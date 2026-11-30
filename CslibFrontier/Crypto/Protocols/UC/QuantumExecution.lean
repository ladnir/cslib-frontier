/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Quantum controllers at the classical ports of a UC execution

A controller can query its quantum device and send classical requests to a closed machine, such
as `UC.execMachine π A k C`. A device operation uses the same finite oracle throughout the run
and preserves the classical machine state. A port request updates that state and returns the
word from the machine's interface, retaining the joint density matrix of the device and reference.

`QuantumExecution.run_classicalOnly` recovers the machine's ordinary output law for any
classical word caller, including off-image requests. A lowered typed caller recovers the original
typed law when its replies fit the decoding bound. These are original execution identities.
The controller's running time, register width and server's running time require separate bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC.QuantumExecution

open Cslib.Probability Cslib.Quantum

variable {ι α Ref : Type} {E : ι → Type} {a b m : ℕ} [Fintype Ref] [DecidableEq Ref]

/-- Interpret the device channels with the native controller handler. The service channels call
the machine through its total word encoding; their replies retain their full encoded lengths. -/
@[expose] noncomputable def wordHandler (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) :
    (DeviceOperation ⊕ I.Channel) × List Bool → StateT (DeviceState m Ref M.State) PMF (List Bool)
  | (.inl op, w) => deviceWordHandler H
      (fun (q : Empty × List Bool) (_ : M.State) => (q.1.elim : PMF ((Fin 0 → Bool) × M.State)))
      (.inl op, w)
  | (.inr op, w) => fun s =>
      (I.encodeOracle (fun q t => Machine.closeEval ((M.handle q).run t))
        (op, w) s.serviceState).map fun p => (p.1, { s with serviceState := p.2 })

/-- A service request updates only the classical machine state and uses the same normalization
of off-image words as the standalone word interface. -/
theorem wordHandler_service (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) (op : I.Channel) (w : List Bool)
    (s : DeviceState m Ref M.State) :
    wordHandler M I H (.inr op, w) s =
      (I.encodeOracle (fun q t => Machine.closeEval ((M.handle q).run t))
        (op, w) s.serviceState).map (fun p => (p.1, { s with serviceState := p.2 })) := rfl

/-- A canonical coherent query acts on the active register with the supplied oracle. -/
theorem wordHandler_query (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) (s : DeviceState m Ref M.State) :
    wordHandler M I H (.inl .query, []) s = PMF.pure ([], s.instruction H .query) := by
  change deviceWordHandler H _ (DeviceRequest.encode (.query : DeviceRequest m Empty)) s = _
  rw [deviceWordHandler_encode, deviceHandler_query]

/-- A canonical wire measurement returns its bit and the corresponding joint conditional state. -/
theorem wordHandler_measure (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) (wire : Fin m) (s : DeviceState m Ref M.State) :
    wordHandler M I H (.inl .measure, Turing.MultiTapeTM.encUnary wire.val) s =
      (s.measure (fun x => x wire)).map (fun p => ([p.1], p.2)) := by
  change deviceWordHandler H _ (DeviceRequest.encode (.measure wire : DeviceRequest m Empty)) s = _
  rw [deviceWordHandler_encode, deviceHandler_measure]

/-- Initialize the endpoint once, run the controller from the supplied joint density matrix,
and return its observable result. The machine's private state stays behind its interface. -/
noncomputable def run (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool)
    (controller : WordOracleComp (DeviceOperation ⊕ I.Channel) α)
    (ρ : Matrix ((Fin m → Bool) × Ref) ((Fin m → Bool) × Ref) ℂ) (hρ : IsDensityMatrix ρ) :
    PMF α :=
  M.init.eval.bind fun s =>
    (ProbOracleComp.runWith (wordHandler M I H) controller ⟨ρ, hρ, s⟩).map Prod.fst

/-- Forward the private coins and classical service calls of a word client on the extended
interface. The client issues no quantum device commands. -/
def classicalOnly {Operation : Type} (p : WordOracleComp Operation α) :
    WordOracleComp (DeviceOperation ⊕ Operation) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (.inr q.1, q.2)) p

/-- For an exclusively classical client the entire final joint state has its initial density
matrix and the machine state returned by the ordinary encoded execution. -/
theorem runWith_classicalOnly (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) (p : WordOracleComp I.Channel α)
    (s : DeviceState m Ref M.State) :
    ProbOracleComp.runWith (wordHandler M I H) (classicalOnly p) s =
      (ProbOracleComp.runWith (I.encodeOracle (fun q t => Machine.closeEval ((M.handle q).run t)))
        p s.serviceState).map (fun x => (x.1, { s with serviceState := x.2 })) := by
  rw [classicalOnly, ProbOracleComp.runWith_simulate]
  symm
  exact ProbOracleComp.runWith_map_state (I.encodeOracle (fun q t =>
    Machine.closeEval ((M.handle q).run t))) _ (fun t => ({ s with serviceState := t } :
      DeviceState m Ref M.State)) (fun ⟨c, w⟩ t => by rw [ProbOracleComp.runWith_query]; rfl)
    p s.serviceState

private theorem runWith_closeHandle (M : Machine OracleSpec.empty E) (p : ProbOracleComp E α)
    (s : M.State) :
    ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) p s =
      Machine.closeEval (M.runFrom p s) := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure x => simp
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, Machine.runFrom_bind, Machine.runFrom_sample,
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
      Function.comp_def, ih]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.closeEval_bind, ih]

private theorem run_classicalOnly_of_runWith_eq (M : Machine OracleSpec.empty E)
    (I : WordInterface E) (H : (Fin a → Bool) → Fin b → Bool)
    (word : WordOracleComp I.Channel α) (typed : ProbOracleComp E α)
    (h : ∀ s, ProbOracleComp.runWith
      (I.encodeOracle (fun q t => Machine.closeEval ((M.handle q).run t))) word s =
      ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) typed s)
    (ρ : Matrix ((Fin m → Bool) × Ref) ((Fin m → Bool) × Ref) ℂ) (hρ : IsDensityMatrix ρ) :
    run M I H (classicalOnly word) ρ hρ = (M.run typed).eval := by
  change _ = Machine.closeEval (M.link typed)
  simp only [run, runWith_classicalOnly, h, runWith_closeHandle, PMF.map_comp, Function.comp_def,
    Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]

/-- With arbitrary classical word calls and arbitrary reply lengths, the controller's output
has precisely the ordinary machine law using the word interface's normalization of requests. -/
theorem run_classicalOnly (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) (p : WordOracleComp I.Channel α)
    (ρ : Matrix ((Fin m → Bool) × Ref) ((Fin m → Bool) × Ref) ℂ) (hρ : IsDensityMatrix ρ) :
    run M I H (classicalOnly p) ρ hρ =
      (M.run (I.toOracleCodec.adapt (I.normalizeRequests p))).eval :=
  run_classicalOnly_of_runWith_eq M I H _ _ (I.runWith_encodeOracle_eq_adapt_normalizeRequests _ p)
    ρ hρ

/-- A typed classical environment, lowered with a bound covering all supported replies,
has exactly its ordinary output law. Choosing `M = execMachine π A k C` gives the law of
`UC.exec`, including initialization of the protocol and adversary. -/
theorem run_classicalOnly_lowerWith (M : Machine OracleSpec.empty E) (I : WordInterface E)
    (H : (Fin a → Bool) → Fin b → Bool) (p : ProbOracleComp E α) (limit : ℕ)
    (hfit : ∀ q s, ∀ x ∈ (Machine.closeEval ((M.handle q).run s)).support,
      (I.reply q x.1).length ≤ limit)
    (ρ : Matrix ((Fin m → Bool) × Ref) ((Fin m → Bool) × Ref) ℂ) (hρ : IsDensityMatrix ρ) :
    run M I H (classicalOnly (p.lowerWith I limit)) ρ hρ = (M.run p).eval :=
  run_classicalOnly_of_runWith_eq M I H _ _ (ProbOracleComp.runWith_lowerWith I _ hfit p) ρ hρ

end Cslib.Crypto.Protocols.UC.QuantumExecution
