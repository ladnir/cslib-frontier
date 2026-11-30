/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages
public import CslibFrontier.Crypto.Protocols.UC.QuantumExecution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# A quantum word environment in the two-controller execution

The word environment operates on the first register. Its classical requests use both ports of
a single closed machine, with a forwarding actor on the second port. Its device replies,
encoded classical replies, and final joint state have the same law as in the word execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

open Cslib.Probability Cslib.Quantum
open OracleComp (sumHandler)

variable {ιP ιN α : Type} {P : ιP → Type} {N : ιN → Type}

private def endpointQuery (q : ιP ⊕ ιN) :
    ProbOracleComp (LocalPort P ⊕ₒ LocalPort N) ((P ⊕ₒ N) q) :=
  match q with
  | .inl p => ProbOracleComp.query (spec := LocalPort P ⊕ₒ LocalPort N) (.inl (.inr p))
  | .inr n => ProbOracleComp.query (spec := LocalPort P ⊕ₒ LocalPort N) (.inr (.inr n))

private def wordRequest (I : WordInterface (P ⊕ₒ N)) :
    (DeviceOperation ⊕ I.Channel) × List Bool → ProbOracleComp (LocalPort P ⊕ₒ LocalPort N)
      (List Bool)
  | (.inl op, w) => ProbOracleComp.query (spec := LocalPort P ⊕ₒ LocalPort N) (.inl (.inl (op, w)))
  | (.inr c, w) => I.reply (I.decodeQuery c w) <$> endpointQuery (I.decodeQuery c w)

/-- Route device calls to the environment's register. Decode every classical request, call its
typed port, and encode the reply using the same word interface. -/
def wordEnvironment (I : WordInterface (P ⊕ₒ N))
    (prog : WordOracleComp (DeviceOperation ⊕ I.Channel) α) :
    ProbOracleComp (LocalPort P ⊕ₒ LocalPort N) α :=
  ProbOracleComp.simulate (wordRequest I) prog

variable {z a x y : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The translated program preserves the joint law of its result, both registers, the
reference, and the shared endpoint's private state from any starting state. -/
theorem runWith_wordEnvironment (M : Machine OracleSpec.empty (P ⊕ₒ N)) (I : WordInterface (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool)
    (prog : WordOracleComp (DeviceOperation ⊕ I.Channel) α) (s : JointRegisters z a Ref M.State) :
    ProbOracleComp.runWith (sumHandler (environmentPort M H) (adversaryPort M H))
      (wordEnvironment I prog) s = ProbOracleComp.runWith (QuantumExecution.wordHandler M I H)
      prog s := by
  rw [wordEnvironment, ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨op, w⟩ t
  cases op with
  | inl op =>
    simp only [wordRequest, ProbOracleComp.runWith_query, sumHandler, environmentPort_device]
    rfl
  | inr c =>
    rw [wordRequest, ProbOracleComp.runWith_map, QuantumExecution.wordHandler_service,
      WordInterface.encodeOracle_apply]
    cases I.decodeQuery c w with
    | inl p =>
      simp only [endpointQuery, ProbOracleComp.runWith_query, sumHandler, environmentPort_endpoint,
        PMF.map_comp]
      rfl
    | inr n =>
      simp only [endpointQuery, ProbOracleComp.runWith_query, sumHandler, adversaryPort_endpoint,
        PMF.map_comp]
      rfl

/-- With a forwarding actor the initialized execution has the word controller's observable
law. This also applies when the closed machine contains a protocol and a classical adversary. -/
theorem run_wordEnvironment (M : Machine OracleSpec.empty (P ⊕ₒ N)) (I : WordInterface (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (prog : WordOracleComp (DeviceOperation ⊕ I.Channel) α)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) :
    run M H (Machine.id (LocalPort N)) (wordEnvironment I prog) ρ hρ =
      QuantumExecution.run M I H prog ρ hρ := by
  rw [run_eq_inline, Machine.liftRight_id, Machine.link_id, QuantumExecution.run]
  simp only [runWith_wordEnvironment]

end Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages
