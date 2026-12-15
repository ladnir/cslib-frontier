/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Laws
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-!
# Phase coherence across activations

The adversary applies a Hadamard to its own wire in one activation and another Hadamard in a later
one. In between, the environment calls an honest party and activates the adversary for a purely
classical network call. The adversary's wire stays in the joint state the whole time, so the two
Hadamards cancel: for every joint initial state the readout has the law of the initial wire
(`phase_preserved`), and from `|0⟩` it reads `0` with certainty (`phase_interference`). Losing the
relative phase between the activations would make that readout uniform.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumRouting

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### Helpers -/

/-- A linked machine whose initial state is deterministic runs the program from that state. -/
theorem link_of_init {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type} (M : Machine I E)
    (s₀ : M.State) (h : M.init = pure s₀) (Z : ProbOracleComp E α) :
    M.link Z = Prod.fst <$> M.runFrom Z s₀ := by
  unfold Machine.link
  rw [h]
  rfl

theorem jointHandler_unitary {a b k : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (w : Fin k ↪ Fin a ⊕ Fin b) (U : Gate k) (s : DeviceState (a + b) Ref σ) :
    jointHandler ⟨k, w, .unitary U⟩ s =
      PMF.pure (α := QDevice (Fin a ⊕ Fin b) ⟨k, w, .unitary U⟩ × DeviceState (a + b) Ref σ)
        ((), s.evolve (place (w.trans finSumFinEquiv.toEmbedding) U)) :=
  rfl

theorem jointHandler_measure {a b k : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (w : Fin k ↪ Fin a ⊕ Fin b) (s : DeviceState (a + b) Ref σ) :
    jointHandler ⟨k, w, .measure⟩ s =
      s.measure (fun x => x ∘ (w.trans finSumFinEquiv.toEmbedding)) :=
  rfl

theorem map_bind_pure {α β γ : Type} (p : PMF α) (f : α → β × γ) :
    (p.bind fun x => PMF.pure (f x)).map Prod.fst = p.map fun x => (f x).1 := by
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- A computational basis state with a trivial reference. -/
noncomputable def basis {N : ℕ} (x : Fin N → Bool) : DeviceState N Unit Unit :=
  ⟨pureState (ket (x, ())), isDensityMatrix_pureState (norm_ket _), ()⟩

theorem measure_basis {N : ℕ} {O : Type} [DecidableEq O] (x : Fin N → Bool)
    (read : (Fin N → Bool) → O) : (basis x).measure read = PMF.pure (read x, basis x) := by
  apply DeviceState.measure_eq_pure_of_branch
  ext ⟨u, _⟩ ⟨v, _⟩
  rw [classicalDensityBranch_apply]
  simp only [basis, pureState_apply, ket_apply, Function.comp_apply, Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

/-! ### The scenario -/

/-- One party that answers every input, and a network port that answers every query. -/
abbrev echo : Protocol 1 Unit Unit Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some (), s)
      | .inr _ => fun s => pure ((), s) }

/-- No hybrid. -/
abbrev noHybrid : ℕ → QFunctionality OracleSpec.empty (fun _ : Empty => Empty)
    OracleSpec.empty := fun _ => QFunctionality.none

/-- The adversary's commands: a Hadamard, a classical network call, a Hadamard and a readout. -/
inductive Cmd | hadamard | ping | readout

abbrev AdvPorts := QPorts (Fin 1 ⊕ Fin 0) (fun _ : Empty => Empty) OracleSpec.empty ⊕ₒ
  netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)

/-- Hadamard on the adversary's own wire. -/
noncomputable abbrev hOp : QOp (Fin 1 ⊕ Fin 0) :=
  ⟨1, Function.Embedding.inl, .unitary Gate.hadamard⟩

/-- Read the adversary's own wire. -/
abbrev mOp : QOp (Fin 1 ⊕ Fin 0) := ⟨1, Function.Embedding.inl, .measure⟩

/-- An adversary with one wire of its own, kept across activations. -/
noncomputable abbrev phaseAdv :
    QAdversary 1 Unit Unit Unit Unit Cmd Bool (fun _ => 0) (fun _ => 1)
      (fun _ : Empty => Empty) OracleSpec.empty := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .hadamard => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl hOp))
          pure (false, s)
      | .ping => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts) (.inr (.inr ()))
          pure (false, s)
      | .readout => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl hOp))
          let b ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl mOp))
          pure (b 0, s) }

abbrev EnvPorts := qexecSpec 1 Unit Unit Cmd Bool (Fin 0) (Fin 0) (fun _ : Empty => Empty) OracleSpec.empty

/-- The environment has no wires and lends none. -/
def lend : Fin 0 ↪ Fin 0 := Function.Embedding.refl _

/-- Hadamard, an honest party call, a classical activation, then Hadamard and readout. -/
def phaseEnv : QEnvironment 1 Unit Unit Cmd Bool (fun _ => 0) (fun _ => 0)
    (fun _ : Empty => Empty) OracleSpec.empty := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.hadamard, lend⟩))
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inl (0, ())))
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.ping, lend⟩))
  let b ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.readout, lend⟩))
  pure !b

noncomputable abbrev PhaseWorld (κ : ℕ) := world echo noHybrid phaseAdv ∅ 0 κ

/-- The only state of the world. -/
noncomputable def phaseState (κ : ℕ) : (PhaseWorld κ).State := ((), (), PUnit.unit)

/-- Where the adversary's own wire lies in the joint register. -/
abbrev advWire : Fin 1 ↪ Fin 0 ⊕ Fin 1 := Function.Embedding.inl.trans (resolve lend)

theorem step_hadamard (κ : ℕ) (s : (PhaseWorld κ).State) :
    ((PhaseWorld κ).handle (.inr (.inr ⟨.hadamard, lend⟩))).run s =
      (fun _ => (false, s)) <$> ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 1))
        ⟨1, advWire, .unitary Gate.hadamard⟩ := by
  rfl

theorem step_party (κ : ℕ) (s : (PhaseWorld κ).State) :
    ((PhaseWorld κ).handle (.inr (.inl (0, ())))).run s = pure (some (), s) := by
  rfl

theorem step_ping (κ : ℕ) (s : (PhaseWorld κ).State) :
    ((PhaseWorld κ).handle (.inr (.inr ⟨.ping, lend⟩))).run s = pure (false, s) := by
  rfl

theorem step_readout (κ : ℕ) (s : (PhaseWorld κ).State) :
    ((PhaseWorld κ).handle (.inr (.inr ⟨.readout, lend⟩))).run s = (do
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 1))
        ⟨1, advWire, .unitary Gate.hadamard⟩
      let b ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 1)) ⟨1, advWire, .measure⟩
      pure (b 0, s)) := by
  rfl

/-- The linked world issues exactly the adversary's three device operations. -/
theorem run_phase (κ : ℕ) (z : List Bool) :
    (PhaseWorld κ).runFrom (phaseEnv κ z) (phaseState κ) = (do
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 1))
        ⟨1, advWire, .unitary Gate.hadamard⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 1))
        ⟨1, advWire, .unitary Gate.hadamard⟩
      let b ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 1)) ⟨1, advWire, .measure⟩
      pure (!b 0, phaseState κ)) := by
  simp only [phaseEnv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rw [step_hadamard]
  simp only [bind_map_left]
  rw [step_party]
  simp only [pure_bind]
  rw [step_ping]
  simp only [pure_bind]
  rw [step_readout]
  simp only [bind_assoc, pure_bind]

/-! ### Results -/

/-- **The phase survives the activations in between.** For every joint initial state, entangled
with any reference, the readout after the two Hadamards has the law of the adversary's wire in the
initial state. -/
theorem phase_preserved (κ : ℕ) (z : List Bool) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : QInit 0 1 Ref) :
    qexec echo noHybrid phaseAdv ∅ phaseEnv κ z ρ =
      (ρ.measure (fun x => x ∘ (advWire.trans finSumFinEquiv.toEmbedding))).map
        (fun p => !p.1 0) := by
  unfold qexec
  rw [link_of_init _ (phaseState κ) rfl, run_phase]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, jointHandler_unitary, jointHandler_measure, PMF.pure_bind]
  rw [← DeviceState.evolve_mul, ← map_mul, Gate.hadamard_mul_self, map_one,
    DeviceState.evolve_one]
  exact map_bind_pure _ _

/-- **Interference is visible.** From `|0⟩` the readout is `0` with certainty, so the environment
outputs `true`. -/
theorem phase_interference (κ : ℕ) (z : List Bool) :
    qexec echo noHybrid phaseAdv ∅ phaseEnv κ z (basis (fun _ => false)) = PMF.pure true := by
  rw [phase_preserved, measure_basis, PMF.pure_map]
  rfl

end CslibFrontierTests.Crypto.UCQuantumRouting
