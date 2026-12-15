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
# A qubit moved from the environment to the adversary and back

The environment lends its wire to the adversary, which swaps it into its own register. While the
adversary holds the qubit, the environment's wire reads `0` and the adversary's wire reads the
environment's bit (`transfer_basis`). When the adversary swaps it back on a later activation, the
state is the original one: for every joint initial state, entangled with any reference, a
Hadamard before and after the round trip leaves the environment's readout law unchanged
(`roundTrip_preserves`).
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumTransfer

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

/-- A placed classical reversible gate sends a basis state to the basis state `y` that agrees with
the permuted bits on the gate's wires and with the old ones elsewhere. -/
theorem evolve_basis_ofPerm {N k : ℕ} (w : Fin k ↪ Fin N) (σ : Equiv.Perm (Fin k → Bool))
    (x y : Fin N → Bool) (hy : ∀ i, y (w i) = σ (x ∘ w) i)
    (hoff : ∀ j, (¬∃ i, w i = j) → y j = x j) :
    (basis x).evolve (place w (Gate.ofPerm σ)) = basis y := by
  have hy' : (splitEquiv w).symm (σ (x ∘ w), (splitEquiv w x).2) = y := by
    funext j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [splitEquiv_symm_apply_wire, hy]
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, hoff j hj, splitEquiv_apply_snd]
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    simp only [basis]
    rw [← prodState_ket x (), densityConj_kronecker_pureState, ← prodState_ket y ()]
    congr 2
    rw [← hy', ← PlacedGate.eval_ofPerm_ket σ w x]
    rfl
  · rfl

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

/-- The adversary's commands: swap the lent wire in, read its own wire, swap the lent wire out. -/
inductive Cmd | take | peek | give
  deriving DecidableEq

/-- The adversary's register: its own wire, then the wire lent by the environment. -/
abbrev AdvPorts := QPorts (Fin 1 ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty ⊕ₒ
  netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)

/-- Exchange two bits. -/
def swapBits (x : Fin 2 → Bool) : Fin 2 → Bool := ![x 1, x 0]

theorem swapBits_involutive : Function.Involutive swapBits := fun x => by
  funext i
  fin_cases i <;> rfl

/-- Exchange two wires. -/
noncomputable def swapGate : Gate 2 := Gate.ofInvolutive swapBits swapBits_involutive

/-- The adversary's own wire and the lent wire, in that order. -/
def ownLent : Fin 2 ↪ Fin 1 ⊕ Fin 1 := ⟨![.inl 0, .inr 0], by decide⟩

/-- Swap the lent wire with the adversary's own wire. -/
noncomputable abbrev swapOp : QOp (Fin 1 ⊕ Fin 1) := ⟨2, ownLent, .unitary swapGate⟩

/-- Read the adversary's own wire. -/
abbrev peekOp : QOp (Fin 1 ⊕ Fin 1) := ⟨1, Function.Embedding.inl, .measure⟩

/-- Holds whatever is swapped into its one wire. -/
noncomputable abbrev holder :
    QAdversary 1 Unit Unit Unit Unit Cmd Bool (fun _ => 1) (fun _ => 1)
      (fun _ : Empty => Empty) OracleSpec.empty := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .take => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl swapOp))
          pure (false, s)
      | .peek => fun s => do
          let b ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl peekOp))
          pure (b 0, s)
      | .give => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl swapOp))
          pure (false, s) }

abbrev EnvPorts := qexecSpec 1 Unit Unit Cmd Bool (Fin 1) (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty

/-- The environment lends its only wire on every activation. -/
def lend : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- Read the environment's wire. -/
abbrev readZ : QOp (Fin 1) := ⟨1, Function.Embedding.refl _, .measure⟩

/-- Hadamard on the environment's wire. -/
noncomputable abbrev hadZ : QOp (Fin 1) := ⟨1, Function.Embedding.refl _, .unitary Gate.hadamard⟩

/-- Lend the wire, read the own wire (now empty), let the adversary read the qubit, take it back,
read it, and report `f` of the three readouts. -/
def transferEnv (f : Bool → Bool → Bool → Bool) :
    QEnvironment 1 Unit Unit Cmd Bool (fun _ => 1) (fun _ => 1) (fun _ : Empty => Empty) OracleSpec.empty :=
      fun _ _ => do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.take, lend⟩))
  let z₁ ← ProbOracleComp.query (spec := EnvPorts) (.inl (.inl readZ))
  let a ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.peek, lend⟩))
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.give, lend⟩))
  let z₂ ← ProbOracleComp.query (spec := EnvPorts) (.inl (.inl readZ))
  pure (f (z₁ 0) a (z₂ 0))

/-- Hadamard, a round trip through the adversary, Hadamard, and a readout. -/
noncomputable def roundTripEnv :
    QEnvironment 1 Unit Unit Cmd Bool (fun _ => 1) (fun _ => 1) (fun _ : Empty => Empty) OracleSpec.empty :=
      fun _ _ => do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inl (.inl hadZ))
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.take, lend⟩))
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨.give, lend⟩))
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inl (.inl hadZ))
  let z ← ProbOracleComp.query (spec := EnvPorts) (.inl (.inl readZ))
  pure (z 0)

noncomputable abbrev TransferWorld (κ : ℕ) := world echo noHybrid holder ∅ 1 κ

/-- The only state of the world. -/
noncomputable def worldState (κ : ℕ) : (TransferWorld κ).State := ((), (), PUnit.unit)

/-- Where the swapped pair lies in the joint register. -/
abbrev swapWires : Fin 2 ↪ Fin 1 ⊕ Fin 1 := ownLent.trans (resolve lend)

/-- Where the environment's wire lies in the joint register. -/
abbrev envWire : Fin 1 ↪ Fin 1 ⊕ Fin 1 := (Function.Embedding.refl _).trans Function.Embedding.inl

/-- Where the adversary's wire lies in the joint register. -/
abbrev advWire : Fin 1 ↪ Fin 1 ⊕ Fin 1 := Function.Embedding.inl.trans (resolve lend)

theorem step_read (κ : ℕ) (s : (TransferWorld κ).State) :
    ((TransferWorld κ).handle (.inl (.inl readZ))).run s =
      (fun r => (r, s)) <$> ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨1, envWire, .measure⟩ := by
  rfl

theorem step_had (κ : ℕ) (s : (TransferWorld κ).State) :
    ((TransferWorld κ).handle (.inl (.inl hadZ))).run s =
      (fun r => (r, s)) <$> ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨1, envWire, .unitary Gate.hadamard⟩ := by
  rfl

theorem step_swap (κ : ℕ) (c : Cmd) (hc : c ≠ .peek) (s : (TransferWorld κ).State) :
    ((TransferWorld κ).handle (.inr (.inr ⟨c, lend⟩))).run s =
      (fun _ => (false, s)) <$> ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨2, swapWires, .unitary swapGate⟩ := by
  cases c
  · rfl
  · exact absurd rfl hc
  · rfl

theorem step_peek (κ : ℕ) (s : (TransferWorld κ).State) :
    ((TransferWorld κ).handle (.inr (.inr ⟨.peek, lend⟩))).run s =
      (fun b => (b 0, s)) <$> ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨1, advWire, .measure⟩ := by
  rfl

/-! ### The qubit moves -/

theorem run_transfer (κ : ℕ) (z : List Bool) (f : Bool → Bool → Bool → Bool) :
    (TransferWorld κ).runFrom (transferEnv f κ z) (worldState κ) = (do
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨2, swapWires, .unitary swapGate⟩
      let z₁ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1)) ⟨1, envWire, .measure⟩
      let a ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1)) ⟨1, advWire, .measure⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨2, swapWires, .unitary swapGate⟩
      let z₂ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1)) ⟨1, envWire, .measure⟩
      pure (f (z₁ 0) (a 0) (z₂ 0), worldState κ)) := by
  simp only [transferEnv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rw [step_swap _ _ (by decide)]
  simp only [bind_map_left]
  rw [step_read]
  simp only [bind_map_left]
  rw [step_peek]
  simp only [bind_map_left]
  rw [step_swap _ _ (by decide)]
  simp only [bind_map_left]
  rw [step_read]
  simp only [bind_map_left]

theorem swap_basis (b c : Bool) :
    (basis ![b, c]).evolve (place (swapWires.trans finSumFinEquiv.toEmbedding) swapGate) =
      basis ![c, b] := by
  apply evolve_basis_ofPerm
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    exact absurd (by fin_cases j <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]) hj

/-- **The qubit moves.** With the environment's wire in the basis state `b` and the adversary's in
`0`: after lending, the environment reads `0` and the adversary reads `b`; after the adversary
gives the wire back, the environment reads `b`. -/
theorem transfer_basis (κ : ℕ) (z : List Bool) (b : Bool) (f : Bool → Bool → Bool → Bool) :
    qexec echo noHybrid holder ∅ (transferEnv f) κ z (basis ![b, false]) =
      PMF.pure (f false b b) := by
  unfold qexec
  rw [link_of_init _ (worldState κ) rfl, run_transfer]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, jointHandler_unitary, jointHandler_measure, PMF.pure_bind]
  rw [swap_basis, measure_basis]
  erw [PMF.pure_bind]
  rw [measure_basis]
  erw [PMF.pure_bind]
  rw [swap_basis, measure_basis]
  erw [PMF.pure_bind, PMF.pure_map]
  rfl

/-! ### The state survives the round trip -/

theorem run_roundTrip (κ : ℕ) (z : List Bool) :
    (TransferWorld κ).runFrom (roundTripEnv κ z) (worldState κ) = (do
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨1, envWire, .unitary Gate.hadamard⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨2, swapWires, .unitary swapGate⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨2, swapWires, .unitary swapGate⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1))
        ⟨1, envWire, .unitary Gate.hadamard⟩
      let r ← ProbOracleComp.query (spec := QDevice (Fin 1 ⊕ Fin 1)) ⟨1, envWire, .measure⟩
      pure (r 0, worldState κ)) := by
  simp only [roundTripEnv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rw [step_had]
  simp only [bind_map_left]
  rw [step_swap _ _ (by decide)]
  simp only [bind_map_left]
  rw [step_swap _ _ (by decide)]
  simp only [bind_map_left]
  rw [step_had]
  simp only [bind_map_left]
  rw [step_read]
  simp only [bind_map_left]

theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, Submonoid.coe_one]
  ext y x
  simp only [swapGate, Gate.ofInvolutive, Matrix.mul_apply, Gate.ofPerm_apply, Matrix.one_apply,
    Function.Involutive.coe_toPerm]
  rw [Finset.sum_eq_single (swapBits x) (fun b _ hb => by simp [hb]) (by simp)]
  simp [swapBits_involutive x]

/-- **The state survives the round trip.** For every joint initial state, entangled with any
reference, sending the environment's qubit to the adversary and back between two Hadamards gives
the readout law of the environment's wire in the initial state. -/
theorem roundTrip_preserves (κ : ℕ) (z : List Bool) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : QInit 1 1 Ref) :
    qexec echo noHybrid holder ∅ roundTripEnv κ z ρ =
      (ρ.measure (fun x => x ∘ (envWire.trans finSumFinEquiv.toEmbedding))).map
        (fun p => p.1 0) := by
  unfold qexec
  rw [link_of_init _ (worldState κ) rfl, run_roundTrip]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, jointHandler_unitary, jointHandler_measure, PMF.pure_bind]
  rw [← DeviceState.evolve_mul (place (swapWires.trans finSumFinEquiv.toEmbedding) swapGate),
    ← map_mul, swapGate_mul_self, map_one, DeviceState.evolve_one, ← DeviceState.evolve_mul,
    ← map_mul, Gate.hadamard_mul_self, map_one, DeviceState.evolve_one]
  exact map_bind_pure _ _

end CslibFrontierTests.Crypto.UCQuantumTransfer
