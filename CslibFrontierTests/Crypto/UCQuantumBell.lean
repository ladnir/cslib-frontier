/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages

/-! Reading a clean ancillary wire preserves the coherence of a Bell pair shared by two actors. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCQuantumBell

open Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum

private abbrev Basis := (Fin 1 → Bool) × (Fin 2 → Bool) × Unit

/-- The first wire of each actor carries the same bit. The second actor also has a zero wire. -/
private def label (bit : Bool) : Basis := (fun _ => bit, fun i => if i = 0 then bit else false, ())

private theorem labels_ne : label false ≠ label true := by decide

private noncomputable def pair : EuclideanSpace ℂ Basis :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (label false) + ket (label true))

private theorem norm_pair : ‖pair‖ = 1 := by
  have h : inner ℂ (ket (label false)) (ket (label true)) = 0 := by
    simp [ket, EuclideanSpace.inner_single_left, labels_ne]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  simp only [norm_ket] at hs
  have hp : ‖ket (label false) + ket (label true)‖ = Real.sqrt 2 := by
    nlinarith [norm_nonneg (ket (label false) + ket (label true)),
      Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [pair, norm_smul, hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

private theorem off_diagonal : pureState pair (label false) (label true) = 1 / 2 := by
  suffices (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by
    simpa [pureState_apply, pair, labels_ne, labels_ne.symm] using this
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem pair_zero (i : Basis) (h : i.2.1 1 ≠ false) : pair.ofLp i = 0 := by
  have hi (bit : Bool) : i ≠ label bit := by
    rintro rfl
    exact h (by simp [label])
  simp [pair, hi]

private abbrev Swapped := (Fin 2 → Bool) × (Fin 1 → Bool) × Unit

private def flip (i : Swapped) : Basis := (i.2.1, i.1, i.2.2)

private theorem ancilla_branch :
    classicalDensityBranch (fun i : Swapped => i.1 1) false
        ((pureState pair).submatrix flip flip) = (pureState pair).submatrix flip flip := by
  ext i j
  rw [classicalDensityBranch_apply]
  by_cases hi : i.1 1 = false <;> by_cases hj : j.1 1 = false
  · simp [hi, hj]
  · simp [hj, Matrix.submatrix_apply, pureState_apply, pair_zero (flip j) hj]
  · simp [hi, Matrix.submatrix_apply, pureState_apply, pair_zero (flip i) hi]
  · simp [hi, Matrix.submatrix_apply, pureState_apply, pair_zero (flip i) hi]

private noncomputable def bellRegisters : JointRegisters 1 2 Unit Unit :=
  ⟨pureState pair, isDensityMatrix_pureState norm_pair, ()⟩

private theorem measure_ancilla {u v : ℕ} (H : (Fin u → Bool) → Fin v → Bool) :
    JointRegisters.secondWord H (.measure, Turing.MultiTapeTM.encUnary 1) bellRegisters =
      PMF.pure ([false], bellRegisters) := by
  have hd : (JointRegisters.swap bellRegisters).density =
      (pureState pair).submatrix flip flip := by
    ext ⟨a, z, r⟩ ⟨b, t, s⟩
    rw [JointRegisters.swap_density_apply]
    rfl
  have hm := DeviceState.measure_eq_pure_of_branch (fun x => x (1 : Fin 2))
    (JointRegisters.swap bellRegisters) false (by rw [hd]; exact ancilla_branch)
  erw [JointRegisters.secondWord_measure H (1 : Fin 2) bellRegisters, hm]
  simp

/-- The reply is zero and the Bell coefficient between |00⟩ and |11⟩ remains one half.
Dephasing the pair during either change of active controller would make this coefficient zero. -/
example {u v : ℕ} (H : (Fin u → Bool) → Fin v → Bool) :
    (JointRegisters.secondWord H (.measure, Turing.MultiTapeTM.encUnary 1) bellRegisters).map
        (fun p => (p.1, p.2.density (label false) (label true))) = PMF.pure ([false], 1 / 2) := by
  rw [measure_ancilla, PMF.pure_map]
  exact congrArg (fun c : ℂ => PMF.pure ([false], c)) off_diagonal

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

private abbrev Permit : Unit → Type := fun _ => Bool
private abbrev Readout : Bool → Type := fun _ => List Bool

private abbrev grant : Machine OracleSpec.empty (Permit ⊕ₒ OracleSpec.empty) where
  State := Unit
  init := pure ()
  handle
    | .inl () => fun s => pure (true, s)
    | .inr e => e.elim

private abbrev reader : Machine (LocalPort OracleSpec.empty) Readout where
  State := Unit
  init := pure ()
  handle permit s := if permit then
    (fun word => (word, s)) <$> ProbOracleComp.query (spec := LocalPort OracleSpec.empty)
      (.inl (.measure, Turing.MultiTapeTM.encUnary 1))
    else pure ([true], s)

private def readAfterGrant : ProbOracleComp (LocalPort Permit ⊕ₒ Readout) (Bool × List Bool) := do
  let permit ← ProbOracleComp.query (spec := LocalPort Permit ⊕ₒ Readout) (.inl (.inr ()))
  let word ← ProbOracleComp.query (spec := LocalPort Permit ⊕ₒ Readout) (.inr permit)
  return (permit, word)

/-- The endpoint grants the read, the second actor returns its ancillary bit, and the final
joint state still has the Bell coefficient between the two distinct basis labels. -/
example {u v : ℕ} (H : (Fin u → Bool) → Fin v → Bool) :
    (ProbOracleComp.runWith (separateHandler grant H reader) readAfterGrant ((), bellRegisters)).map
      (fun (reply, _, registers) => (reply, registers.density (label false) (label true))) =
      PMF.pure ((true, [false]), 1 / 2) := by
  simp only [readAfterGrant, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  erw [separateHandler_direct, environmentPort_endpoint]
  simp only [grant, StateT.run, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]
  erw [separateHandler_activate]
  simp only [reader, ite_true, StateT.run, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  erw [adversaryPort_device, measure_ancilla H]
  simp only [PMF.pure_map, PMF.pure_bind]
  exact congrArg (fun c : ℂ => PMF.pure ((true, [false]), c)) off_diagonal

end CslibFrontierTests.Crypto.UCQuantumBell
