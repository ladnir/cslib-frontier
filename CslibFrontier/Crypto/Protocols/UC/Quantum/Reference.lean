/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages

/-!
# External reference measurements in a two-controller execution

The environment and adversary may start entangled with a third register that belongs to neither
of them. After every adaptive execution, measuring that register has the same distribution as
before the first activation, averaged over the classical outputs. The individual outcomes of an
actor's measurement may determine the conditional reference state.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

open Cslib.Quantum Matrix Finset
open scoped Kronecker ComplexOrder

variable {Ref B : Type} [Fintype Ref] [DecidableEq Ref] [Fintype B]

private noncomputable def onReference (T : Type) [Fintype T] [DecidableEq T] (V : POVM B Ref) :
    POVM B (T × Ref) where
  effect b := (1 : Matrix T T ℂ) ⊗ₖ V.effect b
  posSemidef b := Matrix.PosSemidef.one.kronecker (V.posSemidef b)
  sum_effect := by
    have h : ∑ b, (1 : Matrix T T ℂ) ⊗ₖ V.effect b =
        (1 : Matrix T T ℂ) ⊗ₖ ∑ b, V.effect b := by
      ext ⟨i, r⟩ ⟨j, t⟩
      simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
    rw [h, V.sum_effect, one_kronecker_one]

private theorem right_measure (T : Type) [Fintype T] [DecidableEq T] (V : POVM B Ref)
    (ρ : Matrix (T × Ref) (T × Ref) ℂ) (hρ : IsDensityMatrix ρ) :
    (onReference T V).measureDensity ρ hρ =
      V.measureDensity (partialTraceLeft ρ) hρ.partialTraceLeft := by
  ext b
  simp only [POVM.measureDensity_apply, POVM.densityProb, onReference]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    partialTraceLeft_apply]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

variable {z a x y : ℕ} {St : Type}

/-- The law of measuring the external reference after tracing out both active registers. -/
@[expose] noncomputable def externalReadout (V : POVM B Ref)
    (s : JointRegisters z a Ref St) : PMF B :=
  V.measureDensity (partialTraceLeft (partialTraceLeft s.density))
    s.isDensityMatrix.partialTraceLeft.partialTraceLeft

private theorem externalReadout_swap (V : POVM B Ref) (s : JointRegisters z a Ref St) :
    externalReadout V (JointRegisters.swap s) = externalReadout V s := by
  have hm : partialTraceLeft (partialTraceLeft (JointRegisters.swap s).density) =
      partialTraceLeft (partialTraceLeft s.density) := by
    ext r t
    simp only [partialTraceLeft_apply, JointRegisters.swap_density_apply]
    rw [Finset.sum_comm]
  unfold externalReadout
  congr 1

private theorem externalReadout_eq (V : POVM B Ref) (s : JointRegisters z a Ref St) :
    s.referenceMeasure (onReference (Fin a → Bool) V) = externalReadout V s := by
  rw [DeviceState.referenceMeasure, externalReadout]
  exact right_measure _ V _ _

private theorem first_preserves (V : POVM B Ref) (H : (Fin x → Bool) → Fin y → Bool)
    (q : DeviceOperation × List Bool) (s : JointRegisters z a Ref St) :
    (JointRegisters.firstWord H q s).bind (fun v => externalReadout V v.2) =
      externalReadout V s := by
  simpa only [externalReadout_eq] using
    JointRegisters.firstWord_referenceMeasure (onReference (Fin a → Bool) V) H q s

private theorem second_preserves (V : POVM B Ref) (H : (Fin x → Bool) → Fin y → Bool)
    (q : DeviceOperation × List Bool) (s : JointRegisters z a Ref St) :
    (JointRegisters.secondWord H q s).bind (fun v => externalReadout V v.2) =
      externalReadout V s := by
  simpa only [externalReadout_eq, externalReadout_swap] using
    JointRegisters.secondWord_referenceMeasure (onReference (Fin z → Bool) V) H q s

omit [Fintype B] in
private theorem adaptive_readout {Q State α : Type} {port : Q → Type}
    (handler : (q : Q) → StateT State PMF (port q)) (read : State → PMF B)
    (h : ∀ q s, (handler q s).bind (fun v => read v.2) = read s)
    (program : ProbOracleComp port α) (s : State) :
    (ProbOracleComp.runWith handler program s).bind (fun v => read v.2) = read s := by
  induction program using ProbOracleComp.induction generalizing s with
  | pure x => simp
  | sample_bind k cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    simp only [ih, PMF.bind_const]
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    simp only [ih]
    exact h q s

variable {ιP ιN ιE α : Type} {P : ιP → Type} {N : ιN → Type} {E : ιE → Type}

/-- After discarding the classical outputs of both controllers, measuring the external reference
has its initial law throughout an adaptive interaction with the classical endpoint. -/
theorem runWith_externalReadout (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α) (V : POVM B Ref) (t : A.State)
    (s : JointRegisters z a Ref M.State) :
    (ProbOracleComp.runWith (separateHandler M H A) Z (t, s)).bind
      (fun (_, _, joint) => externalReadout V joint) = externalReadout V s := by
  apply adaptive_readout (separateHandler M H A) (fun pair => externalReadout V pair.2)
  rintro (q | q) ⟨t, s⟩
  · rw [separateHandler_direct, PMF.bind_map]
    cases q with
    | inl device =>
      rw [environmentPort_device]
      exact first_preserves V H device s
    | inr party =>
      rw [environmentPort_endpoint, PMF.bind_map]
      exact PMF.bind_const _ (externalReadout V s)
  · rw [separateHandler_activate, PMF.bind_map]
    refine adaptive_readout (adversaryPort M H) (externalReadout V) ?_ _ s
    rintro (device | network) joint
    · rw [adversaryPort_device]
      exact second_preserves V H device joint
    · rw [adversaryPort_endpoint, PMF.bind_map]
      exact PMF.bind_const _ (externalReadout V joint)

end Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages
