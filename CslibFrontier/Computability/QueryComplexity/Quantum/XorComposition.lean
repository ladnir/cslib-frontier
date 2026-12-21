/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-! # Composition of XOR gates -/

@[expose] public section

namespace Cslib.Quantum

variable {a b : ℕ}

/-- **Two XOR permutations compose** to the XOR permutation of the pointwise XOR. -/
theorem xorPerm_xorPerm (f g : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) :
    xorPerm f (xorPerm g z) = xorPerm (f + g) z := by
  rw [xorPerm_apply, fstBits_xorPerm, sndBits_xorPerm, xorPerm_apply]
  congr 1
  exact add_right_comm _ _ _ |>.trans (add_assoc _ _ _)

/-- **Two XOR oracle gates compose** to the XOR oracle gate of the pointwise XOR of their
functions: `O_f O_g = O_{f ⊕ g}`. -/
theorem xorGate_mul (f g : (Fin a → Bool) → Fin b → Bool) :
    xorGate f * xorGate g = xorGate (f + g) := by
  apply Subtype.ext
  ext y z
  change ((xorGate f : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) *
    (xorGate g : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ)) y z = _
  simp only [Matrix.mul_apply, xorGate_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, xorPerm_xorPerm]

end Cslib.Quantum
