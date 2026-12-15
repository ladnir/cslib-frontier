/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.CleanXor
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources

/-!
# Gate count and encoding length for clean XOR compilation

Forward computation and uncomputation contribute the same number of gates. The output copy
contributes one CNOT per output. The encoded length includes unary wire indices and list framing.

## Main results

* `Cslib.Quantum.CleanXor.length_xorCodes`: exact elementary gate count.
* `Cslib.Quantum.CleanXor.length_xorCodes_le`: upper bound in terms of source gates and outputs.
* `Cslib.Quantum.CleanXor.length_encoding_xorCodes_le`: bound on the encoded gate list.
-/

public section

namespace Cslib.Quantum.CleanXor

open Circuits.Boolean Reversible Turing.MultiTapeTM

/-- Clean compilation uses two copies of the evaluator length and one CNOT per output. -/
theorem length_xorCodes (n : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    (xorCodes n c).length = 2 * (codes n (n + c.1.length) c.1).length + c.2.length := by
  simp only [xorCodes, List.length_append, List.length_reverse, length_outputCopyCodes]
  omega

/-- Each source gate contributes at most six elementary gates and each output contributes one. -/
theorem length_xorCodes_le (n : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    (xorCodes n c).length ≤ 6 * c.1.length + c.2.length := by
  rw [length_xorCodes]
  have h := length_codes_le n (n + c.1.length) c.1
  omega

/-- The gate-list description has bounded length in the unary wire encoding, including framing. -/
theorem length_encoding_xorCodes_le (n : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    (encList encGateCode (xorCodes n c)).length ≤
      (6 * c.1.length + c.2.length) * (12 * (n + scratch c + c.2.length) + 1) := by
  refine (length_encGateCodes_le (m := n + scratch c + c.2.length) ?_).trans
    (Nat.mul_le_mul_right _ (length_xorCodes_le n c))
  intro g hg
  change g ∈ samplerClassicalCodes n c ++ (codes n (n + c.1.length) c.1).reverse at hg
  have hmem : g ∈ samplerClassicalCodes n c := by
    rcases List.mem_append.mp hg with hg | hg
    · exact hg
    · exact List.mem_append.mpr (Or.inl (List.mem_reverse.mp hg))
  simpa only [samplerWidth, samplerOutputStart, samplerZero, scratch, Nat.add_assoc] using
    (isClassical_samplerClassicalCodes n c g hmem).2

end Cslib.Quantum.CleanXor
