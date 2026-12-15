/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.CleanXor.Uniform
import CslibFrontier.Computability.Circuit.Quantum.CleanXor.Resources
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Clean XOR client tests

Compile a growing function with more answer bits than input bits. Check the resulting
coherent semantics on an arbitrary reference and the exact gates on small basis examples.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CleanXor

open Cslib.Quantum Cslib.Quantum.CleanXor Turing.MultiTapeTM

private def duplicate (k : ℕ) (x : Fin k → Bool) := Fin.append x x

private theorem duplicate_family :
    Nonempty (Family encUnary id (fun k => k + k) duplicate) := by
  apply exists_family (F := fun p => p.2 ++ p.2) (by fun_prop) (by fun_prop) (by fun_prop)
  intro k x
  simp [duplicate, List.ofFn_fin_append]

example (k r : ℕ) (v : (Fin k → Bool) → (Fin (k + k) → Bool) → (Fin r → Bool) → ℂ) :
    ∃ D : Family encUnary id (fun j => j + j) duplicate,
      ((Circuit.ofCodes (k + D.work k + (k + k)) (D.gates k)).mapWires (Fin.castAddEmb r)).eval
        (∑ x, ∑ y, ∑ z, v x y z • ket (Fin.append (frame (D.work k) x y) z)) =
      ∑ x, ∑ y, ∑ z, v x y z • ket
        (Fin.append (frame (D.work k) x (fun j => y j ^^ Fin.append x x j)) z) := by
  obtain ⟨D⟩ := duplicate_family
  exact ⟨D, D.coherent k v⟩

-- One negation, two copies of its output, then uncomputation.
example : (xorCodes 1 ([(.not, [0])], [1, 1])).length = 6 := by decide

example : GateCode.classicalRun (xorCodes 1 ([(.not, [0])], [1, 1]))
    (frame 2 (fun _ : Fin 1 => false) (fun i : Fin 2 => decide (i.val = 0))) =
    frame 2 (fun _ : Fin 1 => false) (fun i : Fin 2 => decide (i.val = 1)) := by
  funext i
  fin_cases i <;> decide

example : xorCodes 0 ([], []) = [] := by rfl

end CslibFrontierTests.CleanXor
