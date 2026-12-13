/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)


public import CslibFrontier.Crypto.Computational.LWE.QuantumAdvice
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal

/-!
# From input-dependent quantum advice to the ordinary key experiment

The environment's state may depend on the entire classical auxiliary word.
Fixing these words produces one sequence of states before the challenge is drawn.
The two experiments below still use the original reader and its original inputs.
-/

public section

namespace Cslib.Crypto.LWE

open Protocols.UC Protocols.UC.Quantum Cslib.Probability Cslib.Quantum

/-- The word reader can make adaptive repeated requests. Only the security
assumption sees a closed device program with an ordinary input word. -/
theorem keyTest_of_uniformTester {n m w : ℕ → ℕ}
    {noise : ∀ k, PMF (ZMod (2 ^ w k))}
    (hard : QuantumAdviceDecisionLWE n m w noise)
    (D : ℕ → QEnvironmentOn (fun _ (_ : Unit) => Empty) (fun _ => List Bool))
    (lend : ∀ _ : ℕ, Unit → Empty ≃ Fin 0)
    (hD : Computational.Global.UniformTester (DepQEnvironmentOn.diagonal D)
      (cardS := fun _ _ => 0) keyWordPort lend) :
    Computational.AdviceClose
      (fun k z => (publicMatrixLaw (n k) (m k) (noise k)).bind fun key =>
        readOnlyTest (D k) k z (Matrix.toBinary key))
      (fun k z =>
        (PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))).bind
          fun key => readOnlyTest (D k) k z (Matrix.toBinary key)) := by
  intro z hz
  obtain ⟨a, ha⟩ := hD.specialize z
  let reader : ℕ → QEnvironmentOn (fun _ (_ : Unit) => Empty) (fun _ => List Bool) :=
    fun k => { D k with init := fun j _ => (D k).init j (z j) }
  exact hard.key_test_negligible (D := reader) (a := a) (lend := lend) ha hz

end Cslib.Crypto.LWE
