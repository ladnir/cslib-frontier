/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSample
public import CslibFrontier.Crypto.Computational.LWE.Basic

/-! # Decision LWE against quantum tests with classical advice -/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Cslib.Probability

/-- One decision-LWE instance with a fresh uniform secret and independent errors.
The challenge is the ordinary row-major binary encoding of the augmented matrix
over the power-of-two residue ring, in both worlds. -/
def NonuniformQuantumDecisionLWE (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : Prop :=
  NonuniformQuantumIndistinguishable (fun _ => Matrix.toBinary)
    (fun k => LWE.publicMatrixLaw (n k) (m k) (noise k))
    (fun k => PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k))))

end Cslib.Crypto
