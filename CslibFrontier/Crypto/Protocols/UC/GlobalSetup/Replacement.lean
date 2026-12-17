/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Forwarding

/-!
# Single-child replacement at the plain UC overhead

The child simulator and setup forwarding share an activation budget. After lifting a
dummy simulator through a caller, its extra call already covers the setup branch.
Consequently the same simulator polynomial works for plain and shared-setup UC.
These are call bounds for static corruptions, without a running-time claim.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {Q In Out N R U V X Y M L : Type} {B : Q → Type}
    {G : GlobalSetup B} {π : GlobalProtocol n X Y N R B} {φ : GlobalProtocol n X Y U V B}
    {ρ : GlobalHybridProtocol n In Out M L X Y B}

/-- Attach the actual adversary to the dummy simulator. Any polynomial covering the
two alternative branches suffices, including the original budget at an empty setup. -/
theorem GEmulatesDummyWithin.attach {pD p : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyWithin G π φ pD ε)
    (hp : ∀ k, Ambient.forwardBound Q (pD.eval k) ≤ p.eval k) :
    GEmulatesWithin G π φ (compSimPoly p) (fun pA pZ => ε (absorbPoly pZ pA)) := by
  obtain ⟨D, hD, he⟩ := h.gEmulatesBlackBoxWithin
  intro AQ AR A pA hA
  refine ⟨gCompSim D A, pA * (p + 1) + p, ?_, simPolyBound_compSim p pA, he AQ AR A pA hA⟩
  intro k C
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact (Ambient.gCompSim_bound (D := D) (A := A) (k := k) (C := C) (hD k C) (hA k C)).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hp k))) (hp k))

/-- Replacing one child sharing the setup has the same overhead and advantage
transformation as `EmulatesWithin.compose`. No monotonicity assumption on the error
function is needed. -/
theorem GEmulatesWithin.compose_tight {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : GEmulatesWithin G π φ g ε)
    (hρ : ρ.PolyBounded pρ) :
    GEmulatesWithin G (gCompose ρ π) (gCompose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  obtain ⟨pD, hg, hD⟩ := h.gEmulatesDummyWithin
  apply (hD.compose hρ).attach
  intro k
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  rw [Ambient.forwardBound_pos Q (Nat.le_add_left 1 _)]
  exact Nat.succ_le_succ (hg.le_eval_comp k)

end Cslib.Crypto.Protocols.UC
