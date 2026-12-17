/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Endpoints
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.CallBounds

/-!
# Single-session quantum composition with explicit query budgets

The same lifted simulator works for every corruption set and every environment.
The error is evaluated at the two successive absorption budgets. An arbitrary unitary
counts as one device query, so these bounds concern interaction only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

open scoped NNReal

local instance finiteLendSum {A B : Type} {L : A → Type} {R : B → Type}
    [∀ a, Finite (L a)] [∀ b, Finite (R b)] (q : A ⊕ B) : Finite (Sum.elim L R q) := by
  cases q with
  | inl a => exact inferInstanceAs (Finite (L a))
  | inr b => exact inferInstanceAs (Finite (R b))

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}
  [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
  [∀ k p, Finite (LP k p)] [∀ k q, Finite (LN k q)] [∀ k p, Finite (LS k p)]
  [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
  {π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁}
  {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- Replace a child with an emulating child across arbitrary finite lending interfaces.
The children may have different network requests, replies, loans and private registers. -/
theorem QEmulatesWithin.compose
    {φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂}
    (hρ : ρ.PolyBounded pρ) (h : QEmulatesWithin π φ g ε) :
    QEmulatesWithin (QProtocol.compose ρ π) (QProtocol.compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  obtain ⟨S, pS, hS, hcost, hchild⟩ :=
    h _ _ _ (qDummyAdversary n _ _ (fun k => Sum.elim (LS k) (L₁ k))) 1
      (qDummyAdversary_polyBounded n _ _ _)
  let d := g.comp (Polynomial.X + 1) + 1
  have hD : (qHybridSim LP LN Out NetR S).PolyBounded d :=
    qHybridSim_polyBounded LP LN Out NetR (hS.mono hcost.le_eval_comp)
  intro AdvQ AdvR LA _ A pA hA
  refine ⟨qCompSim (qHybridSim LP LN Out NetR S) A, pA * (d + 1) + d,
    qCompSim_polyBounded hD hA, simPolyBound_compSim d pA, ?_⟩
  intro C Z pZ hZ k z
  rw [qAdvantage_compose]
  exact hchild C _ _
    (qAbsorbHybrid_polyBounded C hρ (qAbsorbAdversary_polyBounded C hA hZ)) k z

/-- Replacing a realization gives the execution with the ideal child. -/
theorem QRealizesWithin.compose
    {F : QIdealFunctionality n SubIn SubOut NQ₂ NR₂ LS L₂}
    (hρ : ρ.PolyBounded pρ) (h : QRealizesWithin π F g ε) :
    QEmulatesWithin (QProtocol.compose ρ π) (QProtocol.compose ρ F.toQProtocol)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) :=
  QEmulatesWithin.compose hρ h

/-- A protocol that realizes a parent functionality with an ideal child still realizes
it with a real implementation, charging the intermediate simulator to the second error. -/
theorem QRealizesWithin.compose_trans {GQ GR : Type} {LG : ℕ → GQ → Type}
    [∀ k q, Finite (LG k q)]
    {F : QIdealFunctionality n SubIn SubOut NQ₂ NR₂ LS L₂}
    {G : QIdealFunctionality n In Out GQ GR LP LG}
    {g' : Polynomial ℕ} {ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : QRealizesWithin π F g ε)
    (hG : QRealizesWithin (QProtocol.compose ρ F.toQProtocol) G g' ε') :
    QRealizesWithin (QProtocol.compose ρ π) G
      (g'.comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ k => ε 1 (absorbPoly (absorbPoly pZ pA) pρ) k +
        ε' ((compSimPoly (g.comp (Polynomial.X + 1) + 1)).comp (Polynomial.X + pA)) pZ k) :=
  (QRealizesWithin.compose hρ hπ).trans hG

end Cslib.Crypto.Protocols.UC.Quantum
