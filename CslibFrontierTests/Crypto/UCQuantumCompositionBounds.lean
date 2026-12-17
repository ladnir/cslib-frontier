/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (quantum composition regression)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Classical
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.CallBounds

/-!
# Contract and boundary regressions for quantum composition
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementChecks

open Cslib.Quantum

open scoped NNReal

section ContractChecks

attribute [local instance] finiteLendSum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}
  [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
  [∀ k p, Finite (LP k p)] [∀ k q, Finite (LN k q)] [∀ k p, Finite (LS k p)]
  [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
  {π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁}
  {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- Check the original query specification without extra assumptions. -/
theorem frozen_contract
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁)
    (φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂)
    (pρ g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    ρ.PolyBounded pρ → QEmulatesWithin π φ g ε →
      QEmulatesWithin (QProtocol.compose ρ π) (QProtocol.compose ρ φ)
        (compSimPoly (g.comp (Polynomial.X + 1) + 1))
        (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) :=
  fun hρ h => h.compose hρ

/-- The outer hybrid can be classical while the emulation hypothesis still ranges
over all quantum adversaries and environments. -/
theorem classical_outer
    {R : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {P : Protocol n SubIn SubOut NQ₁ NR₁} {F : Protocol n SubIn SubOut NQ₂ NR₂}
    (hR : R.PolyBounded pρ)
    (h : QEmulatesWithin (P.toQ (LP := noneL) (LN := noneL)) (F.toQ (LN := noneL)) g ε) :
    QEmulatesWithin (QProtocol.compose (lifted R) (P.toQ (LN := noneL)))
      (QProtocol.compose (lifted R) (F.toQ (LN := noneL)))
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) :=
  h.compose ((lifted_polyBounded R pρ).mpr hR)

end ContractChecks

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}
  [∀ k, Wires (O k)]
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}

/-- Even when both original programs have budget zero, the relay is allowed one call. -/
theorem zero_simulator {AdvQ AdvR : Type} {LA : ℕ → AdvQ → Type}
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (Out NetR : Type)
    {S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k))}
    {A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA}
    (hS : S.PolyBounded 0) (hA : A.PolyBounded 0) :
    (qCompSim (qHybridSim LP LN Out NetR S) A).PolyBounded 1 := by
  simpa only [zero_mul, zero_add] using
    qCompSim_polyBounded (qHybridSim_polyBounded LP LN Out NetR hS) hA

/-- The actual doubly absorbed test has budget at most three at zero input budgets.
The bound includes both initialization charges. -/
theorem zero_test {AdvQ AdvR : Type} {LA : ℕ → AdvQ → Type}
    {A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA}
    {Z : QEnvironment n In Out AdvQ AdvR LP LA} (C : Finset (Fin n))
    (hρ : ρ.PolyBounded 0) (hA : A.PolyBounded 0) (hZ : Z.PolyBounded 0) :
    (qAbsorbHybrid C ρ (qAbsorbAdversary C A Z)).PolyBounded 3 := by
  refine (qAbsorbHybrid_polyBounded C hρ (qAbsorbAdversary_polyBounded C hA hZ)).mono ?_
  intro k
  norm_num

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementChecks
