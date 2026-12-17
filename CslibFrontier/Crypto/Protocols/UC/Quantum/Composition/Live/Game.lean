/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Bounds
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Security
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Budget
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Authenticated replacement with explicit interaction budgets
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

open scoped NNReal
attribute [local instance] finiteLendSum

variable {AQ AR : Type} {LA : ℕ → AQ → Type}
  [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
  {G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B)}
  {ρ : Hybrid E LG B LP LN LS O Out NetR SubOut}
  {π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁}
  {φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂}
  {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- The scoped handler is bounded uniformly over all static corruption sets. -/
abbrev budget (A : ScopedAdv n D owner In Out NetQ NetR AQ AR LG B LP LN LA)
    (p : Polynomial ℕ) : Prop := ∀ k C, (A.machine k C).IsBounded (p.eval k)

/-- Authenticated quantum analog of the classical disjoint-reservation game.
The simulator is chosen before the corruption set, tester, auxiliary input and advice. -/
@[expose] def Within (D : Set I) (owner : I → Option (Fin n))
    [∀ k p, Finite (LS k p)] [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
    (LG : ℕ → Q → Type) [∀ k q, Finite (LG k q)]
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AQ AR : Type) (LA : ℕ → AQ → Type) [∀ k q, Finite (LA k q)]
    (A : ScopedAdv n D owner SubIn SubOut NQ₁ NR₁ AQ AR LG B LS L₁ LA) (pA : Polynomial ℕ),
    budget A pA →
    ∃ (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ AQ AR LG B LS L₂ LA) (pS : Polynomial ℕ),
      budget S pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : QGlobalEnvironment n SubIn SubOut AQ AR
          (fun k => Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B) LS LA)
        (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ k z,
          Game.advantage (GlobalPort.exec G π A C Z k z) (GlobalPort.exec G φ S C Z k z) ≤
            ε pA pZ k

theorem context_budget (hd : Disjoint D E)
    (hρ : ∀ k C, (ρ k C).IsBounded (pρ.eval k))
    {A : ScopedAdv n (D ∪ E) owner In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AQ AR LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA}
    {pA pZ : Polynomial ℕ} (ha : budget A pA)
    (C : Finset (Fin n)) {Z : QGlobalEnvironment n In Out AQ AR
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP LA}
    (hz : Z.PolyBounded pZ) :
    (context hd ρ C (scopedJoint A C Z)).PolyBounded
      (absorbPoly (absorbPoly pZ pA) pρ) := by
  intro k z
  have hj : OracleComp.IsQueryBounded (scopedJoint A C Z k z) ((absorbPoly pZ pA).eval k) := by
    rw [eval_absorbPoly]
    exact isQueryBounded_host_link (outer_cost (LP k) Out (f := Ambient.widen (R := Q)
      (D ∪ E) owner C) (LG := Inside (outside (D ∪ E) owner C) (LG k))
      (B := Inside (outside (D ∪ E) owner C) B) (ha k C)) (hz k z)
  rw [eval_absorbPoly]
  refine isQueryBounded_host_link (pass_cost (QMachine.isBounded_routeCorrupt C
    (wrap_cost (Sum.elim (LS k) (L₁ k)) NR₁ (Inside (outside D owner C) (LG k))
      (Inside (outside D owner C) B) (sibling hd owner C) (hρ k C))))
    (ProbOracleComp.isQueryBounded_simulate_withSamples ?_ hj)
  rintro (op | ⟨j | u, e⟩) <;> exact OracleComp.IsCostBounded.query _

variable [∀ k p, Finite (LP k p)] [∀ k q, Finite (LN k q)] [∀ k p, Finite (LS k p)]
  [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)] [∀ k q, Finite (LG k q)]

/-- Local security loss is exactly the child error evaluated at the derived budgets. -/
theorem Within.compose (hd : Disjoint D E) (hρ : ∀ k C, (ρ k C).IsBounded (pρ.eval k))
    (h : Within D owner LG G π φ g ε) :
    Within (D ∪ E) owner LG G (deploy ρ π) (deploy ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  have hdum : budget (dummy D owner LG B LS L₁ (Out := SubOut) (NR := NR₁)) 1 := by
    intro k C
    rw [Polynomial.eval_one]
    exact ⟨.pure () 1, fun _ s => ProbOracleComp.isQueryBounded_run_lift_query _ s⟩
  obtain ⟨S, pS, hs, hcost, hc⟩ := h _ _ _ _ _ hdum
  let d := g.comp (Polynomial.X + 1) + 1
  intro AQ AR LA _ A pA ha
  refine ⟨GlobalPort.compSim A (lifted E LP LN Out NetR S), pA * (d + 1) + d,
    ?_, simPolyBound_compSim d pA, ?_⟩
  · intro k C
    simp only [d, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    have hb := QMachine.comp_passRight_bound
      (controller_cost (LP k) (LN k) Out NetR
        (Inside (access (D ∪ E) owner C) (LG k)) (Inside (access (D ∪ E) owner C) B)
        (accessUnionMap D E owner C) <|
        (hs k C).mono (hcost.le_eval_comp k)) (ha k C)
    rwa [Cslib.Crypto.Protocols.UC.Ambient.simBound,
      Cslib.Crypto.Protocols.UC.Ambient.forwardBound_pos _ (Nat.le_add_left 1 _)] at hb
  intro C Z pZ hZ k z
  have hp := pair hd G ρ π φ S A C Z k z
  refine (congrArg (fun v => Game.advantage v.1 v.2) hp).le.trans ?_
  exact hc C _ _ (context_budget hd hρ ha C hZ) k z

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
