/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Access
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Absorption preserves the sibling and caller origins
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

variable {G H J K V O P L : Type} {LG B : G → Type} {LJ A : J → Type}
  {LK E : K → Type}

theorem link_right {W α : Type} (r : H → G)
    (M : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E)
    (Z : ProbOracleComp (QPorts W (Sum.elim LK (fun i => LG (r i)))
      (E ⊕ₒ (fun i => B (r i)))) α) :
    (((right LG B r M).passRight).host W).link
        (ProbOracleComp.simulate (Ambient.onRight (B := B) (L := LG) LK E r) Z) =
      ProbOracleComp.simulate (Ambient.onRight (B := B) (L := LG) LJ A r)
        ((M.passRight.host W).link Z) := by
  refine Machine.link_simulate_left ((right LG B r M).passRight.host W)
    (M.passRight.host W) id (Ambient.onRight (B := B) (L := LG) _ _ r)
    (Ambient.onRight (B := B) (L := LG) _ _ r) (id_map _).symm ?_ Z
  intro q s
  refine Eq.trans ?_ (id_map _).symm
  rcases q with op | ⟨j | g, e⟩
  · erw [Ambient.onRight, Machine.runFrom_query, host_handle_inl, host_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [Ambient.onRight, Machine.runFrom_query, host_handle_inr, host_handle_inr,
      pass_left, pass_left]
    exact Ambient.placement (B := B) (L := LG) (E := A) (K := LJ) r _ ((M.handle j).run s)
  · erw [Ambient.onRight, Machine.runFrom_query, host_handle_inr, host_handle_inr,
      pass_setup, pass_setup, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]

theorem twice {U W α : Type} (r : H → G) (t : U → H)
    (Z : ProbOracleComp (QPorts W (Sum.elim LK (fun i => LG (r (t i))))
      (E ⊕ₒ (fun i => B (r (t i))))) α) :
    ProbOracleComp.simulate (Ambient.onRight (B := B) (L := LG) LK E r)
      (ProbOracleComp.simulate (Ambient.onRight (B := fun i => B (r i))
        (L := fun i => LG (r i)) LK E t) Z) =
    ProbOracleComp.simulate (Ambient.onRight (B := B) (L := LG) LK E (r ∘ t)) Z := by
  rw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h Z) (funext fun q => ?_)
  rcases q with op | ⟨j | u, e⟩ <;> exact ProbOracleComp.simulate_query _ _

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

abbrev weaken (D E : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    ↥(outside (D ∪ E) owner C) × Q → ↥(outside D owner C) × Q :=
  Prod.map (Set.inclusion (outside_union_subset D E owner C)) id

variable [∀ k, Wires (O k)]

/-- The tester holds the old advice, with the new private register initialized at zero.
Each old call keeps its origin. The wrapper can call only from its own reservation. -/
@[expose] def context (hd : Disjoint D E)
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))))) :
    QGlobalEnvironment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (fun k => Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B)
      LS (fun k => Sum.elim (LS k) (L₁ k)) where
  Reg k := Z.Reg k ⊕ O k
  init k z := zeroExtend (Z.init k z) (Wires.card (O k))
  prog k z := ((((wrap (Sum.elim (LS k) (L₁ k)) NR₁
    (Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B) (sibling hd owner C)
    (ρ k C)).routeCorrupt C).passRight).host (Z.Reg k)).link
      (ProbOracleComp.simulate (Ambient.onRight (B := Inside (outside D owner C) B)
        (L := Inside (outside D owner C) (LG k)) _ _ (weaken D E owner C)) (Z k z))

theorem bind_context (hd : Disjoint D E)
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) (context hd ρ C Z) k z =
      ((((wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Stamped I (LG k)) (Stamped I B) (inside E)
        (ρ k C)).routeCorrupt C).passRight).host (Z.Reg k)).link
          (GlobalPort.bindEnv (LG := LG) (B := B) (outside (D ∪ E) owner C) Z k z) := by
  simp only [GlobalPort.bindEnv, context, Ambient.stamp_eq]
  erw [← link_right, route_wrap, twice]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
