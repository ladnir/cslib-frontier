/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Pair
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Budget
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Query budgets for the live wrapper and controller
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}
  {G U T : Type} {LG B : G → Type}
  {f : U → G} {g : T → G}

theorem pass_cost {K J : Type} {LK A : K → Type} {LJ E : J → Type}
    {M : QMachine O (Sum.elim LK LG) (A ⊕ₒ B) LJ E} {t : ℕ} (h : M.IsBounded (t + 1)) :
    M.passRight.IsBounded (t + 1) := by
  have hp := QMachine.passRight_bound h
  rwa [Cslib.Crypto.Protocols.UC.Ambient.forwardBound_pos G (Nat.le_add_left 1 t)] at hp

theorem wrap_cost (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G) {M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)} {t : ℕ}
    (h : M.IsBounded t) : (wrap L₂ NR₂ LG B f M).IsBounded (t + 1) := by
  have one {V : Type} (q : QOp V ⊕ (Σ j, Sum.elim LS (fun u => LG (f u)) j ↪ V)) :
      OracleComp.IsQueryBounded (feed (LS := LS) (SubOut := SubOut) L₂ NR₂ LG B f q) 1 := by
    rcases q with op | ⟨p | u, e⟩ <;> exact OracleComp.IsCostBounded.query _
  refine ⟨h.1.mono (Nat.le_succ t), ?_⟩
  rintro (x | q | j) s
  · exact (ProbOracleComp.isQueryBounded_simulate_withSamples one
      (h.2 (.inl x) s)).mono (Nat.le_succ t)
  · dsimp only [wrap, StateT.run]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isQueryBounded_simulate_withSamples one
        (h.2 (.inr q) s)).mono (Nat.le_succ t))
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (Nat.le_add_left 1 t)

theorem controller_cost (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) (LG B : G → Type) (g : T → G)
    {S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))} {t : ℕ}
    (h : S.IsBounded t) : (controller LP LN Out NetR LG B g S).IsBounded (t + 1) := by
  have one {V : Type} (q : QOp V ⊕ (Σ j, Sum.elim L₂ (fun u => LG (g u)) j ↪ V)) :
      OracleComp.IsQueryBounded (raiseChild (L₂ := L₂) (SubOut := SubOut)
        (NR₂ := NR₂) LP LN Out NetR LG B g q) 1 := by
    rcases q with op | ⟨j | u, e⟩
    · exact OracleComp.IsCostBounded.query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    · exact OracleComp.IsCostBounded.query _
  refine ⟨h.1.mono (Nat.le_succ t), ?_⟩
  rintro (p | q | j) s
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (Nat.le_add_left 1 t)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (Nat.le_add_left 1 t)
  · dsimp only [controller, StateT.run]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isQueryBounded_simulate_withSamples one (h.2 j s)).mono (Nat.le_succ t))

theorem outer_cost {AQ AR : Type} {LA : AQ → Type}
    (LP : Fin n × In → Type) (Out : Type)
    {A : QMachine O (Sum.elim LN (fun u => LG (f u)))
      (netSpec NetQ NetR ⊕ₒ (fun u => B (f u))) LA (netSpec AQ AR)} {t : ℕ}
    (h : A.IsBounded t) :
    ((Ambient.bind B LG f A).gLiftAdversary (LP := LP) (Out := Out)).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), ?_⟩
  rintro ((p | q) | g) s
  · exact (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (Nat.le_add_left 1 t)
  · erw [gLiftAdversary_handle_adv]
    dsimp only [Ambient.bind, StateT.run]
    refine (ProbOracleComp.isQueryBounded_simulate_withSamples ?_
      (ProbOracleComp.isQueryBounded_simulate_withSamples ?_ (h.2 q s))).mono (Nat.le_succ t)
    all_goals rintro (op | ⟨j | u, e⟩) <;> exact OracleComp.IsCostBounded.query _
  · exact (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (Nat.le_add_left 1 t)

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
