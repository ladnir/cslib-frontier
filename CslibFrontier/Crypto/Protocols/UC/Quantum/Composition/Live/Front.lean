/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Port

/-!
# Routing an outer component through the authenticated view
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

variable {H : Type} {r : H → G}

@[expose] def transform {K J : Type} {A LK : K → Type} {E LJ : J → Type}
    (σ : ∀ {V : Type} (q : QOp V ⊕ (Σ i, LK i ↪ V)),
      ProbOracleComp (QPorts V LG B) ((QPorts V LK A) q))
    (M : QMachine O LK A LJ E) : QMachine O LG B LJ E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate σ ((M.handle q).run s)

theorem transform_route {K : Type} {A LK : K → Type}
    (σ : ∀ {V : Type} (q : QOp V ⊕ (Σ i, LK i ↪ V)),
      ProbOracleComp (QPorts V LG B) ((QPorts V LK A) q))
    (M : QMachine O LK A (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR))
    (C : Finset (Fin n)) :
    transform σ (M.routeCorrupt C) = (transform σ M).routeCorrupt C := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | j
  · by_cases hi : i ∈ C <;> simp only [transform, QMachine.routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C <;> simp only [transform, QMachine.routeCorrupt, hi, ↓reduceIte]
    · erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
      exact (StateT.run_map (Sum.inl (β := NetR)) ((transform σ M).handle (.inl (i, x))) s).symm
    · rfl
  · simp only [transform, QMachine.routeCorrupt]
    erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
    exact (StateT.run_map (Sum.inr (α := Option Out)) ((transform σ M).handle (.inr j)) s).symm

theorem right_wrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (r : H → G) (t : U → H)
    (M : QMachine O (Sum.elim LS (fun u => LG (r (t u))))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (r (t u)))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    right LG B r (wrap L₂ NR₂ (fun i => LG (r i)) (fun i => B (r i)) t M) =
      wrap L₂ NR₂ LG B (r ∘ t) M := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  · simp only [wrap, StateT.run]
    erw [ProbOracleComp.simulate_simulate]
    refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle (.inl x)).run s))
      (funext fun i => ?_)
    rcases i with op | ⟨p | u, e⟩ <;> exact ProbOracleComp.simulate_query _ _
  · simp only [wrap, StateT.run, ProbOracleComp.simulate_map]
    erw [ProbOracleComp.simulate_simulate]
    congr 2
    funext i
    rcases i with op | ⟨p | u, e⟩ <;> exact ProbOracleComp.simulate_query _ _
  · simp only [wrap, StateT.run, StateT.lift, ProbOracleComp.simulate_bind]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl

theorem right_controller (LP : Fin n × In → Type) (LN : NetQ → Type) (Out NetR : Type)
    (LG B : G → Type) (r : H → G) (t : T → H)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (r (t u))))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (r (t u))))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    right LG B r (controller LP LN Out NetR (fun i => LG (r i)) (fun i => B (r i)) t S) =
      controller LP LN Out NetR LG B (r ∘ t) S := by
  refine congrArg (QMachine.mk S.State S.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  case inr.inr =>
    simp only [controller, StateT.run, ProbOracleComp.simulate_map]
    erw [ProbOracleComp.simulate_simulate]
    congr 2
    funext i
    rcases i with op | ⟨p | u, e⟩ <;>
      simp only [raiseChild, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query] <;> rfl
  all_goals
    simp only [controller, StateT.run, StateT.lift, ProbOracleComp.simulate_bind]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl

theorem route_port (LG B : G → Type) (r : H → G)
    (M : QMachine O (fun i => LG (r i)) (fun i => B (r i)) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) (C : Finset (Fin n)) :
    port LG B r (M.routeCorrupt C) = (port LG B r M).routeCorrupt C :=
  transform_route (fun {_} => reindex LG B r) M C

theorem route_wrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (r : H → G) (t : U → H)
    (M : QMachine O (Sum.elim LS (fun u => LG (r (t u))))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (r (t u)))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) (C : Finset (Fin n)) :
    right LG B r ((wrap L₂ NR₂ (fun i => LG (r i)) (fun i => B (r i)) t M).routeCorrupt C) =
      (wrap L₂ NR₂ LG B (r ∘ t) M).routeCorrupt C := by
  rw [← right_wrap L₂ NR₂ LG B r t M]
  exact transform_route (fun {_} => Ambient.onRight (L := LG) (B := B) _ _ r) _ C

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
