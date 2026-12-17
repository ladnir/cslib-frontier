/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Slide
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Changing the view of a single live service
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

variable {G H J K V O P L : Type} {LG B : G → Type} {LJ A : J → Type}
  {LK E : K → Type}

@[expose] def reindex (LG B : G → Type) (r : H → G) :
    (q : QOp V ⊕ (Σ i : H, LG (r i) ↪ V)) →
      ProbOracleComp (QPorts V LG B)
        ((QPorts V (fun i => LG (r i)) (fun i => B (r i))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V LG B) (.inl op)
  | .inr ⟨i, e⟩ => ProbOracleComp.query (spec := QPorts V LG B) (.inr ⟨r i, e⟩)

@[expose] def port (LG B : G → Type) (r : H → G)
    (M : QMachine O (fun i => LG (r i)) (fun i => B (r i)) LK E) :
    QMachine O LG B LK E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate (reindex LG B r) ((M.handle q).run s)

@[expose] def right (LG B : G → Type) (r : H → G)
    (M : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E) :
    QMachine O (Sum.elim LJ LG) (A ⊕ₒ B) LK E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate (Ambient.onRight (L := LG) (B := B) LJ A r)
    ((M.handle q).run s)

theorem port_twice {U : Type} (r : H → G) (t : U → H)
    (M : QMachine O (fun i => LG (r (t i))) (fun i => B (r (t i))) LK E) :
    port LG B r (port (fun i => LG (r i)) (fun i => B (r i)) t M) = port LG B (r ∘ t) M := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  simp only [port, StateT.run, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle q).run s)) (funext fun i => ?_)
  rcases i with op | ⟨j, e⟩ <;> exact ProbOracleComp.simulate_query _ _

theorem below_port (r : H → G)
    (M : QMachine P (fun i => LG (r i)) (fun i => B (r i)) LJ A)
    (f : (O ⊕ P) ⊕ L ↪ V) {α : Type}
    (x : ProbOracleComp (QPorts (O ⊕ L) (Sum.elim LJ (fun i => LG (r i)))
      (A ⊕ₒ (fun i => B (r i)))) α) (s : M.State) :
    ((port LG B r M).shareRight.below O f).runFrom
      (ProbOracleComp.simulate (Ambient.onRight (L := LG) (B := B) LJ A r) x) s =
    ProbOracleComp.simulate (reindex LG B r) ((M.shareRight.below O f).runFrom x s) := by
  have mid {β σ : Type} {F : Type → Type} [Functor F] [LawfulFunctor F] (p : F (β × σ)) :
      Prod.map id id <$> p = p := by simp
  refine (Machine.runFrom_simulate_left ((port LG B r M).shareRight.below O f)
    (M.shareRight.below O f) id (Ambient.onRight (L := LG) (B := B) LJ A r)
    (reindex LG B r) (fun q st => ?_) x s).trans (mid _)
  rcases q with op | ⟨j | g, e⟩
  · erw [mid, Machine.runFrom_query, below_handle_inl, below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [mid, Machine.runFrom_query, below_handle_inr, below_handle_inr,
      shareRight_handle_inl, shareRight_handle_inl]
    simp only [port, StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle j).run st)) ?_
    funext i
    rcases i with op | ⟨j, u⟩ <;>
      exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
  · erw [mid, Machine.runFrom_query, below_handle_inr, below_handle_inr,
      shareRight_handle_inr, shareRight_handle_inr, ProbOracleComp.simulate_map]

theorem port_comp (r : H → G)
    (X : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E)
    (M : QMachine P (fun i => LG (r i)) (fun i => B (r i)) LJ A) :
    port LG B r (X.comp M.shareRight) =
      (right LG B r X).comp (port LG B r M).shareRight := by
  have h : ∀ q (s : X.State × M.State),
      ((port LG B r (X.comp M.shareRight)).handle q).run s =
      (((right LG B r X).comp (port LG B r M).shareRight).handle q).run s := by
    intro q s
    change ProbOracleComp.simulate (reindex LG B r)
      (((X.comp M.shareRight).handle q).run s) = _
    erw [comp_handle_run_below, comp_handle_run_below, ProbOracleComp.simulate_map, below_port]
    rfl
  exact congrArg (QMachine.mk (X.State × M.State) (X.comp M.shareRight).init)
    (funext fun q => funext (h q))

theorem share_comp (X : QMachine O (Sum.elim LJ LG) (A ⊕ₒ B) LK E)
    (M : QMachine P LG B LJ A) :
    (X.comp M.shareRight).shareRight = X.passRight.comp M.shareRight := by
  have h : ∀ q (s : X.State × M.State),
      ((X.comp M.shareRight).shareRight.handle q).run s =
      ((X.passRight.comp M.shareRight).handle q).run s := by
    rintro (q | g) s
    · rfl
    · rfl
  exact congrArg (QMachine.mk (X.State × M.State) (X.comp M.shareRight).init)
    (funext fun q => funext (h q))

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
