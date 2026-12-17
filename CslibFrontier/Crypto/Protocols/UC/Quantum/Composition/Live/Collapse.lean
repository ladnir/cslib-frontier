/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Recover
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Empty-port deployment agrees with native local composition
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open LocalAmbient

section Machines
variable {K J H V P O L : Type} {LJ A : J → Type} {LK E : K → Type}

theorem below_empty (M : QMachine P (vac Empty) OracleSpec.empty LJ A)
    (f : (O ⊕ P) ⊕ L ↪ V) {α : Type} (x : ProbOracleComp (QPorts (O ⊕ L) LJ A) α)
    (s : M.State) :
    ((silent H M).shareRight.below O f).runFrom
      (ProbOracleComp.simulate (extra (vac H) (vac H)) x) s =
    ProbOracleComp.simulate (nullMap H) ((M.below O f).runFrom x s) := by
  have mid {β σ : Type} {F : Type → Type} [Functor F] [LawfulFunctor F] (p : F (β × σ)) :
      Prod.map id id <$> p = p := by simp
  refine (Machine.runFrom_simulate_left ((silent H M).shareRight.below O f)
    (M.below O f) id (extra (vac H) (vac H)) (nullMap H) (fun q st => ?_) x s).trans (mid _)
  rcases q with op | ⟨j, e⟩
  · erw [mid, Machine.runFrom_query, below_handle_inl, below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [mid, Machine.runFrom_query, below_handle_inr, below_handle_inr, shareRight_handle_inl]
    simp only [silent, transform, StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle j).run st)) ?_
    funext i
    rcases i with op | ⟨u, _⟩
    · exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
    · exact u.elim

theorem silent_comp (H : Type) (X : QMachine O LJ A LK E)
    (M : QMachine P (vac Empty) OracleSpec.empty LJ A) :
    (extend (vac H) (vac H) X).comp (silent H M).shareRight = silent H (X.comp M) := by
  have h : ∀ q (s : X.State × M.State),
      (((extend (vac H) (vac H) X).comp (silent H M).shareRight).handle q).run s =
      ((silent H (X.comp M)).handle q).run s := by
    intro q s
    change _ = ProbOracleComp.simulate (nullMap H) (((X.comp M).handle q).run s)
    erw [comp_handle_run_below, comp_handle_run_below, ProbOracleComp.simulate_map, below_empty]
    rfl
  exact congrArg (QMachine.mk (X.State × M.State) (X.comp M).init)
    (funext fun q => funext (h q))

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {D : Type}
  {G U T : Type} {LG B : G → Type}
  {f : U → G} {g : T → G}

private theorem net_extended (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (a : M.State) :
    ((M.hybridWrap (LNQ := L₂) (NR := RoutedNetR SubOut NR₂)).handle (.inr (.inl q))).run a =
    (fun v => (Sum.inl v.1, v.2)) <$> ProbOracleComp.simulate
      (liftSub (NR := RoutedNetR SubOut NR₂)) ((M.handle (.inr q)).run a) := by
  change ProbOracleComp.simulate (liftSub (LNQ := L₂) (NR := RoutedNetR SubOut NR₂))
    (((Sum.inl <$> M.handle (.inr q) :
      StateT M.State (ProbOracleComp (QPorts (O ⊕ LN q) LS (partySpec n SubIn SubOut)))
        (NetR ⊕ RoutedNetR SubOut NR₂))).run a) = _
  erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
  rfl

theorem wrap_extend (t : U → H) (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    wrap L₂ NR₂ (vac H) (vac H) t (extend (vac U) (vac U) M) =
      extend (vac H) (vac H)
        (M.hybridWrap (LNQ := L₂) (NQ := RoutedNetQ n SubIn NQ₂)
          (NR := RoutedNetR SubOut NR₂)) := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  · simp only [extend, StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    congr 1
    funext i
    rcases i with op | ⟨p, e⟩ <;>
      exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
  · erw [net_extended]
    simp only [extend, StateT.run]
    erw [ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    congr 2
    funext i
    rcases i with op | ⟨p, e⟩ <;>
      exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
  · simp only [extend, StateT.run, StateT.lift]
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    rfl

end Machines

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

abbrev expandOuter (E : Set I)
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN) :
    Hybrid E (fun _ => vac Empty) (vac Empty) LP LN LS O Out NetR SubOut :=
  fun k C => extend (vac (E × Empty)) (vac (E × Empty)) (ρ k C)

theorem deploy_empty (D E : Set I)
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁) :
    deploy (expandOuter E ρ) (expand D π) = expand (D ∪ E) (QProtocol.compose ρ π) := by
  funext k C
  unfold deploy expandOuter expand QProtocol.compose
  erw [wrap_extend, silent_port, ← transform_route (fun {_} => nullMap (↥(D ∪ E) × Empty)),
    silent_comp]

open scoped NNReal
attribute [local instance] finiteLendSum

-- Check that authenticated composition recovers the local theorem.
example [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
    [∀ k p, Finite (LP k p)] [∀ k q, Finite (LN k q)] [∀ k p, Finite (LS k p)]
    [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁)
    (φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂)
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (h : QEmulatesWithin π φ g ε) :
    QEmulatesWithin (QProtocol.compose ρ π) (QProtocol.compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  let R : Set Unit := ∅
  let own : Unit → Option (Fin n) := fun _ => none
  have hchild := (empty_iff R own π φ g ε).mp h
  have hb : ∀ k C, (expandOuter R ρ k C).IsBounded (pρ.eval k) := by
    intro k C
    exact ⟨(hρ k C).1, fun q s =>
      (bound_extra (↥R × Empty) (((ρ k C).handle q).run s) _).mpr ((hρ k C).2 q s)⟩
  have hs := Within.compose (D := R) (E := R) (ρ := expandOuter R ρ)
    (show Disjoint R R from disjoint_bot_left) hb hchild
  rw [deploy_empty, deploy_empty] at hs
  exact (empty_iff (R ∪ R) own _ _ _ _).mpr hs

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
