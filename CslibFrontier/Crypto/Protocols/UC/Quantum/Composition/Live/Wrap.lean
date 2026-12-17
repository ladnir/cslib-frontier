/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Forwarding

/-!
# Forwarding through a live ambient port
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

variable {L β : Type}

/-- Forward the ambient request without changing the caller state or the wire loan. -/
theorem pass_setup {K J : Type} {LK A : K → Type} {LJ E : J → Type}
    (M : QMachine O (Sum.elim LK LG) (A ⊕ₒ B) LJ E) (i : G) (s : M.State) :
    (M.passRight.handle (.inr i)).run s = (fun x => (x, s)) <$>
      ProbOracleComp.query (spec := QPorts (O ⊕ LG i) (Sum.elim LK LG) (A ⊕ₒ B))
        (.inr ⟨.inr i, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

theorem below_outer (LS : Fin n × SubIn → Type)
    (S : QMachine D (Sum.elim L₂ LG)
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B)
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : ProbOracleComp (QPorts (O ⊕ L) (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u)))) β) (b : S.State) :
    ((S.gLiftAdversary (LP := LS) (Out := SubOut)).below O (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (feed L₁ NR₁ LG B f) p) b =
    (fun x => (x, b)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (feed L₂ NR₂ LG B f) p) := by
  rw [ProbOracleComp.simulate_simulate]
  refine forward_program _ _ _ _ ?_ p
  rintro (op | ⟨j | u, e⟩) <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · erw [below_handle_inl, ProbOracleComp.simulate_query]
    rfl
  · erw [below_handle_inr, gLiftAdversary_handle_party, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
  · erw [below_handle_inr, gLiftAdversary_handle_setup, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]

theorem routed_child (C : Finset (Fin n))
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (j : RoutedNetQ n SubIn NQ₂) (a : M.State) :
    ((((wrap L₂ NR₂ LG B f M).routeCorrupt C).passRight.handle
      (.inl (.inr (.inr (.inr j))))).run a) =
    (fun r => (Sum.inr (Sum.inr r), a)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ L₂ j) (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inr ⟨.inl (.inr j), Function.Embedding.inr⟩) := rfl

theorem below_sim (C : Finset (Fin n))
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (p : ProbOracleComp (QPorts (D ⊕ L) (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))) β)
    (a : M.State) :
    (((wrap L₂ NR₂ LG B f M).routeCorrupt C).passRight.below D
      (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out))
        (ProbOracleComp.simulate (raiseChild LP LN Out NetR LG B g) p)) a =
    (fun x => (x, a)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (liftNetImportsWithG (LP := LS) (Out := SubOut))
        (ProbOracleComp.simulate (Ambient.onRight (L := LG) (B := B) L₂
          (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) g) p)) := by
  simp only [ProbOracleComp.simulate_simulate]
  refine forward_program _ _ _ _ ?_ p
  rintro (op | ⟨j | u, e⟩)
  · simp only [raiseChild, Ambient.onRight, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_query, below_handle_inl, ProbOracleComp.simulate_query]
    rfl
  · simp only [raiseChild, Ambient.onRight, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    erw [Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      routed_child, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      Functor.map_map]
  · simp only [raiseChild, Ambient.onRight, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_query, below_handle_inr, pass_setup, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    rfl

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
