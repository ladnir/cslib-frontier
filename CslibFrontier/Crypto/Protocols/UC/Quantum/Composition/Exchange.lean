/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Forwarding
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Transport

/-!
# Exchange the outer protocol and the lifted simulator
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}

/-- Exchange the register placement of the inner machine. -/
theorem swap_inner {L : Type} :
    (innerWires (Function.Embedding.refl ((D ⊕ O) ⊕ L)) Function.Embedding.inr).trans
      (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl L)).toEmbedding = compWires := by
  ext x
  cases x <;> rfl

/-- Exchange the register placement of the outer machine. -/
theorem swap_outer {L : Type} :
    compWires.trans (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl L)).toEmbedding =
      innerWires (Function.Embedding.refl ((O ⊕ D) ⊕ L)) Function.Embedding.inr := by
  ext x
  cases x <;> rfl

private theorem sim_party (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : Fin n × In) (b : S.State) :
    ((qHybridSimMachine LP LN Out NetR S).handle (.inl p)).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim LP (Sum.elim LN L₂))
          (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        (.inr ⟨.inl p, Function.Embedding.inr⟩) := rfl

private theorem sim_net (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : NetQ) (b : S.State) :
    ((qHybridSimMachine LP LN Out NetR S).handle (.inr (.inl q))).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim LP (Sum.elim LN L₂))
          (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        (.inr ⟨.inr (.inl q), Function.Embedding.inr⟩) := rfl

private theorem sim_child (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (j : RoutedNetQ n SubIn NQ₁) (b : S.State) :
    ((qHybridSimMachine LP LN Out NetR S).handle (.inr (.inr j))).run b =
      (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (liftChild LP LN Out NetR) ((S.handle j).run b) := rfl

private theorem outer_net (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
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

/-- Exchange the two private states and registers above an arbitrary child.
Every activation uses the same lent wires, with device calls in the same order. -/
theorem hybrid_swap_handle (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (b : S.State) (a : M.State) :
    (fun x => (x.1, Prod.swap x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr (Equiv.sumComm D O)
        (Equiv.refl (Sum.elim LP (Sum.elim LP (Sum.elim LN L₁)) q))).toEmbedding)
      (((((qHybridSimMachine LP LN Out NetR S).liftRight LP (partySpec n In Out)).comp
        (M.hybridWrap.routeCorrupt C)).handle q).run (b, a)) =
    (((M.hybridWrap.routeCorrupt C).comp
      (S.liftRight LS (partySpec n SubIn SubOut))).handle q).run (a, b) := by
  erw [comp_handle_run_below, comp_handle_run_below]
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | j
  · -- A party call reaches the outer protocol only for an honest party.
    erw [liftRight_handle_inl, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr]
    by_cases hi : i ∈ C
    · erw [routeCorrupt_handle_inl_of_mem _ _ hi, routeCorrupt_handle_inl_of_mem _ _ hi]
      rfl
    · erw [routeCorrupt_handle_inl_of_notMem _ _ hi, routeCorrupt_handle_inl_of_notMem _ _ hi]
      erw [below_party]
      erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, simulate_wireMap_wireMap,
        Functor.map_map, Functor.map_map, Functor.map_map]
      erw [swap_inner]
      rfl
  · -- A routed party call has the complementary corruption check.
    erw [liftRight_handle_inr, sim_party, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Machine.runFrom_map,
      Machine.runFrom_query, below_handle_inr]
    by_cases hi : i ∈ C
    · erw [routeCorrupt_handle_inr_inl_of_mem _ _ hi, routeCorrupt_handle_inr_inl_of_mem _ _ hi,
        StateT.run_map (m := ProbOracleComp _),
        StateT.run_map (m := ProbOracleComp _), Machine.runFrom_map, below_party]
      simp only [ProbOracleComp.simulate_map, Functor.map_map]
      erw [simulate_wireMap_wireMap, swap_inner, ProbOracleComp.simulate_map,
        Functor.map_map, Functor.map_map, Functor.map_map]
      rfl
    · erw [routeCorrupt_handle_inr_inl_of_notMem _ _ hi,
        routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · -- The outer network may itself activate the child through its party port.
    erw [liftRight_handle_inr, sim_net, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Machine.runFrom_map,
      Machine.runFrom_query, below_handle_inr, routeCorrupt_handle_inr_inr,
      routeCorrupt_handle_inr_inr, StateT.run_map (m := ProbOracleComp _),
        StateT.run_map (m := ProbOracleComp _), outer_net, outer_net,
      Machine.runFrom_map, Machine.runFrom_map, below_party]
    simp only [ProbOracleComp.simulate_map, Functor.map_map]
    erw [simulate_wireMap_wireMap, swap_inner, ProbOracleComp.simulate_map,
      Functor.map_map, Functor.map_map, Functor.map_map]
    erw [ProbOracleComp.simulate_map, Functor.map_map]
    rfl
  · -- Only the child network activates the simulator.
    erw [routed_child, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      liftRight_handle_inr, liftRight_handle_inr, sim_child, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map,
      Machine.runFrom_map, below_child]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
      simulate_wireMap_wireMap, Functor.map_map, Functor.map_map, Functor.map_map,
      Functor.map_map, swap_outer]
    rfl

/-- The two orders have the same law even with an entangled reference and adaptive calls. -/
theorem hybrid_swap_run {P : Type} [Wires O] [Wires D] [Wires P] (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (F : QMachine P (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim LS L₂)
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))) :
    RunEq ((((qHybridSimMachine LP LN Out NetR S).liftRight LP (partySpec n In Out)).comp
        (M.hybridWrap.routeCorrupt C)).comp F)
      (((M.hybridWrap.routeCorrupt C).comp
        (S.liftRight LS (partySpec n SubIn SubOut))).comp F) := by
  refine runEq_comp_of_place _ _ F (Equiv.sumComm D O) Prod.swap ?_ ?_
  · simp only [comp, liftRight, routeCorrupt, hybridWrap, qHybridSimMachine,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_comm _ _ _
  · exact fun q s => hybrid_swap_handle C M S q s.1 s.2

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
