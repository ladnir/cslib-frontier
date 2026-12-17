/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator

/-!
# Forwarding through the inactive participant
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}

variable {L β : Type}

/-- Forward a whole program when each request preserves the relay state. -/
theorem forward_program {ι ιJ ιI : Type} {E : ι → Type} {I : ιI → Type} {J : ιJ → Type}
    (M : Machine I J) (s : M.State)
    (σ : (i : ι) → ProbOracleComp J (E i)) (τ : (i : ι) → ProbOracleComp I (E i))
    (h : ∀ i, M.runFrom (σ i) s = (fun x => (x, s)) <$> τ i)
    (p : ProbOracleComp E β) :
    M.runFrom (ProbOracleComp.simulate σ p) s = (fun x => (x, s)) <$>
      ProbOracleComp.simulate τ p := by
  induction p using ProbOracleComp.induction with
  | pure v => simp
  | sample_bind n k ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, map_bind, ih]
  | query_bind q k ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind,
      h, bind_map_left, map_bind, ih]

/-- The simulator's party relay acts only on the wires lent to the child. -/
theorem below_party (LS : Fin n × SubIn → Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : ProbOracleComp (QPorts (O ⊕ L) LS (partySpec n SubIn SubOut)) β) (b : S.State) :
    ((S.liftRight LS (partySpec n SubIn SubOut)).below O (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := RoutedNetR SubOut NR₁)) p) b =
    (fun x => (x, b)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := RoutedNetR SubOut NR₂)) p) := by
  rw [ProbOracleComp.simulate_simulate]
  refine forward_program _ _ _ _ ?_ p
  rintro (op | ⟨j, e⟩) <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · erw [below_handle_inl, ProbOracleComp.simulate_query]
    rfl
  · erw [below_handle_inr, liftRight_handle_inl, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]

/-- A routed child network request is re-lent on the right port. -/
theorem routed_child (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (j : RoutedNetQ n SubIn NQ₂) (a : M.State) :
    (((M.hybridWrap (LNQ := L₂) (NR := RoutedNetR SubOut NR₂)).routeCorrupt C).handle
      (.inr (.inr (.inr j)))).run a =
    (fun r => (Sum.inr (Sum.inr r), a)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ L₂ j) (Sum.elim LS L₂)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)))
      (.inr ⟨.inr j, Function.Embedding.inr⟩) := by
  rfl

/-- Child network traffic passes through the routed outer protocol without running it. -/
theorem below_child (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (p : ProbOracleComp (QPorts (D ⊕ L) L₂
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))) β) (a : M.State) :
    ((M.hybridWrap.routeCorrupt C).below D (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (liftImports LP (partySpec n In Out))
        (ProbOracleComp.simulate (liftChild LP LN Out NetR) p)) a =
    (fun x => (x, a)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (liftImports LS (partySpec n SubIn SubOut)) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine forward_program _ _ _ _ ?_ p
  rintro (op | ⟨j, e⟩)
  · simp only [liftChild, ProbOracleComp.simulate_query]
    refine (Machine.runFrom_query _ _ _).trans ?_
    erw [below_handle_inl]
    rfl
  · simp only [liftChild, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      routed_child, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      Functor.map_map]

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
