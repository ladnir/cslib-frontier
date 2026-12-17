/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup

/-!
# Direct environment calls to a shared setup

The setup runs from the state left by earlier calls. In the authenticated view,
`GlobalPort.install` retains the request's origin while erasing its permission proof.
The protocol uses its reservation. The adversary uses `GlobalPort.access`. A surrounding
environment uses the broader `GlobalPort.outside` view, which includes the adversary's
origins so that absorption can preserve them. The law applies after installation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {n : ℕ} {In Out NQ NR AQ AR Q : Type} {B : Q → Type}
    (G : GlobalSetup B) (π : GlobalProtocol n In Out NQ NR B)
    (A : GlobalExecAdversary n In Out NQ NR AQ AR B) (k : ℕ) (C : Finset (Fin n))

/-- A direct request returns the setup reply and changes only the setup state. -/
theorem gExecMachine_handle_setup (q : Q) (s : (gExecMachine G π A k C).State) :
    ((gExecMachine G π A k C).handle (.inr q)).run s =
      (fun x => (x.1, s.1, x.2)) <$> (((G k).handle q).run s.2) := by
  change Equiv.prodAssoc _ _ _ <$> (G k).runFrom
    ((fun a => (a, s.1)) <$> ProbOracleComp.query q) s.2 = _
  erw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
  rfl

/-- A party call bypasses the adversary. For a corrupt party the direct call has no
effect. Its handler remains accessible through the adversary's routed network. -/
theorem gExecMachine_handle_party (i : Fin n) (x : In)
    (s : (gExecMachine G π A k C).State) :
    ((gExecMachine G π A k C).handle (.inl (.inl (i, x)))).run s =
      if i ∈ C then pure (none, s) else
        let (adv, party) := s.1
        (fun ((y, party'), setup') => (y, (adv, party'), setup')) <$>
          (G k).runFrom (((π k C).handle (.inl (i, x))).run party) s.2 := by
  change Equiv.prodAssoc _ _ _ <$> (G k).runFrom
    (Equiv.prodAssoc _ _ _ <$> (shareRight (routeCorrupt C (π k C))).runFrom
      ((StateT.lift (ProbOracleComp.query (spec := protocolSpec n In Out
        (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ B) (.inl (.inl (i, x))))).run s.1.1)
      s.1.2) s.2 = _
  erw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map (shareRight _),
    Machine.runFrom_query]
  dsimp only [shareRight]
  erw [routeCorrupt_handle_inl C (π k C) i x s.1.2]
  split
  · rfl
  · erw [Machine.runFrom_map, Machine.runFrom_map, Functor.map_map, Functor.map_map]
    rfl

/-- A control call runs the adversary with access to both the routed network and the
shared setup. Its result includes the final state of each participant. -/
theorem gExecMachine_handle_control (q : AQ) (s : (gExecMachine G π A k C).State) :
    ((gExecMachine G π A k C).handle (.inl (.inr q))).run s =
      let (adv, party) := s.1
      Equiv.prodAssoc _ _ _ <$> (G k).runFrom
        (Equiv.prodAssoc _ _ _ <$> (shareRight (routeCorrupt C (π k C))).runFrom
          (liftNetWithG (n := n) (In := In) (Out := Out) (((A k C).handle q).run adv))
          party) s.2 := rfl

end Cslib.Crypto.Protocols.UC
