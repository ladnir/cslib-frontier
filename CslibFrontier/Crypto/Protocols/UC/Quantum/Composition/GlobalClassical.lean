/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Classical agreement for the shared setup

Every participant is a lifted classical machine or program. The shared setup can be
stateful. The environment can interact with it independently of the adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}

namespace QMachine

/-- Forwarding the ambient port commutes with lifting a classical activation. -/
theorem shareRight_ofMachine {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (LI : ιI → Type) (LE : ιE → Type) [∀ i, IsEmpty (LI i)] (M : Machine I E) :
    (ofMachine LI LE M).shareRight =
      ofMachine LI (Sum.elim LE LI) (UC.shareRight M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with e | i
  · rfl
  · exact (bind_query_eq_liftC _ _ _).trans rfl

/-- The two direct forwarding paths and the adversary's own calls commute with lifting. -/
theorem gLiftAdversary_ofMachine (LP : Fin n × In → Type) (LN : NetQ → Type)
    (LG : ιG → Type) (LA : AdvQ → Type)
    [∀ i, IsEmpty (LP i)] [∀ i, IsEmpty (LN i)] [∀ i, IsEmpty (LG i)]
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR)) :
    (ofMachine (Sum.elim LN LG) LA A).gLiftAdversary (LP := LP) (Out := Out) =
      ofMachine (Sum.elim (Sum.elim LP LN) LG) (Sum.elim (Sum.elim LP LA) LG)
        (UC.gLiftAdversary (n := n) (In := In) (Out := Out) A) := by
  change QMachine.mk A.State A.init _ = QMachine.mk A.State A.init _
  congr 1
  funext q s
  rcases q with (p | a) | g
  · exact (bind_query_eq_liftC _ _ _).trans rfl
  · change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ ((A.handle a).run s)) =
      ProbOracleComp.simulate _ (liftNetWithG (n := n) (In := In) (Out := Out)
        ((A.handle a).run s))
    unfold liftNetWithG ProbOracleComp.simulate
    simp only [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    congr 1
    funext q
    rcases q with k | (l | i) <;> rfl
  · exact (bind_query_eq_liftC _ _ _).trans rfl

end QMachine

/-- The ordinary global setup, with no private quantum wires. -/
abbrev _root_.Cslib.Crypto.Protocols.UC.GlobalSetup.toQ (G : GlobalSetup GSpec) :
    QGlobalSetup (fun _ _ => Empty) GSpec :=
  fun k => QMachine.ofMachine _ _ (G k)

/-- Each protocol import lends the empty set of wires. -/
abbrev _root_.Cslib.Crypto.Protocols.UC.GlobalProtocol.toQ
    (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    QGlobalProtocol n In Out NetQ NetR (fun _ _ => Empty) GSpec (fun _ => Empty)
      (fun _ _ => Empty) (fun _ _ => Empty) :=
  fun k C => QMachine.ofMachine _ _ (π k C)

/-- The classical adversary retains its network and setup ports. -/
abbrev _root_.Cslib.Crypto.Protocols.UC.GlobalExecAdversary.toQ
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) :
    QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (fun _ _ => Empty) GSpec
      (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  machine k C := QMachine.ofMachine _ _ (A k C)

/-- Lift the whole environment program, including its direct setup calls. -/
noncomputable abbrev _root_.Cslib.Crypto.Protocols.UC.GlobalEnvironment.toQ
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) :
    QGlobalEnvironment n In Out AdvQ AdvR (fun _ _ => Empty) GSpec
      (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog k z := ProbOracleComp.simulate liftC (Z k z)

/-- For every setup, static corruption set and auxiliary word, the output law
of the lifted execution is the classical shared-setup law. -/
theorem qgExec_ofMachine (G : GlobalSetup GSpec) (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    qgExec G.toQ π.toQ A.toQ C Z.toQ κ z = (GlobalExec G π A C Z κ z).eval := by
  simp only [qgExec, qgExecMachine, QMachine.run, GlobalProtocol.toQ, GlobalSetup.toQ,
    GlobalExecAdversary.toQ, GlobalEnvironment.toQ]
  rw [QMachine.gLiftAdversary_ofMachine, QMachine.routeCorrupt_ofMachine,
    QMachine.shareRight_ofMachine, QMachine.host_link_comp,
    QMachine.host_link_comp, QMachine.ofMachine_host_link,
    QMachine.ofMachine_host_link, simulate_wireMap_liftC, QMachine.ofMachine_host_link,
    simulate_wireMap_liftC, Machine.simulate_closed]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_sample _ _ _)).trans ?_
  rw [PMF.map_comp, GlobalExec, gExecMachine, Machine.run, Machine.link_comp, Machine.link_comp]
  exact PMF.map_id _

/-- On lifted classical participants, the advantage of the two quantum executions
agrees exactly with the classical global-setup advantage. -/
theorem gAdvantage_eq_qgExec_toQ {NetQ' NetR' : Type} (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec) (φ : GlobalProtocol n In Out NetQ' NetR' GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (S : GlobalExecAdversary n In Out NetQ' NetR' AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    gAdvantage G π φ A S C Z κ z =
      Game.advantage (qgExec G.toQ π.toQ A.toQ C Z.toQ κ z)
        (qgExec G.toQ φ.toQ S.toQ C Z.toQ κ z) := by
  rw [qgExec_ofMachine, qgExec_ofMachine]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum
