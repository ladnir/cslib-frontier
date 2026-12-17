/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Origin
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.PassComp
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Attaching a scoped simulator

The simulator controls the routed network. Direct setup calls by the adversary bypass the
simulator. Installing origins commutes with this attachment, including when a setup call
borrows part of the adversary's register.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

section Pass

variable {G Q K R E ER O : Type} {LG GS : G → Type} {LK : K → Type} {LE : E → Type}

/-- Forwarding a setup request preserves the machine state and the original loan. -/
theorem passRight_setup (S : QMachine O (Sum.elim LK LG) (netSpec K R ⊕ₒ GS) LE (netSpec E ER))
    (q : G) (s : S.State) : (S.passRight.handle (.inr q)).run s =
      (fun a => (a,s)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ LG q) (Sum.elim LK LG) (netSpec K R ⊕ₒ GS))
      (.inr ⟨.inr q, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end Pass

section Stamp

variable {I Q N BQ NReply BReply E ER V OA OS : Type}
  {P : Set (Caller I)} {LG G : Q → Type}
  {LN : N → Type} {LB : BQ → Type} {LE : E → Type}

private abbrev stampMachine (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    QMachine OS (Sum.elim LB (Stamped I LG)) (netSpec BQ BReply ⊕ₒ Stamped I G)
      LN (netSpec N NReply) where
  State := S.State
  init := S.init
  handle q s := ProbOracleComp.simulate (stamp P) ((S.handle q).run s)

private theorem below_stamp (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) {L α : Type}
    (f : (OA ⊕ OS) ⊕ L ↪ V)
    (prog : ProbOracleComp (QPorts (OA ⊕ L) (Sum.elim LN (Inside P LG))
      (netSpec N NReply ⊕ₒ Inside P G)) α)
    (s : S.State) :
    ((stampMachine S).passRight.below OA f).runFrom
      (ProbOracleComp.simulate (stamp P) prog) s =
    ProbOracleComp.simulate (stamp P) ((S.passRight.below OA f).runFrom prog s) := by
  have map_id {β σ : Type} {F : Type → Type} [Functor F] [LawfulFunctor F] (x : F (β × σ)) :
      Prod.map id id <$> x = x := by simp
  refine (Machine.runFrom_simulate_left ((stampMachine S).passRight.below OA f)
    (S.passRight.below OA f) id
    (stamp P) (stamp P) (fun q st => ?_) prog s).trans (map_id _)
  rcases q with op | ⟨j | g,e⟩
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inl, QMachine.below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr]
    have h := Ambient.placement (B := Stamped I G) (L := Stamped I LG)
      (E := netSpec BQ BReply) (K := LB) (install P) (innerWires f e) ((S.handle j).run st)
    rw [← Ambient.stamp_eq, ← Ambient.stamp_eq] at h
    exact h
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr,
      passRight_setup, passRight_setup, ProbOracleComp.simulate_map]

private theorem stampMachine_comp
    (A : QMachine OA (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G) LE (netSpec E ER))
    (S : QMachine OS (Sum.elim LB (Inside P LG))
      (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    stampMachine (A.comp S.passRight) = (stampMachine A).comp ((stampMachine S).passRight) := by
  have step : ∀ q (s : A.State × S.State),
      ((stampMachine (A.comp S.passRight)).handle q).run s =
      (((stampMachine A).comp ((stampMachine S).passRight)).handle q).run s := by
    intro q s
    change ProbOracleComp.simulate (stamp P) (((A.comp S.passRight).handle q).run s) = _
    erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
      ProbOracleComp.simulate_map, below_stamp]
    rfl
  exact congrArg (QMachine.mk (A.State × S.State) (A.comp S.passRight).init)
    (funext fun q => funext (step q))

end Stamp

section Attach

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR IQ IR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} {LI : ℕ → IQ → Type}

variable (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))

/-- Attach the adversary to the simulator's outer control port. The adversary's authenticated
setup calls go directly to the setup, alongside requests made by the simulator. -/
@[expose] def compSim : ScopedAdv n D owner In Out IQ IR AQ AR LG B LP LI LA where
  Reg κ := A.Reg κ ⊕ S.Reg κ
  machine κ C := (A.machine κ C).comp (S.machine κ C).passRight

/-- Exact machine equality, including initial state and every scoped setup
request. Setup forwarding keeps the stamp installed by the caller. -/
theorem routeAccess_compSim (k : ℕ) (C : Finset (Fin n)) :
    (routeAccess (compSim A S)) k C =
      ((routeAccess A) k C).comp ((routeAccess S) k C).passRight :=
  stampMachine_comp (A.machine k C) (S.machine k C)

end Attach

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
