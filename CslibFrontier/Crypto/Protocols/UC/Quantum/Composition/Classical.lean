/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Security
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Classical agreement for the actual composed execution
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementChecks

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR : Type}

private theorem liftSub_liftC {V α : Type}
    (LS : Fin n × SubIn → Type) (L : NQ → Type) [∀ i, IsEmpty (LS i)] [∀ q, IsEmpty (L q)]
    (NR : Type) (p : ProbOracleComp (partySpec n SubIn SubOut) α) :
    ProbOracleComp.simulate (liftSub (LNQ := L) (SubOut := SubOut) (NR := NR))
        (ProbOracleComp.simulate (liftC (V := V) (L := LS)) p) =
      ProbOracleComp.simulate (liftC (L := Sum.elim LS L)) (liftParty p) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n k ih =>
    simp only [liftParty_bind, liftParty_sample, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ih]
  | query_bind q k ih =>
    rcases q with ⟨i, x⟩
    simp only [liftParty_bind, liftParty_query, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ih]
    rfl

/-- With empty child loans, lifting commutes with exposing the child network. -/
theorem hybridWrap_ofMachine (LP : Fin n × In → Type) (LN : NetQ → Type)
    (LS : Fin n × SubIn → Type) (L : NQ → Type) [∀ i, IsEmpty (LS i)] [∀ q, IsEmpty (L q)]
    (NR : Type) (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    (QMachine.ofMachine LS (Sum.elim LP LN) M).hybridWrap (LNQ := L) (NR := NR) =
      QMachine.ofMachine (Sum.elim LS L) (Sum.elim LP (Sum.elim LN L)) (UC.hybridWrap M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with p | q | j
  · exact liftSub_liftC LS L NR ((M.handle (.inl p)).run s)
  · change ProbOracleComp.simulate (liftSub (LNQ := L) (NR := NR))
      (((Sum.inl <$> (QMachine.ofMachine LS (Sum.elim LP LN) M).handle (.inr q) :
        StateT M.State (ProbOracleComp (QPorts (Empty ⊕ LN q) LS (partySpec n SubIn SubOut)))
          (NetR ⊕ NR))).run s) = _
    erw [StateT.run_map (m := ProbOracleComp _)]
    refine Eq.trans ?_ (liftSub_liftC LS L NR
      (((Sum.inl <$> M.handle (.inr q) :
        StateT M.State (ProbOracleComp (partySpec n SubIn SubOut)) (NetR ⊕ NR))).run s))
    erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_map]
    rfl
  · simp only [QMachine.ofMachine, UC.hybridWrap, hybridWrapWith,
      StateT.run_lift, bind_pure_comp, ProbOracleComp.simulate_map]
    erw [ProbOracleComp.simulate_query, query_eq_liftC]
    rfl

abbrev noneL {α : Type} (_ : ℕ) (_ : α) := Empty

/-- Embed a classical hybrid with no loans. -/
def lifted (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut) :
    QHybridProtocol n In Out NetQ NetR SubIn SubOut (fun _ => Empty) noneL noneL noneL :=
  fun k C => QMachine.ofMachine _ _ (ρ k C)

/-- The adversary at the composite network, with its nested empty loan families. -/
def liftedAdv (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
    (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR) :
    QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      AdvQ AdvR noneL (fun k => Sum.elim (noneL k) (Sum.elim (noneL k) (noneL k))) noneL where
  Reg _ := Empty
  machine k C := QMachine.ofMachine _ _ (A k C)

/-- For classical participants, composing after lifting has the classical output law. -/
theorem qExec_compose_classical (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose (lifted ρ) (π.toQ (LN := noneL))) (liftedAdv A) C Z.toQ k z =
      (exec (UC.compose ρ π) A C Z k z).eval := by
  unfold qExec
  rw [qExecMachine_compose_run, QMachine.run_comp_assoc, QMachine.run_comp, QMachine.run_comp]
  simp only [lifted, Protocol.toQ, liftedAdv, Environment.toQ]
  rw [QMachine.liftRight_ofMachine, hybridWrap_ofMachine, QMachine.routeCorrupt_ofMachine,
    QMachine.routeCorrupt_ofMachine, QMachine.ofMachine_host_link, QMachine.ofMachine_host_link]
  unfold QMachine.run
  rw [QMachine.ofMachine_host_link, Machine.simulate_closed]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_sample _ _ _)).trans ?_
  rw [PMF.map_comp]
  simp only [exec, execMachine, UC.compose, corruptRouter_comp, Machine.run_comp]
  exact PMF.map_id _

/-- Lifting a classical hybrid preserves its per-activation budget in both directions. -/
theorem lifted_polyBounded (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (p : Polynomial ℕ) : (lifted ρ).PolyBounded p ↔ ρ.PolyBounded p :=
  forall_congr' fun k => forall_congr' fun C => QMachine.isBounded_ofMachine (ρ k C) _

/-- Empty nested loans preserve the classical adversary's call budget. -/
theorem liftedAdv_polyBounded (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
    (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR) (p : Polynomial ℕ) :
    (liftedAdv A).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun k => forall_congr' fun C => QMachine.isBounded_ofMachine (A k C) _

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementChecks
