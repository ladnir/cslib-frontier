/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Concrete budgets for the quantum UC execution

The quantum counterpart of the execution-budget part of
`CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete`, with the quantum execution machine
`qExecMachine` in place of `execMachine`.

As in `CslibFrontier.Crypto.Protocols.UC.Quantum.Execution`, budgets count calls: device
operations, port calls and private samples. A device operation of the adversary passes through
the execution machine as one call, as a private sample does, so the adversary's activations cost
what they cost classically, with device operations counted as samples.

## Main results

* **Tight execution budget & zero-query invariance:**
  `Cslib.Crypto.Protocols.UC.Quantum.isBounded_qExecMachine` (`max (tP + tA) (tA * max 1 tP)`),
  as `Cslib.Crypto.Protocols.UC.isBounded_execMachine`, and
  `Cslib.Crypto.Protocols.UC.Quantum.qExec_eq_of_isExtQueryBounded_zero` (external-call `0`
  invariance with arbitrary private coins), as
  `Cslib.Crypto.Protocols.UC.eval_exec_eq_of_isExtQueryBounded_zero`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR α : Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-! ### 1. Concrete call budgets for `Execution` primitives -/

/-- A machine each of whose activations makes at most `t ≥ 1` calls answers a program with at most
`m` calls with at most `m * t` calls; a private sample of the program is one call. Restated from
the private lemma of the same name in `CslibFrontier.Crypto.Protocols.UC.Quantum.Machine`; it is
the handle-wise form of the classical `isQueryBounded_runFrom_tight`. -/
private theorem isQueryBounded_runFrom_of_handle {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) {t m : ℕ} (ht : 1 ≤ t)
    (hM : ∀ q s, OracleComp.IsQueryBounded ((M.handle q).run s) t)
    {Y : ProbOracleComp E α} (hY : OracleComp.IsQueryBounded Y m) (s : M.State) :
    OracleComp.IsQueryBounded (M.runFrom Y s) (m * t) := by
  refine OracleComp.IsCostBounded.run_interpret (cost := fun _ => t) (fun q s => ?_)
    (OracleComp.IsQueryBounded.isCostBounded_mul_of_forall_le hY fun _ => le_rfl) s
  cases q with
  | inl k =>
    change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) _
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((Machine.isQueryBounded_sample
        (OracleComp.IsCostBounded.query (spec := unifSpec) k)).mono ht)
  | inr q => exact hM q s

/-- Renaming wires makes one call per call. -/
private theorem isQueryBounded_wireMap_call {ι : Type} {L Q : ι → Type} {V V' : Type}
    (f : V ↪ V') (q : QOp V ⊕ (Σ g : ι, L g ↪ V)) :
    OracleComp.IsQueryBounded (wireMap (L := L) (Q := Q) f q) 1 := by
  rcases q with op | ⟨g, e⟩ <;> exact OracleComp.IsCostBounded.query _

/-- A program with no external call, run against two closed machines and closed on the device,
has the same output law, from any machine states and any device states: its only calls are
private samples, which pass through both machines and both devices unchanged. -/
private theorem map_fst_runWith_closedHandler_runFrom_of_isQueryBounded_zero
    {O₁ O₂ WZ ιE : Type} {LE E : ιE → Type} [Wires WZ] [Wires O₁] [Wires O₂]
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (M₁ : QMachine O₁ (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (M₂ : QMachine O₂ (fun _ : Empty => Empty) OracleSpec.empty LE E)
    {Y : ProbOracleComp (QPorts WZ LE E) α} (h0 : ProbOracleComp.IsQueryBounded Y 0)
    (s₁ : M₁.State) (s₂ : M₂.State) (ρ₁ : DeviceState (Wires.card (WZ ⊕ O₁)) Ref Unit)
    (ρ₂ : DeviceState (Wires.card (WZ ⊕ O₂)) Ref Unit) :
    (ProbOracleComp.runWith (closedHandler (WZ ⊕ O₁))
        (Prod.fst <$> (M₁.host WZ).runFrom Y s₁) ρ₁).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O₂))
        (Prod.fst <$> (M₂.host WZ).runFrom Y s₂) ρ₂).map Prod.fst := by
  induction Y using OracleComp.induction generalizing s₁ s₂ ρ₁ ρ₂ with
  | pure a =>
    simp only [Machine.runFrom_pure, map_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
    rcases q with k | i
    · have hY : (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont :
            ProbOracleComp (QPorts WZ LE E) α) =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= cont := by
        rw [PFunctor.FreeM.bind_eq_bind]
        rfl
      simp only [hY, Machine.runFrom_sample_bind, map_bind, ProbOracleComp.runWith_sample_bind,
        PMF.map_bind]
      exact congrArg _ (funext fun a => ih a (hcont a) s₁ s₂ ρ₁ ρ₂)
    · exact absurd hq (by simp)

/-- Tight per-activation call budget of `qExecMachine π A κ C`: `max (tP + tA) (tA * max 1 tP)`,
as `isBounded_execMachine`. Directly inspects initialization, party ports, and adversary ports to
drop `QMachine.liftRight`'s `+ 1` slack, per-call `+ 1` slack when `tP ≥ 1`, and `+ tP` slack over
adversary activations. A device operation of the adversary passes through as one call, as its
private samples do. -/
theorem isBounded_qExecMachine {π : QProtocol n In Out NetQ NetR O LP LN}
    {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv} {κ tP tA : ℕ}
    {C : Finset (Fin n)} (hP : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA) :
    (qExecMachine π A κ C).IsBounded (max (tP + tA) (tA * max 1 tP)) := by
  have hR : ((π κ C).routeCorrupt C).IsBounded tP := QMachine.isBounded_routeCorrupt C hP
  have hB (L : Type) : ∀ q s, OracleComp.IsQueryBounded
      ((((π κ C).routeCorrupt C).below (A.Reg κ)
        (Function.Embedding.refl ((A.Reg κ ⊕ O κ) ⊕ L))).handle q |>.run s) (max 1 tP) := by
    intro q s
    rcases q with op | ⟨j, f⟩
    · rw [QMachine.below_handle_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).mono (le_max_left 1 tP))
    · rw [QMachine.below_handle_inr]
      exact (isQueryBounded_simulate_withSamples (isQueryBounded_wireMap_call _)
        (hR.2 j s)).mono (le_max_right 1 tP)
  change (((A κ C).liftRight (LP κ) (partySpec n In Out)).comp ((π κ C).routeCorrupt C)).IsBounded _
  refine ⟨?_, fun q s => ?_⟩
  · exact (hP.1.bind fun _ => hA.1.bind fun _ => .pure _ 0).mono (by omega)
  · rw [QMachine.comp_handle_run_below]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rcases q with ⟨i, x⟩ | a
    · rw [QMachine.liftRight_handle_inl, Machine.runFrom_map, Machine.runFrom_query]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((isQueryBounded_simulate_withSamples (isQueryBounded_wireMap_call _)
          (hR.2 (.inl (i, x)) s.2)).mono (by omega))
    · rw [QMachine.liftRight_handle_inr]
      have hlift : OracleComp.IsQueryBounded
          (ProbOracleComp.simulate (liftImports (LP κ) (partySpec n In Out))
            (((A κ C).handle a).run s.1)) tA :=
        isQueryBounded_simulate_withSamples (fun q => by
          rcases q with op | ⟨g, e⟩ <;> exact OracleComp.IsCostBounded.query _) (hA.2 a s.1)
      exact (isQueryBounded_runFrom_of_handle _ (le_max_left 1 tP) (hB _) hlift s.2).mono
        (le_max_right _ _)

/-- Zero-external-query invariance, as `eval_exec_eq_of_isExtQueryBounded_zero`: if `Z κ z` makes
`0` external calls (with arbitrarily many private coins), then
`qExec π₁ A₁ C₁ Z κ z = qExec π₂ A₂ C₂ Z κ z` for any protocols, adversaries, and corruption sets.
A device operation of the environment is an external call. -/
theorem qExec_eq_of_isExtQueryBounded_zero
    {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {O₁ O₂ : ℕ → Type} [∀ κ, Wires (O₁ κ)]
    [∀ κ, Wires (O₂ κ)] {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type}
    (π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁) (π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (A₁ : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (A₂ : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv)
    (C₁ C₂ : Finset (Fin n)) {Z : QEnvironment n In Out AdvQ AdvR LP LAdv} {κ : ℕ}
    {z : List Bool} (h0 : ProbOracleComp.IsQueryBounded (Z κ z) 0) :
    qExec π₁ A₁ C₁ Z κ z = qExec π₂ A₂ C₂ Z κ z := by
  rw [qExec_eq_bind, qExec_eq_bind]
  have hconst : ∀ s₁,
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A₁.Reg κ ⊕ O₁ κ)))
        (Prod.fst <$> ((qExecMachine π₁ A₁ κ C₁).host (Z.Reg κ)).runFrom (Z κ z) s₁)
        (zeroExtend (Z.init κ z) (Wires.card (A₁.Reg κ ⊕ O₁ κ)))).map Prod.fst =
        (qExecMachine π₂ A₂ κ C₂).init.eval.bind fun s₂ =>
          (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A₂.Reg κ ⊕ O₂ κ)))
            (Prod.fst <$> ((qExecMachine π₂ A₂ κ C₂).host (Z.Reg κ)).runFrom (Z κ z) s₂)
            (zeroExtend (Z.init κ z) (Wires.card (A₂.Reg κ ⊕ O₂ κ)))).map Prod.fst :=
    fun s₁ => (PMF.bind_const _ _).symm.trans (congrArg _ (funext fun s₂ =>
      map_fst_runWith_closedHandler_runFrom_of_isQueryBounded_zero
        (qExecMachine π₁ A₁ κ C₁) (qExecMachine π₂ A₂ κ C₂) h0 s₁ s₂ _ _))
  simp only [hconst, PMF.bind_const]

end Cslib.Crypto.Protocols.UC.Quantum
