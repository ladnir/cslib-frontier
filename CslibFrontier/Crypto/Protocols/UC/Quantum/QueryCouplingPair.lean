/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
import CslibFrontier.Probability.PMF.Event

/-!
# Coupled handlers of two machines that differ in their gates

`CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling` couples one closed machine with itself,
started from two families of states indexed by a nonce. This module couples two closed machines
with the same state type, register and ports that differ in the gates their activations apply: the
machine `M` and the machine `{ M with handle := handleB }`. The coupling of activations is
`QMachine.HandlerCoupledWith`, with the postcondition `HandlerCoupled.Post R` of the one-machine
case, which is `QMachine.HandlerCoupled` when `handleB = M.handle`
(`QMachine.handlerCoupledWith_self`).

**No nonce.** The runs are coupled for the trivial nonce `N = Unit` only. Two steps of the
one-machine induction (`QMachine.gatesCoupled_runFrom`) use that both sides go on with the same
handler. A coupled activation followed by the rest of the run is one program followed by one
continuation for both sides (`GatesCoupled.bind`); with two machines the continuations are the
runs against two different hosts, and the `done` case of the coupling, in which both sides run one
shared program whose shape may depend on the nonce, does not give two coupled continuations. And the
triggered case `a = b` of `HandlerCoupled.Post` goes on from equal families with replies that may
depend on the nonce, by `GatesCoupled.done`, which needs the same handler on both sides. At
`N = Unit` neither is needed: a shared program is coupled with itself constructor by constructor
(`GatesCoupled.shared_bind_with`), which gives sequencing with two continuations
(`GatesCoupled.bind_with`), and a triggered case is an untriggered one when `R` is reflexive. The
run bound is then `Q c`: the operator-norm hybrid (`QMachine.abs_sub_run_withHandle_le_unit`).

## Main definitions

* `QMachine.HandlerCoupledWith`: every activation of `M` is coupled with the activation of a second
  handler on the same states, along a relation of state families.

## Main results

* `QMachine.handlerCoupledWith_self`: the one-machine coupling is the case `handleB = M.handle`.
* `GatesCoupled.shared_bind_with`, `GatesCoupled.bind_with`: at `N = Unit`, sequencing with one
  continuation on each side.
* `QMachine.gatesCoupled_runFrom_with`, `QMachine.gatesDifferUntil_runFrom_with`: a program run
  against the two machines, from related states, at `N = Unit`.
* `QMachine.abs_sub_run_withHandle_le_unit`: runs of the two machines put probabilities within
  `Q c` on every event.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability
open scoped ENNReal

variable {V : Type} {N : Type} [Fintype N] {α β : Type}

/-! ### Sequencing with two continuations, without a nonce -/

namespace GatesCoupled

variable {c : ℝ}

/-- **A shared program followed by two coupled continuations**, without a nonce: if the
continuations `gA` and `gB` are coupled from every leaf `a`, then running one program `Y` first on
both sides keeps them coupled, with the same budget: the samples, unitaries and measurements of `Y`
are shared operations. -/
theorem shared_bind_with {P' : (Unit → β) → (Unit → β) → Prop} {q : ℕ}
    (Y : ProbOracleComp (ClosedPorts V) α) {gA gB : Unit → α → ProbOracleComp (ClosedPorts V) β}
    (hg : ∀ a, GatesCoupled c P' q (fun n => gA n a) (fun n => gB n a)) :
    GatesCoupled c P' q (fun n => Y >>= gA n) (fun n => Y >>= gB n) := by
  induction Y with
  | pure a => exact hg a
  | liftBind i cont ih =>
    rcases i with k | (⟨k, w, U | _⟩ | ⟨g, _⟩)
    · exact .sample k (fun n j => cont j >>= gA n) (fun n j => cont j >>= gB n) ih
    · exact .same w U (fun n x => cont x >>= gA n) (fun n x => cont x >>= gB n) (ih ())
    · exact .measure w (fun n x => cont x >>= gA n) (fun n x => cont x >>= gB n) ih
    · exact g.elim

/-- **Sequencing with two continuations**, without a nonce: coupled programs followed by the
continuation `gA` on side A and `gB` on side B, which are coupled from every pair of leaves related
by `P`, are coupled; the query budgets add. This is `GatesCoupled.bind` with one continuation on
each side; the postcondition `P'` need not be reflexive. -/
theorem bind_with {P : (Unit → α) → (Unit → α) → Prop} {P' : (Unit → β) → (Unit → β) → Prop}
    {q₁ q₂ : ℕ} {YA YB : Unit → ProbOracleComp (ClosedPorts V) α}
    (h : GatesCoupled c P q₁ YA YB) {gA gB : Unit → α → ProbOracleComp (ClosedPorts V) β}
    (hg : ∀ a b, P a b → GatesCoupled c P' q₂ (fun n => gA n (a n)) (fun n => gB n (b n))) :
    GatesCoupled c P' (q₁ + q₂) (fun n => YA n >>= gA n) (fun n => YB n >>= gB n) := by
  induction h with
  | ret a b h => exact .mono (Nat.le_add_left q₂ _) (hg a b h)
  | @done q YA YB h hP =>
    have hB : (fun n => YB n >>= gB n) = fun n => YA () >>= gB n :=
      funext fun n => by rw [← h n]
    rw [hB]
    exact .mono (Nat.le_add_left q₂ q) (shared_bind_with (YA ()) fun a => hg _ _ (hP fun _ => a))
  | mono hq _ ih => exact .mono (Nat.add_le_add_right hq q₂) ih
  | sample k contA contB _ ih =>
    exact .sample k (fun n i => contA n i >>= gA n) (fun n i => contB n i >>= gB n) ih
  | measure w contA contB _ ih =>
    exact .measure w (fun n x => contA n x >>= gA n) (fun n x => contB n x >>= gB n) ih
  | same w U contA contB _ ih =>
    exact .same w U (fun n x => contA n x >>= gA n) (fun n x => contB n x >>= gB n) ih
  | query w UA UB contA contB hU _ ih =>
    rw [Nat.add_right_comm]
    exact .query w UA UB (fun n x => contA n x >>= gA n) (fun n x => contB n x >>= gB n) hU ih

end GatesCoupled

/-! ### Coupled handlers of two machines -/

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type}

/-- **Coupled handlers of two machines**: from state families related by `R`, every activation `q`
of the closed machine `M` is coupled with the activation `handleB q` of a second handler on the
same states, with at most `cost q` queries, with the postcondition `HandlerCoupled.Post R`. The
second machine is `{ M with handle := handleB }`; `QMachine.HandlerCoupled` is the case
`handleB = M.handle` (`QMachine.handlerCoupledWith_self`). -/
@[expose] def QMachine.HandlerCoupledWith
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (handleB : (q : ιE) → StateT M.State
      (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q))
    (c : ℝ) (R : (N → M.State) → (N → M.State) → Prop) (cost : ιE → ℕ) : Prop :=
  ∀ (q : ιE) (sA sB : N → M.State), R sA sB →
    GatesCoupled c (HandlerCoupled.Post R) (cost q) (fun n => (M.handle q).run (sA n))
      (fun n => (handleB q).run (sB n))

namespace QMachine

variable {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E}
  {handleB : (q : ιE) → StateT M.State
    (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
  {WZ : Type} {c : ℝ} {cost : ιE → ℕ}

/-- The one-machine coupling is the coupling of `M` with its own handler. -/
theorem handlerCoupledWith_self {R : (N → M.State) → (N → M.State) → Prop} :
    M.HandlerCoupledWith M.handle c R cost ↔ M.HandlerCoupled c R cost :=
  Iff.rfl

variable {R : (Unit → M.State) → (Unit → M.State) → Prop}

/-- **A program run against two coupled machines**, without a nonce: from related states, the runs
of `Z` against `M` and against `{ M with handle := handleB }` are coupled with the postcondition
`HandlerCoupled.Post R` on their results and final states, with at most as many queries as the
program's calls cost. The relation `R` is reflexive, so that a triggered activation, which ends in
equal states, goes on as an untriggered one. -/
theorem gatesCoupled_runFrom_with (hM : M.HandlerCoupledWith handleB c R cost)
    (hRrefl : ∀ s, R s s) {Z : ProbOracleComp (QPorts WZ LE E) α} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) {sA sB : Unit → M.State}
    (hR : R sA sB) :
    GatesCoupled c (HandlerCoupled.Post R) Q (fun n => (M.host WZ).runFrom Z (sA n))
      (fun n => (({ M with handle := handleB } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).host WZ).runFrom Z (sB n)) := by
  set MB : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E :=
    { M with handle := handleB } with hMB
  induction hZ generalizing sA sB with
  | pure a Q =>
    exact .ret (fun n => (a, sA n)) (fun n => (a, sB n)) (Or.inl ⟨⟨a, fun _ => ⟨rfl, rfl⟩⟩, hR⟩)
  | liftBind qq cont Q _ ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨q, e⟩)
    · have hA := funext fun n => host_runFrom_sample_bind (M := M) k cont (sA n)
      have hB := funext fun n => host_runFrom_sample_bind (M := MB) k cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      exact .sample k _ _ fun i => ih i hR
    · have hA := funext fun n => host_runFrom_op_bind (M := M) ⟨k, w, .unitary U⟩ cont (sA n)
      have hB := funext fun n => host_runFrom_op_bind (M := MB) ⟨k, w, .unitary U⟩ cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      exact .same (w.trans Function.Embedding.inl) U _ _ (ih () hR)
    · have hA := funext fun n => host_runFrom_op_bind (M := M) ⟨k, w, .measure⟩ cont (sA n)
      have hB := funext fun n => host_runFrom_op_bind (M := MB) ⟨k, w, .measure⟩ cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      exact .measure (w.trans Function.Embedding.inl) _ _ fun x => ih x hR
    · have hA := funext fun n => host_runFrom_port_bind (M := M) q e cont (sA n)
      have hB := funext fun n => host_runFrom_port_bind (M := MB) q e cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      refine .mono (le_of_eq (Nat.add_comm _ _))
        (((hM q sA sB hR).simulate_wireMap (resolve e)).bind_with
          (gA := fun _ x => (M.host WZ).runFrom (cont x.1) x.2)
          (gB := fun _ x => (MB.host WZ).runFrom (cont x.1) x.2) ?_)
      rintro a b (⟨⟨x, hx⟩, hab⟩ | rfl)
      · have ha : (fun n => (M.host WZ).runFrom (cont (a n).1) (a n).2) =
            fun n => (M.host WZ).runFrom (cont x) (a n).2 :=
          funext fun n => by rw [(hx n).1]
        have hb : (fun n => (MB.host WZ).runFrom (cont (b n).1) (b n).2) =
            fun n => (MB.host WZ).runFrom (cont x) (b n).2 :=
          funext fun n => by rw [(hx n).2]
        rw [ha, hb]
        exact ih x hab
      · exact ih (a ()).1 (hRrefl fun n => (a n).2)

/-- **The run theorem for two machines**, without a nonce: a program `Z` whose calls cost at most
`Q`, run against `M` and against `{ M with handle := handleB }` from related states, gives closed
programs whose gates differ, in at most `Q` queries, until a point. -/
theorem gatesDifferUntil_runFrom_with [Wires WZ] [Wires O] (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] (hM : M.HandlerCoupledWith handleB c R cost) (hRrefl : ∀ s, R s s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) {sA sB : Unit → M.State}
    (hR : R sA sB) :
    GatesDifferUntil Ref c Q (fun n => Prod.fst <$> (M.host WZ).runFrom Z (sA n))
      (fun n => Prod.fst <$> (({ M with handle := handleB } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).host WZ).runFrom Z (sB n)) := by
  refine ((gatesCoupled_runFrom_with hM hRrefl hZ hR).map Prod.fst (P' := fun a b => a = b) ?_
    (fun _ => rfl)).toGatesDifferUntil Ref fun _ _ h => h
  rintro a b (⟨⟨x, hx⟩, -⟩ | rfl)
  · exact funext fun n => (hx n).1.trans (hx n).2.symm
  · rfl

end QMachine

/-! ### The run bound -/

section RunBound

/-- Two values within `δ` of each other, in either order, have real parts within `δ`. -/
private theorem abs_toReal_sub_le_of_le_add {a b : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) (hab : a ≤ b + ENNReal.ofReal δ) (hba : b ≤ a + ENNReal.ofReal δ) :
    |a.toReal - b.toReal| ≤ δ := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) hab
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩) hba
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A value whose real part is within `δ` of another's is at most the other plus `δ`. -/
private theorem le_add_ofReal_of_abs_toReal_sub_le' {a b : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : |a.toReal - b.toReal| ≤ δ) : a ≤ b + ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_sub_le_iff.mp h).1])

open Cslib.Probability.PMF (toOuterMeasure_ne_top)

/-- Mixing two families of laws, whose probabilities of an event are within `δ` pointwise, with one
law `μ` keeps the probabilities of the event within `δ`. -/
private theorem abs_toReal_bind_sub_le {Ξ : Type} (μ : PMF Ξ) (FA FB : Ξ → PMF α) (S : Set α)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, |((FA x).toOuterMeasure S).toReal - ((FB x).toOuterMeasure S).toReal| ≤ δ) :
    |((μ.bind FA).toOuterMeasure S).toReal - ((μ.bind FB).toOuterMeasure S).toReal| ≤ δ := by
  have hle : ∀ FA FB : Ξ → PMF α,
      (∀ x, |((FA x).toOuterMeasure S).toReal - ((FB x).toOuterMeasure S).toReal| ≤ δ) →
      (μ.bind FA).toOuterMeasure S ≤ (μ.bind FB).toOuterMeasure S + ENNReal.ofReal δ := by
    intro FA FB h
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    calc ∑' x, μ x * (FA x).toOuterMeasure S
        ≤ ∑' x, μ x * ((FB x).toOuterMeasure S + ENNReal.ofReal δ) :=
          tsum_le_tsum fun x => mul_le_mul' le_rfl
            (le_add_ofReal_of_abs_toReal_sub_le' hδ (toOuterMeasure_ne_top _ _)
              (toOuterMeasure_ne_top _ _) (h x))
      _ = (∑' x, μ x * (FB x).toOuterMeasure S) + ENNReal.ofReal δ := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact abs_toReal_sub_le_of_le_add hδ (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
    (hle FA FB h) (hle FB FA fun x => by rw [abs_sub_comm]; exact h x)

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {WZ : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Two machines that differ in their gates.** The activations of `M` and of the handler
`handleB` on the same states are coupled, without a nonce, from equal states. A program whose calls
cost at most `Q`, run against `M` and against `{ M with handle := handleB }`, which has the initial
law of `M`, from any state `ρ`, puts probabilities within `Q c` on every event. -/
theorem QMachine.abs_sub_run_withHandle_le_unit
    {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E}
    {handleB : (q : ιE) → StateT M.State
      (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    {c : ℝ} {cost : ιE → ℕ}
    (hM : M.HandlerCoupledWith (N := Unit) handleB c (fun a b => a = b) cost) (hc : 0 ≤ c)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((M.run Z ρ).toOuterMeasure S).toReal -
      ((({ M with handle := handleB } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ).toOuterMeasure
          S).toReal| ≤ Q * c := by
  rw [run_eq_bind, run_eq_bind]
  refine abs_toReal_bind_sub_le _ _ _ S (by positivity) fun s => ?_
  have h := (QMachine.gatesDifferUntil_runFrom_with Ref hM (fun _ => rfl) Z hZ
    (sA := fun _ => s) (sB := fun _ => s) rfl).abs_mean_le hc S (zeroExtend ρ (Wires.card O))
  simpa using h

end RunBound

end Cslib.Crypto.Protocols.UC.Quantum
