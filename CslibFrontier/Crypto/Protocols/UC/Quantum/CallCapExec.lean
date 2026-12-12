/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.CallCap
public import CslibFrontier.Crypto.Protocols.UC.Quantum.SampleCollapse
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind

/-!
# Collapse, then cap, inside the quantum UC execution

The budgets of the quantum UC security notions (`QAdversary.PolyBounded`,
`QEnvironmentOn.PolyBounded`) count device operations, port calls and private samples alike, on
**every** state. A bound on the **external** calls of a participant (device operations and port
calls, `ProbOracleComp.IsQueryBounded`) on the states an execution reaches is turned into such a
budget in two steps: collapse the private samples (`QMachine.collapseSamples`,
`QEnvironmentOn.collapseSamples`), so that `m` external calls make at most `2 * m + 1` calls in all,
then cap every activation at `2 * m + 1` calls (`QMachine.capCalls`, `QEnvironmentOn.capCalls`).
The result is bounded on every state, and this file shows that it does not change the execution.

* **One machine.** `(M.collapseSamples).capCalls (2 * n + 1) fallback` has budget `2 * n + 1`
  (`QMachine.isBounded_capCalls_collapseSamples`), and on a state where the activation of `M` makes
  at most `n` external calls its activation is that of `M.collapseSamples`
  (`QMachine.capCalls_collapseSamples_handle_run`).
* **Inside a composition, on reachable states.** For the shape of `qExecMachine`, an adversary
  lifted past the party port (`QMachine.liftRight`) in front of a closed machine `P`, the replaced
  adversary gives the closed run of the adversary
  (`QMachine.run_liftRight_comp_capCalls_collapseSamples`) under an invariant in the style of
  `QMachine.run_capCalls`: a relation `Inv` on the rest of the environment's program, the
  adversary's state, the state of `P` and the joint device state, that
  holds initially, is kept by every private sample, device operation and port call of the
  environment, and at each call of the adversary's port implies that the adversary's activation
  makes at most `n` external calls. The same holds with a further machine `S` composed below the
  adversary (`QMachine.run_comp_liftRight_comp_capCalls_collapseSamples`), the shape of a simulator
  that runs the adversary in front of its own machine; there the invariant is stated for the
  reassociated execution, the adversary in front of the closed machine `S.liftRight.comp P`.
* **Environment.** `(Z.collapseSamples).capCalls (2 * t + 1)` makes at most `2 * t κ z + 1` calls
  at `κ` and `z`, and runs as `Z` against every closed machine whenever `Z κ z` makes at most
  `t κ z` external calls (`QEnvironmentOn.run_capCalls_collapseSamples`). The cap may depend on `z`
  arbitrarily; a `κ`-only budget is the cap `fun κ _ => 2 * p.eval κ + 1`, which is the original
  environment on the inputs `z` with at most `p.eval κ` external calls.
* **Family level.** `QAdversary.collapseSamples` and `QAdversary.capCalls` apply the machine
  operations at every security parameter and set of corrupted parties, as
  `QEnvironmentOn.collapseSamples` and `QEnvironmentOn.capCalls` do for environments. With `κ`-only
  caps they are `PolyBounded` (`QAdversary.polyBounded_capCalls_collapseSamples`,
  `QEnvironmentOn.polyBounded_capCalls_collapseSamples`), and the execution of any protocol is
  unchanged (`qExec_capCalls_collapseSamples`), also when the adversary runs inside a simulator
  `(A κ C).comp (simC κ C)` (`qExec_comp_capCalls_collapseSamples`).

The bounds on the external calls are hypotheses here; nothing in this file is about polynomial
time.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.QAdversary.collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QAdversary.capCalls`.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.isBounded_capCalls_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QMachine.capCalls_collapseSamples_handle_run`.
* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.run_liftRight_comp_capCalls_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QMachine.run_comp_liftRight_comp_capCalls_collapseSamples`.
* `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.run_capCalls_collapseSamples`.
* `Cslib.Crypto.Protocols.UC.Quantum.qExec_capCalls_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.qExec_comp_capCalls_collapseSamples`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

namespace QMachine

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-! ### One machine -/

/-- **Collapse, then cap: budget `2 * n + 1`** on every state. The collapsed initial sampler makes
one call, and every capped activation at most `2 * n + 1`. -/
theorem isBounded_capCalls_collapseSamples (M : QMachine O LI I LE E) (n : ℕ)
    (fallback : ∀ q, E q) :
    (M.collapseSamples.capCalls (2 * n + 1) fallback).IsBounded (2 * n + 1) :=
  isBounded_capCalls ((ProbComp.isQueryBounded_collapseSamples M.init).mono (by omega)) fallback

/-- **An activation with at most `n` external calls is not changed by collapse then cap**: it is the
collapsed activation. -/
theorem capCalls_collapseSamples_handle_run {M : QMachine O LI I LE E} {n : ℕ}
    (fallback : ∀ q, E q) {q : ιE} {s : M.State}
    (h : ProbOracleComp.IsQueryBounded ((M.handle q).run s) n) :
    ((M.collapseSamples.capCalls (2 * n + 1) fallback).handle q).run s =
      (M.collapseSamples.handle q).run s :=
  capCalls_handle_run_of_isQueryBounded fallback (isQueryBounded_collapseSamples_handle h)

/-! ### Inside a composition, on reachable states -/

section Composition

variable {ιL ιR : Type} {LR : ιR → Type} {R : ιR → Type} {OA OP : Type}

/-- The collapsed activation of `A`, its imports lifted by `liftImports` and answered by `P` placed
below it, runs as the activation of `A`, against every stateful oracle. -/
private theorem runWith_below_runFrom_liftRight_collapseSamples (LL : ιL → Type) (L : ιL → Type)
    {V τ : Type} (A : QMachine OA LR R LE E)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim LL LR) (L ⊕ₒ R))
    (q : ιE) (ρ : (OA ⊕ OP) ⊕ LE q ↪ V)
    (oracle : (i : QOp V ⊕ (Σ g : Empty, (fun _ : Empty => Empty) g ↪ V)) →
      StateT τ PMF ((QPorts V (fun _ : Empty => Empty) OracleSpec.empty) i))
    (sA : A.State) (sP : P.State) (t : τ) :
    ProbOracleComp.runWith oracle ((P.below OA ρ).runFrom
        (ProbOracleComp.simulate (liftImports LL L) ((A.collapseSamples.handle q).run sA)) sP) t =
      ProbOracleComp.runWith oracle ((P.below OA ρ).runFrom
        (ProbOracleComp.simulate (liftImports LL L) ((A.handle q).run sA)) sP) t := by
  rw [Machine.runWith_runFrom, Machine.runWith_runFrom, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate]
  exact congrArg (PMF.map _) (ProbOracleComp.runWith_collapseSamples _ _ _)

/-- **Collapse, then cap, inside the closed composition of `qExecMachine`'s shape, on reachable
states.** `A` lifted past the port `L` is composed with a closed machine `P`. Let `Inv` relate the
rest of the caller's program, the state of `A`, the state of `P` and the device state of the joint
register `WZ ⊕ (OA ⊕ OP)`, in the execution with `A`. If `Inv` holds from every initial state with
the caller's state `ρ` and the registers appended in `|0⟩`, every private sample, device operation
and port call of the caller from a related configuration leads to related configurations, and at
each call of `A`'s port the activation of `A` makes at most `n` device operations and port calls,
then replacing `A` by `(A.collapseSamples).capCalls (2 * n + 1) fallback` does not change the run.

This is the closed-composition form of `QMachine.run_capCalls`, with the cap on a component. -/
theorem run_liftRight_comp_capCalls_collapseSamples {WZ : Type} [Wires WZ] [Wires OA] [Wires OP]
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type} (LL : ιL → Type) (L : ιL → Type)
    (A : QMachine OA LR R LE E)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim LL LR) (L ⊕ₒ R))
    (n : ℕ) (fallback : ∀ q, E q)
    (Inv : ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β → A.State → P.State →
      DeviceState (Wires.card (WZ ⊕ (OA ⊕ OP))) Ref Unit → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
      (sA : A.State) (sP : P.State) (t : DeviceState (Wires.card (WZ ⊕ (OA ⊕ OP))) Ref Unit),
      Inv (PFunctor.FreeM.liftBind
          (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιL ⊕ ιE, Sum.elim LL LE q ↪ WZ))) cont) sA sP t →
        ∀ a, Inv (cont a) sA sP t)
    (device : ∀ (op : QOp WZ)
      (cont : QDevice WZ op → ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
      (sA : A.State) (sP : P.State) (t : DeviceState (Wires.card (WZ ⊕ (OA ⊕ OP))) Ref Unit),
      Inv (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιL ⊕ ιE, Sum.elim LL LE q ↪ WZ))) cont)
          sA sP t →
        ∀ x ∈ (ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
            (((((A.liftRight LL L).comp P).host WZ).handle (.inl op)).run (sA, sP)) t).support,
          Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (port : ∀ (q : ιL ⊕ ιE) (e : Sum.elim LL LE q ↪ WZ)
      (cont : (L ⊕ₒ E) q → ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
      (sA : A.State) (sP : P.State) (t : DeviceState (Wires.card (WZ ⊕ (OA ⊕ OP))) Ref Unit),
      Inv (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιL ⊕ ιE, Sum.elim LL LE q ↪ WZ)))
          cont) sA sP t →
        (∀ q' : ιE, q = .inr q' → ProbOracleComp.IsQueryBounded ((A.handle q').run sA) n) ∧
          ∀ x ∈ (ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
              (((((A.liftRight LL L).comp P).host WZ).handle (.inr ⟨q, e⟩)).run (sA, sP))
                t).support,
            Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (hinit : ∀ s ∈ ((A.liftRight LL L).comp P).init.eval.support,
      Inv Z s.1 s.2 (zeroExtend ρ (Wires.card (OA ⊕ OP)))) :
    (((A.collapseSamples.capCalls (2 * n + 1) fallback).liftRight LL L).comp P).run Z ρ =
      ((A.liftRight LL L).comp P).run Z ρ := by
  refine Eq.trans ?_ (runEq_comp_liftRight_collapseSamples LL L A P Z ρ)
  have hinitEval : ((A.collapseSamples.liftRight LL L).comp P).init.eval =
      ((A.liftRight LL L).comp P).init.eval := by
    change (do let sP ← P.init; let sA ← ProbComp.collapseSamples A.init; return (sA, sP)).eval =
      (do let sP ← P.init; let sA ← A.init; return (sA, sP)).eval
    simp only [ProbComp.eval_bind, ProbComp.eval_collapseSamples]
  rw [run_eq_bind, run_eq_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  refine congrArg (PMF.map Prod.fst) ?_
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
  refine congrArg (PMF.map _) ?_
  refine (Machine.runWith_runFrom
    ((((A.collapseSamples.capCalls (2 * n + 1) fallback).liftRight LL L).comp P).host WZ)
    (closedHandler (WZ ⊕ (OA ⊕ OP))) Z s _).trans (Eq.trans ?_ (Machine.runWith_runFrom
      (((A.collapseSamples.liftRight LL L).comp P).host WZ) (closedHandler (WZ ⊕ (OA ⊕ OP))) Z s
      _).symm)
  refine congrArg (PMF.map _) ?_
  unfold ProbOracleComp.runWith
  have hs' : s ∈ ((A.liftRight LL L).comp P).init.eval.support := by
    rw [← hinitEval]; exact hs
  refine OracleComp.runWith_congr_of_reach (fun Z' st => Inv Z' st.1.1 st.1.2 st.2) ?_
    (hinit s hs')
  intro x cont st hR
  rcases x with k | op | ⟨q, e⟩
  · refine ⟨rfl, fun y hy => ?_⟩
    change y ∈ ((ProbComp.unifOracle k).map (·, st)).support at hy
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact coin k cont st.1.1 st.1.2 st.2 hR a
  · refine ⟨rfl, fun y hy => ?_⟩
    change y ∈ ((ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
        (((((A.liftRight LL L).comp P).host WZ).handle (.inl op)).run st.1) st.2).map _).support
      at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact device op cont st.1.1 st.1.2 st.2 hR z hz
  · obtain ⟨hb, hnext⟩ := port q e cont st.1.1 st.1.2 st.2 hR
    rcases q with p | q'
    · refine ⟨rfl, fun y hy => ?_⟩
      change y ∈ ((ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
          (((((A.liftRight LL L).comp P).host WZ).handle (.inr ⟨.inl p, e⟩)).run st.1)
            st.2).map _).support at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact hnext z hz
    · have hrun : (((((A.collapseSamples.capCalls (2 * n + 1) fallback).liftRight LL L).comp
            P).host WZ).handle (.inr ⟨.inr q', e⟩)).run st.1 =
          ((((A.collapseSamples.liftRight LL L).comp P).host WZ).handle
            (.inr ⟨.inr q', e⟩)).run st.1 := by
        erw [host_comp_handle_inr, host_comp_handle_inr, liftRight_handle_inr,
          liftRight_handle_inr, capCalls_collapseSamples_handle_run fallback (hb q' rfl)]
        rfl
      have hlaw : ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
            (((((A.collapseSamples.liftRight LL L).comp P).host WZ).handle
              (.inr ⟨.inr q', e⟩)).run st.1) st.2 =
          ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
            (((((A.liftRight LL L).comp P).host WZ).handle
              (.inr ⟨.inr q', e⟩)).run st.1) st.2 := by
        erw [host_comp_handle_inr, host_comp_handle_inr, liftRight_handle_inr,
          liftRight_handle_inr, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
        exact congrArg (PMF.map _) (runWith_below_runFrom_liftRight_collapseSamples LL L A P
          q' (resolve e) _ st.1.1 st.1.2 st.2)
      refine ⟨?_, fun y hy => ?_⟩
      · change (ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
            ((((((A.collapseSamples.capCalls (2 * n + 1) fallback).liftRight LL L).comp
              P).host WZ).handle (.inr ⟨.inr q', e⟩)).run st.1) st.2).map _ =
          (ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
            (((((A.collapseSamples.liftRight LL L).comp P).host WZ).handle
              (.inr ⟨.inr q', e⟩)).run st.1) st.2).map _
        rw [hrun]
        rfl
      · change y ∈ ((ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ OP)))
            ((((((A.collapseSamples.capCalls (2 * n + 1) fallback).liftRight LL L).comp
              P).host WZ).handle (.inr ⟨.inr q', e⟩)).run st.1) st.2).map _).support at hy
        rw [hrun] at hy
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        exact hnext z (Eq.mp (congrArg (z ∈ ·) (congrArg PMF.support hlaw)) hz)

/-- **A cap inside a further composition**: the shape of a simulator that runs the adversary `A` in
front of its own machine `S`, lifted past the port `L` and composed with a closed machine `P`.
Under the hypotheses of `run_liftRight_comp_capCalls_collapseSamples` for the reassociated
execution, `A` lifted past `L` in front of the closed machine `(S.liftRight LL L).comp P`,
replacing `A` by `(A.collapseSamples).capCalls (2 * n + 1) fallback` inside `A.comp S` does not
change the run. -/
theorem run_comp_liftRight_comp_capCalls_collapseSamples {ιJ : Type} {LJ J : ιJ → Type} {OS : Type}
    {WZ : Type} [Wires WZ] [Wires OA] [Wires OS] [Wires OP] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {β : Type} (LL : ιL → Type) (L : ιL → Type) (A : QMachine OA LJ J LE E)
    (S : QMachine OS LR R LJ J)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim LL LR) (L ⊕ₒ R))
    (n : ℕ) (fallback : ∀ q, E q)
    (Inv : ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β → A.State →
      ((S.liftRight LL L).comp P).State →
      DeviceState (Wires.card (WZ ⊕ (OA ⊕ (OS ⊕ OP)))) Ref Unit → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
      (sA : A.State) (sP : ((S.liftRight LL L).comp P).State)
      (t : DeviceState (Wires.card (WZ ⊕ (OA ⊕ (OS ⊕ OP)))) Ref Unit),
      Inv (PFunctor.FreeM.liftBind
          (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιL ⊕ ιE, Sum.elim LL LE q ↪ WZ))) cont) sA sP t →
        ∀ a, Inv (cont a) sA sP t)
    (device : ∀ (op : QOp WZ)
      (cont : QDevice WZ op → ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
      (sA : A.State) (sP : ((S.liftRight LL L).comp P).State)
      (t : DeviceState (Wires.card (WZ ⊕ (OA ⊕ (OS ⊕ OP)))) Ref Unit),
      Inv (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιL ⊕ ιE, Sum.elim LL LE q ↪ WZ))) cont)
          sA sP t →
        ∀ x ∈ (ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ (OS ⊕ OP))))
            (((((A.liftRight LL L).comp ((S.liftRight LL L).comp P)).host WZ).handle
              (.inl op)).run (sA, sP)) t).support,
          Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (port : ∀ (q : ιL ⊕ ιE) (e : Sum.elim LL LE q ↪ WZ)
      (cont : (L ⊕ₒ E) q → ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
      (sA : A.State) (sP : ((S.liftRight LL L).comp P).State)
      (t : DeviceState (Wires.card (WZ ⊕ (OA ⊕ (OS ⊕ OP)))) Ref Unit),
      Inv (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιL ⊕ ιE, Sum.elim LL LE q ↪ WZ)))
          cont) sA sP t →
        (∀ q' : ιE, q = .inr q' → ProbOracleComp.IsQueryBounded ((A.handle q').run sA) n) ∧
          ∀ x ∈ (ProbOracleComp.runWith (closedHandler (WZ ⊕ (OA ⊕ (OS ⊕ OP))))
              (((((A.liftRight LL L).comp ((S.liftRight LL L).comp P)).host WZ).handle
                (.inr ⟨q, e⟩)).run (sA, sP)) t).support,
            Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim LL LE) (L ⊕ₒ E)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (hinit : ∀ s ∈ ((A.liftRight LL L).comp ((S.liftRight LL L).comp P)).init.eval.support,
      Inv Z s.1 s.2 (zeroExtend ρ (Wires.card (OA ⊕ (OS ⊕ OP))))) :
    ((((A.collapseSamples.capCalls (2 * n + 1) fallback).comp S).liftRight LL L).comp P).run Z ρ =
      (((A.comp S).liftRight LL L).comp P).run Z ρ := by
  rw [liftRight_comp, liftRight_comp, run_comp_assoc, run_comp_assoc]
  exact run_liftRight_comp_capCalls_collapseSamples LL L A ((S.liftRight LL L).comp P) n fallback
    Inv coin device port Z ρ hinit

end Composition

end QMachine

/-- The budget `2 * p + 1` at `κ`. -/
private theorem eval_two_mul_add_one (p : Polynomial ℕ) (κ : ℕ) :
    (2 * p + 1).eval κ = 2 * p.eval κ + 1 := by
  simp

/-! ### Environment -/

namespace QEnvironmentOn

variable {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}

/-- **Collapse, then cap: at most `2 * t κ z + 1` calls** at `κ` and `z`, whatever the input. -/
theorem isQueryBounded_capCalls_collapseSamples (t : ℕ → List Bool → ℕ) (Z : QEnvironmentOn L S)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded ((Z.collapseSamples.capCalls fun κ z => 2 * t κ z + 1) κ z)
      (2 * t κ z + 1) :=
  isQueryBounded_capCalls _ _ κ z

/-- **A `κ`-only cap gives a `PolyBounded` environment**: capped at `2 * p.eval κ + 1` calls after
collapse, the environment has budget `2 * p + 1`, for every input. -/
theorem polyBounded_capCalls_collapseSamples (Z : QEnvironmentOn L S) (p : Polynomial ℕ) :
    (Z.collapseSamples.capCalls fun κ _ => 2 * p.eval κ + 1).PolyBounded (2 * p + 1) :=
  fun κ z => by
    rw [eval_two_mul_add_one]
    exact isQueryBounded_capCalls_collapseSamples (fun κ _ => p.eval κ) Z κ z

/-- At an input where `Z` makes at most `t κ z` external calls, the cap after collapse is not hit:
the program is the collapsed program. -/
theorem capCalls_collapseSamples_apply_of_isQueryBounded {t : ℕ → List Bool → ℕ}
    {Z : QEnvironmentOn L S} {κ : ℕ} {z : List Bool}
    (h : ProbOracleComp.IsQueryBounded (Z κ z) (t κ z)) :
    (Z.collapseSamples.capCalls fun κ z => 2 * t κ z + 1) κ z = Z.collapseSamples κ z := by
  change (fun r => r.getD false) <$> OracleComp.capCalls (fun _ => 1) (2 * t κ z + 1)
      (Z.collapseSamples.prog κ z) = Z.collapseSamples.prog κ z
  rw [OracleComp.capCalls_eq_of_isCostBounded (isQueryBounded_collapseSamples h), Functor.map_map]
  exact id_map _

/-- **Collapse, then cap, does not change the run of the environment** against any closed machine,
at an input where `Z` makes at most `t κ z` device operations and port calls. -/
theorem run_capCalls_collapseSamples {O : Type} [Wires O] (t : ℕ → List Bool → ℕ)
    (Z : QEnvironmentOn L S) (κ : ℕ) (z : List Bool)
    (h : ProbOracleComp.IsQueryBounded (Z κ z) (t κ z))
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (L κ) S) {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (ρ : DeviceState (Wires.card (Z.Reg κ)) Ref Unit) :
    M.run ((Z.collapseSamples.capCalls fun κ z => 2 * t κ z + 1) κ z) ρ = M.run (Z κ z) ρ := by
  rw [capCalls_collapseSamples_apply_of_isQueryBounded h]
  exact QMachine.run_congr_of_runWith M (fun oracle s => runWith_collapseSamples Z κ z oracle s) ρ

end QEnvironmentOn

/-! ### Family level -/

namespace QAdversary

variable {n : ℕ} {AdvQ AdvR ιI : Type} {I : ιI → Type} {LI : ℕ → ιI → Type}
  {LAdv : ℕ → AdvQ → Type}

/-- **The quantum adversary with its private samples collapsed**, as
`QEnvironmentOn.collapseSamples`: every machine collapsed (`QMachine.collapseSamples`), the
register unchanged. -/
def collapseSamples (A : QAdversary n AdvQ AdvR I LI LAdv) : QAdversary n AdvQ AdvR I LI LAdv where
  Reg := A.Reg
  wires := A.wires
  machine κ C := (A κ C).collapseSamples

/-- **The quantum adversary capped at `t κ` calls per activation**, as `QEnvironmentOn.capCalls`:
every machine capped (`QMachine.capCalls`), replying `fallback q` in place of a call beyond the cap,
the register unchanged. -/
def capCalls (t : ℕ → ℕ) (fallback : AdvQ → AdvR) (A : QAdversary n AdvQ AdvR I LI LAdv) :
    QAdversary n AdvQ AdvR I LI LAdv where
  Reg := A.Reg
  wires := A.wires
  machine κ C := (A κ C).capCalls (t κ) fallback

@[simp] theorem collapseSamples_machine (A : QAdversary n AdvQ AdvR I LI LAdv) (κ : ℕ)
    (C : Finset (Fin n)) : A.collapseSamples κ C = (A κ C).collapseSamples := rfl

@[simp] theorem capCalls_machine (t : ℕ → ℕ) (fallback : AdvQ → AdvR)
    (A : QAdversary n AdvQ AdvR I LI LAdv) (κ : ℕ) (C : Finset (Fin n)) :
    A.capCalls t fallback κ C = (A κ C).capCalls (t κ) fallback := rfl

/-- **A `κ`-only cap after collapse gives a `PolyBounded` adversary**: capped at
`2 * p.eval κ + 1` calls per activation, the collapsed adversary has budget `2 * p + 1`, with no
hypothesis on `A`. -/
theorem polyBounded_capCalls_collapseSamples (A : QAdversary n AdvQ AdvR I LI LAdv)
    (p : Polynomial ℕ) (fallback : AdvQ → AdvR) :
    (A.collapseSamples.capCalls (fun κ => 2 * p.eval κ + 1) fallback).PolyBounded (2 * p + 1) :=
  fun κ C => by
    rw [eval_two_mul_add_one]
    exact QMachine.isBounded_capCalls_collapseSamples (A κ C) (p.eval κ) fallback

end QAdversary

section Exec

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- **The environment side of the execution**: at an input where `Z` makes at most `pZ.eval κ`
device operations and port calls, the collapsed environment capped at `2 * pZ.eval κ + 1` calls
gives the execution of `Z`, with any protocol and adversary. -/
theorem qExec_env_capCalls_collapseSamples [∀ κ, Wires (O κ)]
    (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (pZ : Polynomial ℕ)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) (pZ.eval κ)) :
    qExec π A C (Z.collapseSamples.capCalls fun κ _ => 2 * pZ.eval κ + 1) κ z =
      qExec π A C Z κ z :=
  QEnvironmentOn.run_capCalls_collapseSamples (fun κ _ => pZ.eval κ) Z κ z hZ
    (qExecMachine π A κ C) (Z.init κ z)

/-- **Collapse, then cap, both participants: the execution is unchanged.** For any protocol `π`,
the adversary `A` collapsed and capped at `2 * pA.eval κ + 1` calls per activation and the
environment `Z` collapsed and capped at `2 * pZ.eval κ + 1` calls give the execution of `A` and `Z`
at `κ` and `z`, when `Z κ z` makes at most `pZ.eval κ` device operations and port calls and the
activations of `A` reached in the execution make at most `pA.eval κ`. Reachability is stated with an
invariant `Inv` of the execution of `A` and `Z`, on the rest of the environment's program, the state
of `A`, the state of the routed protocol and the joint device state, as in
`QMachine.run_liftRight_comp_capCalls_collapseSamples`. -/
theorem qExec_capCalls_collapseSamples [∀ κ, Wires (O κ)]
    (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (pA pZ : Polynomial ℕ)
    (fallback : AdvQ → AdvR) (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv)
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) (pZ.eval κ))
    (Inv : ProbOracleComp (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ))
        (execSpec n In Out AdvQ AdvR)) Bool →
      (A κ C).State → ((π κ C).routeCorrupt C).State →
      DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ))) Unit Unit → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (QPorts (Z.Reg κ)
        (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool)
      (sA : (A κ C).State) (sP : ((π κ C).routeCorrupt C).State)
      (t : DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ))) Unit Unit),
      Inv (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp (Z.Reg κ) ⊕
          (Σ q : (Fin n × In) ⊕ AdvQ, Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ))) cont) sA sP t →
        ∀ a, Inv (cont a) sA sP t)
    (device : ∀ (op : QOp (Z.Reg κ)) (cont : QDevice (Z.Reg κ) op → ProbOracleComp
        (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool)
      (sA : (A κ C).State) (sP : ((π κ C).routeCorrupt C).State)
      (t : DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ))) Unit Unit),
      Inv (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp (Z.Reg κ) ⊕
          (Σ q : (Fin n × In) ⊕ AdvQ, Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ))) cont) sA sP t →
        ∀ x ∈ (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ)))
            ((((qExecMachine π A κ C).host (Z.Reg κ)).handle (.inl op)).run (sA, sP)) t).support,
          Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (port : ∀ (q : (Fin n × In) ⊕ AdvQ) (e : Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ)
      (cont : execSpec n In Out AdvQ AdvR q → ProbOracleComp
        (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool)
      (sA : (A κ C).State) (sP : ((π κ C).routeCorrupt C).State)
      (t : DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ))) Unit Unit),
      Inv (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp (Z.Reg κ) ⊕
          (Σ q : (Fin n × In) ⊕ AdvQ, Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ))) cont) sA sP t →
        (∀ a : AdvQ, q = .inr a →
          ProbOracleComp.IsQueryBounded (((A κ C).handle a).run sA) (pA.eval κ)) ∧
          ∀ x ∈ (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ O κ)))
              ((((qExecMachine π A κ C).host (Z.Reg κ)).handle (.inr ⟨q, e⟩)).run (sA, sP))
                t).support,
            Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (hinit : ∀ s ∈ (qExecMachine π A κ C).init.eval.support,
      Inv (Z κ z) s.1 s.2 (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ ⊕ O κ)))) :
    qExec π (A.collapseSamples.capCalls (fun κ => 2 * pA.eval κ + 1) fallback) C
        (Z.collapseSamples.capCalls fun κ _ => 2 * pZ.eval κ + 1) κ z =
      qExec π A C Z κ z :=
  (qExec_env_capCalls_collapseSamples π _ pZ C Z κ z hZ).trans
    (QMachine.run_liftRight_comp_capCalls_collapseSamples (LP κ) (partySpec n In Out) (A κ C)
      ((π κ C).routeCorrupt C) (pA.eval κ) fallback Inv coin device port (Z κ z) (Z.init κ z)
      hinit)

/-- **Collapse, then cap, inside a simulator: the ideal execution is unchanged.** The ideal
adversary runs the adversary `A` in front of a simulator machine `simC κ C` (register
`A.Reg κ ⊕ SReg κ`, machine `(A κ C).comp (simC κ C)`). Replacing `A` inside it by its collapse
capped at `2 * pA.eval κ + 1` calls per activation, and `Z` by its collapse capped at
`2 * pZ.eval κ + 1` calls, gives the execution with `A` and `Z` at `κ` and `z`, for any protocol
`φ`, when `Z κ z` makes at most `pZ.eval κ` device operations and port calls and the activations of
`A` reached in the execution make at most `pA.eval κ`. The invariant `Inv` is stated for the
reassociated execution: `A` lifted past the party port in front of the closed machine
`(simC κ C).liftRight.comp (φ κ C).routeCorrupt C`, on the joint register
`Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ))`
(`QMachine.run_comp_liftRight_comp_capCalls_collapseSamples`). -/
theorem qExec_comp_capCalls_collapseSamples {NetQ' NetR' : Type} {LN' : ℕ → NetQ' → Type}
    [∀ κ, Wires (O κ)] {SReg : ℕ → Type} [∀ κ, Wires (SReg κ)]
    (φ : QProtocol n In Out NetQ' NetR' O LP LN')
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (simC : (κ : ℕ) → Finset (Fin n) → QMachine (SReg κ) (Sum.elim (LP κ) (LN' κ))
      (netSpec (RoutedNetQ n In NetQ') (RoutedNetR Out NetR')) (Sum.elim (LP κ) (LN κ))
      (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)))
    (pA pZ : Polynomial ℕ) (fallback : AdvQ → AdvR) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) (pZ.eval κ))
    (Inv : ProbOracleComp (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ))
        (execSpec n In Out AdvQ AdvR)) Bool →
      (A κ C).State →
      (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp ((φ κ C).routeCorrupt C)).State →
      DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ)))) Unit Unit → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (QPorts (Z.Reg κ)
        (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool)
      (sA : (A κ C).State)
      (sP : (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp
        ((φ κ C).routeCorrupt C)).State)
      (t : DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ)))) Unit Unit),
      Inv (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp (Z.Reg κ) ⊕
          (Σ q : (Fin n × In) ⊕ AdvQ, Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ))) cont) sA sP t →
        ∀ a, Inv (cont a) sA sP t)
    (device : ∀ (op : QOp (Z.Reg κ)) (cont : QDevice (Z.Reg κ) op → ProbOracleComp
        (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool)
      (sA : (A κ C).State)
      (sP : (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp
        ((φ κ C).routeCorrupt C)).State)
      (t : DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ)))) Unit Unit),
      Inv (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp (Z.Reg κ) ⊕
          (Σ q : (Fin n × In) ⊕ AdvQ, Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ))) cont) sA sP t →
        ∀ x ∈ (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ))))
            ((((((A κ C).liftRight (LP κ) (partySpec n In Out)).comp
              (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp
                ((φ κ C).routeCorrupt C))).host (Z.Reg κ)).handle (.inl op)).run (sA, sP))
              t).support,
          Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (port : ∀ (q : (Fin n × In) ⊕ AdvQ) (e : Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ)
      (cont : execSpec n In Out AdvQ AdvR q → ProbOracleComp
        (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool)
      (sA : (A κ C).State)
      (sP : (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp
        ((φ κ C).routeCorrupt C)).State)
      (t : DeviceState (Wires.card (Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ)))) Unit Unit),
      Inv (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp (Z.Reg κ) ⊕
          (Σ q : (Fin n × In) ⊕ AdvQ, Sum.elim (LP κ) (LAdv κ) q ↪ Z.Reg κ))) cont) sA sP t →
        (∀ a : AdvQ, q = .inr a →
          ProbOracleComp.IsQueryBounded (((A κ C).handle a).run sA) (pA.eval κ)) ∧
          ∀ x ∈ (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ (A.Reg κ ⊕ (SReg κ ⊕ O κ))))
              ((((((A κ C).liftRight (LP κ) (partySpec n In Out)).comp
                (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp
                  ((φ κ C).routeCorrupt C))).host (Z.Reg κ)).handle (.inr ⟨q, e⟩)).run (sA, sP))
                t).support,
            Inv (cont x.1.1) x.1.2.1 x.1.2.2 x.2)
    (hinit : ∀ s ∈ (((A κ C).liftRight (LP κ) (partySpec n In Out)).comp
        (((simC κ C).liftRight (LP κ) (partySpec n In Out)).comp
          ((φ κ C).routeCorrupt C))).init.eval.support,
      Inv (Z κ z) s.1 s.2 (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ ⊕ (SReg κ ⊕ O κ))))) :
    qExec φ ({ Reg := fun κ => A.Reg κ ⊕ SReg κ
               machine := fun κ C =>
                 ((A.collapseSamples.capCalls (fun κ => 2 * pA.eval κ + 1) fallback) κ C).comp
                   (simC κ C) } : QExecAdversary n In Out NetQ' NetR' AdvQ AdvR LP LN' LAdv) C
        (Z.collapseSamples.capCalls fun κ _ => 2 * pZ.eval κ + 1) κ z =
      qExec φ ({ Reg := fun κ => A.Reg κ ⊕ SReg κ
                 machine := fun κ C => (A κ C).comp (simC κ C) } :
          QExecAdversary n In Out NetQ' NetR' AdvQ AdvR LP LN' LAdv) C Z κ z :=
  (qExec_env_capCalls_collapseSamples φ _ pZ C Z κ z hZ).trans
    (QMachine.run_comp_liftRight_comp_capCalls_collapseSamples (LP κ) (partySpec n In Out) (A κ C)
      (simC κ C) ((φ κ C).routeCorrupt C) (pA.eval κ) fallback Inv coin device port (Z κ z)
      (Z.init κ z) hinit)

end Exec

end Cslib.Crypto.Protocols.UC.Quantum
