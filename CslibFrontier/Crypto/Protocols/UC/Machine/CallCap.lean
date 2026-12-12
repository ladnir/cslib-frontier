/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.CallCap
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Probability.PMF.Bind

/-!
# Capping the calls of a machine and of an environment

A machine is call-bounded (`Machine.IsBounded`) when every activation, from **every** state, makes
at most `n` calls. A machine whose call count depends on its state is bounded only on the states an
execution reaches. `Machine.capCalls n fallback M` is a copy of `M` that is bounded on every state
and agrees with `M` on every run in which no activation of `M` exceeds the cap.

Each activation of the capped machine runs the activation of `M` capped at `n` calls
(`OracleComp.capCalls`), counting private samples and imported calls alike, as `Machine.IsBounded`
does. If the activation would make a call beyond the cap, the capped machine replies `fallback q`
and keeps the state the activation **started** from. The state at the cut itself is not available:
an activation is a `StateT` program, whose updated state is part of its result, so a run cut short
has no updated state. Nothing is lost on the runs the equalities below speak about, since on those
the cut never happens.

The initial sampler is not capped: a fallback state is not available either. So the capped machine
has budget `n` when the initial sampler of `M` has (`Machine.isBounded_capCalls`), and its
activations have budget `n` in any case (`Machine.isQueryBounded_capCalls_handle`).

**Runs within the cap.** A run against `M` reaches a state from which an activation is made only on
some supported paths. "Every activation reached on a supported path is within the cap" is stated
with a relation `R` between the rest of the caller's program, the machine's state and the state of
the oracle answering the machine's imports: `R` holds at the start, each private sample of the
caller keeps it, and at each call of the caller from a related triple the activation is within the
cap and every supported outcome leads to a related triple. This is the invariant form of
`RepliesFitOn` (`RepliesFitOn.of_inv`); the reachable triples form the least such relation. Under
it the run against the capped machine is the run against `M`, against any stateful oracle answering
the imports (`Machine.runWith_runFrom_capCalls`), and for a closed composition with the machine
answering the imports (`Machine.eval_run_comp_capCalls`).

An environment is a program, budgeted in total rather than per activation
(`Environment.PolyBounded`). `Environment.capCalls t Z` caps the program at security parameter `κ`
and auxiliary input `z` at `t κ z` calls in total, outputting `false` when the cap is hit.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.capCalls`: the machine with every activation capped at `n`
  calls.
* `Cslib.Crypto.Protocols.UC.Environment.capCalls`: the environment capped at `t κ z` calls.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.isBounded_capCalls`: the capped machine is bounded on every
  state.
* `Cslib.Crypto.Protocols.UC.Machine.capCalls_eq_of_isBounded`: a bounded machine is its own cap.
* `Cslib.Crypto.Protocols.UC.Machine.runWith_runFrom_capCalls`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_comp_capCalls`: a run in which every reached
  activation is within the cap is the run against the capped machine.
* `Cslib.Crypto.Protocols.UC.Environment.isQueryBounded_capCalls`,
  `Cslib.Crypto.Protocols.UC.Environment.capCalls_eq_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Environment.runWith_capCalls`: the same three for environments.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

namespace Machine

variable {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-- **The machine capped at `n` calls per activation.** Each activation runs the activation of `M`
while it has made at most `n` calls, counting private samples and imported calls alike, as
`Machine.IsBounded` does. In place of a call beyond the cap it replies `fallback q` and keeps the
state the activation started from. The initial sampler is that of `M`. -/
def capCalls (n : ℕ) (fallback : ∀ q, E q) (M : Machine I E) : Machine I E where
  State := M.State
  init := M.init
  handle q := fun s => (fun r => r.getD (fallback q, s)) <$>
    OracleComp.capCalls (fun _ => 1) n ((M.handle q).run s)

/-- The capped machine samples its initial state as `M` does. -/
@[simp] theorem capCalls_init (n : ℕ) (fallback : ∀ q, E q) (M : Machine I E) :
    (M.capCalls n fallback).init = M.init := rfl

/-- One activation of the capped machine is the activation of `M` capped at `n` calls. -/
@[simp] theorem capCalls_handle_run (n : ℕ) (fallback : ∀ q, E q) (M : Machine I E) (q : ιE)
    (s : M.State) :
    ((M.capCalls n fallback).handle q).run s =
      (fun r => r.getD (fallback q, s)) <$>
        OracleComp.capCalls (fun _ => 1) n ((M.handle q).run s) := rfl

/-- **Every activation of the capped machine makes at most `n` calls**, from every state. -/
theorem isQueryBounded_capCalls_handle (n : ℕ) (fallback : ∀ q, E q) (M : Machine I E) (q : ιE)
    (s : M.State) : OracleComp.IsQueryBounded (((M.capCalls n fallback).handle q).run s) n :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.capCalls _ n _)

/-- **The capped machine has budget `n`** when the initial sampler of `M` makes at most `n`
calls. -/
theorem isBounded_capCalls {M : Machine I E} {n : ℕ} (hinit : M.init.IsQueryBounded n)
    (fallback : ∀ q, E q) : (M.capCalls n fallback).IsBounded n :=
  ⟨hinit, isQueryBounded_capCalls_handle n fallback M⟩

/-- An activation within the cap is not changed by the cap. -/
theorem capCalls_handle_run_of_isQueryBounded {M : Machine I E} {n : ℕ} (fallback : ∀ q, E q)
    {q : ιE} {s : M.State} (h : OracleComp.IsQueryBounded ((M.handle q).run s) n) :
    ((M.capCalls n fallback).handle q).run s = (M.handle q).run s := by
  rw [capCalls_handle_run, OracleComp.capCalls_eq_of_isCostBounded h, Functor.map_map]
  exact id_map _

/-- **A machine with budget `n` is its own cap.** -/
theorem capCalls_eq_of_isBounded {M : Machine I E} {n : ℕ} (h : M.IsBounded n)
    (fallback : ∀ q, E q) : M.capCalls n fallback = M := by
  have key : ∀ q, (M.capCalls n fallback).handle q = M.handle q := fun q =>
    funext fun s => capCalls_handle_run_of_isQueryBounded fallback (h.2 q s)
  cases M
  exact congrArg (Machine.mk _ _) (funext key)

/-- **A run in which every reached activation is within the cap is the run against the capped
machine.** Against a stateful oracle answering the imports, suppose a relation `R` between the rest
of the caller's program, the machine's state and the oracle's state holds at the start, each
private sample of the caller keeps it, and at each call `q` of the caller from a related triple the
activation of `M` makes at most `n` calls and every supported outcome of it leads to a related
triple. Then running against `M.capCalls n fallback` is running against `M`. -/
theorem runWith_runFrom_capCalls {τ β : Type} (M : Machine I E) (n : ℕ) (fallback : ∀ q, E q)
    (oracle : (i : ιI) → StateT τ PMF (I i)) (R : ProbOracleComp E β → M.State → τ → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp E β) (s : M.State) (t : τ),
      R (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont) s t → ∀ a, R (cont a) s t)
    (query : ∀ (q : ιE) (cont : E q → ProbOracleComp E β) (s : M.State) (t : τ),
      R (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont) s t →
        OracleComp.IsQueryBounded ((M.handle q).run s) n ∧
          ∀ x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support,
            R (cont x.1.1) x.1.2 x.2)
    {Z : ProbOracleComp E β} {s : M.State} {t : τ} (hZ : R Z s t) :
    ProbOracleComp.runWith oracle ((M.capCalls n fallback).runFrom Z s) t =
      ProbOracleComp.runWith oracle (M.runFrom Z s) t := by
  refine (runWith_runFrom (M.capCalls n fallback) oracle Z s t).trans
    (Eq.trans ?_ (runWith_runFrom M oracle Z s t).symm)
  refine congrArg (PMF.map _) ?_
  unfold ProbOracleComp.runWith
  refine OracleComp.runWith_congr_of_reach (fun Z' st => R Z' st.1 st.2) ?_ hZ
  intro x cont st hR
  rcases x with k | q
  · refine ⟨rfl, fun y hy => ?_⟩
    change y ∈ ((ProbComp.unifOracle k).map (·, st)).support at hy
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact coin k cont st.1 st.2 hR a
  · obtain ⟨hb, hnext⟩ := query q cont st.1 st.2 hR
    refine ⟨?_, fun y hy => ?_⟩
    · change (ProbOracleComp.runWith oracle (((M.capCalls n fallback).handle q).run st.1)
          st.2).map _ = (ProbOracleComp.runWith oracle ((M.handle q).run st.1) st.2).map _
      rw [capCalls_handle_run_of_isQueryBounded fallback hb]
      rfl
    · change y ∈ ((ProbOracleComp.runWith oracle (((M.capCalls n fallback).handle q).run st.1)
          st.2).map _).support at hy
      rw [capCalls_handle_run_of_isQueryBounded fallback hb] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact hnext z hz

/-- **A closed run in which every reached activation is within the cap**, as
`Machine.runWith_runFrom_capCalls` for the machine composed with a closed machine `P` answering
its imports: if `R` holds from every pair of initial states, the run against
`(A.capCalls n fallback).comp P` has the law of the run against `A.comp P`. -/
theorem eval_run_comp_capCalls {β : Type} (A : Machine J E) (P : Machine OracleSpec.empty J)
    (n : ℕ) (fallback : ∀ q, E q) (R : ProbOracleComp E β → A.State → P.State → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp E β) (s : A.State) (t : P.State),
      R (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont) s t → ∀ a, R (cont a) s t)
    (query : ∀ (q : ιE) (cont : E q → ProbOracleComp E β) (s : A.State) (t : P.State),
      R (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont) s t →
        OracleComp.IsQueryBounded ((A.handle q).run s) n ∧
          ∀ x ∈ (ProbOracleComp.runWith (fun j t' => closeEval ((P.handle j).run t'))
              ((A.handle q).run s) t).support,
            R (cont x.1.1) x.1.2 x.2)
    (Z : ProbOracleComp E β)
    (hinit : ∀ s ∈ A.init.eval.support, ∀ t ∈ P.init.eval.support, R Z s t) :
    (((A.capCalls n fallback).comp P).run Z).eval = ((A.comp P).run Z).eval := by
  rw [run_comp, run_comp, eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [closeEval_runFrom, closeEval_runFrom]
  refine congrArg (PMF.map Prod.fst) ?_
  simp only [link, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  refine congrArg (PMF.map _) ?_
  exact runWith_runFrom_capCalls A n fallback
    (fun j => (fun t' => closeEval ((P.handle j).run t') : StateT P.State PMF (J j))) R coin
    query (hinit s hs t ht)

end Machine

namespace Environment

variable {n : ℕ} {In Out AdvQ AdvR : Type}

/-- **The environment capped at `t κ z` calls**: at security parameter `κ` and auxiliary input `z`,
the program of `Z` run while it has made at most `t κ z` calls in total, counting private samples
and calls to the execution alike, as `Environment.PolyBounded` does. It outputs `false` in place of
a call beyond the cap. -/
def capCalls (t : ℕ → List Bool → ℕ) (Z : Environment n In Out AdvQ AdvR) :
    Environment n In Out AdvQ AdvR :=
  fun κ z => (fun r => r.getD false) <$> OracleComp.capCalls (fun _ => 1) (t κ z) (Z κ z)

/-- The capped environment at `κ` and `z` is the program of `Z` capped at `t κ z` calls. -/
@[simp] theorem capCalls_apply (t : ℕ → List Bool → ℕ) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    Z.capCalls t κ z =
      (fun r => r.getD false) <$> OracleComp.capCalls (fun _ => 1) (t κ z) (Z κ z) := rfl

/-- **The capped environment makes at most `t κ z` calls**, whatever its inputs. -/
theorem isQueryBounded_capCalls (t : ℕ → List Bool → ℕ) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) : OracleComp.IsQueryBounded (Z.capCalls t κ z) (t κ z) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.capCalls _ _ _)

/-- **An environment within the cap is its own cap.** -/
theorem capCalls_eq_of_isQueryBounded {Z : Environment n In Out AdvQ AdvR}
    {t : ℕ → List Bool → ℕ} (h : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (t κ z)) :
    Z.capCalls t = Z := by
  funext κ z
  rw [capCalls_apply, OracleComp.capCalls_eq_of_isCostBounded (h κ z), Functor.map_map]
  exact id_map _

/-- **A run within the cap is the run of the capped environment.** Against a stateful oracle
answering the private samples and the calls of the environment's program at `κ` and `z`, from the
state `s`, if every supported run records at most `t κ z` calls, the capped environment runs as
`Z`. -/
theorem runWith_capCalls {σ : Type} (t : ℕ → List Bool → ℕ) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool)
    (oracle : (q : ℕ ⊕ ((Fin n × In) ⊕ AdvQ)) →
      StateT σ PMF (probOracleSpec (execSpec n In Out AdvQ AdvR) q))
    {s : σ}
    (h : ∀ (result : Bool) (s' : σ)
      (transcript : OracleComp.Transcript (probOracleSpec (execSpec n In Out AdvQ AdvR))),
      (result, s', transcript) ∈
          (OracleComp.runWith (OracleComp.withTranscript oracle) (Z κ z) (s, [])).support →
        transcript.length ≤ t κ z) :
    OracleComp.runWith oracle (Z.capCalls t κ z) s = OracleComp.runWith oracle (Z κ z) s := by
  have hid : (Prod.map (fun r : Option Bool => r.getD false) id ∘ Prod.map some id :
      Bool × σ → Bool × σ) = id := funext fun _ => rfl
  rw [capCalls_apply, OracleComp.runWith_map,
    OracleComp.runWith_capCalls (cost := fun _ => 1) oracle (by simpa using h), PMF.map_comp, hid,
    PMF.map_id]

end Environment

end Cslib.Crypto.Protocols.UC
