/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Bind

/-!
# Capping the calls of a program

`OracleComp.capCalls cost n Z` runs `Z` while the calls it has made cost at most `n` in total,
where a call `q` costs `cost q`. It returns `some a` when `Z` returns `a` within the cap, and `none`
in place of the first call that would take the total over `n`; that call is not made. So the
capped program is within the budget on every path, whatever `Z` does
(`OracleComp.IsCostBounded.capCalls`), and a program within the budget is its own cap
(`OracleComp.capCalls_eq_of_isCostBounded`).

**Runs within the cap.** Against a stateful oracle, a run of `Z` that stays within the cap on
every supported path is the run of its cap (`OracleComp.runWith_capCalls`). "Every supported path"
is said with the transcript of `OracleComp.withTranscript`, as in
`OracleComp.IsCostBounded.transcript_cost_le`: every call recorded on a supported run, from the
given state, costs at most `n` in total. The structural budget `IsCostBounded cost Z n` implies
this condition against every oracle, but not conversely: the cap only has to cover the paths the
oracle can produce.

**Runs that agree on the reached calls.** `OracleComp.runWith_congr_of_reach` compares the runs of
one program against two oracles that agree on every call a supported run reaches. Reachability is
given by a relation between the rest of the program and the oracle state that holds at the start
and is carried by every supported call, as `RepliesFitOn.of_inv` does for reply lengths. This is
the step from per-call facts to a whole run, used for machines whose activations are capped.

`OracleComp.untilCall` (in `CslibFrontier.Crypto.Protocols.UC.Quantum.Truncation`) truncates at
the first call that meets a stopping condition; `capCalls` truncates at a count.

## Main definitions

* `Cslib.OracleComp.capCalls`: the program run while its calls cost at most `n`.

## Main results

* `Cslib.OracleComp.IsCostBounded.capCalls`: the cap is within the budget, for every program.
* `Cslib.OracleComp.capCalls_eq_of_isCostBounded`: a program within the budget is its own cap.
* `Cslib.OracleComp.join_capCalls_capCalls`: capping at `n` after capping at `m ≥ n` caps at `n`.
* `Cslib.OracleComp.runWith_capCalls`: a run within the cap on every supported path is the run of
  the cap.
* `Cslib.OracleComp.runWith_congr_of_reach`: two oracles that agree on every reached call give the
  same run.
-/

@[expose] public section

namespace Cslib.OracleComp

universe u v s

section Cap

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- **The program capped at cost `n`**: run `Z` while its calls cost at most `n` in total, where a
call `q` costs `cost q`. Returns `some a` when `Z` returns `a`, and `none` in place of the first
call that would take the total over `n`; that call is not made. -/
def capCalls (cost : ι → ℕ) : ℕ → OracleComp spec α → OracleComp spec (Option α)
  | _, .pure a => pure (some a)
  | n, .liftBind q cont =>
      if cost q ≤ n then PFunctor.FreeM.liftBind q fun r => capCalls cost (n - cost q) (cont r)
      else pure none

variable (cost : ι → ℕ)

/-- A returned value is returned within any cap. -/
@[simp] theorem capCalls_pure (n : ℕ) (a : α) :
    capCalls cost n (pure a : OracleComp spec α) = pure (some a) := rfl

/-- A call within the cap is made, and its continuations are capped at the rest of the budget. -/
theorem capCalls_liftBind_of_le {n : ℕ} {q : ι} (h : cost q ≤ n)
    (cont : spec q → OracleComp spec α) :
    capCalls cost n (PFunctor.FreeM.liftBind q cont) =
      PFunctor.FreeM.liftBind q fun r => capCalls cost (n - cost q) (cont r) := by
  simp only [capCalls, h, ↓reduceIte]

/-- A call over the cap is not made. -/
theorem capCalls_liftBind_of_lt {n : ℕ} {q : ι} (h : n < cost q)
    (cont : spec q → OracleComp spec α) :
    capCalls cost n (PFunctor.FreeM.liftBind q cont) = pure none := by
  have hn : ¬cost q ≤ n := Nat.not_le.mpr h
  simp only [capCalls, hn, ↓reduceIte]

/-- **The cap is within the budget**, for every program. -/
theorem IsCostBounded.capCalls (n : ℕ) (Z : OracleComp spec α) :
    IsCostBounded cost (OracleComp.capCalls cost n Z) n := by
  induction Z generalizing n with
  | pure a => exact .pure _ n
  | liftBind q cont ih =>
    by_cases h : cost q ≤ n
    · rw [capCalls_liftBind_of_le cost h]
      exact IsCostBounded.liftBind_iff.mpr ⟨h, fun r => ih r _⟩
    · rw [capCalls_liftBind_of_lt cost (Nat.lt_of_not_le h)]
      exact .pure _ n

variable {cost}

/-- **A program within the budget is its own cap.** -/
theorem capCalls_eq_of_isCostBounded {Z : OracleComp spec α} {n : ℕ}
    (h : IsCostBounded cost Z n) : capCalls cost n Z = some <$> Z := by
  induction h with
  | pure a n => rfl
  | liftBind q cont n _ ih =>
    change capCalls cost (n + cost q) (PFunctor.FreeM.liftBind q cont) =
      PFunctor.FreeM.liftBind q fun r => some <$> cont r
    rw [capCalls_liftBind_of_le cost (Nat.le_add_left _ _), Nat.add_sub_cancel]
    exact congrArg (PFunctor.FreeM.liftBind (P := ⟨ι, spec⟩) q) (funext fun r => ih r)

/-- **Monotonicity in the cap**: capping at `n` the cap at `m ≥ n` is capping at `n`, once the two
layers of `Option` are joined. -/
theorem join_capCalls_capCalls {n m : ℕ} (hnm : n ≤ m) (Z : OracleComp spec α) :
    Option.join <$> capCalls cost n (capCalls cost m Z) = capCalls cost n Z := by
  induction Z generalizing n m with
  | pure a => rfl
  | liftBind q cont ih =>
    by_cases hm : cost q ≤ m
    · rw [capCalls_liftBind_of_le cost hm]
      by_cases hn : cost q ≤ n
      · rw [capCalls_liftBind_of_le cost hn, capCalls_liftBind_of_le cost hn]
        exact congrArg (PFunctor.FreeM.liftBind (P := ⟨ι, spec⟩) q)
          (funext fun r => @ih r (n - cost q) (m - cost q) (by omega))
      · rw [capCalls_liftBind_of_lt cost (Nat.lt_of_not_le hn),
          capCalls_liftBind_of_lt cost (Nat.lt_of_not_le hn)]
        rfl
    · rw [capCalls_liftBind_of_lt cost (Nat.lt_of_not_le hm),
        capCalls_liftBind_of_lt cost (by omega)]
      rfl

/-- A program within the budget `n` is its own cap at every `m ≥ n`. -/
theorem capCalls_eq_of_isCostBounded_of_le {Z : OracleComp spec α} {n m : ℕ}
    (h : IsCostBounded cost Z n) (hnm : n ≤ m) : capCalls cost m Z = some <$> Z :=
  capCalls_eq_of_isCostBounded (h.mono hnm)

end Cap

/-! ### Runs against a stateful oracle -/

section Run

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- A call followed by a continuation, run against a stateful oracle. -/
private theorem runWith_liftBind' {σ : Type s} (h : (q : ι) → σ → PMF (spec q × σ)) (q : ι)
    (cont : spec q → OracleComp spec α) (t : σ) :
    runWith h (PFunctor.FreeM.liftBind q cont : OracleComp spec α) t =
      (h q t).bind fun r => runWith h (cont r.1) r.2 :=
  rfl

/-- **Runs that agree on the reached calls.** If a relation `R` between the rest of a program and
the oracle state holds at the start, and at every call `q` of a program in `R` the two oracles
agree from that state and every supported reply leads to a continuation in `R`, the runs against
the two oracles are equal. -/
theorem runWith_congr_of_reach {σ : Type s} {h₁ h₂ : (q : ι) → σ → PMF (spec q × σ)}
    (R : OracleComp spec α → σ → Prop)
    (step : ∀ (q : ι) (cont : spec q → OracleComp spec α) (t : σ),
      R (PFunctor.FreeM.liftBind q cont) t →
        h₁ q t = h₂ q t ∧ ∀ x ∈ (h₁ q t).support, R (cont x.1) x.2)
    {Z : OracleComp spec α} {t : σ} (hZ : R Z t) :
    runWith h₁ Z t = runWith h₂ Z t := by
  induction Z generalizing t with
  | pure a => rfl
  | liftBind q cont ih =>
    obtain ⟨heq, hnext⟩ := step q cont t hZ
    rw [runWith_liftBind', runWith_liftBind', ← heq]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ih x.1 (hnext x hx)

end Run

section Transcript

variable {ι : Type u} {spec : ι → Type u} {σ α : Type u}

/-- An existing transcript is an untouched suffix of the newly recorded interaction, stated with
`runWith`. -/
private theorem runWith_withTranscript_append (oracle : (q : ι) → StateT σ PMF (spec q))
    (Z : OracleComp spec α) (s : σ) (transcript : Transcript spec) :
    runWith (withTranscript oracle) Z (s, transcript) =
      (runWith (withTranscript oracle) Z (s, [])).map
        (fun x => (x.1, x.2.1, x.2.2 ++ transcript)) := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact run_interpret_withTranscript_append oracle Z s transcript

/-- A supported run of a continuation, after a supported first reply, is part of a supported run
of the whole program, with the first call recorded last. -/
private theorem mem_support_runWith_withTranscript_liftBind
    (oracle : (q : ι) → StateT σ PMF (spec q)) {q : ι} {cont : spec q → OracleComp spec α}
    {s : σ} {r : spec q × σ} (hr : r ∈ (oracle q s).support) {x : α × σ × Transcript spec}
    (hx : x ∈ (runWith (withTranscript oracle) (cont r.1) (r.2, [])).support) :
    (x.1, x.2.1, x.2.2 ++ [⟨q, r.1⟩]) ∈
      (runWith (withTranscript oracle) (PFunctor.FreeM.liftBind q cont) (s, [])).support := by
  rw [runWith_liftBind', PMF.mem_support_bind_iff]
  refine ⟨(r.1, r.2, [(⟨q, r.1⟩ : (q : ι) × spec q)]), ?_, ?_⟩
  · change (r.1, r.2, [(⟨q, r.1⟩ : (q : ι) × spec q)]) ∈ ((oracle q s).map
      (fun (answer, s') => (answer, (s', [⟨q, answer⟩])))).support
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩
  · rw [runWith_withTranscript_append, PMF.mem_support_map_iff]
    exact ⟨x, hx, rfl⟩

/-- **A run within the cap is the run of the cap.** Against a stateful oracle, from the state `s`,
if every supported run of `Z` records calls costing at most `n` in total, the capped program runs
as `Z`, returning `some` of its result. -/
theorem runWith_capCalls {cost : ι → ℕ} (oracle : (q : ι) → StateT σ PMF (spec q)) {n : ℕ}
    {Z : OracleComp spec α} {s : σ}
    (h : ∀ (result : α) (s' : σ) (transcript : Transcript spec),
      (result, s', transcript) ∈ (runWith (withTranscript oracle) Z (s, [])).support →
        (transcript.map fun entry => cost entry.1).sum ≤ n) :
    runWith oracle (capCalls cost n Z) s = (runWith oracle Z s).map (Prod.map some id) := by
  induction Z generalizing n s with
  | pure a =>
    change PMF.pure (some a, s) = (PMF.pure (a, s)).map (Prod.map some id)
    rw [PMF.pure_map]
    rfl
  | liftBind q cont ih =>
    -- Every supported run of a continuation is part of a supported run of the whole program.
    have key : ∀ r ∈ (oracle q s).support, ∀ (result : α) (s' : σ)
        (transcript : Transcript spec),
        (result, s', transcript) ∈ (runWith (withTranscript oracle) (cont r.1) (r.2, [])).support →
          (transcript.map fun entry => cost entry.1).sum + cost q ≤ n := by
      intro r hr result s' transcript hx
      have := h _ _ _ (mem_support_runWith_withTranscript_liftBind oracle hr hx)
      simpa [List.map_append, List.sum_append] using this
    obtain ⟨r₀, hr₀⟩ := (oracle q s).support_nonempty
    obtain ⟨⟨result₀, s₀, transcript₀⟩, hx₀⟩ :=
      (runWith (withTranscript oracle) (cont r₀.1) (r₀.2, [])).support_nonempty
    have hle : cost q ≤ n := by
      have := key r₀ hr₀ result₀ s₀ transcript₀ hx₀
      omega
    rw [capCalls_liftBind_of_le cost hle, runWith_liftBind', runWith_liftBind', PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    refine @ih r.1 (n - cost q) r.2 fun result s' transcript hx => ?_
    have := key r hr result s' transcript hx
    omega

end Transcript

end Cslib.OracleComp
