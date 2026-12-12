/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Bind

/-!
# Collapsing the private samples of a program

A program with private coins, `ProbOracleComp spec α`, may draw any number of private samples
between two external calls. A stretch of private samples is a finite tree of uniform draws, so it
has the law of **one** uniform draw of a suitable range followed by a decoding.
`ProbOracleComp.collapseSamples Z` does this for every stretch: it makes exactly one private sample
before each external call and one before returning, and calls the oracle as `Z` does. Against
every stateful oracle it has the run law of `Z` (`ProbOracleComp.runWith_collapseSamples`), with no
hypothesis on the interface or on the oracle.

So the external budget is kept (`ProbOracleComp.IsCostBounded.collapseSamples`), and a program
with at most `n` external calls collapses to one with at most `n + 1` private samples and
`2 * n + 1` calls in all (`ProbOracleComp.isQueryBounded_collapseSamples`). A private sample of
`Fin (k + 1)` is one call of `OracleComp.IsQueryBounded` whatever `k` is; so the count of private
samples carries no information about work, and the collapse is within the definitions as they
stand.

A closed sampler `ProbComp α` is one stretch: `ProbComp.collapseSamples p` makes one call and has
the law of `p` (`ProbComp.eval_collapseSamples`, `ProbComp.isQueryBounded_collapseSamples`).

**Construction.** `ProbComp.mergeDraws k n f` merges a draw `a` from `Fin (k + 1)` followed by a
draw from `Fin (n a + 1)` into one draw from `Fin ((k + 1) * D)`, `D = ∏ a, (n a + 1)`: an index
`i` decodes to `a = i / D` and to `(i % D) % (n a + 1)`, which is uniform since `n a + 1` divides
`D` (`ProbComp.unifOracle_bind_mergeDraws`). `ProbOracleComp.collapseAux` gives, by structural
recursion, the range and the decoded family of the stretch at the head of a program, each member
of which is a `pure` or an external call whose continuations are collapsed. Everything is
computable. Unlike `ProbOracleComp.fixCoins`
(`CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing`), which fixes every coin of a program,
no finiteness of the reply types is needed, since an external call is never crossed.

## Main definitions

* `Cslib.ProbComp.mergeDraws`: two successive uniform draws merged into one.
* `Cslib.ProbComp.collapseSamples`: a closed sampler as one draw.
* `Cslib.ProbOracleComp.collapseSamples`: one private sample before each external call and before
  returning.

## Main results

* `Cslib.ProbOracleComp.runWith_collapseSamples`: the collapsed program has the run law of the
  program, against every stateful oracle.
* `Cslib.ProbOracleComp.IsCostBounded.collapseSamples`,
  `Cslib.ProbOracleComp.IsQueryBounded.collapseSamples`: external budgets are kept.
* `Cslib.ProbOracleComp.isQueryBounded_collapseSamples`: `n` external calls give `2 * n + 1` calls
  in all.
* `Cslib.ProbComp.eval_collapseSamples`, `Cslib.ProbComp.isQueryBounded_collapseSamples`: a closed
  sampler as one call.
-/
@[expose] public section

namespace Cslib

open Probability

universe u w s

namespace ProbComp

/-! ### Merging two uniform draws -/

section Merge

variable {β : Type*}

/-- The product `∏ a, (n a + 1)` is positive. -/
theorem prod_succ_pos {k : ℕ} (n : Fin (k + 1) → ℕ) : 0 < ∏ a, (n a + 1) :=
  Finset.prod_pos fun a _ => Nat.succ_pos (n a)

/-- The merged range `(k + 1) * ∏ a, (n a + 1)` is positive. -/
theorem mergeDraws_count_pos (k : ℕ) (n : Fin (k + 1) → ℕ) : 0 < (k + 1) * ∏ a, (n a + 1) :=
  Nat.mul_pos (Nat.succ_pos k) (prod_succ_pos n)

/-- Decode a pair `(a, j)` with `j < ∏ b, (n b + 1)` to the member `f a (j % (n a + 1))`. -/
def mergeDecode (k : ℕ) (n : Fin (k + 1) → ℕ) (f : (a : Fin (k + 1)) → Fin (n a + 1) → β)
    (p : Fin (k + 1) × Fin (∏ a, (n a + 1))) : β :=
  f p.1 ⟨p.2 % (n p.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- **Two successive uniform draws merged into one.** A draw `a` from `Fin (k + 1)` followed by a
draw from `Fin (n a + 1)` and the member `f a` of it is one draw from `Fin ((k + 1) * D)`,
`D = ∏ a, (n a + 1)`, decoded by `mergeDecode` at `(i / D, i % D)`. Returned as the range minus
one and the decoded family. -/
def mergeDraws (k : ℕ) (n : Fin (k + 1) → ℕ)
    (f : (a : Fin (k + 1)) → Fin (n a + 1) → β) : Σ N : ℕ, (Fin (N + 1) → β) :=
  ⟨(k + 1) * ∏ a, (n a + 1) - 1, fun i =>
    mergeDecode k n f
      (finProdFinEquiv.symm (Fin.cast (Nat.sub_add_cancel (mergeDraws_count_pos k n)) i))⟩

/-- Every member of the merged family is a member of one of the families merged. -/
theorem exists_mergeDraws_snd_eq (k : ℕ) (n : Fin (k + 1) → ℕ)
    (f : (a : Fin (k + 1)) → Fin (n a + 1) → β) (i : Fin ((mergeDraws k n f).1 + 1)) :
    ∃ a j, (mergeDraws k n f).2 i = f a j :=
  ⟨_, _, rfl⟩

/-- A uniform draw read through an equivalence is a uniform draw. -/
private theorem uniformOfFintype_bind_equiv {X Y : Type*} {γ : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (e : X ≃ Y) (g : Y → PMF γ) :
    (PMF.uniformOfFintype Y).bind g = (PMF.uniformOfFintype X).bind (g ∘ e) := by
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]

/-- A uniform draw of a pair is a uniform draw of each component. -/
private theorem uniformOfFintype_prod_bind {X Y : Type*} {γ : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (g : X × Y → PMF γ) :
    (PMF.uniformOfFintype (X × Y)).bind g =
      (PMF.uniformOfFintype X).bind fun a =>
        (PMF.uniformOfFintype Y).bind fun b => g (a, b) := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_map]
  rfl

/-- A uniform draw from `Fin D` read modulo a divisor `c` of `D` is a uniform draw from `Fin c`. -/
private theorem uniformOfFintype_bind_mod {γ : Type*} {c D : ℕ} [Nonempty (Fin c)]
    [Nonempty (Fin D)] (hc : 0 < c) (hcD : c ∣ D) (g : Fin c → PMF γ) :
    (PMF.uniformOfFintype (Fin D)).bind (fun j => g ⟨j % c, Nat.mod_lt _ hc⟩) =
      (PMF.uniformOfFintype (Fin c)).bind g := by
  obtain ⟨d, rfl⟩ := hcD
  have hd : 0 < d := Nat.pos_of_mul_pos_left (Fin.pos (Classical.arbitrary (Fin (c * d))))
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [uniformOfFintype_bind_equiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm d c))),
    uniformOfFintype_prod_bind]
  have key : ∀ (a : Fin d) (b : Fin c),
      ((fun j : Fin (c * d) => g ⟨j % c, Nat.mod_lt _ hc⟩) ∘
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm d c)))) (a, b) = g b := by
    intro a b
    refine congrArg g (Fin.ext ?_)
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  simp only [key]
  exact PMF.bind_const _ _

/-- **Merging is exact**: the merged draw, decoded, has the law of the two successive draws. -/
theorem unifOracle_bind_mergeDraws {γ : Type*} (k : ℕ) (n : Fin (k + 1) → ℕ)
    (f : (a : Fin (k + 1)) → Fin (n a + 1) → β) (g : β → PMF γ) :
    (unifOracle (mergeDraws k n f).1).bind (fun i => g ((mergeDraws k n f).2 i)) =
      (unifOracle k).bind fun a => (unifOracle (n a)).bind fun j => g (f a j) := by
  have hN : (mergeDraws k n f).1 + 1 = (k + 1) * ∏ a, (n a + 1) :=
    Nat.sub_add_cancel (mergeDraws_count_pos k n)
  have : Nonempty (Fin (∏ a, (n a + 1))) := ⟨⟨0, prod_succ_pos n⟩⟩
  unfold unifOracle
  rw [uniformOfFintype_bind_equiv (finProdFinEquiv.trans (finCongr hN.symm)),
    uniformOfFintype_prod_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  have hdec : ∀ b : Fin (∏ a, (n a + 1)),
      ((fun i => g ((mergeDraws k n f).2 i)) ∘
        (finProdFinEquiv.trans (finCongr hN.symm))) (a, b) =
        g (f a ⟨b % (n a + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
    intro b
    have hcast : finProdFinEquiv.symm
        (Fin.cast hN ((finProdFinEquiv.trans (finCongr hN.symm)) (a, b))) = (a, b) := by
      simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.symm_apply_apply]
    change g (mergeDecode k n f (finProdFinEquiv.symm
      (Fin.cast hN ((finProdFinEquiv.trans (finCongr hN.symm)) (a, b))))) = _
    rw [hcast]
    rfl
  simp only [hdec]
  exact uniformOfFintype_bind_mod (Nat.succ_pos _)
    (Finset.dvd_prod_of_mem (fun b => n b + 1) (Finset.mem_univ a)) fun j => g (f a j)

end Merge

/-! ### A closed sampler as one draw -/

section Closed

variable {α : Type w}

/-- The range minus one and the decoding of one draw with the law of a closed sampler. -/
def collapseAux : ProbComp α → Σ k : ℕ, (Fin (k + 1) → α)
  | .pure a => ⟨0, fun _ => a⟩
  | .liftBind k cont =>
      mergeDraws k (fun a => (collapseAux (cont a)).1) fun a => (collapseAux (cont a)).2

/-- **A closed sampler as one draw**: one uniform draw, decoded. -/
def collapseSamples (p : ProbComp α) : ProbComp α :=
  PFunctor.FreeM.liftBind (collapseAux p).1 fun i => PFunctor.FreeM.pure ((collapseAux p).2 i)

/-- The decoded draw has the law of the sampler. -/
theorem unifOracle_bind_collapseAux (p : ProbComp α) :
    (unifOracle (collapseAux p).1).bind (fun i => PMF.pure ((collapseAux p).2 i)) = p.eval := by
  induction p with
  | pure a => exact PMF.bind_const (unifOracle 0) (PMF.pure a)
  | liftBind k cont ih =>
    change (unifOracle (mergeDraws k _ _).1).bind (fun i => PMF.pure ((mergeDraws k _ _).2 i)) =
      (unifOracle k).bind fun a => eval (cont a)
    rw [unifOracle_bind_mergeDraws (g := PMF.pure)]
    exact congrArg (PMF.bind _) (funext ih)

/-- **The collapsed sampler has the law of the sampler.** -/
@[simp] theorem eval_collapseSamples (p : ProbComp α) : (collapseSamples p).eval = p.eval :=
  unifOracle_bind_collapseAux p

end Closed

/-- **The collapsed sampler makes one call.** -/
theorem isQueryBounded_collapseSamples {α : Type} (p : ProbComp α) :
    OracleComp.IsQueryBounded (collapseSamples p) 1 :=
  OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

end ProbComp

namespace ProbOracleComp

variable {Query : Type u} {spec : Query → Type}

/-! ### The collapsed program -/

section Def

variable {α : Type w}

/-- The stretch of private samples at the head of a program, as one draw: the range minus one, and
for each outcome a program that is a `pure` or an external call whose continuations are
collapsed. -/
def collapseAux : ProbOracleComp spec α → Σ k : ℕ, (Fin (k + 1) → ProbOracleComp spec α)
  | .pure a => ⟨0, fun _ => pure a⟩
  | .liftBind q cont =>
    match q, cont with
    | .inl k, cont =>
        ProbComp.mergeDraws k (fun a => (collapseAux (cont a)).1) fun a => (collapseAux (cont a)).2
    | .inr q, cont =>
        ⟨0, fun _ => PFunctor.FreeM.liftBind (Sum.inr q) fun r =>
          PFunctor.FreeM.liftBind (Sum.inl (collapseAux (cont r)).1) (collapseAux (cont r)).2⟩

/-- **The program with its private samples collapsed**: one private sample before each external call
and before returning, each with the law of the stretch of samples it replaces. -/
def collapseSamples (Z : ProbOracleComp spec α) : ProbOracleComp spec α :=
  PFunctor.FreeM.liftBind (Sum.inl (collapseAux Z).1) (collapseAux Z).2

/-- The collapsed program is one private sample followed by the decoded family. -/
theorem collapseSamples_eq (Z : ProbOracleComp spec α) :
    collapseSamples Z = PFunctor.FreeM.liftBind (Sum.inl (collapseAux Z).1) (collapseAux Z).2 :=
  rfl

/-- A returned value collapses to one trivial draw. -/
@[simp] theorem collapseAux_pure (a : α) :
    collapseAux (pure a : ProbOracleComp spec α) = ⟨0, fun _ => pure a⟩ := rfl

/-- An external call at the head stays, after one trivial draw, with its continuations collapsed. -/
@[simp] theorem collapseAux_liftBind_inr (q : Query) (cont : spec q → ProbOracleComp spec α) :
    collapseAux (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ Query) cont) =
      ⟨0, fun _ => PFunctor.FreeM.liftBind (Sum.inr q) fun r => collapseSamples (cont r)⟩ := rfl

/-- A private sample at the head merges with the stretches of its continuations. -/
@[simp] theorem collapseAux_liftBind_inl (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp spec α) :
    collapseAux (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Query) cont) =
      ProbComp.mergeDraws k (fun a => (collapseAux (cont a)).1)
        fun a => (collapseAux (cont a)).2 := rfl

end Def

/-! ### Runs against a stateful oracle -/

section Run

variable {α : Type w} {State : Type s} (oracle : (q : Query) → State → PMF (spec q × State))

/-- A private sample followed by a family, run against a stateful oracle. -/
private theorem runWith_liftBind_inl (k : ℕ) (f : Fin (k + 1) → ProbOracleComp spec α)
    (t : State) :
    runWith oracle (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Query) f) t =
      (ProbComp.unifOracle k).bind fun i => runWith oracle (f i) t := by
  change ((ProbComp.unifOracle k).map (·, t)).bind (fun r => runWith oracle (f r.1) r.2) = _
  rw [PMF.bind_map]
  rfl

/-- An external call followed by its continuations, run against a stateful oracle. -/
private theorem runWith_liftBind_inr (q : Query) (cont : spec q → ProbOracleComp spec α)
    (t : State) :
    runWith oracle (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ Query) cont) t =
      (oracle q t).bind fun r => runWith oracle (cont r.1) r.2 :=
  rfl

/-- The decoded family of the head stretch, averaged over its draw, runs as the program. -/
theorem unifOracle_bind_runWith_collapseAux (Z : ProbOracleComp spec α) (t : State) :
    (ProbComp.unifOracle (collapseAux Z).1).bind
        (fun i => runWith oracle ((collapseAux Z).2 i) t) = runWith oracle Z t := by
  induction Z generalizing t with
  | pure a => exact PMF.bind_const _ _
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      rw [collapseAux_liftBind_inl,
        ProbComp.unifOracle_bind_mergeDraws (g := fun P => runWith oracle P t),
        runWith_liftBind_inl]
      exact congrArg (PMF.bind _) (funext fun a => ih a t)
    | inr q =>
      change (ProbComp.unifOracle 0).bind (fun _ => runWith oracle
        (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ Query) fun r => collapseSamples (cont r))
          t) = _
      rw [PMF.bind_const, runWith_liftBind_inr, runWith_liftBind_inr]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      rw [collapseSamples_eq, runWith_liftBind_inl]
      exact ih r.1 r.2

/-- **The collapsed program has the run law of the program**, against every stateful oracle, from
every state. -/
theorem runWith_collapseSamples (Z : ProbOracleComp spec α) (t : State) :
    runWith oracle (collapseSamples Z) t = runWith oracle Z t := by
  rw [collapseSamples_eq, runWith_liftBind_inl]
  exact unifOracle_bind_runWith_collapseAux oracle Z t

/-- **Against a memoryless oracle**, the collapsed program has the law of the program. -/
theorem evalWith_collapseSamples (h : (q : Query) → PMF (spec q)) (Z : ProbOracleComp spec α) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h) (collapseSamples Z) =
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h) Z := by
  have key := congrArg (PMF.map Prod.fst)
    (runWith_collapseSamples (fun q (st : PUnit.{1}) => (h q).map (·, st)) Z PUnit.unit)
  have hid : (Prod.fst ∘ fun x : α => (x, PUnit.unit.{1})) = id := rfl
  rw [runWith_memoryless, runWith_memoryless, PMF.map_comp, PMF.map_comp, hid, PMF.map_id,
    PMF.map_id] at key
  exact key

end Run

/-! ### Budgets -/

section Budget

variable {α : Type}

/-- Every member of the head family keeps an external budget of the program. -/
private theorem isCostBounded_collapseAux {cost : Query → ℕ} {Z : ProbOracleComp spec α}
    {n : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) Z n)
    (i : Fin ((collapseAux Z).1 + 1)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) ((collapseAux Z).2 i) n := by
  induction Z generalizing n with
  | pure a => exact .pure a n
  | liftBind q cont ih =>
    obtain ⟨-, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    cases q with
    | inl k =>
      obtain ⟨a, j, hj⟩ := ProbComp.exists_mergeDraws_snd_eq k _ _ i
      change OracleComp.IsCostBounded _ ((ProbComp.mergeDraws k (fun a => (collapseAux (cont a)).1)
        fun a => (collapseAux (cont a)).2).2 i) n
      rw [hj]
      simpa using ih a (hcont a) j
    | inr q =>
      obtain ⟨hle, -⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hle, fun r => ?_⟩
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun j => ?_⟩
      simpa using ih r (hcont r) j

/-- **External budgets are kept**, for every cost of the external calls. -/
theorem IsCostBounded.collapseSamples {cost : Query → ℕ} {Z : ProbOracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) Z n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (collapseSamples Z) n :=
  OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨Nat.zero_le _, fun i => by simpa using isCostBounded_collapseAux h i⟩

/-- **External calls are kept**: same external budget. -/
theorem IsQueryBounded.collapseSamples {Z : ProbOracleComp spec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded Z n) :
    ProbOracleComp.IsQueryBounded (collapseSamples Z) n :=
  IsCostBounded.collapseSamples h

/-- Every member of the head family of a program with `n` external calls makes at most `n` private
samples. -/
private theorem isCostBounded_sample_collapseAux {Z : ProbOracleComp spec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded Z n) (i : Fin ((collapseAux Z).1 + 1)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) ((collapseAux Z).2 i) n := by
  induction Z generalizing n with
  | pure a => exact .pure a n
  | liftBind q cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    cases q with
    | inl k =>
      obtain ⟨a, j, hj⟩ := ProbComp.exists_mergeDraws_snd_eq k _ _ i
      change OracleComp.IsCostBounded _ ((ProbComp.mergeDraws k (fun a => (collapseAux (cont a)).1)
        fun a => (collapseAux (cont a)).2).2 i) n
      rw [hj]
      simpa using ih a (hcont a) j
    | inr q =>
      simp only [Sum.elim_inr] at hle hcont
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun r => ?_⟩
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simpa using hle, fun j => ?_⟩
      simpa using ih r (hcont r) j

/-- **A program with `n` external calls collapses to one with at most `n + 1` private samples.** -/
theorem isCostBounded_sample_collapseSamples {Z : ProbOracleComp spec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded Z n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) (collapseSamples Z) (n + 1) :=
  OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨by simp, fun i => by simpa using isCostBounded_sample_collapseAux h i⟩

/-- **All calls, private samples included: at most `2 * n + 1`.** -/
theorem isQueryBounded_collapseSamples {Z : ProbOracleComp spec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded Z n) :
    OracleComp.IsQueryBounded (collapseSamples Z) (2 * n + 1) := by
  refine (((isCostBounded_sample_collapseSamples h).add h.collapseSamples).of_le
    fun q => ?_).mono (by omega)
  cases q <;> simp

end Budget

end ProbOracleComp

end Cslib
