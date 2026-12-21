/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Probability.Product

/-! # Independent samples with nonuniform side information

A test on a product has an adjacent hybrid and a fixed context attaining
at least the average gap. The computational application must separately
pay for encoding this context and for inserting a fresh challenge.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Game

open Cslib.Probability
open scoped NNReal

variable {X : Type} [Finite X] {n : ℕ}

private theorem resample (ds : Fin n → PMF X) (i : Fin n) (d : PMF X)
    (test : (Fin n → X) → Game) :
    (PMF.pi (Function.update ds i d)).bind test =
      (PMF.pi ds).bind fun x => d.bind fun a => test (Function.update x i a) := by
  rw [PMF.bind_comm, ← PMF.pi_bind_update (Function.update ds i d) i,
    Function.update_self, PMF.bind_bind]
  congr 1
  funext a
  rw [Function.update_idem]
  let f (j : Fin n) := if j = i then Function.const X a else id
  have h : Function.update ds i (PMF.pure a) = fun j => (ds j).map (f j) := by
    funext j
    by_cases e : j = i <;> simp [e, f, PMF.map_const, PMF.map_id]
  rw [h, PMF.pi_map (β := fun _ => X) ds f, PMF.bind_map]
  congr 1
  funext x
  apply congrArg test
  funext j
  by_cases e : j = i <;> simp [e, f]

/-- Explicit loss for one coordinate and one deterministic context. -/
theorem exists_fixed_context [Nonempty X] [NeZero n] (p q : PMF X)
    (test : (Fin n → X) → Game) :
    ∃ c : Fin n × (Fin n → X),
      advantage ((PMF.pi fun _ : Fin n => p).bind test)
        ((PMF.pi fun _ : Fin n => q).bind test) ≤
      n * advantage (p.bind fun x => test (Function.update c.2 c.1 x))
        (q.bind fun x => test (Function.update c.2 c.1 x)) := by
  classical
  let := Fintype.ofFinite X
  let gap (c : Fin n × (Fin n → X)) :=
    advantage (p.bind fun x => test (Function.update c.2 c.1 x))
      (q.bind fun x => test (Function.update c.2 c.1 x))
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
  refine ⟨c, ?_⟩
  let a : Fin n → PMF X := fun _ => p
  let b : Fin n → PMF X := fun _ => q
  let run (ds : Fin n → PMF X) := (PMF.pi ds).bind test
  suffices h : advantage (run (hybridFamily a b 0)) (run (hybridFamily a b n)) ≤
      n * gap c by simpa only [hybridFamily_zero, hybridFamily_self] using h
  apply advantage_hybrid_le (fun j => run (hybridFamily a b j))
  intro j hj
  let i : Fin n := ⟨j, hj⟩
  let ds := hybridFamily a b j
  change advantage (run ds) (run (hybridFamily a b (i.val + 1))) ≤ gap c
  rw [← update_hybridFamily_ideal a b i,
    show run ds = run (Function.update ds i p) by rw [show p = a i from rfl,
      show Function.update ds i (a i) = ds from update_hybridFamily_real a b i]]
  unfold run
  rw [resample, resample]
  exact NNReal.coe_le_coe.mp (advantage_bind_le _ _ _ fun x =>
    NNReal.coe_le_coe.mpr (hc (i, x) (Finset.mem_univ _)))

/-- The context family can depend on the security parameter and the test.
A polynomial sample count preserves negligibility. -/
theorem negligible_of_fixed_context {Y : ℕ → Type} [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {m : ℕ → ℕ} [∀ k, NeZero (m k)] (hm : PolynomiallyBounded m)
    (p q : ∀ k, PMF (Y k)) (test : ∀ k, (Fin (m k) → Y k) → Game)
    (h : ∀ c : ∀ k, Fin (m k) × (Fin (m k) → Y k), Negligible fun k =>
      advantage ((p k).bind fun x => test k (Function.update (c k).2 (c k).1 x))
        ((q k).bind fun x => test k (Function.update (c k).2 (c k).1 x))) :
    Negligible fun k => advantage ((PMF.pi fun _ : Fin (m k) => p k).bind (test k))
      ((PMF.pi fun _ : Fin (m k) => q k).bind (test k)) := by
  choose c hc using fun k => exists_fixed_context (p k) (q k) (test k)
  exact negligible_of_le ((h c).polynomiallyBounded_mul hm) hc

end Cslib.Crypto.Game
