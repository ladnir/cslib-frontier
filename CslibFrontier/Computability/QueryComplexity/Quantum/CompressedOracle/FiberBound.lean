/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.FiberState
import Mathlib.Data.Int.CardIntervalMod

/-!
# How far the fiber state is from the uniform cell state

`FiberState.lean` intertwines the uniform compressed oracle over `V` with the compressed oracle over
`S` at the cell state `fiberState s`, the image of `plus V` under the fiber isometry of
`s : S → V`. This file bounds the distance from `fiberState s` to the uniform cell state `plus S`,
the number that the hybrid lemma turns into a run gap.

* **The bound.** If every fiber has `k` or `k + 1` elements, in the form
  `| |V| |s⁻¹ v| - |S| | ≤ |V|`, then `‖fiberState s - plus S‖ ≤ |V| / |S|`
  (`norm_fiberState_sub_plus_le`). Per fiber, `(√α - √β)² ≤ (α - β)² / α`.
* **Reduction mod `q`.** For `s : Fin N → Fin q`, `y ↦ y mod q`: onto for `q ≤ N`
  (`mod_surjective`), every fiber has `⌊N / q⌋` or `⌊N / q⌋ + 1` elements
  (`card_filter_mod_eq`), so the distance is at most `q / N`
  (`norm_fiberState_mod_sub_plus_le`), and `q / 2 ^ w` for `N = 2 ^ w`
  (`norm_fiberState_mod_two_pow_sub_plus_le`).
* **Tuples.** For `n` coordinates reduced separately, the fiber state and the uniform state are
  product states; with `‖fiberState s - plus S‖² = 2 - 2 c` and the overlap `c ≤ 1` raised to the
  `n`-th power, `‖fiberState s' - plus S'‖ ≤ √n ‖fiberState s - plus S‖`
  (`norm_fiberState_pi_sub_plus_le`).

## Main results

* `Cslib.Quantum.CompressedOracle.norm_fiberState_sub_plus_le`: the bound for nearly equal fibers.
* `Cslib.Quantum.CompressedOracle.norm_fiberState_mod_sub_plus_le`,
  `Cslib.Quantum.CompressedOracle.norm_fiberState_mod_two_pow_sub_plus_le`: reduction mod `q`.
* `Cslib.Quantum.CompressedOracle.norm_fiberState_pi_sub_plus_le`,
  `Cslib.Quantum.CompressedOracle.norm_fiberState_pi_mod_two_pow_sub_plus_le`: tuples.
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset

/-- **One fiber.** For `q, N, n > 0` with `|q n - N| ≤ q`,
`n ((q n)^(-1/2) - N^(-1/2))² ≤ q / N²`. -/
theorem mul_inv_sqrt_sub_inv_sqrt_sq_le {q N n : ℝ} (hq : 0 < q) (hN : 0 < N) (hn : 0 < n)
    (h : |q * n - N| ≤ q) :
    n * ((Real.sqrt (q * n))⁻¹ - (Real.sqrt N)⁻¹) ^ 2 ≤ q / N ^ 2 := by
  have hA : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hB : 0 < Real.sqrt (q * n) := Real.sqrt_pos.mpr (mul_pos hq hn)
  have hA2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hB2 : Real.sqrt (q * n) ^ 2 = q * n := Real.sq_sqrt (mul_pos hq hn).le
  set A := Real.sqrt N
  set B := Real.sqrt (q * n)
  have key : (A - B) ^ 2 * N ≤ q ^ 2 := by
    have h1 : (A - B) ^ 2 * (A + B) ^ 2 = (N - q * n) ^ 2 := by
      rw [← hA2, ← hB2]
      ring
    have h2 : (N - q * n) ^ 2 ≤ q ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h3 : N ≤ (A + B) ^ 2 := by nlinarith
    calc (A - B) ^ 2 * N ≤ (A - B) ^ 2 * (A + B) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (N - q * n) ^ 2 := h1
      _ ≤ q ^ 2 := h2
  rw [inv_sub_inv hB.ne' hA.ne', div_pow, mul_pow, hA2, hB2, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hk := mul_le_mul_of_nonneg_left key (mul_pos hn hN).le
  calc n * (A - B) ^ 2 * N ^ 2 = (n * N) * ((A - B) ^ 2 * N) := by ring
    _ ≤ (n * N) * q ^ 2 := hk
    _ = q * (q * n * N) := by ring

/-! ### Nearly equal fibers -/

section Bound

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]

/-- The squared distance from the fiber state to the uniform cell state, entry by entry. -/
theorem norm_fiberState_sub_plus_sq (s : S → V) :
    ‖fiberState s - plus S‖ ^ 2 =
      ∑ y, ((Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ -
        (Real.sqrt (Fintype.card S))⁻¹) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, fiberState_none, plus_none, sub_zero, norm_zero,
    zero_pow two_ne_zero, zero_add, fiberState_some, plus_some, amp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The fiber state is within `|V| / |S|` of the uniform cell state** when the fibers have
nearly equal sizes: `| |V| |s⁻¹ v| - |S| | ≤ |V|` for every `v` (every fiber has `k` or `k + 1`
elements). -/
theorem norm_fiberState_sub_plus_le (s : S → V)
    (hfib : ∀ v, |(Fintype.card V : ℝ) * (univ.filter fun y => s y = v).card -
      Fintype.card S| ≤ Fintype.card V) :
    ‖fiberState s - plus S‖ ≤ Fintype.card V / Fintype.card S := by
  have hv : ∀ v, ((univ.filter fun y => s y = v).card : ℝ) *
      ((Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y => s y = v).card))⁻¹ -
        (Real.sqrt (Fintype.card S))⁻¹) ^ 2 ≤ Fintype.card V / (Fintype.card S : ℝ) ^ 2 := by
    intro v
    rcases Nat.eq_zero_or_pos (univ.filter fun y => s y = v).card with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
      positivity
    · have hN : (0 : ℝ) < Fintype.card S := by
        exact_mod_cast hpos.trans_le (Finset.card_le_univ _)
      have hq : (0 : ℝ) < Fintype.card V := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
      exact mul_inv_sqrt_sub_inv_sqrt_sq_le hq hN (by exact_mod_cast hpos) (hfib v)
  have hsq : ‖fiberState s - plus S‖ ^ 2 ≤ ((Fintype.card V : ℝ) / Fintype.card S) ^ 2 := by
    rw [norm_fiberState_sub_plus_sq, ← Finset.sum_fiberwise univ s]
    calc ∑ v, ∑ y ∈ univ with s y = v,
          ((Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ -
            (Real.sqrt (Fintype.card S))⁻¹) ^ 2
        = ∑ v, ((univ.filter fun y => s y = v).card : ℝ) *
            ((Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y => s y = v).card))⁻¹ -
              (Real.sqrt (Fintype.card S))⁻¹) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _v : V, (Fintype.card V : ℝ) / (Fintype.card S : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => hv v
      _ = ((Fintype.card V : ℝ) / Fintype.card S) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow]
          ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end Bound

/-! ### Reduction mod `q` -/

section Mod

/-- **Reduction mod `q` is onto** `Fin q` from `Fin N` for `q ≤ N`. -/
theorem mod_surjective {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) :
    Function.Surjective fun y : Fin N => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q) :=
  fun v => ⟨⟨v.val, lt_of_lt_of_le v.isLt hqN⟩, Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩

/-- **The fibers of reduction mod `q`** on `Fin N`: `⌊N / q⌋` elements, one more below `N mod q`. -/
theorem card_filter_mod_eq (N : ℕ) {q : ℕ} (hq : 0 < q) (v : Fin q) :
    (univ.filter fun y : Fin N => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q) = v).card =
      N / q + if v.val < N % q then 1 else 0 := by
  have h : (univ.filter fun y : Fin N => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q) = v).card =
      N.count (· ≡ v.val [MOD q]) := by
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun y _ => y.val) (fun y hy => ?_) (fun a _ b _ h => Fin.ext h)
      (fun k hk => ?_)
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_range.mpr y.isLt, ?_⟩
      change y.val % q = v.val % q
      rw [Nat.mod_eq_of_lt v.isLt]
      exact congrArg Fin.val hy.2
    · rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
      have h2 : k % q = v.val % q := hk.2
      rw [Nat.mod_eq_of_lt v.isLt] at h2
      exact h2
  rw [h, Nat.count_modEq_card _ hq, Nat.mod_eq_of_lt v.isLt]

/-- **The fibers of reduction mod `q` have nearly equal sizes**: `|q |s⁻¹ v| - N| ≤ q`. -/
theorem abs_mul_card_filter_mod_sub_le (N : ℕ) {q : ℕ} (hq : 0 < q) (v : Fin q) :
    |(q : ℝ) * (univ.filter fun y : Fin N => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q) = v).card -
      N| ≤ q := by
  rw [card_filter_mod_eq N hq v]
  have hN : (N : ℝ) = q * (N / q : ℕ) + (N % q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod N q).symm
  have hlt : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N hq
  have h0 : (0 : ℝ) ≤ (N % q : ℕ) := Nat.cast_nonneg _
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> nlinarith

/-- **Reduction mod `q`**: the fiber state of `Fin N → Fin q` is within `q / N` of the uniform
cell state on `Fin N`. -/
theorem norm_fiberState_mod_sub_plus_le (N : ℕ) {q : ℕ} (hq : 0 < q) :
    ‖fiberState (fun y : Fin N => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q)) - plus (Fin N)‖ ≤
      (q : ℝ) / N := by
  have h := norm_fiberState_sub_plus_le (fun y : Fin N => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q))
    (fun v => by
      rw [Fintype.card_fin, Fintype.card_fin]
      exact abs_mul_card_filter_mod_sub_le N hq v)
  rwa [Fintype.card_fin, Fintype.card_fin] at h

/-- **Reduction mod `q` of `w`-bit values**: the distance is at most `q / 2 ^ w`. -/
theorem norm_fiberState_mod_two_pow_sub_plus_le (w : ℕ) {q : ℕ} (hq : 0 < q) :
    ‖fiberState (fun y : Fin (2 ^ w) => (⟨y.val % q, Nat.mod_lt _ hq⟩ : Fin q)) -
      plus (Fin (2 ^ w))‖ ≤ (q : ℝ) / 2 ^ w := by
  have h := norm_fiberState_mod_sub_plus_le (2 ^ w) hq
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

end Mod

/-! ### Tuples -/

section Tuple

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]

/-- The entries of the fiber state sum to one in square. -/
theorem sum_inv_sqrt_sq [Nonempty V] {s : S → V} (hs : Function.Surjective s) :
    ∑ y, (Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ ^ 2 =
      1 := by
  have h := norm_fiberState hs
  have h2 : ‖fiberState s‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, fiberState_none, norm_zero,
    zero_pow two_ne_zero, zero_add] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fiberState_some, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The squared distance as an overlap**: `‖fiberState s - plus S‖² = 2 - 2 c` with
`c = ∑ y, (|V| |s⁻¹ (s y)|)^(-1/2) |S|^(-1/2)`. -/
theorem norm_fiberState_sub_plus_sq_eq [Nonempty V] {s : S → V} (hs : Function.Surjective s) :
    ‖fiberState s - plus S‖ ^ 2 =
      2 - 2 * ((∑ y, (Real.sqrt ((Fintype.card V : ℝ) *
        (univ.filter fun y' => s y' = s y).card))⁻¹) * (Real.sqrt (Fintype.card S))⁻¹) := by
  have hS : Nonempty S := ⟨(hs (Classical.arbitrary V)).choose⟩
  have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hβ : (Fintype.card S : ℝ) * (Real.sqrt (Fintype.card S))⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  rw [norm_fiberState_sub_plus_sq]
  have hterm : ∀ y,
      ((Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ -
        (Real.sqrt (Fintype.card S))⁻¹) ^ 2 =
      (Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ ^ 2 -
        2 * (Real.sqrt (Fintype.card S))⁻¹ *
          (Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ +
        (Real.sqrt (Fintype.card S))⁻¹ ^ 2 := fun y => by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_inv_sqrt_sq hs, hβ]
  ring

/-- `√(x ^ n) = √x ^ n` for `0 ≤ x`. -/
theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [show x ^ n = (Real.sqrt x ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]]
  exact Real.sqrt_sq (by positivity)

/-- The overlap of tuples is the `n`-th power of the overlap of one coordinate. -/
theorem sum_inv_sqrt_pi (n : ℕ) (s : S → V) :
    (∑ y : Fin n → S, (Real.sqrt ((Fintype.card (Fin n → V) : ℝ) *
        (univ.filter fun y' : Fin n → S => (fun i => s (y' i)) = fun i => s (y i)).card))⁻¹) *
      (Real.sqrt (Fintype.card (Fin n → S)))⁻¹ =
    ((∑ y, (Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹) *
      (Real.sqrt (Fintype.card S))⁻¹) ^ n := by
  have hfil : ∀ y : Fin n → S,
      (univ.filter fun y' : Fin n → S => (fun i => s (y' i)) = fun i => s (y i)) =
        Fintype.piFinset fun i => univ.filter fun z => s z = s (y i) := fun y => by
    ext y'
    simp [Fintype.mem_piFinset, funext_iff]
  have hentry : ∀ y : Fin n → S,
      (Real.sqrt ((Fintype.card (Fin n → V) : ℝ) *
        (univ.filter fun y' : Fin n → S => (fun i => s (y' i)) = fun i => s (y i)).card))⁻¹ =
      ∏ i, (Real.sqrt ((Fintype.card V : ℝ) *
        (univ.filter fun y' => s y' = s (y i)).card))⁻¹ := fun y => by
    rw [hfil, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, Finset.prod_inv_distrib,
      ← Real.sqrt_prod _ (fun i _ => by positivity), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_prod, Nat.cast_pow]
  have hβ : (Real.sqrt (Fintype.card (Fin n → S)))⁻¹ = (Real.sqrt (Fintype.card S))⁻¹ ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, sqrt_pow_eq (Nat.cast_nonneg _),
      inv_pow]
  simp only [hentry, hβ, mul_pow]
  congr 1
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset S))
    (fun _ y => (Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Tuples.** For `n` coordinates reduced separately by a surjection `s`, the fiber state of
`fun y i => s (y i)` is within `√n ε` of the uniform cell state on `Fin n → S` when the fiber state
of `s` is within `ε` of `plus S`. -/
theorem norm_fiberState_pi_sub_plus_le [Nonempty V] {s : S → V} (hs : Function.Surjective s)
    (n : ℕ) {ε : ℝ} (hε : ‖fiberState s - plus S‖ ≤ ε) :
    ‖fiberState (fun (y : Fin n → S) i => s (y i)) - plus (Fin n → S)‖ ≤ Real.sqrt n * ε := by
  have hs' : Function.Surjective fun (y : Fin n → S) i => s (y i) := hs.comp_left
  have h1 := norm_fiberState_sub_plus_sq_eq hs
  have hn := norm_fiberState_sub_plus_sq_eq hs'
  rw [sum_inv_sqrt_pi n s] at hn
  have hc0 : 0 ≤ (∑ y, (Real.sqrt ((Fintype.card V : ℝ) *
      (univ.filter fun y' => s y' = s y).card))⁻¹) * (Real.sqrt (Fintype.card S))⁻¹ := by
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  generalize (∑ y, (Real.sqrt ((Fintype.card V : ℝ) *
      (univ.filter fun y' => s y' = s y).card))⁻¹) * (Real.sqrt (Fintype.card S))⁻¹ = c
    at h1 hn hc0
  have hd : 2 - 2 * c ≤ ε ^ 2 := by
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hε 2
  have hbern : 1 + (n : ℝ) * (c - 1) ≤ c ^ n := by
    have := one_add_mul_le_pow (a := c - 1) (by linarith) n
    rwa [add_sub_cancel] at this
  have hnd := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)
  have hsq : ‖fiberState (fun (y : Fin n → S) i => s (y i)) - plus (Fin n → S)‖ ^ 2 ≤
      (Real.sqrt n * ε) ^ 2 := by
    rw [hn, mul_pow (Real.sqrt (n : ℝ)) ε, Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Tuples reduced mod `q`**: for `n` coordinates of `w` bits each reduced mod `q`, the distance
is at most `√n q / 2 ^ w`. -/
theorem norm_fiberState_pi_mod_two_pow_sub_plus_le (n w : ℕ) {q : ℕ} (hq : 0 < q)
    (hqw : q ≤ 2 ^ w) :
    ‖fiberState (fun (y : Fin n → Fin (2 ^ w)) i => (⟨(y i).val % q, Nat.mod_lt _ hq⟩ : Fin q)) -
      plus (Fin n → Fin (2 ^ w))‖ ≤ Real.sqrt n * ((q : ℝ) / 2 ^ w) :=
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  norm_fiberState_pi_sub_plus_le (mod_surjective hq hqw) n
    (norm_fiberState_mod_two_pow_sub_plus_le w hq)

end Tuple

end Cslib.Quantum.CompressedOracle
