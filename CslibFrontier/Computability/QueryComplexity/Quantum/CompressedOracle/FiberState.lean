/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.GeneralCellLayout

/-!
# The fiber isometry of a compressed-oracle register

Let `s : S → V` be a surjection of finite types. The **fiber isometry** `fiberIso s` maps a register
over `V` into a register over `S`: it keeps `⊥` and sends `some v` to the uniform unit vector on
the fiber `s⁻¹ v`. The **fiber state** `fiberState s` is the image of the uniform cell state
`plus V`. The isometry intertwines the compressed oracle over `V` with uniform cells and the
compressed oracle over `S` with the cell state `fiberState s`, whose controls are read through `s`:
the values of one fiber control the same operator, so the controls commute with the isometry.

* **The isometry.** `fiberIso s`, with `(fiberIso s)ᴴ * fiberIso s = 1`
  (`fiberIso_conjTranspose_mul_self`).
* **The fiber state.** `fiberState s = fiberIso s (plus V)`, with no weight on `⊥`
  (`fiberState_none`), of norm one (`norm_fiberState`), and with the entries
  `(|V| |s⁻¹ (s y)|)^(-1/2)` (`fiberState_some`).
* **The compression step.** `Fψ (fiberState s) * fiberIso s = fiberIso s * F V`
  (`Fψ_fiberState_mul_fiberIso`).
* **One register.** `compressedQueryψ (fiberState s) (C ∘ Option.map s)` and
  `compressedQuery V C` are intertwined by `1 ⊗ fiberIso s`
  (`compressedQueryψ_fiberState_mul_fiberIso`); in particular the scratch XOR of a read with the
  answer `f ∘ s` (`compressedQueryψ_fiberState_read_mul_fiberIso`).
* **The database.** `dbFiberIso s`, the fiber isometry in every register, is an isometry
  (`dbFiberIso_conjTranspose_mul_self`) keeping the empty database (`dbFiberIso_empty`); it
  intertwines every operator placed on one register (`atRegister_mul_one_kronecker_dbFiberIso`),
  the address-controlled query (`queryψ_fiberState_mul_dbFiberIso`), the typed XOR query
  (`typedXorQueryψ_fiberState_mul_dbFiberIso`) and the read of one register
  (`atRegister_read_mul_dbFiberIso`).

The identities are stated on the database (`Database`), not on wires: the layout of the registers
on wires, the invalid wire patterns, and the run-level isometry of registers are not treated here.

## Main definitions

* `Cslib.Quantum.CompressedOracle.fiberIso`: the fiber isometry of one register.
* `Cslib.Quantum.CompressedOracle.fiberState`: the image of the uniform cell state.
* `Cslib.Quantum.CompressedOracle.dbFiberIso`: the fiber isometry in every register.

## Main results

* `Cslib.Quantum.CompressedOracle.fiberIso_conjTranspose_mul_self`,
  `Cslib.Quantum.CompressedOracle.dbFiberIso_conjTranspose_mul_self`: isometries.
* `Cslib.Quantum.CompressedOracle.fiberState_none`,
  `Cslib.Quantum.CompressedOracle.norm_fiberState`,
  `Cslib.Quantum.CompressedOracle.fiberState_some`: the fiber state.
* `Cslib.Quantum.CompressedOracle.Fψ_fiberState_mul_fiberIso`,
  `Cslib.Quantum.CompressedOracle.compressedQueryψ_fiberState_mul_fiberIso`,
  `Cslib.Quantum.CompressedOracle.queryψ_fiberState_mul_dbFiberIso`,
  `Cslib.Quantum.CompressedOracle.typedXorQueryψ_fiberState_mul_dbFiberIso`,
  `Cslib.Quantum.CompressedOracle.atRegister_read_mul_dbFiberIso`: the intertwinings.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

/-! ### Answers read through a map -/

section Comp

/-- The scratch XOR of a read with the answer `f ∘ s` is the one of `f` read through `s`. -/
theorem typedScratchXorψ_comp {S V : Type*} {wa : ℕ} (f : V → (Fin wa → Bool)) (s : S → V) :
    typedScratchXorψ (f ∘ s) = fun o => typedScratchXorψ f (o.map s) := by
  funext o
  cases o <;> rfl

/-- The XOR control of the answer `f ∘ s` is the one of `f` read through `s`. -/
theorem typedXorCtrlψ_comp {S V : Type*} {wa : ℕ} (f : V → (Fin wa → Bool)) (s : S → V)
    (R : Type*) [Fintype R] [DecidableEq R] :
    typedXorCtrlψ (f ∘ s) R = fun o => typedXorCtrlψ f R (o.map s) := by
  funext o
  cases o <;> rfl

/-- `n · (n^(-1/2))² = 1` for `n ≠ 0`. -/
theorem natCast_mul_inv_sqrt_mul_inv_sqrt {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ) * ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ)) = 1 := by
  have h : (n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
  exact_mod_cast h

/-- An isometry keeps the norm. -/
theorem norm_toLp_mulVec_of_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {J : Matrix κ ι ℂ} (hJ : Jᴴ * J = 1) (x : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 (J *ᵥ x.ofLp) : EuclideanSpace ℂ κ)‖ = ‖x‖ := by
  have key : star (J *ᵥ x.ofLp) ⬝ᵥ (J *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hJ, one_mulVec]
  have h : ∀ z : EuclideanSpace ℂ κ, star z.ofLp ⬝ᵥ z.ofLp = ⟪z, z⟫_ℂ := fun z => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h' : ∀ z : EuclideanSpace ℂ ι, star z.ofLp ⬝ᵥ z.ofLp = ⟪z, z⟫_ℂ := fun z => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hsq := key
  rw [h (WithLp.toLp 2 (J *ᵥ x.ofLp)), h' x, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at hsq
  have hsq' : ‖(WithLp.toLp 2 (J *ᵥ x.ofLp) : EuclideanSpace ℂ κ)‖ ^ 2 = ‖x‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'

end Comp

/-! ### The fiber isometry of one register -/

section Fiber

variable {S V : Type*} [Fintype S] [DecidableEq V]

/-- **The fiber isometry** of `s : S → V`, from a register over `V` into a register over `S`: `⊥`
goes to `⊥`, and `some v` to the uniform unit vector on the fiber `s⁻¹ v`. -/
noncomputable def fiberIso (s : S → V) : Matrix (Option S) (Option V) ℂ :=
  Matrix.of fun o' o => match o', o with
    | none, none => 1
    | some y, some v =>
      if s y = v then (((Real.sqrt (univ.filter fun y' => s y' = v).card)⁻¹ : ℝ) : ℂ) else 0
    | _, _ => 0

@[simp] theorem fiberIso_none_none (s : S → V) : fiberIso s none none = 1 :=
  rfl

@[simp] theorem fiberIso_none_some (s : S → V) (v : V) : fiberIso s none (some v) = 0 :=
  rfl

@[simp] theorem fiberIso_some_none (s : S → V) (y : S) : fiberIso s (some y) none = 0 :=
  rfl

theorem fiberIso_some_some (s : S → V) (y : S) (v : V) :
    fiberIso s (some y) (some v) =
      if s y = v then (((Real.sqrt (univ.filter fun y' => s y' = v).card)⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

/-- The fiber isometry has an entry only where the value is the image of the stored value. -/
theorem fiberIso_map_eq {s : S → V} {o' : Option S} {o : Option V} (h : fiberIso s o' o ≠ 0) :
    o'.map s = o := by
  cases o' with
  | none => cases o with
    | none => rfl
    | some v => exact absurd (fiberIso_none_some s v) h
  | some y => cases o with
    | none => exact absurd (fiberIso_some_none s y) h
    | some v =>
      by_cases hv : s y = v
      · simp [hv]
      · rw [fiberIso_some_some, ite_eq_right hv] at h
        exact absurd rfl h

/-- A fiber of a surjection is not empty. -/
theorem card_filter_pos {s : S → V} (hs : Function.Surjective s) (v : V) :
    0 < (univ.filter fun y => s y = v).card := by
  obtain ⟨y, hy⟩ := hs v
  exact Finset.card_pos.mpr ⟨y, by simp [hy]⟩

/-- **The fiber isometry is an isometry** for a surjection. -/
theorem fiberIso_conjTranspose_mul_self {s : S → V} (hs : Function.Surjective s) :
    (fiberIso s)ᴴ * fiberIso s = 1 := by
  ext o₁ o₂
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases o₁ with
  | none => cases o₂ with
    | none => simp
    | some v => simp
  | some v₁ => cases o₂ with
    | none => simp
    | some v₂ =>
      simp only [conjTranspose_apply, fiberIso_none_some, star_zero, zero_mul, zero_add,
        Matrix.one_apply, Option.some.injEq]
      by_cases hv : v₁ = v₂
      · subst hv
        have hterm : ∀ y, star (fiberIso s (some y) (some v₁)) * fiberIso s (some y) (some v₁) =
            if s y = v₁ then
              (((Real.sqrt (univ.filter fun y' => s y' = v₁).card)⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (univ.filter fun y' => s y' = v₁).card)⁻¹ : ℝ) : ℂ)
            else 0 := fun y => by
          rw [fiberIso_some_some]
          split_ifs <;> simp [Complex.conj_ofReal]
        simp only [hterm, ite_true]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        exact natCast_mul_inv_sqrt_mul_inv_sqrt (card_filter_pos hs v₁).ne'
      · rw [ite_eq_right hv]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [fiberIso_some_some, fiberIso_some_some]
        split_ifs with h1 h2 h2 <;> first | exact absurd (h1.symm.trans h2) hv | simp

variable [Fintype V]

/-- **The fiber state**: the image of the uniform cell state `plus V` under the fiber isometry. -/
noncomputable def fiberState (s : S → V) : EuclideanSpace ℂ (Option S) :=
  WithLp.toLp 2 (fiberIso s *ᵥ (plus V).ofLp)

theorem fiberState_ofLp (s : S → V) : (fiberState s).ofLp = fiberIso s *ᵥ (plus V).ofLp :=
  rfl

/-- The fiber state has no weight on `⊥`. -/
theorem fiberState_none (s : S → V) : (fiberState s).ofLp none = 0 := by
  rw [fiberState_ofLp, mulVec, dotProduct, Fintype.sum_option]
  simp

/-- **The entries of the fiber state**: `(|V| |s⁻¹ (s y)|)^(-1/2)`. -/
theorem fiberState_some (s : S → V) (y : S) :
    (fiberState s).ofLp (some y) =
      (((Real.sqrt ((Fintype.card V : ℝ) * (univ.filter fun y' => s y' = s y).card))⁻¹ : ℝ) :
        ℂ) := by
  rw [fiberState_ofLp, mulVec, dotProduct, Fintype.sum_option]
  simp only [fiberIso_some_none, plus_none, mul_zero, plus_some, fiberIso_some_some, ite_mul,
    zero_mul, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ite_true, amp]
  rw [← Complex.ofReal_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_comm]

/-- **The fiber state is a unit vector** for a surjection onto a nonempty type. -/
theorem norm_fiberState [Nonempty V] {s : S → V} (hs : Function.Surjective s) :
    ‖fiberState s‖ = 1 := by
  rw [fiberState, norm_toLp_mulVec_of_isometry (fiberIso_conjTranspose_mul_self hs), norm_plus]

variable [DecidableEq S]

/-- The fiber isometry keeps `⊥`. -/
theorem fiberIso_mulVec_bot (s : S → V) : fiberIso s *ᵥ (bot V).ofLp = (bot S).ofLp := by
  ext o'
  rw [mulVec, dotProduct, Fintype.sum_option]
  cases o' <;> simp

/-- The fiber isometry carries `⊥ - plus V` to `⊥ - fiberState s`. -/
theorem fiberIso_mulVec_bot_sub_plus (s : S → V) :
    fiberIso s *ᵥ (bot V - plus V).ofLp = (bot S - fiberState s).ofLp := by
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, mulVec_sub, fiberIso_mulVec_bot, fiberState_ofLp]

/-- **The compression steps are intertwined**: `Fψ (fiberState s) * fiberIso s = fiberIso s * F V`.
-/
theorem Fψ_fiberState_mul_fiberIso {s : S → V} (hs : Function.Surjective s) :
    Fψ (fiberState s) * fiberIso s = fiberIso s * F V := by
  have h := one_sub_vecMulVec_mul_isometry (fiberIso s) (fiberIso_conjTranspose_mul_self hs)
    (bot V - plus V).ofLp
  rw [fiberIso_mulVec_bot_sub_plus] at h
  exact h

variable {Dev : Type*} [Fintype Dev] [DecidableEq Dev]

/-- **Controls read through `s` commute with the fiber isometry**: the value `some y` controls
`C (some (s y))`. -/
theorem valueControlled_map_mul_one_kronecker_fiberIso (s : S → V)
    (C : Option V → Matrix Dev Dev ℂ) :
    valueControlled S (fun o => C (o.map s)) * ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso s) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso s) * valueControlled V C := by
  ext ⟨d', o'⟩ ⟨d, o⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single (d, o'),
    Fintype.sum_eq_single (d', o)]
  · simp only [valueControlled, blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply,
      ite_true, one_mul]
    by_cases h : fiberIso s o' o = 0
    · simp [h]
    · rw [fiberIso_map_eq h, mul_comm]
  · rintro ⟨x, x₁⟩ hx
    simp only [valueControlled, blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply]
    split_ifs with h1 h2 <;> simp_all
  · rintro ⟨x, x₁⟩ hx
    simp only [valueControlled, blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply]
    split_ifs with h1 h2 <;> simp_all

/-- **One register.** The compressed query of the fiber state, with the controls read through `s`,
and the uniform compressed query over `V` are intertwined by `1 ⊗ fiberIso s`. -/
theorem compressedQueryψ_fiberState_mul_fiberIso {s : S → V} (hs : Function.Surjective s)
    (C : Option V → Matrix Dev Dev ℂ) :
    compressedQueryψ (fiberState s) (fun o => C (o.map s)) *
        ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso s) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso s) * compressedQuery V C := by
  have hF : ((1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ (fiberState s)) *
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso s) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso s) * ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Fψ_fiberState_mul_fiberIso hs]
  rw [compressedQueryψ, compressedQuery]
  simp only [Matrix.mul_assoc]
  rw [hF, ← Matrix.mul_assoc (valueControlled S _),
    valueControlled_map_mul_one_kronecker_fiberIso, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ (fiberState s)), hF, Matrix.mul_assoc]

/-- **The read of one register.** The scratch XOR of the answer `f ∘ s` commutes with the fiber
isometry on the read register, and the read operators are intertwined. -/
theorem compressedQueryψ_fiberState_read_mul_fiberIso {s : S → V} (hs : Function.Surjective s)
    {wa : ℕ} (f : V → (Fin wa → Bool)) :
    compressedQueryψ (fiberState s) (typedScratchXorψ (f ∘ s)) *
        ((1 : Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ) ⊗ₖ fiberIso s) =
      ((1 : Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ) ⊗ₖ fiberIso s) *
        compressedQuery V (typedScratchXorψ f) := by
  rw [typedScratchXorψ_comp]
  exact compressedQueryψ_fiberState_mul_fiberIso hs _

/-- The scratch XOR itself commutes with the fiber isometry. -/
theorem valueControlled_typedScratchXorψ_mul_fiberIso (s : S → V) {wa : ℕ}
    (f : V → (Fin wa → Bool)) :
    valueControlled S (typedScratchXorψ (f ∘ s)) *
        ((1 : Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ) ⊗ₖ fiberIso s) =
      ((1 : Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ) ⊗ₖ fiberIso s) *
        valueControlled V (typedScratchXorψ f) := by
  rw [typedScratchXorψ_comp]
  exact valueControlled_map_mul_one_kronecker_fiberIso s _

end Fiber

/-! ### The database -/

section Database

variable {X : Type*} [Fintype X] {S V : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (V x)]

/-- **The fiber isometry in every register** of the database, for a family `s x : S x → V x`. -/
noncomputable def dbFiberIso (s : (x : X) → S x → V x) : Matrix (Database S) (Database V) ℂ :=
  Matrix.of fun d' d => ∏ x, fiberIso (s x) (d' x) (d x)

theorem dbFiberIso_apply (s : (x : X) → S x → V x) (d' : Database S) (d : Database V) :
    dbFiberIso s d' d = ∏ x, fiberIso (s x) (d' x) (d x) :=
  rfl

/-- The database fiber isometry keeps the empty database. -/
theorem dbFiberIso_empty [∀ x, DecidableEq (S x)] (s : (x : X) → S x → V x) (d' : Database S) :
    dbFiberIso s d' (fun _ => none) = if d' = (fun _ => none) then 1 else 0 := by
  rw [dbFiberIso_apply]
  have h : ∀ x, fiberIso (s x) (d' x) none = if d' x = none then 1 else 0 := fun x => by
    cases d' x <;> simp
  simp only [h, Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases hd : d' = fun _ => none
  · simp [hd]
  · rw [ite_eq_right (fun h => hd (funext h)), ite_eq_right hd]

variable [DecidableEq X]

/-- **The database fiber isometry is an isometry** when every `s x` is surjective. -/
theorem dbFiberIso_conjTranspose_mul_self {s : (x : X) → S x → V x}
    (hs : ∀ x, Function.Surjective (s x)) : (dbFiberIso s)ᴴ * dbFiberIso s = 1 := by
  ext d₁ d₂
  have h : ∀ x, ∑ o, star (fiberIso (s x) o (d₁ x)) * fiberIso (s x) o (d₂ x) =
      (1 : Matrix (Option (V x)) (Option (V x)) ℂ) (d₁ x) (d₂ x) := fun x => by
    rw [← fiberIso_conjTranspose_mul_self (hs x), Matrix.mul_apply]
    rfl
  simp only [Matrix.mul_apply, conjTranspose_apply, dbFiberIso_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun x => (univ : Finset (Option (S x))))
    (fun x o => star (fiberIso (s x) o (d₁ x)) * fiberIso (s x) o (d₂ x))]
  simp only [h, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases hd : d₁ = d₂
  · simp [hd]
  · rw [ite_eq_right (fun h => hd (funext h)), ite_eq_right hd]

variable {Dev : Type*} [DecidableEq Dev]

/-- The database fiber isometry on the registers other than `x`. -/
noncomputable def dbFiberIsoOff (s : (x : X) → S x → V x) (x : X) :
    Matrix ((y : {y // y ≠ x}) → Option (S y)) ((y : {y // y ≠ x}) → Option (V y)) ℂ :=
  Matrix.of fun d' d => ∏ y : {y // y ≠ x}, fiberIso (s y) (d' y) (d y)

/-- `1 ⊗ dbFiberIso s` splits at register `x` into the fiber isometry of `x` and the others. -/
theorem one_kronecker_dbFiberIso_eq (s : (x : X) → S x → V x) (x : X) :
    (1 : Matrix Dev Dev ℂ) ⊗ₖ dbFiberIso s =
      (((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso (s x)) ⊗ₖ dbFiberIsoOff s x).submatrix
        (splitAt Dev x) (splitAt Dev x) := by
  ext ⟨e', d'⟩ ⟨e, d⟩
  simp only [kroneckerMap_apply, submatrix_apply, splitAt_apply, dbFiberIso_apply, dbFiberIsoOff,
    Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ x, mul_assoc]

variable [Fintype Dev] [∀ x, DecidableEq (S x)] [∀ x, Fintype (V x)]

/-- **An operator on one register.** If `M'` on register `x` over `S x` and `M` over `V x` are
intertwined by `1 ⊗ fiberIso (s x)`, their placements on the database are intertwined by
`1 ⊗ dbFiberIso s`. -/
theorem atRegister_mul_one_kronecker_dbFiberIso (s : (x : X) → S x → V x) (x : X)
    {M' : Matrix (Dev × Option (S x)) (Dev × Option (S x)) ℂ}
    {M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ}
    (h : M' * ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso (s x)) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ fiberIso (s x)) * M) :
    atRegister x M' * ((1 : Matrix Dev Dev ℂ) ⊗ₖ dbFiberIso s) =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ dbFiberIso s) * atRegister x M := by
  rw [one_kronecker_dbFiberIso_eq s x, atRegister, atRegister, submatrix_mul_equiv,
    submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.one_mul,
    Matrix.mul_one]

/-- A controlled operator and `1 ⊗ K` commute blockwise. -/
theorem controlled_mul_one_kronecker {κ ι ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [Fintype ι'] (A : κ → Matrix ι ι ℂ) (B : κ → Matrix ι' ι' ℂ) (K : Matrix ι ι' ℂ)
    (h : ∀ c, A c * K = K * B c) :
    controlled A * ((1 : Matrix κ κ ℂ) ⊗ₖ K) = ((1 : Matrix κ κ ℂ) ⊗ₖ K) * controlled B := by
  ext ⟨c', i'⟩ ⟨c, i⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_eq_single c', Fintype.sum_eq_single c]
  · simp only [controlled_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases hc : c' = c
    · subst hc
      simp only [ite_true, one_mul]
      rw [← Matrix.mul_apply, ← Matrix.mul_apply, h]
    · simp [hc]
  · intro c'' hc''
    refine Finset.sum_eq_zero fun i'' _ => ?_
    simp [hc'']
  · intro c'' hc''
    refine Finset.sum_eq_zero fun i'' _ => ?_
    simp [Ne.symm hc'']

variable {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- **The database query.** The address-controlled query of the fiber states, with every control
read through `s x`, and the uniform query over `V` are intertwined by the fiber isometry in every
register, the control and the device untouched. -/
theorem queryψ_fiberState_mul_dbFiberIso {s : (x : X) → S x → V x}
    (hs : ∀ x, Function.Surjective (s x)) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    queryψ (fun x => fiberState (s x)) addr (fun c x o => C c x (o.map (s x))) C₀ *
        ((1 : Matrix Ctrl Ctrl ℂ) ⊗ₖ ((1 : Matrix Dev Dev ℂ) ⊗ₖ dbFiberIso s)) =
      ((1 : Matrix Ctrl Ctrl ℂ) ⊗ₖ ((1 : Matrix Dev Dev ℂ) ⊗ₖ dbFiberIso s)) *
        query addr C C₀ := by
  rw [query_eq_ψ, queryψ, queryψ]
  refine controlled_mul_one_kronecker _ _ _ fun c => ?_
  cases hc : addr c with
  | none =>
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | some x =>
    simp only
    exact atRegister_mul_one_kronecker_dbFiberIso s x
      (compressedQueryψ_fiberState_mul_fiberIso (hs x) (C c x))

/-- **The typed XOR query.** The typed XOR query of the fiber states with the answers
`enc x ∘ s x` and the uniform typed XOR query of `enc` are intertwined by the fiber isometry in
every register. -/
theorem typedXorQueryψ_fiberState_mul_dbFiberIso {wa : ℕ} {s : (x : X) → S x → V x}
    (hs : ∀ x, Function.Surjective (s x)) (enc : (x : X) → V x ↪ (Fin wa → Bool)) (R : Type*)
    [Fintype R] [DecidableEq R] (addr : Ctrl → Option X) :
    typedXorQueryψ (fun x => fiberState (s x)) (fun x => enc x ∘ s x) R addr *
        ((1 : Matrix Ctrl Ctrl ℂ) ⊗ₖ
          ((1 : Matrix ((Fin wa → Bool) × R) ((Fin wa → Bool) × R) ℂ) ⊗ₖ dbFiberIso s)) =
      ((1 : Matrix Ctrl Ctrl ℂ) ⊗ₖ
          ((1 : Matrix ((Fin wa → Bool) × R) ((Fin wa → Bool) × R) ℂ) ⊗ₖ dbFiberIso s)) *
        typedXorQuery R enc addr := by
  have h : (fun (_ : Ctrl) (x : X) => typedXorCtrlψ (enc x ∘ s x) R) =
      fun _ x o => typedXorCtrlψ (enc x) R (o.map (s x)) := by
    funext c x
    exact typedXorCtrlψ_comp _ _ R
  rw [typedXorQuery_eq_ψ, typedXorQueryψ, typedXorQueryψ, h]
  exact queryψ_fiberState_mul_dbFiberIso hs addr _ _

/-- **The read of register `x`** on the database: the read operator of the fiber state with the
answer `f ∘ s x`, placed on register `x` beside the scratch, and the uniform read of `f` are
intertwined by the fiber isometry in every register, the scratch untouched. -/
theorem atRegister_read_mul_dbFiberIso {wa : ℕ} {s : (x : X) → S x → V x}
    (hs : ∀ x, Function.Surjective (s x)) (x : X) (f : V x → (Fin wa → Bool)) :
    atRegister x (compressedQueryψ (fiberState (s x)) (typedScratchXorψ (f ∘ s x))) *
        ((1 : Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ) ⊗ₖ dbFiberIso s) =
      ((1 : Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ) ⊗ₖ dbFiberIso s) *
        atRegister x (compressedQuery (V x) (typedScratchXorψ f)) :=
  atRegister_mul_one_kronecker_dbFiberIso s x
    (compressedQueryψ_fiberState_read_mul_fiberIso (hs x) f)

end Database

end Cslib.Quantum.CompressedOracle
