/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout
public import CslibFrontier.Computability.Circuit.Quantum.QueryEnergy

/-!
# The compressed oracle for a general cell state

`Register.lean` builds one register of the compressed oracle [Zhandry2019] around the uniform
vector `plus V`: the compression step `F V = 1 - |⊥ - plus⟩⟨⊥ - plus|` swaps `|⊥⟩` and `|plus⟩`.
Nothing in the construction uses that `plus` is uniform, only that it is a unit vector with no
weight on `⊥`. This file states the construction for an arbitrary **cell state** `ψ` on
`Option V`, beside the uniform one, and bounds how far two cell states move it.

* **The compression step.** `Fψ ψ = 1 - |⊥ - ψ⟩⟨⊥ - ψ|`; the stack's `F V` is `Fψ (plus V)` by
  definition (`F_eq_Fψ_plus`). For a unit `ψ` with `ψ ⊥ = 0`, `⟨⊥ - ψ, ⊥ - ψ⟩ = 2`, so `Fψ ψ` is a
  self-adjoint involution, hence unitary (`Fψ_mem_unitaryGroup`).
* **The query.** `compressedQueryψ ψ C = (1 ⊗ Fψ ψ) C (1 ⊗ Fψ ψ)` on one register and
  `queryψ ψ addr C C₀` on the database, with a cell state `ψ x` per address; at `ψ = plus` they are
  `compressedQuery` and `query` by definition (`compressedQuery_eq_ψ`, `query_eq_ψ`).
* **Two cell states.** `‖Fψ ψ - Fψ ψ'‖ ≤ ‖ψ' - ψ‖ (‖⊥ - ψ‖ + ‖⊥ - ψ'‖)` (`normBound_Fψ_sub`), and
  `‖⊥ - ψ‖ = √2` for a unit `ψ` with `ψ ⊥ = 0` (`norm_bot_sub`). A compressed query with unitary
  controls moves by at most twice that (`normBound_compressedQueryψ_sub`), so by at most
  `4 √2 ‖ψ - ψ'‖` for unit cell states (`normBound_compressedQueryψ_sub_of_norm_le`); the whole
  address-controlled query moves by at most the largest register's bound, for every decoder
  (`normBound_queryψ_sub`), and placing an operator on wires keeps the bound
  (`normBound_embedOp_sub`).
* **The hybrid lemma's interface.** An operator-norm bound is the energy bound
  `Cslib.Quantum.SumSqBound` of a family indexed by `Unit` (`sumSqBound_unit_of_normBound`).
* **Isometries.** An isometry `J` intertwines `1 - |d⟩⟨d|` and `1 - |J d⟩⟨J d|`
  (`one_sub_vecMulVec_mul_isometry`).

## Main definitions

* `Cslib.Quantum.CompressedOracle.Fψ`: the compression step of a cell state.
* `Cslib.Quantum.CompressedOracle.compressedQueryψ`: the query on one register.
* `Cslib.Quantum.CompressedOracle.queryψ`: the address-controlled query on the database.

## Main results

* `Cslib.Quantum.CompressedOracle.F_eq_Fψ_plus`,
  `Cslib.Quantum.CompressedOracle.compressedQuery_eq_ψ`,
  `Cslib.Quantum.CompressedOracle.query_eq_ψ`: the uniform cell state is the stack's oracle.
* `Cslib.Quantum.CompressedOracle.Fψ_mem_unitaryGroup`,
  `Cslib.Quantum.CompressedOracle.compressedQueryψ_mem_unitaryGroup`,
  `Cslib.Quantum.CompressedOracle.queryψ_mem_unitaryGroup`: unitarity.
* `Cslib.Quantum.CompressedOracle.norm_plus`: the uniform cell state is a unit vector.
* `Cslib.Quantum.CompressedOracle.normBound_Fψ_sub`, `Cslib.Quantum.CompressedOracle.norm_bot_sub`,
  `Cslib.Quantum.CompressedOracle.normBound_Fψ_sub_of_norm_le`,
  `Cslib.Quantum.CompressedOracle.normBound_compressedQueryψ_sub`,
  `Cslib.Quantum.CompressedOracle.normBound_compressedQueryψ_sub_of_norm_le`,
  `Cslib.Quantum.CompressedOracle.normBound_queryψ_sub`,
  `Cslib.Quantum.CompressedOracle.normBound_embedOp_sub`: the bounds for two cell states.
* `Cslib.Quantum.CompressedOracle.sumSqBound_unit_of_normBound`: the bridge to the hybrid lemma.
* `Cslib.Quantum.CompressedOracle.one_sub_vecMulVec_mul_isometry`: isometries intertwine.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

/-! ### The compression step of a cell state -/

section Register

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The compression step for a cell state** `ψ` on `Option V`: `1 - |⊥ - ψ⟩⟨⊥ - ψ|`. For a unit
`ψ` with no weight on `⊥` it swaps `|⊥⟩` and `|ψ⟩`. -/
noncomputable def Fψ (ψ : EuclideanSpace ℂ (Option V)) : Matrix (Option V) (Option V) ℂ :=
  1 - vecMulVec (bot V - ψ).ofLp (star (bot V - ψ).ofLp)

/-- The stack's `F` is the compression step of the uniform cell state, by definition. -/
theorem F_eq_Fψ_plus : F V = Fψ (plus V) :=
  rfl

omit [DecidableEq V] in
/-- The uniform cell state is a unit vector. -/
theorem norm_plus [Nonempty V] : ‖plus V‖ = 1 := by
  have h : ‖plus V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, plus_none, norm_zero]
    simp only [plus_some, norm_amp_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [zero_pow two_ne_zero, zero_add,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [← Real.sqrt_sq (norm_nonneg (plus V)), h, Real.sqrt_one]

/-- `1 - |d⟩⟨d|` is an involution when `⟨d, d⟩ = 2`. -/
theorem one_sub_vecMulVec_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (h : star d ⬝ᵥ d = 2) :
    (1 - vecMulVec d (star d)) * (1 - vecMulVec d (star d)) = 1 := by
  have hP : vecMulVec d (star d) * vecMulVec d (star d) =
      vecMulVec d (star d) + vecMulVec d (star d) := by
    rw [vecMulVec_mul_vecMulVec, h]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply]
    ring
  simp only [sub_mul, mul_sub, one_mul, mul_one, hP]
  abel

/-- For a unit cell state with no weight on `⊥`, `⟨⊥ - ψ, ⊥ - ψ⟩ = 2`. -/
theorem star_dotProduct_bot_sub_self (ψ : EuclideanSpace ℂ (Option V)) (h0 : ψ.ofLp none = 0)
    (h1 : ‖ψ‖ = 1) : star (bot V - ψ).ofLp ⬝ᵥ (bot V - ψ).ofLp = 2 := by
  have hin : star (bot V - ψ).ofLp ⬝ᵥ (bot V - ψ).ofLp = ⟪bot V - ψ, bot V - ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hb : ⟪bot V, ψ⟫_ℂ = 0 := by
    rw [bot, EuclideanSpace.inner_single_left, h0, mul_zero]
  have hb' : ⟪ψ, bot V⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hb, map_zero]
  have hbn : ⟪bot V, bot V⟫_ℂ = 1 := by
    rw [bot, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  rw [hin, inner_sub_left, inner_sub_right, inner_sub_right, hb, hb', hbn, hψ]
  norm_num

omit [Fintype V] in
/-- `Fψ ψ` is self-adjoint. -/
theorem Fψ_conjTranspose (ψ : EuclideanSpace ℂ (Option V)) : (Fψ ψ)ᴴ = Fψ ψ := by
  rw [Fψ, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

/-- `Fψ ψ` is an involution for a unit cell state with no weight on `⊥`. -/
theorem Fψ_mul_self (ψ : EuclideanSpace ℂ (Option V)) (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) :
    Fψ ψ * Fψ ψ = 1 :=
  one_sub_vecMulVec_mul_self _ (star_dotProduct_bot_sub_self ψ h0 h1)

/-- **`Fψ ψ` is unitary** for a unit cell state with no weight on `⊥`. -/
theorem Fψ_mem_unitaryGroup (ψ : EuclideanSpace ℂ (Option V)) (h0 : ψ.ofLp none = 0)
    (h1 : ‖ψ‖ = 1) : Fψ ψ ∈ unitaryGroup (Option V) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Fψ_conjTranspose]
  exact Fψ_mul_self ψ h0 h1

/-- **Two compression steps**: `‖Fψ ψ - Fψ ψ'‖ ≤ ‖ψ' - ψ‖ (‖⊥ - ψ‖ + ‖⊥ - ψ'‖)`, which is
`2 √2 ‖ψ - ψ'‖` for unit cell states with no weight on `⊥` (`norm_bot_sub`). -/
theorem normBound_Fψ_sub (ψ ψ' : EuclideanSpace ℂ (Option V)) :
    NormBound (Fψ ψ - Fψ ψ')
      (‖ψ' - ψ‖ * ‖bot V - ψ‖ + ‖bot V - ψ'‖ * ‖ψ' - ψ‖) := by
  have h : Fψ ψ - Fψ ψ' =
      -(vecMulVec (ψ' - ψ).ofLp (star (bot V - ψ).ofLp) +
        vecMulVec (bot V - ψ').ofLp (star (ψ' - ψ).ofLp)) := by
    ext i j
    simp only [Fψ, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply,
      vecMulVec_apply, WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_sub]
    ring
  rw [h]
  exact ((normBound_vecMulVec _ _).add (normBound_vecMulVec _ _)).neg

/-- `‖⊥ - ψ‖ = √2` for a unit cell state with no weight on `⊥`. -/
theorem norm_bot_sub (ψ : EuclideanSpace ℂ (Option V)) (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) :
    ‖bot V - ψ‖ = Real.sqrt 2 := by
  have h := star_dotProduct_bot_sub_self ψ h0 h1
  have hin : star (bot V - ψ).ofLp ⬝ᵥ (bot V - ψ).ofLp = ⟪bot V - ψ, bot V - ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hin, inner_self_eq_norm_sq_to_K] at h
  have h3 : ‖bot V - ψ‖ ^ 2 = 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  rw [← h3, Real.sqrt_sq (norm_nonneg _)]

/-- **Two compression steps of unit cell states**: `‖Fψ ψ - Fψ ψ'‖ ≤ 2 √2 ε` when
`‖ψ - ψ'‖ ≤ ε`. -/
theorem normBound_Fψ_sub_of_norm_le {ψ ψ' : EuclideanSpace ℂ (Option V)} (h0 : ψ.ofLp none = 0)
    (h1 : ‖ψ‖ = 1) (h0' : ψ'.ofLp none = 0) (h1' : ‖ψ'‖ = 1) {ε : ℝ} (hε : ‖ψ - ψ'‖ ≤ ε) :
    NormBound (Fψ ψ - Fψ ψ') (2 * Real.sqrt 2 * ε) := by
  refine (normBound_Fψ_sub ψ ψ').mono ?_
  rw [norm_bot_sub ψ h0 h1, norm_bot_sub ψ' h0' h1', norm_sub_rev ψ' ψ]
  nlinarith [Real.sqrt_nonneg 2]

variable {Dev : Type*} [Fintype Dev] [DecidableEq Dev]

/-- **The compressed query for a cell state** `ψ`: `(1 ⊗ Fψ ψ) C (1 ⊗ Fψ ψ)` on `Dev × Option V`,
`compressedQuery` with `F` replaced by `Fψ ψ`. -/
noncomputable def compressedQueryψ (ψ : EuclideanSpace ℂ (Option V))
    (C : Option V → Matrix Dev Dev ℂ) : Matrix (Dev × Option V) (Dev × Option V) ℂ :=
  ((1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ ψ) * valueControlled V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ ψ)

/-- The stack's compressed query is the one of the uniform cell state, by definition. -/
theorem compressedQuery_eq_ψ (C : Option V → Matrix Dev Dev ℂ) :
    compressedQuery V C = compressedQueryψ (plus V) C :=
  rfl

theorem compressedQueryψ_mem_unitaryGroup {ψ : EuclideanSpace ℂ (Option V)}
    (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) {C : Option V → Matrix Dev Dev ℂ}
    (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    compressedQueryψ ψ C ∈ unitaryGroup (Dev × Option V) ℂ := by
  have hF : (1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ ψ ∈ unitaryGroup (Dev × Option V) ℂ :=
    kronecker_mem_unitary (one_mem _) (Fψ_mem_unitaryGroup ψ h0 h1)
  have hV : valueControlled V C ∈ unitaryGroup (Dev × Option V) ℂ := by
    rw [valueControlled_eq_submatrix]
    exact submatrix_equiv_mem_unitary.mpr (controlled_mem_unitaryGroup hC)
  exact mul_mem (mul_mem hF hV) hF

omit [Fintype V] [DecidableEq V] [Fintype Dev] in
theorem one_kronecker_sub (A B : Matrix (Option V) (Option V) ℂ) :
    (1 : Matrix Dev Dev ℂ) ⊗ₖ (A - B) =
      (1 : Matrix Dev Dev ℂ) ⊗ₖ A - (1 : Matrix Dev Dev ℂ) ⊗ₖ B := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub]

/-- **Two compressed queries** with the same unitary controls differ by at most twice the
difference of their compression steps. -/
theorem normBound_compressedQueryψ_sub {ψ ψ' : EuclideanSpace ℂ (Option V)}
    {C : Option V → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) {ε : ℝ}
    (hF : NormBound (Fψ ψ - Fψ ψ') ε) (hA : NormBound (Fψ ψ) 1) (hB : NormBound (Fψ ψ') 1) :
    NormBound (compressedQueryψ ψ C - compressedQueryψ ψ' C) (2 * ε) := by
  have h : compressedQueryψ ψ C - compressedQueryψ ψ' C =
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ (Fψ ψ - Fψ ψ')) * valueControlled V C *
          ((1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ ψ) +
        ((1 : Matrix Dev Dev ℂ) ⊗ₖ Fψ ψ') * valueControlled V C *
          ((1 : Matrix Dev Dev ℂ) ⊗ₖ (Fψ ψ - Fψ ψ')) := by
    simp only [compressedQueryψ, one_kronecker_sub, sub_mul, mul_sub]
    abel
  rw [h]
  have := ((((hF.one_kronecker (κ := Dev)).mul (normBound_valueControlled hC)).mul
    (hA.one_kronecker (κ := Dev))).add
    (((hB.one_kronecker (κ := Dev)).mul (normBound_valueControlled hC)).mul
      (hF.one_kronecker (κ := Dev))))
  convert this using 1
  ring

/-- **Two compressed queries of unit cell states**: `4 √2 ε` when `‖ψ - ψ'‖ ≤ ε`, for every family
of unitary controls. -/
theorem normBound_compressedQueryψ_sub_of_norm_le {ψ ψ' : EuclideanSpace ℂ (Option V)}
    (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) (h0' : ψ'.ofLp none = 0) (h1' : ‖ψ'‖ = 1) {ε : ℝ}
    (hε : ‖ψ - ψ'‖ ≤ ε) {C : Option V → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    NormBound (compressedQueryψ ψ C - compressedQueryψ ψ' C) (4 * Real.sqrt 2 * ε) := by
  have h := normBound_compressedQueryψ_sub hC (normBound_Fψ_sub_of_norm_le h0 h1 h0' h1' hε)
    (normBound_of_mem_unitaryGroup (Fψ_mem_unitaryGroup ψ h0 h1))
    (normBound_of_mem_unitaryGroup (Fψ_mem_unitaryGroup ψ' h0' h1'))
  convert h using 1
  ring

end Register

/-! ### The bridge to the hybrid lemma, and isometries -/

/-- **The hybrid lemma's interface.** An operator-norm bound is the energy bound of the family
indexed by `Unit`. -/
theorem sumSqBound_unit_of_normBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c : ℝ} (h : NormBound A c) :
    Cslib.Quantum.SumSqBound (fun _ : Unit => A) c := fun v => by
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact h.norm_sq_le v

/-- **Isometries intertwine.** An isometry `J` of value registers (`Jᴴ J = 1`) intertwines the
reflections `1 - |d⟩⟨d|` and `1 - |J d⟩⟨J d|`. With `J ⊥ = ⊥` this is `Fψ (J ψ) J = J Fψ ψ`. -/
theorem one_sub_vecMulVec_mul_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (J : Matrix κ ι ℂ) (hJ : Jᴴ * J = 1) (d : ι → ℂ) :
    (1 - vecMulVec (J *ᵥ d) (star (J *ᵥ d))) * J = J * (1 - vecMulVec d (star d)) := by
  have hv : vecMulVec (J *ᵥ d) (star (J *ᵥ d)) = J * vecMulVec d (star d) * Jᴴ := by
    ext i j
    simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Pi.star_apply,
      conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hv, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_assoc (J * vecMulVec d (star d)) Jᴴ J, hJ, Matrix.mul_one]

/-! ### The address-controlled query -/

section Query

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev] {Ctrl : Type*}
  [DecidableEq Ctrl]

/-- **The compressed-oracle query for a cell state per address**: `query` with the cell state
`ψ x` in place of `plus (V x)` on register `x`. -/
noncomputable def queryψ (ψ : (x : X) → EuclideanSpace ℂ (Option (V x))) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ :=
  controlled fun c => match addr c with
    | some x => atRegister x (compressedQueryψ (ψ x) (C c x))
    | none => C₀ c ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)

/-- The stack's query is the one of the uniform cell states, by definition. -/
theorem query_eq_ψ (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    query addr C C₀ = queryψ (fun x => plus (V x)) addr C C₀ :=
  rfl

theorem queryψ_mem_unitaryGroup [Fintype Ctrl] {ψ : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, C₀ c ∈ unitaryGroup Dev ℂ) :
    queryψ ψ addr C C₀ ∈ unitaryGroup (Ctrl × (Dev × Database V)) ℂ := by
  unfold queryψ
  refine controlled_mem_unitaryGroup fun c => ?_
  split
  · next x _ =>
    unfold atRegister
    exact submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (compressedQueryψ_mem_unitaryGroup (h0 x) (h1 x) (hC c x))
        (one_mem _))
  · exact kronecker_mem_unitary (hC₀ c) (one_mem _)

/-- **Two address-controlled queries.** If every register's compressed queries differ by at most
`ε`, the whole controlled queries differ by at most `ε`, whatever the decoder. -/
theorem normBound_queryψ_sub [Fintype Ctrl] {ψ ψ' : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (addr : Ctrl → Option X) (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ)
    (C₀ : Ctrl → Matrix Dev Dev ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c x, NormBound (compressedQueryψ (ψ x) (C c x) - compressedQueryψ (ψ' x) (C c x)) ε) :
    NormBound (queryψ ψ addr C C₀ - queryψ ψ' addr C C₀) ε := by
  rw [queryψ, queryψ, controlled_sub_controlled]
  refine normBound_controlled fun c => ?_
  cases hc : addr c with
  | none => simpa using normBound_zero hε
  | some x =>
    simp only
    rw [← atRegister_sub]
    exact normBound_atRegister (h c x)

end Query

/-! ### Placement on wires -/

/-- **Placement on wires keeps the bound.** Two operators embedded on the range of `e`, the
identity elsewhere, differ by the embedded difference, zero elsewhere. -/
theorem normBound_embedOp_sub {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W]
    [DecidableEq W] (e : A ↪ W) {M M' : Matrix A A ℂ} {ε : ℝ} (h : NormBound (M - M') ε)
    (hε : 0 ≤ ε) : NormBound (embedOp e M - embedOp e M') ε := by
  rw [embedOp, embedOp, blockEmbed_sub, sub_self]
  exact normBound_blockEmbed h (normBound_zero hε) hε

end Cslib.Quantum.CompressedOracle
