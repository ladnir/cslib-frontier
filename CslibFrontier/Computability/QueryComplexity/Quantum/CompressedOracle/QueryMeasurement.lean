/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.FirstHit

/-!
# Interchanging a compressed query and a first-hit measurement

For each address `x`, mark a set of values `Rx x`. We bound the difference between
querying and then measuring the first marked cell, and performing those operations
in the reverse order. The estimate depends on the largest marked fraction at any address.
We give a coherent measurement bound and a sum of squared norms over classical outcomes.

This is a finite, address-dependent version of the commutator argument of Don et al.
[DonFehrMajenzSchaffner2022, Section 3].
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

/-! ### Theorem 3.1 -/

section Theorem

variable {X : Type*} [Fintype X] [LinearOrder X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- **DFMS Lemma 3.3 (b), on the database**: the query `O^x` on register `x` satisfies
`‖[O^x, Π x] φ‖ ≤ 2 √(2 |Rx x| / |V x|) ‖φ‖`. -/
theorem normBound_commutator_atRegister_hitProj (Rx : (x : X) → Finset (V x)) (x : X)
    {C : Option (V x) → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    NormBound (atRegister x (compressedQuery (V x) C) * hitProj (dbHit Rx) x -
        hitProj (dbHit Rx) x * atRegister x (compressedQuery (V x) C))
      (2 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) := by
  rw [hitProj_dbHit, ← atRegister_mul, ← atRegister_mul, ← atRegister_sub]
  exact normBound_atRegister (normBound_commutator_compressedQuery_valueProj hC (Rx x))

omit [∀ x, Nonempty (V x)] in
/-- An operator on register `x` commutes with the hit projector of every other address. -/
theorem atRegister_mul_hitProj (Rx : (x : X) → Finset (V x)) (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) (ξ : X) (hξ : ξ ≠ x) :
    atRegister x M * hitProj (dbHit Rx) ξ = hitProj (dbHit Rx) ξ * atRegister x M :=
  atRegister_mul_diagonal x M fun _ _ hij => if_congr (dbHit_congr Rx (hij ξ hξ)) rfl rfl

omit [∀ x, Nonempty (V x)] in
/-- An operator on register `x` commutes with the projector onto *no hit off `x`*. -/
theorem atRegister_mul_noHitOffProj (Rx : (x : X) → Finset (V x)) (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    atRegister x M * noHitOffProj (dbHit Rx) x = noHitOffProj (dbHit Rx) x * atRegister x M :=
  atRegister_mul_diagonal x M fun _ _ hij =>
    if_congr (forall_congr' fun ξ => imp_congr_right fun hξ =>
      not_congr (dbHit_congr Rx (hij ξ hξ))) rfl rfl

/-- **DFMS Lemma 3.3 (c)**: the query `O^x` on register `x` satisfies
`‖[O^x, Σ none] φ‖ ≤ 2 √(2 |Rx x| / |V x|) ‖φ‖`, for `Σ none` the projector onto *no hit*. -/
theorem normBound_commutator_atRegister_noHitProj (Rx : (x : X) → Finset (V x)) (x : X)
    {C : Option (V x) → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    NormBound (atRegister x (compressedQuery (V x) C) * noHitProj (dbHit Rx) -
        noHitProj (dbHit Rx) * atRegister x (compressedQuery (V x) C))
      (2 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) :=
  normBound_commutator_noHitProj _ _ x (atRegister_mul_noHitOffProj Rx x _)
    (normBound_commutator_atRegister_hitProj Rx x hC)

/-- **Theorem 3.1 for one address**: the query `O^x` on register `x` satisfies
`‖[O^x ⊗ 1, M] φ‖ ≤ 8 √(2 |Rx x| / |V x|) ‖φ‖`, by Lemma 3.4 with Lemma 3.3 (b) and (c). -/
theorem normBound_commutator_atRegister_purifiedMeas (Rx : (x : X) → Finset (V x)) (x : X)
    {C : Option (V x) → Matrix Dev Dev ℂ} (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) :
    NormBound ((atRegister x (compressedQuery (V x) C) ⊗ₖ (1 : Matrix P P ℂ)) *
        purifiedMeas (dbHit Rx) U -
        purifiedMeas (dbHit Rx) U * (atRegister x (compressedQuery (V x) C) ⊗ₖ
          (1 : Matrix P P ℂ)))
      (8 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) :=
  (normBound_commutator_purifiedMeas _ x (atRegister_mul_hitProj Rx x _) U hU
    (normBound_commutator_atRegister_hitProj Rx x hC)
    (normBound_commutator_atRegister_noHitProj Rx x hC)).mono (le_of_eq (by ring))

omit [∀ x, Nonempty (V x)] in
/-- An operator on the output wires alone commutes with the purified measurement. -/
theorem commutator_kronecker_one_purifiedMeas_eq_zero (Rx : (x : X) → Finset (V x))
    (D : Matrix Dev Dev ℂ) (U : Option X → Matrix P P ℂ) :
    ((D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) ⊗ₖ (1 : Matrix P P ℂ)) *
        purifiedMeas (dbHit Rx) U -
      purifiedMeas (dbHit Rx) U *
        ((D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) ⊗ₖ (1 : Matrix P P ℂ)) = 0 := by
  rw [commutator_purifiedMeas_eq_sum]
  refine sum_eq_zero fun ξ _ => ?_
  have hc : (D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) * outcomeProj (dbHit Rx) ξ =
      outcomeProj (dbHit Rx) ξ * (D ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) := by
    rw [outcomeProj_eq]
    refine mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j hij => ?_
    have h2 : i.2 = j.2 := by
      by_contra hne
      rw [kronecker_apply, Matrix.one_apply_ne hne, mul_zero] at hij
      exact hij rfl
    rw [firstHit_congr fun ξ => dbHit_congr Rx (congrFun h2 ξ)]
  rw [hc, sub_self, zero_kronecker]

variable {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- **DFMS Theorem 3.1**, operator form. If `√(2 |Rx x| / |V x|) ≤ ε` for every address `x`, the
compressed-oracle query almost commutes with the purified first-hit measurement of the relation:
`‖[O ⊗ 1, M] φ‖ ≤ 8 ε ‖φ‖`. -/
theorem normBound_commutator_query_purifiedMeas (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (Rx : (x : X) → Finset (V x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, Real.sqrt (2 * (Rx x).card / Fintype.card (V x)) ≤ ε)
    (U : Option X → Matrix P P ℂ) (hU : ∀ ξ, U ξ ∈ unitaryGroup P ℂ) :
    NormBound ((query addr C C₀ ⊗ₖ (1 : Matrix P P ℂ)) * purifiedMeas (queryHit Rx) U -
      purifiedMeas (queryHit Rx) U * (query addr C C₀ ⊗ₖ (1 : Matrix P P ℂ))) (8 * ε) := by
  refine normBound_commutator_controlled_purifiedMeas (hit := dbHit Rx)
    (fun _ _ _ => Iff.rfl) _ U fun c => ?_
  split
  · next x _ =>
    refine (normBound_commutator_atRegister_purifiedMeas Rx x (hC c x) U hU).mono ?_
    linarith [hε x]
  · rw [commutator_kronecker_one_purifiedMeas_eq_zero]
    exact normBound_zero (by linarith)

/-- **DFMS Theorem 3.1**, sum-of-squares form, with no purifying register: if
`√(2 |Rx x| / |V x|) ≤ ε` for every address `x`, then
`∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (8 ε)² ‖φ‖²`, the sum over the outcomes of the first-hit measurement. -/
theorem sum_norm_sq_commutator_query_outcomeProj_le (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (Rx : (x : X) → Finset (V x)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, Real.sqrt (2 * (Rx x).card / Fintype.card (V x)) ≤ ε)
    (φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))) :
    ∑ ξ, ‖(query addr C C₀ * outcomeProj (queryHit Rx) ξ -
      outcomeProj (queryHit Rx) ξ * query addr C C₀).toEuclideanLin φ‖ ^ 2 ≤
      (8 * ε) ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_commutator_outcomeProj_le_of_normBound _ swapNone none
    (by
      simp only [swapNone_toEuclideanLin_single]
      exact EuclideanSpace.orthonormal_single)
    (normBound_commutator_query_purifiedMeas addr hC C₀ Rx hε0 hε swapNone
      swapNone_mem_unitaryGroup) φ

end Theorem

end Cslib.Quantum.CompressedOracle
