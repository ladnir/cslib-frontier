/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Register

/-!
# The compressed-oracle database

The database of the compressed oracle [Zhandry2019], in the variant of
[Don, Fehr, Majenz, Schaffner, §2.2 and §3][DonFehrMajenzSchaffner2022].
The overview below includes the global commutator bound (Theorem 3.1), proved in
`QueryMeasurement.lean`.

Addresses form a finite linear order `X`, and the register of the address `x` has the basis
`Option (V x)`, with `none` the empty symbol `⊥`. The database basis is
`Database V = (x : X) → Option (V x)`. An adversary's output wires form the register `Dev`.

* `atRegister x M` places an operator `M` on `Dev × Option (V x)` on `Dev × Database V`, as `M ⊗ 1`
  on the other registers. The reindexing splits register `x` off with `Equiv.piSplitAt`. It acts
  jointly on the output wires and register `x`; when `M = 1 ⊗ M'` leaves the wires alone, it is
  the operator `Cslib.Quantum.TableRegister.onRegister x M'` on the database as a table of the
  registers `Option (V x)` (`atRegister_one_kronecker`). Against a value projector of register `x`
  that depends on the other registers, the commutator of `atRegister x M` is bounded register by
  register, by Corollary 2.2 (`normBound_commutator_atRegister_diagonal`).
* **The query.** A query is controlled by a register `Ctrl`, decoded to an address by
  `addr : Ctrl → Option X` (`none` for a string that codes no address). On the control `c` with
  `addr c = some x` it applies the compressed-oracle query `(1 ⊗ F) C (1 ⊗ F)` of register `x`,
  and on a control with `addr c = none` an operator `C₀ c ⊗ 1` on the output wires alone. This is
  `O_{XYD}` of the paper's eq. (7), with the CNOT replaced by any controlled unitary `C c x`.
* **The relation.** A relation `Rx : (x : X) → Finset (V x)` gives the hit predicate
  `dbHit Rx x b`: register `x` of `b` holds a value in `Rx x`. Its first-hit measurement and the
  purification of it are those of `FirstHit.lean`. The query is a contraction
  (`normBound_query`).
* **Lemma 3.3 (c).** `‖[O^x, Σ none]‖ ≤ 2 √(2 |Rx x| / |V x|)`, for `O^x` the query on register
  `x`: the projector onto *no hit* is `(1 - Π x)` times the projector onto *no hit off `x`*, and
  the query commutes with the latter.
* **Theorem 3.1.** If `√(2 |Rx x| / |V x|) ≤ ε` for every `x`, then the query almost commutes with
  the purified first-hit measurement: `‖[O ⊗ 1, M]‖ ≤ 8 ε`. The query is controlled by `Ctrl`, and
  the measurement does not touch `Ctrl`, so Corollary 2.2 reduces the claim to one control; on a
  control with an address `x` it is Lemma 3.4 with `a = b = 2 √(2 |Rx x| / |V x|)` from
  Lemma 3.3 (b) and (c), and on a control with no address the commutator is zero.
  The sum-of-squares form `∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (8 ε)² ‖φ‖²` needs no purifying register.
* **The initial database.** `F` on every register maps the uniform superposition of `V`-valued
  tables (embedded by `some`) to the empty database `|⊥ … ⊥⟩`: the link to the purified oracle.

A *classical read* at `x` is the query with the control register set to a string `c` with
`addr c = some x` and the output register in a fixed basis state, followed by a measurement of the
output in the computational basis. Its unitary part is the query itself, so the bounds here apply
to it unchanged.

## Main definitions

* `Cslib.Quantum.CompressedOracle.Database`: the database basis `(x : X) → Option (V x)`.
* `Cslib.Quantum.CompressedOracle.atRegister`: an operator on one register, placed on the database.
* `Cslib.Quantum.CompressedOracle.query`: the compressed-oracle query `O_{XYD}`.
* `Cslib.Quantum.CompressedOracle.dbHit`, `Cslib.Quantum.CompressedOracle.queryHit`: the hit
  predicate of a relation, on `Dev × Database V` and on `Ctrl × (Dev × Database V)`.
* `Cslib.Quantum.CompressedOracle.initDB`, `Cslib.Quantum.CompressedOracle.uniformTable`,
  `Cslib.Quantum.CompressedOracle.FAll`: the empty database, the uniform superposition of tables
  and `F^{⊗X}`.

## Main results

* `Cslib.Quantum.CompressedOracle.normBound_atRegister`,
  `Cslib.Quantum.CompressedOracle.atRegister_mul`,
  `Cslib.Quantum.CompressedOracle.atRegister_mul_diagonal`: `atRegister` keeps bounds, multiplies,
  and commutes with the diagonal matrices that depend only on the other registers.
* `Cslib.Quantum.CompressedOracle.atRegister_one_kronecker`: the bridge to
  `Cslib.Quantum.TableRegister.onRegister`.
* `Cslib.Quantum.CompressedOracle.normBound_commutator_atRegister_diagonal`: an operator on
  register `x` against a value projector of register `x` that depends on the other registers.
* `Cslib.Quantum.CompressedOracle.normBound_query`: the query is a contraction.
* `Cslib.Quantum.CompressedOracle.normBound_commutator_atRegister_hitProj`: Lemma 3.3 (b) on the
  database.
* `Cslib.Quantum.CompressedOracle.normBound_commutator_atRegister_noHitProj`: Lemma 3.3 (c).
* `Cslib.Quantum.CompressedOracle.normBound_commutator_query_purifiedMeas`: **Theorem 3.1**.
* `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_query_outcomeProj_le`: Theorem 3.1, in
  the sum-of-squares form.
* `Cslib.Quantum.CompressedOracle.FAll_uniformTable`: `F^{⊗X}` maps the uniform superposition of
  tables to the empty database.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open Cslib.Crypto.QROM (uniformSome localDecomp_uniformSome)
open scoped Kronecker InnerProductSpace

/-! ### The database and the query -/

section Database

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, DecidableEq (V x)]
  {Dev : Type*}

variable (V) in
/-- The database basis: register `x` holds `none` (the empty symbol `⊥`) or a value `some v`. -/
abbrev Database := (x : X) → Option (V x)

variable (Dev) in
/-- Split register `x` off: `Dev × Database V ≃ (Dev × Option (V x)) × (the other registers)`. -/
def splitAt (x : X) :
    Dev × Database V ≃ (Dev × Option (V x)) × ((y : {y // y ≠ x}) → Option (V y)) :=
  ((Equiv.refl Dev).prodCongr (Equiv.piSplitAt x fun y => Option (V y))).trans
    (Equiv.prodAssoc Dev (Option (V x)) _).symm

omit [Fintype X] [∀ x, DecidableEq (V x)] in
@[simp] theorem splitAt_apply (x : X) (i : Dev × Database V) :
    splitAt Dev x i = ((i.1, i.2 x), fun y : {y // y ≠ x} => i.2 y) :=
  rfl

/-- The operator `M` on `Dev × Option (V x)`, placed on `Dev × Database V` as `M ⊗ 1` on the other
registers. -/
def atRegister (x : X) (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    Matrix (Dev × Database V) (Dev × Database V) ℂ :=
  (M ⊗ₖ (1 : Matrix ((y : {y // y ≠ x}) → Option (V y)) ((y : {y // y ≠ x}) → Option (V y)) ℂ)
    ).submatrix (splitAt Dev x) (splitAt Dev x)

theorem atRegister_apply (x : X) (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ)
    (i j : Dev × Database V) :
    atRegister x M i j =
      if ∀ y, y ≠ x → i.2 y = j.2 y then M (i.1, i.2 x) (j.1, j.2 x) else 0 := by
  simp only [atRegister, submatrix_apply, splitAt_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ∀ y, y ≠ x → i.2 y = j.2 y
  · have he : (fun y : {y // y ≠ x} => i.2 y) = fun y : {y // y ≠ x} => j.2 y :=
      funext fun y => h y.val y.property
    rw [ite_eq_left he, ite_eq_left h, mul_one]
  · have he : (fun y : {y // y ≠ x} => i.2 y) ≠ fun y : {y // y ≠ x} => j.2 y :=
      fun he => h fun y hy => congrFun he ⟨y, hy⟩
    rw [ite_eq_right he, ite_eq_right h, mul_zero]

/-- `atRegister` keeps a bound. -/
theorem normBound_atRegister [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] {x : X}
    {M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ} {c : ℝ} (h : NormBound M c) :
    NormBound (atRegister x M) c :=
  h.kronecker_one.submatrix _

/-- `atRegister` multiplies. -/
theorem atRegister_mul [∀ x, Fintype (V x)] [Fintype Dev] (x : X)
    (M N : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    atRegister x (M * N) = atRegister x M * atRegister x N := by
  rw [atRegister, atRegister, atRegister, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

theorem atRegister_sub (x : X) (M N : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    atRegister x (M - N) = atRegister x M - atRegister x N := by
  ext i j
  simp only [atRegister_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem atRegister_one [DecidableEq Dev] (x : X) :
    atRegister x (1 : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) = 1 := by
  rw [atRegister, one_kronecker_one, submatrix_one_equiv]

/-- **The bridge to the table register**: an operator `1 ⊗ M` on `Dev × Option (V x)` that does not
touch the device is `Cslib.Quantum.TableRegister.onRegister x M`, for the registers
`W x = Option (V x)` of the database. -/
theorem atRegister_one_kronecker [DecidableEq Dev] (x : X)
    (M : Matrix (Option (V x)) (Option (V x)) ℂ) :
    atRegister x ((1 : Matrix Dev Dev ℂ) ⊗ₖ M) =
      TableRegister.onRegister (W := fun x => Option (V x)) x M := by
  ext i j
  rw [atRegister_apply]
  simp only [TableRegister.onRegister, kroneckerMap_apply, TableRegister.tableOp_apply,
    Function.update_eq_iff, true_and]
  split_ifs <;> simp

/-- A diagonal operator on one register is diagonal on the database. -/
theorem atRegister_diagonal [DecidableEq Dev] (x : X) (f : Dev × Option (V x) → ℂ) :
    atRegister x (diagonal f) = diagonal fun i : Dev × Database V => f (i.1, i.2 x) := by
  rw [atRegister, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext i
  simp

/-- `atRegister x M` commutes with every diagonal matrix that depends only on the registers other
than `x`. -/
theorem atRegister_mul_diagonal [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) {d : Dev × Database V → ℂ}
    (hd : ∀ i j : Dev × Database V, (∀ y, y ≠ x → i.2 y = j.2 y) → d i = d j) :
    atRegister x M * diagonal d = diagonal d * atRegister x M :=
  mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j h => hd i j (by
    by_contra hn
    rw [atRegister_apply, ite_eq_right hn] at h
    exact h rfl)

/-- **The compressed-oracle query** `O_{XYD}` of the paper's eq. (7), on
`Ctrl × (Dev × Database V)`. The control `c` is decoded to an address by `addr`. On an address `x`
it applies `(1 ⊗ F) C (1 ⊗ F)` to the output wires and register `x`, with `C c x o` the unitary that
the value `o` of register `x` applies to the output wires; on a control with no address it applies
`C₀ c` to the output wires alone. -/
noncomputable def query [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] {Ctrl : Type*}
    [DecidableEq Ctrl]
    (addr : Ctrl → Option X) (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ)
    (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ :=
  controlled fun c => match addr c with
    | some x => atRegister x (compressedQuery (V x) (C c x))
    | none => C₀ c ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)

/-- The database component of a controlled query basis state, in either the abstract or wire
representation. -/
abbrev queryDatabase {Ctrl Dev Db : Type*} (b : Ctrl × (Dev × Db)) : Db :=
  let (_, _, database) := b
  database

/-- The device component of a controlled query basis state, beside its control and database. -/
abbrev queryDevice {Ctrl Dev Db : Type*} (b : Ctrl × (Dev × Db)) : Dev :=
  let (_, device, _) := b
  device

/-- The hit predicate of a relation `Rx` on `Dev × Database V`: register `x` holds a value in
`Rx x`. -/
def dbHit (Rx : (x : X) → Finset (V x)) (x : X) (b : Dev × Database V) : Prop :=
  ∃ v ∈ Rx x, b.2 x = some v

instance (Rx : (x : X) → Finset (V x)) (x : X) (b : Dev × Database V) :
    Decidable (dbHit Rx x b) :=
  inferInstanceAs (Decidable (∃ v ∈ Rx x, b.2 x = some v))

/-- The hit predicate of a relation `Rx` on `Ctrl × (Dev × Database V)`: register `x` holds a value
in `Rx x`. -/
def queryHit {Ctrl : Type*} (Rx : (x : X) → Finset (V x)) (x : X)
    (b : Ctrl × (Dev × Database V)) : Prop :=
  ∃ v ∈ Rx x, queryDatabase b x = some v

instance {Ctrl : Type*} (Rx : (x : X) → Finset (V x)) (x : X) (b : Ctrl × (Dev × Database V)) :
    Decidable (queryHit Rx x b) :=
  inferInstanceAs (Decidable (∃ v ∈ Rx x, queryDatabase b x = some v))

omit [Fintype X] [DecidableEq X] [∀ x, DecidableEq (V x)] in
theorem dbHit_congr (Rx : (x : X) → Finset (V x)) {x : X} {i j : Dev × Database V}
    (h : i.2 x = j.2 x) : dbHit Rx x i ↔ dbHit Rx x j := by
  unfold dbHit
  rw [h]

/-- The hit projector of `x` is the value projector of register `x`. -/
theorem hitProj_dbHit [DecidableEq Dev] (Rx : (x : X) → Finset (V x)) (x : X) :
    hitProj (dbHit (Dev := Dev) Rx) x =
      atRegister x ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj (Rx x)) := by
  rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal, atRegister_diagonal, hitProj]
  congr 1
  funext i
  rcases hi : i.2 x with _ | v
  · simp [dbHit, hi]
  · simp [dbHit, hi]

end Database

/-! ### An operator on one register against a value projector that depends on the others -/

section Block

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- Split register `x` off, with the other registers first. -/
private def splitOff (x : X) :
    Dev × Database V ≃ ((y : {y // y ≠ x}) → Option (V y)) × (Dev × Option (V x)) :=
  (splitAt Dev x).trans (Equiv.prodComm _ _)

omit [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] in
private theorem atRegister_eq_controlled (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ) :
    atRegister x M = (controlled fun _ : ((y : {y // y ≠ x}) → Option (V y)) => M).submatrix
      (splitOff x) (splitOff x) := by
  ext i j
  rw [atRegister_apply]
  simp only [submatrix_apply, controlled_apply, splitOff, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, splitAt_apply]
  exact if_congr ⟨fun h => funext fun y => h y y.property, fun h y hy => congrFun h ⟨y, hy⟩⟩
    rfl rfl

omit [∀ x, Fintype (V x)] [Fintype Dev] in
private theorem diagonal_eq_controlled (x : X)
    (S : ((y : {y // y ≠ x}) → Option (V y)) → Finset (V x)) :
    (diagonal fun i : Dev × Database V =>
        (i.2 x).elim 0 fun v => if v ∈ S (fun y => i.2 y) then 1 else 0) =
      (controlled fun r => (1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj (S r)).submatrix
        (splitOff x) (splitOff x) := by
  have h1 : (fun r => (1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj (S r)) =
      fun r => diagonal fun p : Dev × Option (V x) =>
        p.2.elim 0 fun v => if v ∈ S r then 1 else 0 := by
    funext r
    rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [one_mul]
  rw [h1, controlled_diagonal, submatrix_diagonal_equiv]
  rfl

/-- **An operator on register `x` against a value projector of register `x` that depends on the
other registers.** Let `Pₓ` be the diagonal projector onto the basis states whose register `x`
holds a value in `S r`, for `r` the values of the other registers. If
`‖[M, 1 ⊗ Π (S r)] φ‖ ≤ c ‖φ‖` for every `r`, then `‖[atRegister x M, Pₓ] φ‖ ≤ c ‖φ‖`, by
Corollary 2.2. -/
theorem normBound_commutator_atRegister_diagonal (x : X)
    (M : Matrix (Dev × Option (V x)) (Dev × Option (V x)) ℂ)
    (S : ((y : {y // y ≠ x}) → Option (V y)) → Finset (V x)) {c : ℝ}
    (h : ∀ r, NormBound (M * ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj (S r)) -
      ((1 : Matrix Dev Dev ℂ) ⊗ₖ valueProj (S r)) * M) c) :
    NormBound (atRegister x M * (diagonal fun i : Dev × Database V =>
        (i.2 x).elim 0 fun v => if v ∈ S (fun y => i.2 y) then 1 else 0) -
      (diagonal fun i : Dev × Database V =>
        (i.2 x).elim 0 fun v => if v ∈ S (fun y => i.2 y) then 1 else 0) * atRegister x M) c := by
  have hsub (A B : Matrix (((y : {y // y ≠ x}) → Option (V y)) × (Dev × Option (V x)))
      (((y : {y // y ≠ x}) → Option (V y)) × (Dev × Option (V x))) ℂ) :
      A.submatrix (splitOff x) (splitOff x) - B.submatrix (splitOff x) (splitOff x) =
        (A - B).submatrix (splitOff (Dev := Dev) x) (splitOff x) :=
    rfl
  rw [atRegister_eq_controlled, diagonal_eq_controlled, submatrix_mul_equiv, submatrix_mul_equiv,
    hsub, controlled_mul_controlled, controlled_mul_controlled, controlled_sub_controlled]
  exact (normBound_controlled h).submatrix _

/-- The query is a contraction, if every `C c x o` is unitary and every `C₀ c` a contraction. -/
theorem normBound_query [∀ x, Nonempty (V x)] (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, NormBound (C₀ c) 1) :
    NormBound (query (V := V) addr C C₀) 1 := by
  unfold query
  refine normBound_controlled fun c => ?_
  split
  · next x _ =>
    refine normBound_atRegister ?_
    have hF : NormBound ((1 : Matrix Dev Dev ℂ) ⊗ₖ F (V x)) 1 :=
      (normBound_of_mem_unitaryGroup F_mem_unitaryGroup).one_kronecker
    have h := (hF.mul (normBound_valueControlled (hC c x))).mul hF
    rw [mul_one, mul_one] at h
    exact h
  · exact (hC₀ c).kronecker_one

end Block

/-! ### The initial database -/

section Init

variable {X : Type*} [Fintype X] [DecidableEq X] (V : X → Type*) [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)]

/-- The empty database `|⊥ … ⊥⟩`. -/
noncomputable def initDB : EuclideanSpace ℂ (Database V) :=
  EuclideanSpace.single (fun _ => none) 1

/-- The uniform superposition of the `V`-valued tables, embedded by `some`:
`∏ x, |plus⟩` with `|plus⟩ = |V x|^{-1/2} ∑ v, |some v⟩`. -/
noncomputable def uniformTable : EuclideanSpace ℂ (Database V) :=
  WithLp.toLp 2 fun b => ∏ x, (uniformSome (V x)).ofLp (b x)

/-- `F^{⊗X}`: the unitary `F` on every register. -/
noncomputable def FAll : Matrix (Database V) (Database V) ℂ :=
  Matrix.of fun b b' => ∏ x, F (V x) (b x) (b' x)

/-- `F^{⊗X}` maps the uniform superposition of tables to the empty database. This links the
compressed oracle to the purified oracle, whose table register starts uniform. -/
theorem FAll_uniformTable [∀ x, Nonempty (V x)] :
    (FAll V).toEuclideanLin (uniformTable V) = initDB V := by
  have hx (x : X) (o : Option (V x)) :
      ∑ o', F (V x) o o' * (uniformSome (V x)).ofLp o' = (ket (none : Option (V x))).ofLp o := by
    have hx := (F_toEuclideanLin (uniformSome (V x))).trans (localDecomp_uniformSome (V x))
    have h := congrArg (fun v => v.ofLp o) hx
    simpa [Matrix.toLpLin_apply, mulVec, dotProduct] using h
  ext b
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, FAll, uniformTable,
    Matrix.of_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x o' => F (V x) (b x) o' * (uniformSome (V x)).ofLp o')]
  simp only [hx, ket, initDB, PiLp.single_apply]
  rw [Fintype.prod_boole]
  exact if_congr funext_iff.symm rfl rfl

end Init

/-! ### Sparsity in the compressed basis -/

section Sparse

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- The number of non-empty registers of a database. -/
def dbSize (D : Database V) : ℕ :=
  (univ.filter fun x => D x ≠ none).card

/-- A vector on `Ctrl × (Dev × Database V)` is **`k`-sparse** when it vanishes on the basis states
whose database has more than `k` non-empty registers. This is sparsity in the compressed basis,
where an occupied register is a non-empty one; `Cslib.Quantum.PurifiedOracle.Sparse` is the
uncompressed notion, where an occupied register is one that fails the test `E x`. -/
def CSparse (k : ℕ) (φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))) : Prop :=
  ∀ b, k < dbSize (queryDatabase b) → φ.ofLp b = 0

/-- The operator `A` acts block-diagonally on the database: its entries vanish between basis
states with different databases. Up to the order of the factors, these are the operators
`Cslib.Quantum.TableRegister.ctrl` controlled by the database, which never change it, so they keep
`CSparse k`. On the purified side the operators that keep `Cslib.Quantum.PurifiedOracle.Sparse k`
are instead the operators on the device and the tests `E x`, `R x`. -/
def IsDBBlockDiagonal (A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ) :
    Prop :=
  ∀ b b', A b b' ≠ 0 → queryDatabase b = queryDatabase b'

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [Fintype Dev] [DecidableEq Dev]
  [Fintype Ctrl] [DecidableEq Ctrl] in
theorem CSparse.mono {k k' : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) (hk : k ≤ k') : CSparse k' φ :=
  fun b hb => hφ b (lt_of_le_of_lt hk hb)

/-- An operator that adds at most `m` non-empty registers along each of its nonzero entries maps
`k`-sparse vectors to `(k + m)`-sparse ones. -/
theorem CSparse.toEuclideanLin {k m : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) {A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : ∀ b b', A b b' ≠ 0 → dbSize (queryDatabase b) ≤ dbSize (queryDatabase b') + m) :
    CSparse (k + m) (A.toEuclideanLin φ) := by
  intro b hb
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine sum_eq_zero fun b' _ => ?_
  by_cases h0 : A b b' = 0
  · rw [h0, zero_mul]
  · rw [hφ b' (by have := hA b b' h0; omega), mul_zero]

/-- An operator that acts block-diagonally on the database keeps `k`-sparsity. -/
theorem CSparse.of_isDBBlockDiagonal {k : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) {A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : IsDBBlockDiagonal A) : CSparse k (A.toEuclideanLin φ) := by
  have h := hφ.toEuclideanLin (m := 0) fun b b' h => by rw [hA b b' h]; omega
  rwa [add_zero] at h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [Fintype Ctrl] in
/-- A diagonal operator acts block-diagonally on the database; this covers every projector that
is diagonal in the database basis. -/
theorem isDBBlockDiagonal_diagonal (d : Ctrl × (Dev × Database V) → ℂ) :
    IsDBBlockDiagonal (diagonal d) := by
  intro b b' h
  rw [diagonal_apply] at h
  split_ifs at h with hbb
  · rw [hbb]
  · exact absurd rfl h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl] in
/-- A controlled operator on the output wires, `∑ c, |c⟩⟨c| ⊗ G c ⊗ 1`, acts block-diagonally on
the database. -/
theorem isDBBlockDiagonal_controlled (G : Ctrl → Matrix Dev Dev ℂ) :
    IsDBBlockDiagonal (controlled fun c => G c ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) := by
  rintro ⟨c, d, D⟩ ⟨c', d', D'⟩ h
  change D = D'
  rw [controlled_apply] at h
  split_ifs at h
  · rw [kronecker_apply] at h
    by_contra hne
    rw [Matrix.one_apply_ne hne, mul_zero] at h
    exact h rfl
  · exact absurd rfl h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl]
  [DecidableEq Ctrl] in
/-- An operator `G ⊗ 1` on the control and output wires acts block-diagonally on the database. -/
theorem isDBBlockDiagonal_kronecker_one (G : Matrix (Ctrl × Dev) (Ctrl × Dev) ℂ) :
    IsDBBlockDiagonal ((G ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)).submatrix
      (Equiv.prodAssoc Ctrl Dev (Database V)).symm
      (Equiv.prodAssoc Ctrl Dev (Database V)).symm) := by
  rintro ⟨c, d, D⟩ ⟨c', d', D'⟩ h
  change D = D'
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, kronecker_apply] at h
  by_contra hne
  rw [Matrix.one_apply_ne hne, mul_zero] at h
  exact h rfl

omit [∀ x, DecidableEq (V x)] [DecidableEq Dev] [DecidableEq Ctrl] in
theorem IsDBBlockDiagonal.mul
    {A B : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : IsDBBlockDiagonal A) (hB : IsDBBlockDiagonal B) : IsDBBlockDiagonal (A * B) := by
  intro b b' h
  rw [Matrix.mul_apply] at h
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (hA b m (left_ne_zero_of_mul hm)).trans (hB m b' (right_ne_zero_of_mul hm))

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] in
/-- Two databases that agree off the register `x` differ by at most one non-empty register. -/
theorem dbSize_le_of_eq_off {x : X} {D D' : Database V} (h : ∀ y, y ≠ x → D y = D' y) :
    dbSize D ≤ dbSize D' + 1 := by
  classical
  unfold dbSize
  refine (card_le_card (t := insert x (univ.filter fun y => D' y ≠ none)) ?_).trans
    (card_insert_le _ _)
  intro y hy
  rw [mem_insert, mem_filter]
  by_cases hyx : y = x
  · exact Or.inl hyx
  · exact Or.inr ⟨mem_univ _, h y hyx ▸ (mem_filter.mp hy).2⟩

omit [Fintype Ctrl] in
/-- Along a nonzero entry of the query, the database gains at most one non-empty register. -/
theorem dbSize_le_of_query_apply_ne_zero {addr : Ctrl → Option X}
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ} {C₀ : Ctrl → Matrix Dev Dev ℂ}
    {b b' : Ctrl × (Dev × Database V)} (h : query addr C C₀ b b' ≠ 0) :
    dbSize (queryDatabase b) ≤ dbSize (queryDatabase b') + 1 := by
  obtain ⟨c, i⟩ := b
  obtain ⟨c', j⟩ := b'
  rw [query, controlled_apply] at h
  dsimp only [queryDatabase] at h ⊢
  split_ifs at h with hc
  · subst hc
    cases hx : addr c with
    | some x =>
      simp only [hx] at h
      rw [atRegister_apply] at h
      split_ifs at h with hag
      · exact dbSize_le_of_eq_off hag
      · exact absurd rfl h
    | none =>
      simp only [hx] at h
      rw [kronecker_apply] at h
      have hij : i.2 = j.2 := by
        by_contra hne
        rw [Matrix.one_apply_ne hne, mul_zero] at h
        exact h rfl
      rw [hij]
      exact Nat.le_succ _
  · exact absurd rfl h

/-- A query maps `k`-sparse vectors to `(k + 1)`-sparse ones. -/
theorem CSparse.toEuclideanLin_query {k : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    CSparse (k + 1) ((query addr C C₀).toEuclideanLin φ) :=
  hφ.toEuclideanLin fun _ _ h => dbSize_le_of_query_apply_ne_zero h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl]
  [DecidableEq Ctrl] in
/-- A start vector `u ⊗ |⊥ … ⊥⟩`, with the empty database, is `0`-sparse. -/
theorem cSparse_zero_initDB (u : Ctrl × Dev → ℂ) :
    CSparse 0 (WithLp.toLp 2 fun b : Ctrl × (Dev × Database V) =>
      u (b.1, queryDevice b) * (initDB V).ofLp (queryDatabase b)) := by
  intro b hb
  have hne : queryDatabase b ≠ fun _ => none := by
    intro he
    rw [he] at hb
    simp [dbSize] at hb
  simp [initDB, hne]

end Sparse

end Cslib.Quantum.CompressedOracle
