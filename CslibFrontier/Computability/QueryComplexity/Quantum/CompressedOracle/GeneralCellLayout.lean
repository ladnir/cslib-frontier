/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.GeneralCell
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout

/-!
# Typed gates for a general cell state, with storage and answer separated

`TypedLayout.lean` places the typed compressed oracle on wires with one injective encoding
`enc x : V x ↪ (Fin w → Bool)` that both lays out register `x` and gives the answer XORed into the
output wires. This file separates the two and replaces the uniform cell state by a cell state
`ψ x` per address (`GeneralCell.lean`):

* **Storage.** Register `x` holds `Option (V x)`, laid out on `w + 1` wires by
  `typedRegEmbed (enc x)` as before.
* **Answer.** A stored value `v` answers `ans x v : Fin wa → Bool`, on `wa` wires. The answer map
  is a function, not an embedding: XOR gates are unitary for every function.
* **The query** (`typedXorCtrlψ`, `typedXorQueryψ`, `typedDenseQueryψ`, `typedQueryGateψ`): the
  stored value `v` of register `x` XORs `ans x v` into the `wa` output wires, inside the compressed
  query of the cell state `ψ x`; as a gate on the `a + wa + |X| (w + 1)` wires of the address, the
  output and the database, in the order of `queryWiresEquivAns`.
* **The read** (`typedScratchXorψ`, `typedReadEmbedAns`, `typedReadRegψ`, `typedReadGateψ`): the
  compressed query of register `x` that XORs `ans x v` into `wa` scratch wires, as a gate on the
  `wa + (w + 1)` wires of the scratch and the register, in the order of `readWiresEquivAns`.
  Measuring the scratch measures the answer of the stored value, the fiber of the answer map.
* **Names.** A definition that takes a cell state carries the suffix `ψ`; one that only separates
  the answer width `wa` from the storage width `w` carries the suffix `Ans` (`queryWiresEquivAns`,
  `readWiresEquivAns`, `typedReadEmbedAns`).
* **Links.** At `ψ = plus`, `ans = enc` and `wa = w` every definition is the one of
  `TypedLayout.lean` or `DenseLayout.lean`, by definition (`typedXorCtrl_eq_ψ`,
  `typedXorQuery_eq_ψ`, `typedDenseQuery_eq_ψ`, `typedQueryGate_eq_ψ`, `typedScratchXor_eq_ψ`,
  `typedReadReg_eq_ψ`, `typedReadGate_eq_ψ`, `queryWiresEquiv_eq_ans`, `readWiresEquiv_eq_ans`,
  `typedReadEmbed_eq_ans`).
* **Two cell-state families.** If `‖ψ x - ψ' x‖ ≤ ε` for every `x`, the query gates of `ψ` and
  `ψ'` differ by at most `4 √2 ε` in operator norm, and so do the read gates of one register
  (`normBound_typedQueryGateψ_sub`, `normBound_typedReadGateψ_sub`); with `N = Unit` this is the
  energy bound `Cslib.Quantum.SumSqBound` of `Cslib.Crypto.Protocols.UC.Quantum.GatesCoupled.query`
  (`sumSqBound_typedQueryGateψ_sub`, `sumSqBound_typedReadGateψ_sub`).

## Main definitions

* `Cslib.Quantum.CompressedOracle.typedXorCtrlψ`, `Cslib.Quantum.CompressedOracle.typedXorQueryψ`,
  `Cslib.Quantum.CompressedOracle.typedDenseQueryψ`,
  `Cslib.Quantum.CompressedOracle.typedQueryGateψ`: the query, abstract, on wires and as a gate.
* `Cslib.Quantum.CompressedOracle.typedScratchXorψ`,
  `Cslib.Quantum.CompressedOracle.typedReadEmbedAns`,
  `Cslib.Quantum.CompressedOracle.typedReadRegψ`,
  `Cslib.Quantum.CompressedOracle.typedReadGateψ`: the read.
* `Cslib.Quantum.CompressedOracle.queryWiresEquivAns`,
  `Cslib.Quantum.CompressedOracle.readWiresEquivAns`: the wire orders with an answer width `wa`.

## Main results

* The links at the uniform cell state listed above.
* `Cslib.Quantum.CompressedOracle.typedDenseQueryψ_mem_unitaryGroup`,
  `Cslib.Quantum.CompressedOracle.typedReadRegψ_mem_unitaryGroup`: unitarity.
* `Cslib.Quantum.CompressedOracle.normBound_typedQueryGateψ_sub`,
  `Cslib.Quantum.CompressedOracle.normBound_typedReadGateψ_sub`,
  `Cslib.Quantum.CompressedOracle.sumSqBound_typedQueryGateψ_sub`,
  `Cslib.Quantum.CompressedOracle.sumSqBound_typedReadGateψ_sub`: the gate-difference bounds.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix
open scoped Kronecker

local notation "Op " n:max => Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-! ### The wire orders with an answer width -/

section Wires

variable (X : Type*) [Fintype X] [DecidableEq X] (a w wa : ℕ)

/-- The wires of the query gate with answer width `wa`: `a` address wires, then `wa` output wires,
then the database wires of `w + 1` per register. -/
noncomputable def queryWiresEquivAns :
    (Fin (a + wa + Fintype.card X * (w + 1)) → Bool) ≃
      (Fin a → Bool) × (((Fin wa → Bool) × Unit) × DenseWires X w) :=
  (Fin.appendEquiv (a + wa) (Fintype.card X * (w + 1))).symm.trans <|
    ((Fin.appendEquiv a wa).symm.prodCongr (dbWiresEquiv X w)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        (Equiv.refl _).prodCongr ((Equiv.prodPUnit _).symm.prodCongr (Equiv.refl _))

omit [DecidableEq X] in
theorem queryWiresEquiv_eq_ans : queryWiresEquiv X a w = queryWiresEquivAns X a w w :=
  rfl

/-- The wires of the read gate with answer width `wa`: `wa` scratch wires, then the `w + 1` wires
of one register. -/
noncomputable def readWiresEquivAns :
    (Fin (wa + (w + 1)) → Bool) ≃ (Fin wa → Bool) × (Fin (w + 1) → Bool) :=
  (Fin.appendEquiv wa (w + 1)).symm

theorem readWiresEquiv_eq_ans : readWiresEquiv w = readWiresEquivAns w w :=
  rfl

end Wires

/-! ### The typed query -/

section Query

variable {w wa : ℕ}

/-- The controlled operator of the XOR oracle with answer map `f` on the device
`(Fin wa → Bool) × R`: the value `some v` XORs `f v` into the `wa` output wires, and `⊥` does
nothing. -/
noncomputable def typedXorCtrlψ {W : Type*} (f : W → (Fin wa → Bool)) (R : Type*) [Fintype R]
    [DecidableEq R] (o : Option W) : Matrix ((Fin wa → Bool) × R) ((Fin wa → Bool) × R) ℂ :=
  o.elim 1 fun v => xorMat (f v) ⊗ₖ (1 : Matrix R R ℂ)

theorem typedXorCtrl_eq_ψ (R : Type*) [Fintype R] [DecidableEq R] {W : Type*}
    (e : W ↪ (Fin w → Bool)) : typedXorCtrl R e = typedXorCtrlψ e R :=
  rfl

theorem typedXorCtrlψ_mem_unitaryGroup {W : Type*} (f : W → (Fin wa → Bool)) (R : Type*)
    [Fintype R] [DecidableEq R] (o : Option W) :
    typedXorCtrlψ f R o ∈ unitaryGroup ((Fin wa → Bool) × R) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact kronecker_mem_unitary (xorMat_mem_unitaryGroup (f v)) (one_mem _)

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- **The typed XOR compressed query for a cell state per address and an answer map** on
`Ctrl × (Dev × Database V)`, with `Dev = (Fin wa → Bool) × R`: `queryψ ψ addr C C₀` with
`C c x = typedXorCtrlψ (ans x) R` and `C₀ c = 1`. -/
noncomputable def typedXorQueryψ (ψ : (x : X) → EuclideanSpace ℂ (Option (V x)))
    (ans : (x : X) → V x → (Fin wa → Bool)) (R : Type*) [Fintype R] [DecidableEq R]
    (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin wa → Bool) × R) × Database V))
      (Ctrl × (((Fin wa → Bool) × R) × Database V)) ℂ :=
  queryψ ψ addr (fun _ x => typedXorCtrlψ (ans x) R) fun _ => 1

omit [Fintype Ctrl] in
theorem typedXorQuery_eq_ψ (R : Type*) [Fintype R] [DecidableEq R]
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X) :
    typedXorQuery R enc addr =
      typedXorQueryψ (fun x => plus (V x)) (fun x => enc x) R addr :=
  rfl

/-- **The typed query on wires for a cell state per address and an answer map**: the typed XOR
compressed query on the valid wires of the storage layout `enc`, the identity as soon as one
register is not in its range. -/
noncomputable def typedDenseQueryψ (ψ : (x : X) → EuclideanSpace ℂ (Option (V x)))
    (ans : (x : X) → V x → (Fin wa → Bool)) (R : Type*) [Fintype R] [DecidableEq R]
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin wa → Bool) × R) × DenseWires X w))
      (Ctrl × (((Fin wa → Bool) × R) × DenseWires X w)) ℂ :=
  embedOp (typedCtrlDbEmbed ((Fin wa → Bool) × R) Ctrl enc) (typedXorQueryψ ψ ans R addr)

theorem typedDenseQuery_eq_ψ (R : Type*) [Fintype R] [DecidableEq R]
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X) :
    typedDenseQuery R enc addr =
      typedDenseQueryψ (fun x => plus (V x)) (fun x => enc x) R enc addr :=
  rfl

theorem typedXorQueryψ_mem_unitaryGroup {ψ : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1)
    (ans : (x : X) → V x → (Fin wa → Bool)) (R : Type*) [Fintype R] [DecidableEq R]
    (addr : Ctrl → Option X) :
    typedXorQueryψ ψ ans R addr ∈
      unitaryGroup (Ctrl × (((Fin wa → Bool) × R) × Database V)) ℂ :=
  queryψ_mem_unitaryGroup h0 h1 addr (fun _ x o => typedXorCtrlψ_mem_unitaryGroup (ans x) R o)
    fun _ => one_mem _

theorem typedDenseQueryψ_mem_unitaryGroup {ψ : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1)
    (ans : (x : X) → V x → (Fin wa → Bool)) (R : Type*) [Fintype R] [DecidableEq R]
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X) :
    typedDenseQueryψ ψ ans R enc addr ∈
      unitaryGroup (Ctrl × (((Fin wa → Bool) × R) × DenseWires X w)) ℂ :=
  embedOp_mem_unitaryGroup (typedXorQueryψ_mem_unitaryGroup h0 h1 ans R addr)

/-- **Two typed dense queries**: `4 √2 ε` when `‖ψ x - ψ' x‖ ≤ ε` for every address. -/
theorem normBound_typedDenseQueryψ_sub {ψ ψ' : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1) (h0' : ∀ x, (ψ' x).ofLp none = 0)
    (h1' : ∀ x, ‖ψ' x‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ x, ‖ψ x - ψ' x‖ ≤ ε)
    (ans : (x : X) → V x → (Fin wa → Bool)) (R : Type*) [Fintype R] [DecidableEq R]
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : Ctrl → Option X) :
    NormBound (typedDenseQueryψ ψ ans R enc addr - typedDenseQueryψ ψ' ans R enc addr)
      (4 * Real.sqrt 2 * ε) := by
  have hc : 0 ≤ 4 * Real.sqrt 2 * ε := by positivity
  refine normBound_embedOp_sub _ ?_ hc
  exact normBound_queryψ_sub addr _ _ hc fun _ x =>
    normBound_compressedQueryψ_sub_of_norm_le (h0 x) (h1 x) (h0' x) (h1' x) (hε x)
      (typedXorCtrlψ_mem_unitaryGroup (ans x) R)

end Query

/-! ### The typed query gate -/

section Gate

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {a w wa : ℕ}

/-- **The typed query gate for a cell state per address and an answer map** on the
`a + wa + |X| (w + 1)` wires of the address, the output and the database, in the wire order of
`queryWiresEquivAns`. -/
noncomputable def typedQueryGateψ (ψ : (x : X) → EuclideanSpace ℂ (Option (V x)))
    (ans : (x : X) → V x → (Fin wa → Bool)) (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) (h0 : ∀ x, (ψ x).ofLp none = 0)
    (h1 : ∀ x, ‖ψ x‖ = 1) : Gate (a + wa + Fintype.card X * (w + 1)) :=
  ⟨(typedDenseQueryψ ψ ans Unit enc addr).submatrix (queryWiresEquivAns X a w wa)
      (queryWiresEquivAns X a w wa),
    submatrix_equiv_mem_unitary.mpr (typedDenseQueryψ_mem_unitaryGroup h0 h1 ans Unit enc addr)⟩

/-- The typed query gate's matrix is the typed dense query under `queryWiresEquivAns`. -/
theorem typedQueryGateψ_coe (ψ : (x : X) → EuclideanSpace ℂ (Option (V x)))
    (ans : (x : X) → V x → (Fin wa → Bool)) (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) (h0 : ∀ x, (ψ x).ofLp none = 0)
    (h1 : ∀ x, ‖ψ x‖ = 1) :
    (typedQueryGateψ ψ ans enc addr h0 h1 : Matrix _ _ ℂ) =
      (typedDenseQueryψ ψ ans Unit enc addr).submatrix (queryWiresEquivAns X a w wa)
        (queryWiresEquivAns X a w wa) :=
  rfl

theorem typedQueryGate_eq_ψ [∀ x, Nonempty (V x)] (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) :
    typedQueryGate enc addr =
      typedQueryGateψ (fun x => plus (V x)) (fun x => enc x) enc addr (fun _ => plus_none)
        (fun _ => norm_plus) :=
  rfl

/-- **Two typed query gates**: if `‖ψ x - ψ' x‖ ≤ ε` for every address, the gates differ by at
most `4 √2 ε` in operator norm. -/
theorem normBound_typedQueryGateψ_sub {ψ ψ' : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1) (h0' : ∀ x, (ψ' x).ofLp none = 0)
    (h1' : ∀ x, ‖ψ' x‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ x, ‖ψ x - ψ' x‖ ≤ ε)
    (ans : (x : X) → V x → (Fin wa → Bool)) (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) :
    NormBound ((typedQueryGateψ ψ ans enc addr h0 h1 : Op (a + wa + Fintype.card X * (w + 1))) -
      (typedQueryGateψ ψ' ans enc addr h0' h1' : Op (a + wa + Fintype.card X * (w + 1))))
      (4 * Real.sqrt 2 * ε) := by
  have h := (normBound_typedDenseQueryψ_sub h0 h1 h0' h1' hε0 hε ans Unit enc addr).submatrix
    (queryWiresEquivAns X a w wa)
  rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply] at h

/-- **Two typed query gates, as the energy bound of a coupled query** with the nonce type
`Unit`. -/
theorem sumSqBound_typedQueryGateψ_sub {ψ ψ' : (x : X) → EuclideanSpace ℂ (Option (V x))}
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1) (h0' : ∀ x, (ψ' x).ofLp none = 0)
    (h1' : ∀ x, ‖ψ' x‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ x, ‖ψ x - ψ' x‖ ≤ ε)
    (ans : (x : X) → V x → (Fin wa → Bool)) (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) :
    SumSqBound (fun _ : Unit =>
      (typedQueryGateψ ψ ans enc addr h0 h1 : Op (a + wa + Fintype.card X * (w + 1))) -
        (typedQueryGateψ ψ' ans enc addr h0' h1' : Op (a + wa + Fintype.card X * (w + 1))))
      (4 * Real.sqrt 2 * ε) :=
  sumSqBound_unit_of_normBound
    (normBound_typedQueryGateψ_sub h0 h1 h0' h1' hε0 hε ans enc addr)

end Gate

/-! ### The typed read -/

section Read

variable {W : Type*} {w wa : ℕ}

/-- The controlled operator of a read with answer map `f` on `wa` scratch wires: the value `some v`
XORs `f v` into the scratch, and `⊥` writes nothing. -/
noncomputable def typedScratchXorψ (f : W → (Fin wa → Bool)) (o : Option W) :
    Matrix (Fin wa → Bool) (Fin wa → Bool) ℂ :=
  o.elim 1 fun v => xorMat (f v)

theorem typedScratchXor_eq_ψ (e : W ↪ (Fin w → Bool)) : typedScratchXor e = typedScratchXorψ e :=
  rfl

theorem typedScratchXorψ_mem_unitaryGroup (f : W → (Fin wa → Bool)) (o : Option W) :
    typedScratchXorψ f o ∈ unitaryGroup (Fin wa → Bool) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact xorMat_mem_unitaryGroup (f v)

/-- The typed read embedding with answer width `wa`: `wa` scratch wires untouched, next to one
register laid out by `e`. -/
def typedReadEmbedAns (e : W ↪ (Fin w → Bool)) :
    (Fin wa → Bool) × Option W ↪ (Fin wa → Bool) × (Fin (w + 1) → Bool) :=
  (Function.Embedding.refl _).prodMap (typedRegEmbed e)

theorem typedReadEmbed_eq_ans (e : W ↪ (Fin w → Bool)) : typedReadEmbed e = typedReadEmbedAns e :=
  rfl

variable [Fintype W] [DecidableEq W]

/-- **The typed read gate's operator for a cell state and an answer map** on the `wa` scratch wires
and the `w + 1` wires of one register: the compressed query of the cell state `ψ` that XORs the
answer `f v` of the stored value into the scratch, the identity off the layout. -/
noncomputable def typedReadRegψ (ψ : EuclideanSpace ℂ (Option W)) (f : W → (Fin wa → Bool))
    (e : W ↪ (Fin w → Bool)) :
    Matrix ((Fin wa → Bool) × (Fin (w + 1) → Bool)) ((Fin wa → Bool) × (Fin (w + 1) → Bool)) ℂ :=
  embedOp (typedReadEmbedAns e) (compressedQueryψ ψ (typedScratchXorψ f))

theorem typedReadReg_eq_ψ (e : W ↪ (Fin w → Bool)) : typedReadReg e = typedReadRegψ (plus W) e e :=
  rfl

theorem typedReadRegψ_mem_unitaryGroup {ψ : EuclideanSpace ℂ (Option W)} (h0 : ψ.ofLp none = 0)
    (h1 : ‖ψ‖ = 1) (f : W → (Fin wa → Bool)) (e : W ↪ (Fin w → Bool)) :
    typedReadRegψ ψ f e ∈ unitaryGroup ((Fin wa → Bool) × (Fin (w + 1) → Bool)) ℂ :=
  embedOp_mem_unitaryGroup
    (compressedQueryψ_mem_unitaryGroup h0 h1 (typedScratchXorψ_mem_unitaryGroup f))

/-- **The typed read gate for a cell state and an answer map** on the `wa + (w + 1)` wires of the
scratch and one register, in the order of `readWiresEquivAns`. -/
noncomputable def typedReadGateψ (ψ : EuclideanSpace ℂ (Option W)) (f : W → (Fin wa → Bool))
    (e : W ↪ (Fin w → Bool)) (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) : Gate (wa + (w + 1)) :=
  ⟨(typedReadRegψ ψ f e).submatrix (readWiresEquivAns w wa) (readWiresEquivAns w wa),
    submatrix_equiv_mem_unitary.mpr (typedReadRegψ_mem_unitaryGroup h0 h1 f e)⟩

/-- The typed read gate's matrix is `typedReadRegψ` under `readWiresEquivAns`. -/
theorem typedReadGateψ_coe (ψ : EuclideanSpace ℂ (Option W)) (f : W → (Fin wa → Bool))
    (e : W ↪ (Fin w → Bool)) (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) :
    (typedReadGateψ ψ f e h0 h1 : Matrix _ _ ℂ) =
      (typedReadRegψ ψ f e).submatrix (readWiresEquivAns w wa) (readWiresEquivAns w wa) :=
  rfl

theorem typedReadGate_eq_ψ [Nonempty W] (e : W ↪ (Fin w → Bool)) :
    typedReadGate e = typedReadGateψ (plus W) e e plus_none norm_plus :=
  rfl

/-- **Two typed read gates**: if `‖ψ - ψ'‖ ≤ ε`, the read gates of one register differ by at most
`4 √2 ε` in operator norm, for every answer map. -/
theorem normBound_typedReadGateψ_sub {ψ ψ' : EuclideanSpace ℂ (Option W)} (h0 : ψ.ofLp none = 0)
    (h1 : ‖ψ‖ = 1) (h0' : ψ'.ofLp none = 0) (h1' : ‖ψ'‖ = 1) {ε : ℝ} (hε : ‖ψ - ψ'‖ ≤ ε)
    (f : W → (Fin wa → Bool)) (e : W ↪ (Fin w → Bool)) :
    NormBound ((typedReadGateψ ψ f e h0 h1 : Op (wa + (w + 1))) -
      (typedReadGateψ ψ' f e h0' h1' : Op (wa + (w + 1)))) (4 * Real.sqrt 2 * ε) := by
  have hc : 0 ≤ 4 * Real.sqrt 2 * ε := by
    have := (norm_nonneg _).trans hε
    positivity
  have h := (normBound_embedOp_sub (typedReadEmbedAns e)
    (normBound_compressedQueryψ_sub_of_norm_le h0 h1 h0' h1' hε
      (typedScratchXorψ_mem_unitaryGroup f)) hc).submatrix (readWiresEquivAns w wa)
  rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply] at h

/-- **Two typed read gates, as the energy bound of a coupled query** with the nonce type
`Unit`. -/
theorem sumSqBound_typedReadGateψ_sub {ψ ψ' : EuclideanSpace ℂ (Option W)}
    (h0 : ψ.ofLp none = 0) (h1 : ‖ψ‖ = 1) (h0' : ψ'.ofLp none = 0) (h1' : ‖ψ'‖ = 1) {ε : ℝ}
    (hε : ‖ψ - ψ'‖ ≤ ε) (f : W → (Fin wa → Bool)) (e : W ↪ (Fin w → Bool)) :
    SumSqBound (fun _ : Unit => (typedReadGateψ ψ f e h0 h1 : Op (wa + (w + 1))) -
      (typedReadGateψ ψ' f e h0' h1' : Op (wa + (w + 1)))) (4 * Real.sqrt 2 * ε) :=
  sumSqBound_unit_of_normBound (normBound_typedReadGateψ_sub h0 h1 h0' h1' hε f e)

end Read

end Cslib.Quantum.CompressedOracle
