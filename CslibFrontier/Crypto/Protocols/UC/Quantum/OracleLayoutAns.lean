/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.GeneralCellLayout

/-!
# Wire layout for compressed random oracles with a separate answer width

`DBLayout V X n` of `OracleLayout.lean` places a database of `n + 1` wires per register and a read
scratch of `n` wires: one width for the stored value and for the answer. `DBLayoutAns V X n na`
is the same layout with a scratch of `na` wires, the answer width of the gates of
`GeneralCellLayout.lean` (`typedReadGateψ`, `typedQueryGateψ`).

* **The structure** `DBLayoutAns`: the three fields of `DBLayout`, with `scr : Fin na ↪ V`.
* **The link** `DBLayout.toAns : DBLayout V X n → DBLayoutAns V X n n` keeps the fields, so the
  positions, the placements and the wires read off a basis state are those of `DBLayout`, by
  definition (`DBLayout.toAns_readEmb`, `DBLayout.toAns_dbWires`, `DBLayout.toAns_scrBits`,
  `DBLayout.toAns_queryEmb`, `DBLayout.toAns_map`).
* **The placements.** `readEmb x` lays the scratch, then register `x`, on the `na + (n + 1)` wires
  in the order of `readWiresEquivAns`; `queryEmb aw ow h` lays the address wires, the `na` output
  wires and the database in the order of `queryWiresEquivAns`
  (`readWiresEquivAns_comp_readEmb`, `queryWiresEquivAns_comp_queryEmb`).

Not ported from `OracleLayout.lean`: `DBLayout.readStep` and `DBLayout.simulate_wireMap_readStep`.
The read step applies the read gate `readGate n` of one width; its two-width form needs an answer
map, and is `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.readStepψ`. `appendEmb`,
`DBLayout.appendEmb_trans`, `xorConstGate` and `appendEmb_lent` do not involve the layout and are
used as they are.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns`: the layout.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.toAns`: the link from `DBLayout`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns.readEmb`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns.queryEmb`: the gate placements.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns.map`: the layout along an embedding.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns.readWiresEquivAns_comp_readEmb`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns.queryWiresEquivAns_comp_queryEmb`:
  the gates' wires carry the scratch, the register and the database where the wire orders
  expect them.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum Cslib.Quantum.CompressedOracle

/-- **The layout of the compressed database with answer width `na`** on the wires `V` of a
closed program: the `n + 1` wires `db (x, ·)` of register `x` (`db (x, 0)` the flag, then the
value), and the `na` wires `scr` of the read scratch, disjoint from the database. -/
structure DBLayoutAns (V : Type) [Wires V] (X : Type) (n na : ℕ) where
  /-- The flag and value wires of the registers. -/
  db : X × Fin (n + 1) ↪ V
  /-- The wires of the read scratch. -/
  scr : Fin na ↪ V
  /-- The database and the scratch are disjoint. -/
  db_ne_scr : ∀ p i, db p ≠ scr i

/-- **A one-width layout as a layout with answer width `n`**: the same fields. -/
def DBLayout.toAns {V : Type} [Wires V] {X : Type} {n : ℕ} (L : DBLayout V X n) :
    DBLayoutAns V X n n where
  db := L.db
  scr := L.scr
  db_ne_scr := L.db_ne_scr

namespace DBLayoutAns

variable {V : Type} [Wires V] {X : Type} {n na : ℕ} (L : DBLayoutAns V X n na)

/-! #### Positions of the wires -/

/-- The positions of the database wires in the register. -/
def dbPos : X × Fin (n + 1) ↪ Fin (Wires.card V) :=
  L.db.trans (Wires.equiv (W := V)).toEmbedding

/-- The positions of the scratch wires in the register. -/
def scrPos : Fin na ↪ Fin (Wires.card V) :=
  L.scr.trans (Wires.equiv (W := V)).toEmbedding

theorem dbPos_apply (p : X × Fin (n + 1)) : L.dbPos p = Wires.equiv (W := V) (L.db p) :=
  rfl

theorem scrPos_apply (i : Fin na) : L.scrPos i = Wires.equiv (W := V) (L.scr i) :=
  rfl

/-- **The database wires of a basis state**. -/
def dbWires (z : Fin (Wires.card V) → Bool) : DenseWires X n :=
  fun x i => z (L.dbPos (x, i))

/-- The scratch wires of a basis state. -/
def scrBits (z : Fin (Wires.card V) → Bool) : Fin na → Bool :=
  fun i => z (L.scrPos i)

/-- The wires `w` miss the database. -/
def MissesDB {k : ℕ} (w : Fin k ↪ V) : Prop :=
  ∀ i p, w i ≠ L.db p

/-- **The wires `w` are not the oracle's**: they miss the database and the scratch. -/
def OwnsNot {k : ℕ} (w : Fin k ↪ V) : Prop :=
  L.MissesDB w ∧ ∀ i j, w i ≠ L.scr j

/-- The address wires `aw` and the output wires `ow` of a query: not the oracle's, and disjoint. -/
def QueryWires {a : ℕ} (aw : Fin a ↪ V) (ow : Fin na ↪ V) : Prop :=
  L.OwnsNot aw ∧ L.OwnsNot ow ∧ ∀ i j, aw i ≠ ow j

/-- The address and output wires of one coherent query are disjoint. -/
theorem QueryWires.disjoint {a : ℕ} {aw : Fin a ↪ V} {ow : Fin na ↪ V}
    (h : L.QueryWires aw ow) : ∀ i j, aw i ≠ ow j := h.2.2

theorem missesDB_scr : L.MissesDB L.scr :=
  fun i p h => L.db_ne_scr p i h.symm

/-! #### The placements of the gates -/

/-- The `n + 1` wires of register `x`. -/
def regEmb (x : X) : Fin (n + 1) ↪ V :=
  ⟨fun i => L.db (x, i), fun _ _ h => (Prod.ext_iff.1 (L.db.injective h)).2⟩

/-- **The wires of the read gate** at `x`: the `na` scratch wires, then register `x`, the order of
`readWiresEquivAns`. -/
def readEmb (x : X) : Fin (na + (n + 1)) ↪ V :=
  appendEmb L.scr (L.regEmb x) fun i j h => L.db_ne_scr (x, j) i h.symm

variable [Fintype X]

/-- The database wires in the order of `dbWiresEquiv`: `X` enumerated by `Fintype.equivFin`, and
in each register its `n + 1` wires. -/
noncomputable def dbEnum : Fin (Fintype.card X * (n + 1)) ↪ V :=
  (finProdFinEquiv.symm.trans
    ((Fintype.equivFin X).symm.prodCongr (Equiv.refl _))).toEmbedding.trans L.db

theorem dbEnum_finProdFinEquiv (x : X) (i : Fin (n + 1)) :
    L.dbEnum (finProdFinEquiv (Fintype.equivFin X x, i)) = L.db (x, i) := by
  simp [dbEnum]

/-- **The wires of the query gate**: the address wires `aw`, the `na` output wires `ow`, then the
database in the order of `dbWiresEquiv`, the order of `queryWiresEquivAns`. -/
noncomputable def queryEmb {a : ℕ} (aw : Fin a ↪ V) (ow : Fin na ↪ V) (h : L.QueryWires aw ow) :
    Fin (a + na + Fintype.card X * (n + 1)) ↪ V :=
  appendEmb (appendEmb aw ow h.disjoint) L.dbEnum fun i j => by
    induction i using Fin.addCases with
    | left i =>
      rw [appendEmb_castAdd]
      exact h.1.1 i _
    | right i =>
      rw [appendEmb_natAdd]
      exact h.2.1.1 i _

/-- The query gate's wires carry the database wires where `queryWiresEquivAns` expects them. -/
theorem queryWiresEquivAns_comp_queryEmb {a : ℕ} (aw : Fin a ↪ V) (ow : Fin na ↪ V)
    (h : L.QueryWires aw ow) (z : Fin (Wires.card V) → Bool) :
    queryDatabase (queryWiresEquivAns X a n na
      (z ∘ ((L.queryEmb aw ow h).trans (Wires.equiv (W := V)).toEmbedding))) = L.dbWires z := by
  funext x i
  change z (Wires.equiv (W := V) (L.queryEmb aw ow h
      (Fin.natAdd (a + na) (finProdFinEquiv (Fintype.equivFin X x, i))))) =
    z (Wires.equiv (W := V) (L.db (x, i)))
  rw [queryEmb, appendEmb_natAdd, dbEnum_finProdFinEquiv]

omit [Fintype X] in
/-- **The read gate's wires carry the scratch and register `x` where `readWiresEquivAns` expects
them.** -/
theorem readWiresEquivAns_comp_readEmb (x : X) (z : Fin (Wires.card V) → Bool) :
    readWiresEquivAns n na (z ∘ ((L.readEmb x).trans (Wires.equiv (W := V)).toEmbedding)) =
      (L.scrBits z, L.dbWires z x) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change z (Wires.equiv (W := V) (L.readEmb x (Fin.castAdd (n + 1) i))) =
      z (Wires.equiv (W := V) (L.scr i))
    rw [readEmb, appendEmb_castAdd]
  · change z (Wires.equiv (W := V) (L.readEmb x (Fin.natAdd na i))) =
      z (Wires.equiv (W := V) (L.db (x, i)))
    rw [readEmb, appendEmb_natAdd]
    rfl

end DBLayoutAns

/-! ### Layouts along an embedding -/

namespace DBLayoutAns

variable {V V' : Type} [Wires V] [Wires V'] {X : Type} {n na : ℕ}

/-- **The layout moved along an embedding of the wires.** -/
def map (L : DBLayoutAns V X n na) (f : V ↪ V') : DBLayoutAns V' X n na where
  db := L.db.trans f
  scr := L.scr.trans f
  db_ne_scr p i h := L.db_ne_scr p i (f.injective h)

variable (L : DBLayoutAns V X n na) (f : V ↪ V')

theorem readEmb_map (x : X) : (L.map f).readEmb x = (L.readEmb x).trans f := by
  rw [readEmb, readEmb, DBLayout.appendEmb_trans]
  rfl

theorem dbEnum_map [Fintype X] : (L.map f).dbEnum = L.dbEnum.trans f :=
  rfl

end DBLayoutAns

/-! ### The link at one width -/

namespace DBLayout

variable {V V' : Type} [Wires V] [Wires V'] {X : Type} {n : ℕ} (L : DBLayout V X n)

@[simp] theorem toAns_db : L.toAns.db = L.db :=
  rfl

@[simp] theorem toAns_scr : L.toAns.scr = L.scr :=
  rfl

theorem toAns_dbWires : L.toAns.dbWires = L.dbWires :=
  rfl

theorem toAns_scrBits : L.toAns.scrBits = L.scrBits :=
  rfl

theorem toAns_readEmb (x : X) : L.toAns.readEmb x = L.readEmb x :=
  rfl

theorem toAns_dbEnum [Fintype X] : L.toAns.dbEnum = L.dbEnum :=
  rfl

/-- The query wires of the two layouts are the same predicate. -/
theorem toAns_queryWires {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) :
    L.toAns.QueryWires aw ow ↔ L.QueryWires aw ow :=
  Iff.rfl

theorem toAns_queryEmb [Fintype X] {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V)
    (h : L.QueryWires aw ow) :
    L.toAns.queryEmb aw ow ((L.toAns_queryWires aw ow).2 h) = L.queryEmb aw ow h :=
  rfl

theorem toAns_map (f : V ↪ V') : (L.map f).toAns = L.toAns.map f :=
  rfl

end DBLayout

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
