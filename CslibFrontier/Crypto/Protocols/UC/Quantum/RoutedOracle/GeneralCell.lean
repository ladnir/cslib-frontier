/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.GeneralCellLayout
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayoutAns

/-! # The routed compressed oracle for a general cell state and an answer map

`CompressedRO V addr enc` of `RoutedOracle/Basic.lean` stores the value of address `x` in
`V x`, with the uniform cell state, and one injective encoding `enc x` both lays out the register
and answers. `CompressedROψ` is the same machine with the gates of `GeneralCellLayout.lean`:

* **Storage.** Register `x` holds `Option (S x)`, laid out on `w + 1` wires by
  `typedRegEmbed (encS x)`, with the cell state `ψ x` in place of the uniform one.
* **Answer.** A stored value `v` answers `ans x v : Fin wa → Bool`. A query routed around `T`
  XORs it into the `wa` lent output wires (`typedQueryGateψ`), and a read of `x` copies it to the
  `wa` scratch wires (`typedReadGateψ`), measures the scratch with the outcome `h`, resets it, and
  replies `typedDecode (enc x) h : V x`, decoded by the reply encoding
  `enc x : V x ↪ (Fin wa → Bool)` (`readStepψ`). The read runs on a layout
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayoutAns` with answer width `wa`.
* **The register** `ROWiresAns X w wa`: the `|X| (w + 1)` database wires, then the `wa` scratch
  wires, with the layout `roLayoutAns`. It is `ROWires X w` with `roLayout` when `wa = w`.
* **The link.** With the uniform cell states, `S = V`, `ans = enc`, `encS = enc` and `wa = w`,
  `CompressedROψ` is `CompressedRO`, by definition (`CompressedROψ_eq`); so are `readStepψ` on
  `L.toAns` and `readStep` on `L` (`readStep_eq_ψ`).

The suffix `ψ` marks a definition that takes a cell state; `Ans` one that only separates the
answer width `wa` from the storage width `w`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.ROWiresAns`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.roLayoutAns`: the register with answer width `wa`.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.readStepψ`: the read with an answer map.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.queryActWiresAns`: the wires of the query gate.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.CompressedROψ`: the machine.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.readStep_eq_ψ`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.CompressedROψ_eq`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.ROWires_eq_ans`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.roLayout_toAns`,
  `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.queryActWires_eq_ans`: the links to
  `RoutedOracle/Basic.lean`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.Extraction

/-! ### The register -/

section Register

variable (X : Type) (w wa : ℕ)

/-- **The register of the compressed oracle with answer width `wa`**: the database wires
`X × Fin (w + 1)`, then the `wa` wires of the read scratch. -/
def ROWiresAns : Type :=
  (X × Fin (w + 1)) ⊕ Fin wa

/-- The positions of the register's wires, as for `ROWires`: the database in the order of
`finProdFinEquiv`, with `X` enumerated by `Fintype.equivFin`, then the scratch. -/
noncomputable instance instWiresROWiresAns [Fintype X] : Wires (ROWiresAns X w wa) where
  card := Fintype.card X * (w + 1) + wa
  equiv := (Equiv.sumCongr (((Fintype.equivFin X).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

theorem ROWires_eq_ans : ROWires X w = ROWiresAns X w w :=
  rfl

variable {X w wa}

/-- **The layout of the database** on the register with answer width `wa`: the database wires and
the scratch, as `roLayout`. -/
def roLayoutAns [Fintype X] : DBLayoutAns (ROWiresAns X w wa) X w wa where
  db := Function.Embedding.inl
  scr := Function.Embedding.inr
  db_ne_scr _ _ := Sum.inl_ne_inr

theorem roLayout_toAns [Fintype X] :
    (roLayout : DBLayout (ROWires X w) X w).toAns = roLayoutAns :=
  rfl

end Register

/-! ### The read -/

section ReadStep

variable {X : Type} {S : X → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] {V : X → Type}
  [∀ x, Nonempty (V x)] {w wa : ℕ} {U : Type} [Wires U] {α : Type}

/-- **A typed classical read with a cell state and an answer map** of `x` on the layout `L`: the
read gate `typedReadGateψ (ψ x) (ans x) (encS x)` on the scratch and register `x`, a measurement of
the scratch with the outcome `h`, the reset `xorConstGate h` of the scratch, then `cont` at the
value `typedDecode (enc x) h`. -/
noncomputable def readStepψ (ψ : (x : X) → EuclideanSpace ℂ (Option (S x)))
    (ans : (x : X) → S x → (Fin wa → Bool)) (encS : (x : X) → S x ↪ (Fin w → Bool))
    (enc : (x : X) → V x ↪ (Fin wa → Bool)) (h0 : ∀ x, (ψ x).ofLp none = 0)
    (h1 : ∀ x, ‖ψ x‖ = 1) (L : DBLayoutAns U X w wa) (x : X)
    (cont : V x → ProbOracleComp (ClosedPorts U) α) : ProbOracleComp (ClosedPorts U) α :=
  PFunctor.FreeM.liftBind (Sum.inr (Sum.inl
    ⟨wa + (w + 1), L.readEmb x, .unitary (typedReadGateψ (ψ x) (ans x) (encS x) (h0 x) (h1 x))⟩))
    fun _ => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨wa, L.scr, .measure⟩)) fun h =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨wa, L.scr, .unitary (xorConstGate h)⟩))
        fun _ => cont (typedDecode (enc x) h)

/-- The typed read of `RoutedOracle/Basic.lean` on the layout `L` is the read of the uniform cell
states with the answer map `enc` on `L.toAns`, by definition. -/
theorem readStep_eq_ψ [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (L : DBLayout U X w) (x : X)
    (cont : V x → ProbOracleComp (ClosedPorts U) α) :
    readStep enc L x cont =
      readStepψ (fun x => plus (V x)) (fun x => enc x) enc enc (fun _ => plus_none)
        (fun _ => norm_plus) L.toAns x cont :=
  rfl

end ReadStep

/-! ### The machine -/

section Machines

variable {X : Type} [Fintype X] [DecidableEq X] {S : X → Type} [∀ x, Fintype (S x)]
  [∀ x, DecidableEq (S x)] {a w wa : ℕ}

/-- The wires of the query gate in an activation: the lent address and output wires, then the
database in the order of `dbEnum`, the order of `queryWiresEquivAns`. -/
noncomputable def queryActWiresAns :
    Fin (a + wa + Fintype.card X * (w + 1)) ↪ ROWiresAns X w wa ⊕ Fin (a + wa) :=
  appendEmb Function.Embedding.inr (roLayoutAns.dbEnum.trans Function.Embedding.inl)
    fun _ _ => Sum.inr_ne_inl

omit [DecidableEq X] in
theorem queryActWires_eq_ans :
    (queryActWires : Fin (a + w + Fintype.card X * (w + 1)) ↪ ROWires X w ⊕ Fin (a + w)) =
      queryActWiresAns :=
  rfl

/-- **The compressed oracle for a cell state per address and an answer map**: no classical state;
the database of the storage types `S x` on the register `ROWiresAns X w wa`, starting in `|0⟩`, the
empty database. A query routed around `T` applies
`typedQueryGateψ ψ ans encS (routedAddr addr T)` to the lent wires and the database, and a read of
`x` is `readStepψ` on register `x` of the layout `roLayoutAns`, replying a value of `V x`. -/
noncomputable abbrev CompressedROψ (ψ : (x : X) → EuclideanSpace ℂ (Option (S x)))
    (ans : (x : X) → S x → (Fin wa → Bool)) (V : X → Type) [∀ x, Nonempty (V x)]
    (addr : (Fin a → Bool) → Option X) (encS : (x : X) → S x ↪ (Fin w → Bool))
    (enc : (x : X) → V x ↪ (Fin wa → Bool))
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1) :
    QMachine (ROWiresAns X w wa) (fun _ : Empty => Empty) OracleSpec.empty
      (Port.Lend (X := X) a wa) (Port.Reply V) where
  State := Unit
  init := pure ()
  handle
    | .query T => fun _ => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl
        ⟨a + wa + Fintype.card X * (w + 1), queryActWiresAns,
          .unitary (typedQueryGateψ ψ ans encS (routedAddr addr T) h0 h1)⟩)) fun _ =>
        pure ((), ())
    | .read x => fun _ =>
        readStepψ ψ ans encS enc h0 h1 (roLayoutAns.map Function.Embedding.inl) x
          fun v => pure (v, ())

/-- **The link**: with the uniform cell states, the storage and answer both `enc`, and the reply
decoded by `enc`, the machine is `CompressedRO`, by definition. -/
theorem CompressedROψ_eq (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    [∀ x, DecidableEq (V x)] (addr : (Fin a → Bool) → Option X)
    (enc : (x : X) → V x ↪ (Fin w → Bool)) :
    CompressedROψ (fun x => plus (V x)) (fun x => enc x) V addr enc enc (fun _ => plus_none)
        (fun _ => norm_plus) =
      CompressedRO V addr enc :=
  rfl

end Machines

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
