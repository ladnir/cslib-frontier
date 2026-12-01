/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Quantum devices and quantum ports

The device layer of quantum UC executions. Wires are named by a type `W`. A device operation
`QOp W` is one `k`-qubit unitary, or one computational-basis measurement, of distinct wires
`Fin k ↪ W`. Embeddings are injective by type, so there are no malformed operations.

A quantum port of another machine is called with a query together with wires of the caller,
lent for the duration of the call (`QCall`). The lent wires may depend on the query: a call of
the query `q` lends `L q` wires. The callee acts on them as its own wires `L q`.

A quantum actor is an ordinary `Machine` (or program) importing `QPorts W L Q`. Running it on
other wires is `comp` with the stateless `relabel` machine. The only interpreter is the existing
`ProbOracleComp.runWith`, against the device handler `qHandler`, which reuses the native
`DeviceState.evolve` (with `place`) and `DeviceState.measure`.

**Cost model.** Every device operation is one call, whatever its unitary. The budgets built on
these ports therefore bound calls, not time: they are query- and call-bounded notions.

## Main definitions

* `QAction`, `QOp`, `QDevice`, `QOp.map`: device operations on named wires.
* `QCall`, `QPorts`: quantum ports that lend wires, with lending depending on the query.
* `relabel`, `relabelDevice`: running quantum ports on other wires.
* `qHandler`, `jointHandler`: the device handlers over `DeviceState`.
* `QInit.reindex`, `QInit.Off`, `QInit.wireSplit`: moving wires between a register and its
  reference.

## Main results

The statements below are fixed here; their proofs are open obligations.

* `QHandlerMap`: device naturality, an operation on the wires `ι` of a register is the same
  operation on those wires with the other wires moved into the reference.
* `RunWithRelabelDevice`: the same for whole device programs.
* `RunWithReference`: the output law of a device program depends only on the reduced state of
  the wires (and the service state), not on the reference.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder

/-! ### Device operations and quantum ports -/

/-- What one device operation does to its `k` wires. One operation is one call of the device,
whatever its unitary: budgets over device calls are not time bounds. -/
inductive QAction (k : ℕ) : Type where
  /-- Apply an arbitrary `k`-qubit unitary, as one call. -/
  | unitary (U : Gate k)
  /-- Measure the `k` wires in the computational basis. -/
  | measure

/-- A unitary returns nothing; a measurement returns its `k` outcome bits. -/
def QAction.Reply {k : ℕ} : QAction k → Type
  | .unitary _ => Unit
  | .measure => Fin k → Bool

/-- One operation on distinct wires of a register whose wires are named by `W`. -/
structure QOp (W : Type) : Type where
  /-- Number of wires acted on. -/
  arity : ℕ
  /-- The wires, in order. -/
  wires : Fin arity ↪ W
  /-- The operation. -/
  action : QAction arity

/-- The device port of a register with wires `W`. -/
abbrev QDevice (W : Type) : QOp W → Type := fun op => op.action.Reply

/-- Rename the wires of an operation. The reply type is unchanged definitionally. -/
def QOp.map {W W' : Type} (f : W ↪ W') (op : QOp W) : QOp W' :=
  ⟨op.arity, op.wires.trans f, op.action⟩

/-- The caller's view of a quantum port `Q` whose call of the query `q` lends `L q` wires: a query
`q` of `Q` with the caller's wires `e : L q ↪ W`. The reply is `Q`'s classical reply. -/
abbrev QCall {ι : Type} (W : Type) (L : ι → Type) (Q : ι → Type) :
    (Σ q : ι, L q ↪ W) → Type :=
  fun p => Q p.1

/-- The quantum ports of an actor with wires `W`: its device, and one quantum port `Q` of another
machine whose call of `q` lends `L q` wires. -/
abbrev QPorts {ι : Type} (W : Type) (L : ι → Type) (Q : ι → Type) :=
  QDevice W ⊕ₒ QCall W L Q

variable {ιQ ιJ : Type} {W W' : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}

/-- The stateless machine running an actor's quantum ports on the wires `f` of a larger register.
Lent wires are renamed with the device. Classical ports `J` pass through unchanged. -/
def relabel (f : W ↪ W') : Machine (QPorts W' L Q ⊕ₒ J) (QPorts W L Q ⊕ₒ J) where
  State := PUnit
  init := pure PUnit.unit
  handle
    | .inl (.inl op) => StateT.lift
        (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inl (op.map f))))
    | .inl (.inr ⟨q, e⟩) => StateT.lift
        (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inr ⟨q, e.trans f⟩)))
    | .inr j => StateT.lift (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inr j))

/-- Rename the device calls of a program that uses only a device. -/
def relabelDevice {α : Type} (f : W ↪ W') (p : ProbOracleComp (QDevice W) α) :
    ProbOracleComp (QDevice W') α :=
  ProbOracleComp.simulate
    (fun (op : QOp W) => ProbOracleComp.query (spec := QDevice W') (op.map f)) p

/-! ### The device handler -/

/-- The device handler of an `N`-wire register entangled with a reference. It reuses the native
`DeviceState.evolve` with `place`, and `DeviceState.measure`. -/
noncomputable def qHandler {N : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref] :
    (op : QOp (Fin N)) → StateT (DeviceState N Ref σ) PMF (QDevice (Fin N) op)
  | ⟨_, w, .unitary U⟩ => fun s => PMF.pure ((), s.evolve (place w U))
  | ⟨k, w, .measure⟩ => fun s => s.measure (Outcome := Fin k → Bool) (fun x => x ∘ w)

/-- The device of a register split into two blocks, the first block's wires first. -/
noncomputable def jointHandler {a b : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (op : QOp (Fin a ⊕ Fin b)) : StateT (DeviceState (a + b) Ref σ) PMF (QDevice _ op) :=
  qHandler (op.map finSumFinEquiv.toEmbedding)

/-! ### Moving wires into the reference -/

namespace QInit

/-- Relabel the index of a joint state along an equivalence. -/
def reindex {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R'] {σ : Type}
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    DeviceState k R' σ where
  density := s.density.submatrix e e
  isDensityMatrix :=
    ⟨s.isDensityMatrix.posSemidef.submatrix _,
      (e.sum_comp (fun p => s.density p p)).trans s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

/-- The wires off an embedding. -/
abbrev Off {k N : ℕ} (ι : Fin k ↪ Fin N) := {j : Fin N // ¬∃ i, ι i = j}

/-- Split a register into the wires of `ι` and the rest, and move the rest into the reference. -/
noncomputable def wireSplit {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) :
    (Fin k → Bool) × ((Off ι → Bool) × R) ≃ (Fin N → Bool) × R :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (splitEquiv ι).symm (Equiv.refl R))

end QInit

/-! ### Open obligations

The statements are fixed. Each `Prop` below is proved by the theorem of the same name in
lower camel case (`QHandlerMap` by `qHandler_map`), currently collected in
`CslibFrontier.Crypto.Protocols.UC.Quantum.Skeleton`. -/

/-- Statement of `qHandler_map`, **device naturality**: an operation on the wires `ι` of a
register is the same operation on a register of those wires whose reference also holds the other
wires. -/
def QHandlerMap : Prop :=
  ∀ {k N : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref] (ι : Fin k ↪ Fin N)
    (op : QOp (Fin k)) (s : DeviceState N Ref σ),
    qHandler (op.map ι) s =
      (qHandler op (QInit.reindex (QInit.wireSplit ι) s)).map
        (fun p => (p.1, QInit.reindex (QInit.wireSplit ι).symm p.2))

/-- Statement of `runWith_relabelDevice`: a device program run on the wires `ι` of a register is
the same program run on those wires, with the other wires in the reference. -/
def RunWithRelabelDevice : Prop :=
  ∀ {k N : ℕ} {Ref σ α : Type} [Fintype Ref] [DecidableEq Ref] (ι : Fin k ↪ Fin N)
    (p : ProbOracleComp (QDevice (Fin k)) α) (s : DeviceState N Ref σ),
    ProbOracleComp.runWith qHandler (relabelDevice ι p) s =
      (ProbOracleComp.runWith qHandler p (QInit.reindex (QInit.wireSplit ι) s)).map
        (fun x => (x.1, QInit.reindex (QInit.wireSplit ι).symm x.2))

/-- Statement of `runWith_reference`, **the reference is unobservable**: the output law of a
device program depends only on the reduced state of the wires and on the service state. In
particular a product reference factor, or a reindexing of the reference, changes nothing. -/
def RunWithReference : Prop :=
  ∀ {N : ℕ} {R₁ R₂ σ α : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    (p : ProbOracleComp (QDevice (Fin N)) α) (s₁ : DeviceState N R₁ σ)
    (s₂ : DeviceState N R₂ σ),
    partialTraceRight s₁.density = partialTraceRight s₂.density →
    s₁.serviceState = s₂.serviceState →
    (ProbOracleComp.runWith qHandler p s₁).map Prod.fst =
      (ProbOracleComp.runWith qHandler p s₂).map Prod.fst

end Cslib.Crypto.Protocols.UC.Quantum
