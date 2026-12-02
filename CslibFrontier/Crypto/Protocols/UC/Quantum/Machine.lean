/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Device
public import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Quantum machines

A quantum machine `QMachine O LI I LE E` is a `Machine I E` with a private register of wires `O`
and ports that lend wires. A call of the export `q` lends `LE q` wires of the caller; the activation
acts on its own wires and the lent ones (`O ⊕ LE q`), and its call of the import `i` lends `LI i` of
them. A classical port lends `Empty`, and a classical machine is a machine with `O = Empty` whose
imports lend nothing (`QMachine.ofMachine`).

A quantum machine placed below a caller with wires `WC` is an ordinary cslib `Machine`
(`QMachine.host`): the caller's device calls pass through, and a call lending `e` runs the
activation with its own wires on the right of the caller's and its lent wires at `e`. So `link`,
`runFrom` and `runWith` are the classical ones. Sequential composition `QMachine.comp` is
`Machine.comp` of the hosted machines, with the wires put back in the local order; the registers
add. The only quantum-specific step is closing the device (`QMachine.run`): the register of the
caller and the machine is placed in a finite register (`Wires`), the machine's wires start in
`|0⟩`, and the program runs against the device handler.

## Main definitions

* `QMachine`, `QFunctionality`: quantum machines, and those without a register.
* `wireMap`, `resolve`: renaming wires, and placing an activation's wires below a caller.
* `QMachine.host`, `QMachine.comp`, `QMachine.ofMachine`, `QMachine.IsBounded`.
* `liftC`: a classical call, lending no wires.
* `Wires`, `closedHandler`, `QMachine.run`: closing the device.

## Main results

* `QMachine.host_runFrom_wireMap`: `host` is natural in the caller's wires.
* `QMachine.host_comp_handle`, `QMachine.host_comp_link`: hosting a composition is composing the
  hosts, up to the order of the wires.
* `QMachine.ofMachine_host_runFrom`, `QMachine.ofMachine_host_link`: a hosted classical machine
  answers classical calls as the machine does.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-! ### The machine -/

/-- A quantum machine: `Machine` with a private register of wires `O` and ports that lend wires.
A call of the export `q` lends `LE q` wires of the caller; the activation acts on the device of its
own and the lent wires, `O ⊕ LE q`, and its call of the import `i` lends `LI i` of them. A
classical port lends `Empty`, and a classical machine has `O = Empty` (`QMachine.ofMachine`). The
register starts in `|0⟩` (`QMachine.run`). -/
structure QMachine (O : Type) {ιI ιE : Type} (LI : ιI → Type) (I : ιI → Type)
    (LE : ιE → Type) (E : ιE → Type) : Type 1 where
  /-- The private classical state. -/
  State : Type
  /-- The initial state sampler. -/
  init : ProbComp State
  /-- The activation answering `q`, over the device of `O ⊕ LE q` and the imports. -/
  handle : (q : ιE) → StateT State (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q)

/-- A functionality: a quantum machine with no register. Its ports may lend wires, on which it
acts during the call, but it keeps no quantum state between activations. Functionalities with
quantum state would be `QMachine O` for a nonempty `O`; nothing else changes. -/
abbrev QFunctionality {ιI ιE : Type} (LI : ιI → Type) (I : ιI → Type) (LE : ιE → Type)
    (E : ιE → Type) : Type 1 :=
  QMachine Empty LI I LE E

variable {O OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- Rename the wires of every device operation and of every lent set. -/
@[expose] def wireMap {ι : Type} {L Q : ι → Type} {V V' : Type} (f : V ↪ V') :
    (q : QOp V ⊕ (Σ g : ι, L g ↪ V)) → ProbOracleComp (QPorts V' L Q) ((QPorts V L Q) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V' L Q) (.inl (op.map f))
  | .inr ⟨g, e⟩ => ProbOracleComp.query (spec := QPorts V' L Q) (.inr ⟨g, e.trans f⟩)

/-- Where an activation's wires lie below a caller with wires `WC`, for a call lending `e`: its own
wires on the right of the caller's, its lent wires at `e`. Injective by construction. -/
@[expose] def resolve {LE' WC : Type} (e : LE' ↪ WC) : O ⊕ LE' ↪ WC ⊕ O :=
  (Function.Embedding.sumMap (Function.Embedding.refl O) e).trans
    (Equiv.sumComm O WC).toEmbedding

namespace QMachine

/-- The machine placed below a caller whose wires are `WC`: an ordinary cslib `Machine`. The
caller's device calls pass through, on the left of the joint register; a call lending `e` runs the
activation on `resolve e`. -/
@[expose, reducible] def host (M : QMachine O LI I LE E) (WC : Type) :
    Machine (QPorts (WC ⊕ O) LI I) (QPorts WC LE E) where
  State := M.State
  init := M.init
  handle
    | .inl op => StateT.lift (ProbOracleComp.query (spec := QPorts (WC ⊕ O) LI I)
        (.inl (op.map Function.Embedding.inl)))
    | .inr ⟨q, e⟩ => fun s =>
        ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s)

/-- Sequential composition, as `Machine.comp`: `A.comp P` answers a query of `A`'s exports by
running `A`'s activation, whose calls to `J` are answered by `P`. The registers add. It is
`Machine.comp` of the two hosted machines, with the wires put back in the local order. -/
@[expose, reducible] def comp (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) :
    QMachine (OA ⊕ OP) LI I LE E where
  State := A.State × P.State
  init := do
    let sP ← P.init
    let sA ← A.init
    return (sA, sP)
  handle q := fun s =>
    ProbOracleComp.simulate
      (wireMap ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding)
      ((((A.host (LE q)).comp (P.host (LE q ⊕ OA))).handle
        (.inr ⟨q, Function.Embedding.refl _⟩)).run s)

/-- The per-activation call budget `t`, as `Machine.IsBounded`: the initial sampler and every
activation, from every state, make at most `t` calls on every path. Device operations, port calls
and private samples all count; one arbitrary unitary is one call. -/
@[expose] def IsBounded (M : QMachine O LI I LE E) (t : ℕ) : Prop :=
  M.init.IsQueryBounded t ∧ ∀ q s, ((M.handle q).run s).IsQueryBounded t

/-- A larger budget is still a budget. -/
theorem IsBounded.mono {M : QMachine O LI I LE E} {t t' : ℕ} (h : M.IsBounded t)
    (htt' : t ≤ t') : M.IsBounded t' :=
  ⟨h.1.mono htt', fun q s => (h.2 q s).mono htt'⟩

end QMachine

/-! ### Laws of `host` -/

/-- Comparing two machines with the same state through `Prod.map id id`. -/
private theorem map_prodMap_id {m : Type → Type} [Functor m] [LawfulFunctor m] {β σ : Type}
    (x : m (β × σ)) : Prod.map _root_.id _root_.id <$> x = x := by
  simp

/-- Renaming twice is renaming along the composite. -/
theorem simulate_wireMap_wireMap {ι : Type} {L Q : ι → Type} {V V' V'' β : Type} (f : V ↪ V')
    (g : V' ↪ V'') (p : ProbOracleComp (QPorts V L Q) β) :
    ProbOracleComp.simulate (wireMap g) (ProbOracleComp.simulate (wireMap f) p) =
      ProbOracleComp.simulate (wireMap (f.trans g)) p := by
  rw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨i, e⟩ <;> exact ProbOracleComp.simulate_query _ _

/-- Renaming the caller's wires after resolving is resolving the renamed lending. -/
theorem resolve_trans_sumMap {LE' WC WC' : Type} (e : LE' ↪ WC) (f : WC ↪ WC') :
    (resolve (O := O) e).trans (Function.Embedding.sumMap f (Function.Embedding.refl O)) =
      resolve (e.trans f) := by
  ext x; rcases x with o | l <;> rfl

namespace QMachine

/-- A device call of the caller passes through, on the left of the joint register. -/
theorem host_handle_inl (M : QMachine O LI I LE E) (WC : Type) (op : QOp WC) (s : M.State) :
    ((M.host WC).handle (.inl op)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (WC ⊕ O) LI I) (.inl (op.map Function.Embedding.inl)) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- A call lending `e` runs the activation with its wires resolved by `e`. -/
theorem host_handle_inr (M : QMachine O LI I LE E) (WC : Type) (q : ιE) (e : LE q ↪ WC)
    (s : M.State) :
    ((M.host WC).handle (.inr ⟨q, e⟩)).run s =
      ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s) := rfl

/-- One activation of a composition, unfolded. -/
theorem comp_handle_run (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (q : ιE)
    (s : A.State × P.State) :
    ((A.comp P).handle q).run s =
      ProbOracleComp.simulate
        (wireMap ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding)
        (Equiv.prodAssoc _ _ _ <$> (P.host (LE q ⊕ OA)).runFrom
          (ProbOracleComp.simulate (wireMap (resolve (Function.Embedding.refl (LE q))))
            ((A.handle q).run s.1)) s.2) := rfl

/-- `host` is natural in the caller's wires, call by call. -/
theorem host_wireMap_handle (M : QMachine O LI I LE E) {WC WC' : Type}
    (f : WC ↪ WC') (q : QOp WC ⊕ (Σ i : ιE, LE i ↪ WC)) (s : M.State) :
    (M.host WC').runFrom (wireMap f q) s =
      ProbOracleComp.simulate (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
        (((M.host WC).handle q).run s) := by
  rcases q with op | ⟨i, e⟩ <;> refine (Machine.runFrom_query (M.host WC') _ s).trans ?_
  · rfl
  · rw [host_handle_inr, host_handle_inr, simulate_wireMap_wireMap, resolve_trans_sumMap]

/-- **Naturality of `host`**: renaming the caller's wires renames the hosted machine's. -/
theorem host_runFrom_wireMap (M : QMachine O LI I LE E) {WC WC' β : Type}
    (f : WC ↪ WC') (Y : ProbOracleComp (QPorts WC LE E) β) (s : M.State) :
    (M.host WC').runFrom (ProbOracleComp.simulate (wireMap f) Y) s =
      ProbOracleComp.simulate (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
        ((M.host WC).runFrom Y s) := by
  refine (Machine.runFrom_simulate_left (M.host WC') (M.host WC) _root_.id (wireMap f)
    (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
    (fun q s => (M.host_wireMap_handle f q s).trans (map_prodMap_id _).symm) Y s).trans ?_
  exact map_prodMap_id _

/-- **Hosting a composition is composing the hosts**, activation by activation, up to the order
of the wires. -/
theorem host_comp_handle (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
    (WC : Type) (q : QOp WC ⊕ (Σ i : ιE, LE i ↪ WC)) (s : A.State × P.State) :
    (((A.comp P).host WC).handle q).run s =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        ((((A.host WC).comp (P.host (WC ⊕ OA))).handle q).run s) := by
  rcases s with ⟨sA, sP⟩
  change _ = ProbOracleComp.simulate _ (Equiv.prodAssoc _ _ _ <$>
    (P.host (WC ⊕ OA)).runFrom (((A.host WC).handle q).run sA) sP)
  rcases q with op | ⟨q, e⟩
  · rfl
  · have hres : resolve (O := OA) e = (resolve (Function.Embedding.refl (LE q))).trans
        (Function.Embedding.sumMap e (Function.Embedding.refl OA)) :=
      (resolve_trans_sumMap (Function.Embedding.refl (LE q)) e).symm
    have hwires : ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding.trans
          (resolve e) =
        (Function.Embedding.sumMap (Function.Embedding.sumMap e (Function.Embedding.refl OA))
          (Function.Embedding.refl OP)).trans (Equiv.sumAssoc WC OA OP).toEmbedding := by
      ext x; rcases x with (l | a) | p <;> rfl
    rw [host_handle_inr, comp_handle_run, host_handle_inr, hres, ← simulate_wireMap_wireMap,
      host_runFrom_wireMap P (Function.Embedding.sumMap e (Function.Embedding.refl OA))]
    simp only [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, hwires]

/-- Hosting a composition is composing the hosts, up to the order of the wires: a program linked
against the hosted composition is the program linked against the composed hosts, with its wires
reassociated. -/
theorem host_comp_link (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
    (WC : Type) (Z : ProbOracleComp (QPorts WC LE E) α) :
    ((A.comp P).host WC).link Z =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        (((A.host WC).comp (P.host (WC ⊕ OA))).link Z) :=
  Machine.link_simulate ((A.comp P).host WC) ((A.host WC).comp (P.host (WC ⊕ OA))) _root_.id
    (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding) (id_map _).symm
    (fun q s => (A.host_comp_handle P WC q s).trans (map_prodMap_id _).symm) Z

end QMachine

/-! ### Classical machines -/

/-- Lending from an empty family lends nothing: a sum of empty families is empty. -/
instance isEmpty_sumElim {β γ : Type} {f : β → Type} {g : γ → Type} [∀ b, IsEmpty (f b)]
    [∀ c, IsEmpty (g c)] (x : β ⊕ γ) : IsEmpty (Sum.elim f g x) :=
  match x with
  | .inl b => inferInstanceAs (IsEmpty (f b))
  | .inr c => inferInstanceAs (IsEmpty (g c))

/-- A classical call: the query, lending no wires. -/
abbrev liftC {ι V : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι) :
    ProbOracleComp (QPorts V L Q) (Q i) :=
  ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, Function.Embedding.ofIsEmpty⟩)

/-- A classical machine is a quantum machine with no register (a `QFunctionality`) whose imports
lend nothing; it ignores the wires its callers lend. Its calls are made by `liftC`. -/
@[expose, reducible] def QMachine.ofMachine (LI : ιI → Type) (LE : ιE → Type)
    [∀ i, IsEmpty (LI i)] (M : Machine I E) : QMachine Empty LI I LE E where
  State := M.State
  init := M.init
  handle q := fun s => ProbOracleComp.simulate liftC ((M.handle q).run s)

/-- Lending no wires is lending the empty embedding: the lending of a classical call is unique
only propositionally. -/
theorem query_eq_liftC {ι V : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι)
    (e : L i ↪ V) : ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, e⟩) = liftC i := by
  rw [show e = Function.Embedding.ofIsEmpty from Function.Embedding.ext fun x => isEmptyElim x]

/-- `query_eq_liftC` under a continuation. -/
theorem bind_query_eq_liftC {ι V β : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι)
    (e : L i ↪ V) (k : Q i → ProbOracleComp (QPorts V L Q) β) :
    ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, e⟩) >>= k = liftC i >>= k := by
  rw [query_eq_liftC]

/-- Renaming the wires of a classical program changes nothing. -/
theorem simulate_wireMap_liftC {ι V V' β : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)]
    (f : V ↪ V') (p : ProbOracleComp Q β) :
    ProbOracleComp.simulate (wireMap (L := L) (Q := Q) f)
        (ProbOracleComp.simulate (liftC (V := V)) p) =
      ProbOracleComp.simulate (liftC (V := V')) p := by
  rw [ProbOracleComp.simulate_simulate]
  exact congrArg (fun h => ProbOracleComp.simulate h p) (funext fun i =>
    (ProbOracleComp.simulate_query _ _).trans (query_eq_liftC i _))

/-- A program with no imports, run in any interface, is its private sampling. -/
theorem simulate_closed {ι' β : Type} {spec' : ι' → Type}
    (h : (q : Empty) → ProbOracleComp spec' (OracleSpec.empty q))
    (p : ProbOracleComp OracleSpec.empty β) :
    ProbOracleComp.simulate h p = ProbOracleComp.sample (Machine.closeProgram p) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      Machine.closeProgram_bind, Machine.closeProgram_sample, ProbOracleComp.sample_bind, ih]
  | query_bind q cont ih => exact q.elim

namespace QMachine

variable [∀ i, IsEmpty (LI i)] [∀ q, IsEmpty (LE q)]

/-- The hosted classical machine answers classical calls as the machine does. -/
theorem ofMachine_host_runFrom (M : Machine I E) (WC : Type) {β : Type}
    (Y : ProbOracleComp E β) (s : M.State) :
    ((ofMachine LI LE M).host WC).runFrom
        (ProbOracleComp.simulate (liftC (V := WC) (L := LE)) Y) s =
      ProbOracleComp.simulate (liftC (V := WC ⊕ Empty) (L := LI)) (M.runFrom Y s) := by
  refine (Machine.runFrom_simulate_left ((ofMachine LI LE M).host WC) M _root_.id liftC liftC
    (fun q s => (Machine.runFrom_query _ _ _).trans <|
      (simulate_wireMap_liftC (resolve (O := Empty) (Function.Embedding.ofIsEmpty : LE q ↪ WC))
        ((M.handle q).run s)).trans (map_prodMap_id _).symm) Y s).trans ?_
  exact map_prodMap_id _

/-- A classical program linked against a hosted classical machine is the program linked against
the machine. -/
theorem ofMachine_host_link (M : Machine I E) (WC : Type) {β : Type}
    (Z : ProbOracleComp E β) :
    ((ofMachine LI LE M).host WC).link (ProbOracleComp.simulate (liftC (V := WC) (L := LE)) Z) =
      ProbOracleComp.simulate (liftC (V := WC ⊕ Empty) (L := LI)) (M.link Z) := by
  simp only [Machine.link, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_map]
  exact bind_congr fun s => congrArg _ (ofMachine_host_runFrom M WC Z s)

end QMachine

/-! ### Closing the device -/

/-- A wire type with a chosen position in a finite register. -/
class Wires (W : Type) where
  /-- The number of wires. -/
  card : ℕ
  /-- Their positions. -/
  equiv : W ≃ Fin card

instance (k : ℕ) : Wires (Fin k) := ⟨k, Equiv.refl _⟩

instance : Wires Empty := ⟨0, Equiv.equivOfIsEmpty _ _⟩

instance {A B : Type} [Wires A] [Wires B] : Wires (A ⊕ B) :=
  ⟨Wires.card A + Wires.card B, (Equiv.sumCongr Wires.equiv Wires.equiv).trans finSumFinEquiv⟩

/-- The device of a whole register `V`, placed by `Wires`; there are no other imports left. -/
@[expose] noncomputable def closedHandler (V : Type) [Wires V] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] :
    (q : QOp V ⊕ (Σ g : Empty, (fun _ : Empty => Empty) g ↪ V)) →
      StateT (DeviceState (Wires.card V) Ref Unit) PMF
        ((QPorts V (fun _ : Empty => Empty) OracleSpec.empty) q)
  | .inl op => qHandler (op.map (Wires.equiv (W := V)).toEmbedding)
  | .inr ⟨g, _⟩ => g.elim

/-- Run a program with wires `WZ` against a closed machine, from a state `ρ` of the program's
wires entangled with a reference: `Machine.link` of the hosted machine, then the device handler,
with the machine's register appended in `|0⟩`. The classical `Machine.run` is this with
`closeProgram` in place of the device handler. -/
@[expose] noncomputable def QMachine.run {WZ : Type} [Wires WZ] [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : PMF α :=
  (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) ((M.host WZ).link Z)
    (zeroExtend ρ (Wires.card O))).map Prod.fst

end Cslib.Crypto.Protocols.UC.Quantum
