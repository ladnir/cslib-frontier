/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (statement-level spike, not for merge)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Device
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Embedding
public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Linking
public import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Spike: one machine type with a register and lending ports

Statement-level check of the unified design. `QMachine` is `Machine` with a private register `O`
and ports that lend wires. `QMachine.host` turns it into an ordinary cslib `Machine`, so `link`,
`comp` and `runWith` are the classical ones. The UC execution is the classical formula.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Unified

open Cslib.Quantum
open scoped NNReal ComplexOrder

/-! ### The machine -/

/-- `Machine` with a private register `O`. A call of the export `q` lends `LE q` wires; the
activation acts on its own and the lent wires, and its call of the import `i` lends `LI i` of
them. A classical port lends `Empty`; a classical machine has `O = Empty`. -/
structure QMachine (O : Type) {ιI ιE : Type} (LI : ιI → Type) (I : ιI → Type)
    (LE : ιE → Type) (E : ιE → Type) : Type 1 where
  /-- The private classical state. -/
  State : Type
  /-- The initial state sampler. -/
  init : ProbComp State
  /-- The activation answering `q`, over the device of `O ⊕ LE q` and the imports. -/
  handle : (q : ιE) → StateT State (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q)

variable {O OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- Rename the wires of every device operation and of every lent set. -/
def wireMap {ι : Type} {L Q : ι → Type} {V V' : Type} (f : V ↪ V') :
    (q : QOp V ⊕ (Σ g : ι, L g ↪ V)) → ProbOracleComp (QPorts V' L Q) ((QPorts V L Q) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V' L Q) (.inl (op.map f))
  | .inr ⟨g, e⟩ => ProbOracleComp.query (spec := QPorts V' L Q) (.inr ⟨g, e.trans f⟩)

/-- Own wires on the right of the caller's namespace, lent wires at `e`. -/
def resolve {LE' WC : Type} (e : LE' ↪ WC) : O ⊕ LE' ↪ WC ⊕ O :=
  (Function.Embedding.sumMap (Function.Embedding.refl O) e).trans
    (Equiv.sumComm O WC).toEmbedding

/-- The machine placed below a caller whose wires are `WC`: an ordinary cslib `Machine`. The
caller's device calls pass through; a call lending `e` runs the activation on `resolve e`. -/
@[reducible] def QMachine.host (M : QMachine O LI I LE E) (WC : Type) :
    Machine (QPorts (WC ⊕ O) LI I) (QPorts WC LE E) where
  State := M.State
  init := M.init
  handle
    | .inl op => StateT.lift (ProbOracleComp.query (spec := QPorts (WC ⊕ O) LI I)
        (.inl (op.map Function.Embedding.inl)))
    | .inr ⟨q, e⟩ => fun s =>
        ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s)

/-- Sequential composition, as `Machine.comp`: the registers add. It is `Machine.comp` of the two
hosted machines, with the wires put back in the local order. -/
@[reducible] def QMachine.comp (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) :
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

/-! ### Laws of `host` -/

/-- Comparing two machines with the same state through `Prod.map id id`. -/
theorem map_prodMap_id {m : Type → Type} [Functor m] [LawfulFunctor m] {β σ : Type}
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

theorem QMachine.host_handle_inl (M : QMachine O LI I LE E) (WC : Type) (op : QOp WC)
    (s : M.State) :
    ((M.host WC).handle (.inl op)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (WC ⊕ O) LI I) (.inl (op.map Function.Embedding.inl)) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

theorem QMachine.host_handle_inr (M : QMachine O LI I LE E) (WC : Type) (q : ιE)
    (e : LE q ↪ WC) (s : M.State) :
    ((M.host WC).handle (.inr ⟨q, e⟩)).run s =
      ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s) := rfl

theorem QMachine.comp_handle_run (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
    (q : ιE) (s : A.State × P.State) :
    ((A.comp P).handle q).run s =
      ProbOracleComp.simulate
        (wireMap ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding)
        (Equiv.prodAssoc _ _ _ <$> (P.host (LE q ⊕ OA)).runFrom
          (ProbOracleComp.simulate (wireMap (resolve (Function.Embedding.refl (LE q))))
            ((A.handle q).run s.1)) s.2) := rfl

/-- `host` is natural in the caller's wires, call by call. -/
theorem QMachine.host_wireMap_handle (M : QMachine O LI I LE E) {WC WC' : Type}
    (f : WC ↪ WC') (q : QOp WC ⊕ (Σ i : ιE, LE i ↪ WC)) (s : M.State) :
    (M.host WC').runFrom (wireMap f q) s =
      ProbOracleComp.simulate (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
        (((M.host WC).handle q).run s) := by
  rcases q with op | ⟨i, e⟩ <;> refine (Machine.runFrom_query (M.host WC') _ s).trans ?_
  · rfl
  · rw [host_handle_inr, host_handle_inr, simulate_wireMap_wireMap, resolve_trans_sumMap]

/-- **Naturality of `host`**: renaming the caller's wires renames the hosted machine's. -/
theorem QMachine.host_runFrom_wireMap (M : QMachine O LI I LE E) {WC WC' β : Type}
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
theorem QMachine.host_comp_handle (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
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

/-- Hosting a composition is composing the hosts, up to the order of the wires. -/
theorem QMachine.host_comp_link (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
    (WC : Type) (Z : ProbOracleComp (QPorts WC LE E) α) :
    ((A.comp P).host WC).link Z =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        (((A.host WC).comp (P.host (WC ⊕ OA))).link Z) :=
  Machine.link_simulate ((A.comp P).host WC) ((A.host WC).comp (P.host (WC ⊕ OA))) _root_.id
    (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding) (id_map _).symm
    (fun q s => (A.host_comp_handle P WC q s).trans (map_prodMap_id _).symm) Z

/-- A classical machine is a machine with no register whose ports lend nothing. -/
@[reducible] def ofMachine (LI : ιI → Type) (LE : ιE → Type) [∀ i, IsEmpty (LI i)]
    (M : Machine I E) :
    QMachine Empty LI I LE E where
  State := M.State
  init := M.init
  handle q := fun s =>
    ProbOracleComp.simulate
      (fun i => ProbOracleComp.query (spec := QPorts (Empty ⊕ LE q) LI I)
        (.inr ⟨i, Function.Embedding.ofIsEmpty⟩))
      ((M.handle q).run s)

instance {β γ : Type} {f : β → Type} {g : γ → Type} [∀ b, IsEmpty (f b)] [∀ c, IsEmpty (g c)]
    (x : β ⊕ γ) : IsEmpty (Sum.elim f g x) :=
  match x with
  | .inl b => inferInstanceAs (IsEmpty (f b))
  | .inr c => inferInstanceAs (IsEmpty (g c))

/-! ### Classical machines never touch a wire -/

section Classical

/-- A classical call: the query, lending no wires. `ofMachine` makes its calls by `liftC`. -/
abbrev liftC {ι V : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι) :
    ProbOracleComp (QPorts V L Q) (Q i) :=
  ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, Function.Embedding.ofIsEmpty⟩)

/-- Lending no wires is lending the empty embedding. -/
theorem query_eq_liftC {ι V : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι)
    (e : L i ↪ V) : ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, e⟩) = liftC i := by
  rw [show e = Function.Embedding.ofIsEmpty from Function.Embedding.ext fun x => isEmptyElim x]

theorem bind_query_eq_liftC {ι V β : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι)
    (e : L i ↪ V) (k : Q i → ProbOracleComp (QPorts V L Q) β) :
    ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, e⟩) >>= k = liftC i >>= k := by
  rw [query_eq_liftC]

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

/-- `StateT.run_map` over any interface. -/
theorem stateT_run_map {ι σ α β : Type} {spec : ι → Type} (f : α → β)
    (x : StateT σ (ProbOracleComp spec) α) (s : σ) :
    (f <$> x).run s = (fun p => (f p.1, p.2)) <$> x.run s :=
  StateT.run_map f x s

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

theorem ofMachine_host_link (M : Machine I E) (WC : Type) {β : Type}
    (Z : ProbOracleComp E β) :
    ((ofMachine LI LE M).host WC).link (ProbOracleComp.simulate (liftC (V := WC) (L := LE)) Z) =
      ProbOracleComp.simulate (liftC (V := WC ⊕ Empty) (L := LI)) (M.link Z) := by
  simp only [Machine.link, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_map]
  exact bind_congr fun s => congrArg _ (ofMachine_host_runFrom M WC Z s)

theorem liftRightProgram_eq_simulate {ιL ιR β : Type} (L : ιL → Type) {R : ιR → Type}
    (p : ProbOracleComp R β) :
    Machine.liftRightProgram L p =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := L ⊕ₒ R) (.inr q)) p := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]

end Classical

/-- Per-activation call budget, the classical one on the hosted machine. -/
def QMachine.IsBounded (M : QMachine O LI I LE E) (t : ℕ) : Prop :=
  ∀ WC : Type, (M.host WC).IsBounded t

/-! ### Closing the device: the only quantum-specific step -/

/-- A wire type with a chosen position in a finite register. -/
class Wires (W : Type) where
  /-- Number of wires. -/
  card : ℕ
  /-- Their positions. -/
  equiv : W ≃ Fin card

instance (k : ℕ) : Wires (Fin k) := ⟨k, Equiv.refl _⟩
instance : Wires Empty := ⟨0, Equiv.equivOfIsEmpty _ _⟩
instance {A B : Type} [Wires A] [Wires B] : Wires (A ⊕ B) :=
  ⟨Wires.card A + Wires.card B, (Equiv.sumCongr Wires.equiv Wires.equiv).trans finSumFinEquiv⟩

/-- The device of the whole register; there are no other imports left. -/
noncomputable def closedHandler (V : Type) [Wires V] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] :
    (q : QOp V ⊕ (Σ g : Empty, (fun _ : Empty => Empty) g ↪ V)) →
      StateT (DeviceState (Wires.card V) Ref Unit) PMF
        ((QPorts V (fun _ : Empty => Empty) OracleSpec.empty) q)
  | .inl op => qHandler (op.map (Wires.equiv (W := V)).toEmbedding)
  | .inr ⟨g, _⟩ => g.elim

/-- Append `b` wires in state `0` to a basis index. -/
def zeroIndex {a : ℕ} (b : ℕ) (x : Fin a → Bool) : Fin (a + b) → Bool :=
  Fin.append x fun _ => false

theorem zeroIndex_injective {a : ℕ} (b : ℕ) : Function.Injective (zeroIndex (a := a) b) :=
  fun x y h => funext fun i => by simpa [zeroIndex] using congrFun h (Fin.castAdd b i)

/-- `ρ ⊗ |0^b⟩⟨0^b|`, as the conjugation of `ρ` by the isometry `zeroIndex`: machine registers
start in `|0⟩`, and only the caller's wires and the reference carry an arbitrary state. This is
`QInit.padAdv` with an empty environment block, without its `0 + b` cast. -/
noncomputable def zeroExtend {a : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState a Ref Unit) (b : ℕ) : DeviceState (a + b) Ref Unit where
  density := densityConj (QInit.embedMatrix (Prod.map (zeroIndex b) (id : Ref → Ref))) ρ.density
  isDensityMatrix := ρ.isDensityMatrix.densityConj
    (QInit.embedMatrix_isometry ((zeroIndex_injective b).prodMap Function.injective_id))
  serviceState := ()

/-- Run a program with wires `WZ` against a closed machine: `Machine.link` of the hosted machine,
then the device handler. The classical `Machine.run` is this with `closeProgram`. -/
noncomputable def QMachine.run {WZ : Type} [Wires WZ] [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : PMF α :=
  (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) ((M.host WZ).link Z)
    (zeroExtend ρ (Wires.card O))).map Prod.fst

/-! ### The classical combinators, with lending -/

section Combinators

variable {ιL ιR : Type} {LR : ιR → Type} {R : ιR → Type}

/-- Send the imports `R` to the right summand of `L ⊕ₒ R`. -/
def liftImports (LL : ιL → Type) (L : ιL → Type) {V : Type} :
    (q : QOp V ⊕ (Σ g : ιR, LR g ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) ((QPorts V LR R) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inl op)
  | .inr ⟨g, e⟩ =>
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inr ⟨.inr g, e⟩)

/-- `Machine.liftRight`: the port `L` passes through, with the wires lent to it re-lent. -/
def QMachine.liftRight (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E) :
    QMachine O (Sum.elim LL LR) (L ⊕ₒ R) (Sum.elim LL LE) (L ⊕ₒ E) where
  State := M.State
  init := M.init
  handle
    | .inl p => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LL p) (Sum.elim LL LR) (L ⊕ₒ R))
        (.inr ⟨.inl p, Function.Embedding.inr⟩))
    | .inr q => fun s => ProbOracleComp.simulate (liftImports LL L) ((M.handle q).run s)

/-- `shareRight` of `UC/GlobalSetup.lean`: the imports are also exported, re-lending. -/
def QMachine.shareRight (M : QMachine O LI I LE E) :
    QMachine O LI I (Sum.elim LE LI) (E ⊕ₒ I) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query (spec := QPorts (O ⊕ LI i) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩))

end Combinators

section ClassicalCombinators

/-- `QMachine.liftRight` of a classical machine is the classical `Machine.liftRight`. -/
theorem liftRight_ofMachine {ιL ιR : Type} (LL L : ιL → Type) {LR R : ιR → Type}
    [∀ p, IsEmpty (LL p)] [∀ r, IsEmpty (LR r)] (M : Machine R E) :
    (ofMachine LR LE M).liftRight LL L =
      ofMachine (Sum.elim LL LR) (Sum.elim LL LE) (Machine.liftRight L M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with p | q
  · exact (bind_query_eq_liftC _ _ _).trans rfl
  · refine (ProbOracleComp.simulate_simulate _ _ _).trans (Eq.trans ?_
      ((ProbOracleComp.simulate_simulate _ _ _).symm.trans
        (congrArg (ProbOracleComp.simulate _) (liftRightProgram_eq_simulate L _).symm)))
    exact congrArg (fun h => ProbOracleComp.simulate h _) (funext fun i =>
      (ProbOracleComp.simulate_query (liftImports LL L) _).trans
        (ProbOracleComp.simulate_query
          (liftC (V := Empty ⊕ LE q) (L := Sum.elim LL LR) (Q := L ⊕ₒ R)) (Sum.inr i)).symm)

end ClassicalCombinators

/-! ### UC execution: the classical formula -/

section UC

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LAdv : AdvQ → Type}

/-- `routeCorrupt` of `UC/Composition.lean`, with the party port's lending on the routed port. -/
def QMachine.routeCorrupt (C : Finset (Fin n))
    (P : QMachine O LI I (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR)) :
    QMachine O LI I (Sum.elim LP (Sum.elim LP LN))
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) where
  State := P.State
  init := P.init
  handle
    | .inl (i, x) => if i ∈ C then pure none else P.handle (.inl (i, x))
    | .inr (.inl (i, x)) =>
        if i ∈ C then
          (Sum.inl <$> P.handle (.inl (i, x)) :
            StateT P.State (ProbOracleComp (QPorts (O ⊕ LP (i, x)) LI I)) (RoutedNetR Out NetR))
        else pure (.inl none)
    | .inr (.inr q) =>
        (Sum.inr <$> P.handle (.inr q) :
          StateT P.State (ProbOracleComp (QPorts (O ⊕ LN q) LI I)) (RoutedNetR Out NetR))

end UC

section ClassicalRouting

variable [∀ i, IsEmpty (LI i)]

/-- `QMachine.routeCorrupt` of a classical machine is the classical `routeCorrupt`. -/
theorem routeCorrupt_ofMachine {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type}
    {LN : NetQ → Type} [∀ x, IsEmpty (LP x)] [∀ q, IsEmpty (LN q)] (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) :
    (ofMachine LI (Sum.elim LP LN) P).routeCorrupt C =
      ofMachine LI (Sum.elim LP (Sum.elim LP LN)) (routeCorrupt C P) := by
  change QMachine.mk P.State P.init _ = QMachine.mk P.State P.init _
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C <;> simp only [routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C <;> simp only [routeCorrupt, routeNet, hi, ↓reduceIte]
    · exact (stateT_run_map _ _ _).trans ((ProbOracleComp.simulate_map _ _ _).symm.trans
        (congrArg (ProbOracleComp.simulate _) (stateT_run_map _ _ _).symm))
    · rfl
  · exact (stateT_run_map _ _ _).trans ((ProbOracleComp.simulate_map _ _ _).symm.trans
      (congrArg (ProbOracleComp.simulate _) (stateT_run_map _ _ _).symm))

end ClassicalRouting

section Execution

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type)

/-- A protocol whose machines have registers `O κ`; its party port lends `LP κ` and its network
port `LN κ`. `Protocol` is the case `O = Empty` with nothing lent. -/
abbrev QProtocol (O : ℕ → Type) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR)

/-- An adversary, as `ExecAdversary`: it calls the routed network port. -/
abbrev QExecAdversary (OA : ℕ → Type) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (OA κ) (Sum.elim (LP κ) (LN κ))
      (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (LAdv κ) (netSpec AdvQ AdvR)

/-- An environment with wires `WZ κ`, as `Environment`. -/
abbrev QEnvironment (WZ : ℕ → Type) (LP : ℕ → Fin n × In → Type) (LAdv : ℕ → AdvQ → Type) :
    Type :=
  (κ : ℕ) → List Bool →
    ProbOracleComp (QPorts (WZ κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool

end Execution

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {Oπ OAd WZ : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- `execMachine`, by the same formula. -/
def qexecMachine (π : QProtocol n In Out NetQ NetR Oπ LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR OAd LP LN LAdv) (κ : ℕ)
    (C : Finset (Fin n)) :
    QMachine (OAd κ ⊕ Oπ κ) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR) :=
  ((A κ C).liftRight (LP κ) (partySpec n In Out)).comp ((π κ C).routeCorrupt C)

/-- `exec`, by the same formula; closing the device replaces `closeProgram`. -/
noncomputable def qexec [∀ κ, Wires (Oπ κ)] [∀ κ, Wires (OAd κ)] [∀ κ, Wires (WZ κ)]
    (π : QProtocol n In Out NetQ NetR Oπ LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR OAd LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR WZ LP LAdv) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : DeviceState (Wires.card (WZ κ)) Ref Unit) :
    PMF Bool :=
  (qexecMachine π A κ C).run (Z κ z) ρ

/-- `EmulatesWithin`, by the same definition. Registers are `Fin` of a width here; a composed
simulator's sum register is moved onto one by a relabelling. -/
def QEmulatesWithin {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {O₁ O₂ : ℕ → Type} [∀ κ, Wires (O₁ κ)]
    [∀ κ, Wires (O₂ κ)] {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type}
    (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁) (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (wA : ℕ → ℕ)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR (fun κ => Fin (wA κ)) LP LN₁ LAdv)
    (pA : Polynomial ℕ), (∀ κ C, (A κ C).IsBounded (pA.eval κ)) →
    ∃ (wS : ℕ → ℕ)
      (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR (fun κ => Fin (wS κ)) LP LN₂ LAdv)
      (pS : Polynomial ℕ), (∀ κ C, (S κ C).IsBounded (pS.eval κ)) ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (wZ : ℕ → ℕ)
        (Z : QEnvironment n In Out AdvQ AdvR (fun κ => Fin (wZ κ)) LP LAdv) (pZ : Polynomial ℕ),
        (∀ κ z, (Z κ z).IsQueryBounded (pZ.eval κ)) →
        ∀ (κ : ℕ) (z : List Bool) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
          (ρ : DeviceState (wZ κ) Ref Unit),
          Game.advantage (qexec π A C Z κ z ρ) (qexec φ S C Z κ z ρ) ≤ ε pA pZ κ

/-! ### The classical instance -/

/-- **Classical agreement**: classical machines, placed in the generalized execution, give
`UC.exec`, from every initial state. -/
theorem qexec_ofMachine (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (ρ : DeviceState 0 Ref Unit) :
    qexec (Oπ := fun _ => Empty) (OAd := fun _ => Empty) (WZ := fun _ => Empty)
        (LP := fun _ _ => Empty) (LN := fun _ _ => Empty) (LAdv := fun _ _ => Empty)
        (fun κ C => ofMachine _ _ (π κ C)) (fun κ C => ofMachine _ _ (A κ C)) C
        (fun κ z => ProbOracleComp.simulate
          (fun q => ProbOracleComp.query
            (spec := QPorts Empty (Sum.elim (fun _ => Empty) (fun _ => Empty))
              (execSpec n In Out AdvQ AdvR))
            (.inr ⟨q, Function.Embedding.ofIsEmpty⟩)) (Z κ z)) κ z ρ =
      (exec π A C Z κ z).eval := by
  simp only [qexec, qexecMachine, QMachine.run]
  rw [liftRight_ofMachine, routeCorrupt_ofMachine, QMachine.host_comp_link, Machine.link_comp,
    ofMachine_host_link, ofMachine_host_link, ProbOracleComp.simulate_simulate, simulate_closed,
    ProbOracleComp.runWith_sample, PMF.map_comp, ← Machine.link_comp]
  exact PMF.map_id _

/-! ### A local quantum oracle: a network port that lends two wires -/

/-- A one-party protocol holding a table. The party looks an entry up classically; the adversary
queries it in superposition through the network port, lending two wires. In the ideal world the
simulator answers that port itself, so it may program the table. -/
noncomputable def oracleProtocol (gate : (Bool → Bool) → Gate 2) :
    QProtocol 1 Bool Bool Unit Unit (fun _ => Empty) (fun _ _ => Empty) (fun _ _ => Fin 2) :=
  fun _ _ =>
    { State := Bool → Bool
      init := pure fun _ => false
      handle := fun
        | .inl (_, x) => fun H => pure ((some (H x) : Option Bool), H)
        | .inr () => fun H => do
            let _ ← ProbOracleComp.query
              (spec := QPorts (Empty ⊕ Fin 2) (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl ⟨2, Function.Embedding.inr, .unitary (gate H)⟩)
            pure ((), H) }

/-- A simulator is the adversary composed with a machine implementing its network port: `comp`.
Its register is the adversary's plus the shim's, with no padding. -/
def QExecAdversary.withShim {NetQ' NetR' : Type} {LN' : ℕ → NetQ' → Type} {OS : ℕ → Type}
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR OAd LP LN LAdv)
    (shim : (κ : ℕ) → Finset (Fin n) →
      QMachine (OS κ) (Sum.elim (LP κ) (LN' κ))
        (netSpec (RoutedNetQ n In NetQ') (RoutedNetR Out NetR'))
        (Sum.elim (LP κ) (LN κ)) (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))) :
    QExecAdversary n In Out NetQ' NetR' AdvQ AdvR (fun κ => OAd κ ⊕ OS κ) LP LN' LAdv :=
  fun κ C => (A κ C).comp (shim κ C)

/-! ### Local hybrids: `hybridWrap` and `compose` of `UC/Composition.lean`, by the same formula -/

section Hybrid

variable {SubIn SubOut NQ NR : Type} {LS : Fin n × SubIn → Type} {LNQ : NQ → Type}
  {LPh : Fin n × In → Type} {LNh : NetQ → Type}

/-- `liftParty`: the subroutine's party port, among the ports of a protocol, re-lending. -/
def liftSub {V : Type} :
    (q : QOp V ⊕ (Σ g : Fin n × SubIn, LS g ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR))
        ((QPorts V LS (partySpec n SubIn SubOut)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)) (.inl op)
  | .inr ⟨g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)) (.inr ⟨.inl g, e⟩)

/-- `hybridWrap`: the hybrid protocol's subroutine calls go to the party port of an imported
protocol, whose network port is exposed beside the hybrid protocol's own, re-lending. -/
def QMachine.hybridWrap
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LPh LNh)
      (protocolSpec n In Out NetQ NetR)) :
    QMachine O (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)
      (Sum.elim LPh (Sum.elim LNh LNQ)) (protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR))
        ((M.handle (.inl p)).run s)
    | .inr (.inl q) => fun s => ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR))
        (((Sum.inl <$> M.handle (.inr q) :
          StateT M.State (ProbOracleComp (QPorts (O ⊕ LNh q) LS (partySpec n SubIn SubOut)))
            (NetR ⊕ NR))).run s)
    | .inr (.inr q) => StateT.lift (Sum.inr <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ LNQ q) (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR))
        (.inr ⟨.inr q, Function.Embedding.inr⟩))

end Hybrid

/-- A hybrid protocol: its parties call the party port of a subroutine, lending `LS κ`. -/
abbrev QHybridProtocol (n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) (O : ℕ → Type)
    (LS : ℕ → Fin n × SubIn → Type) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) :
    Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (LS κ) (partySpec n SubIn SubOut) (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR)

/-- `compose`, by the same formula: `ρ^σ = hybridWrap ρ ∘ routeCorrupt σ`. The registers add. The
adversary reaches `σ`'s network port, with its lending, through the routed network port. -/
def QProtocol.compose {SubIn SubOut NQ NR : Type} {Oρ Oσ : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LNσ : ℕ → NQ → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN)
    (σ : QProtocol n SubIn SubOut NQ NR Oσ LS LNσ) :
    QProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (fun κ => Oρ κ ⊕ Oσ κ) LP (fun κ => Sum.elim (LN κ) (Sum.elim (LS κ) (LNσ κ))) :=
  fun κ C => (ρ κ C).hybridWrap.comp ((σ κ C).routeCorrupt C)

/-- A one-party hybrid protocol that answers each input by a classical lookup of the subroutine. -/
def lookupHybrid : QHybridProtocol 1 Bool Bool Empty Empty Bool Bool (fun _ => Empty)
    (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl p => fun s => (fun r => (r, s)) <$> ProbOracleComp.query
            (spec := QPorts (Empty ⊕ Empty) (fun _ => Empty) (partySpec 1 Bool Bool))
            (.inr ⟨p, Function.Embedding.ofIsEmpty⟩)
        | .inr e => e.elim }

/-- **A local quantum oracle shared by the honest parties and the adversary**: the honest parties
look the table up classically through `lookupHybrid`, and the adversary queries the same table in
superposition through the network port `.inr (.inr ())`, lending two wires. It is one protocol
machine, so the oracle is local: the simulator of a protocol using it answers that port. -/
noncomputable example (gate : (Bool → Bool) → Gate 2) :
    QProtocol 1 Bool Bool (Empty ⊕ RoutedNetQ 1 Bool Unit) (Empty ⊕ RoutedNetR Bool Unit)
      (fun _ => Empty ⊕ Empty) (fun _ _ => Empty)
      (fun _ => Sum.elim (fun _ => Empty) (Sum.elim (fun _ => Empty) (fun _ => Fin 2))) :=
  QProtocol.compose lookupHybrid (oracleProtocol gate)

/-- The adversary's superposition query lends two wires of its own register. -/
example : (fun _ : ℕ => Sum.elim (fun _ : Empty => Empty)
    (Sum.elim (fun _ : Fin 1 × Bool => Empty) (fun _ : Unit => Fin 2))) 0 (.inr (.inr ())) =
      Fin 2 := rfl

/-! ### A global setup: `gExecMachine` of `UC/GlobalSetup.lean`, by the same formula -/

section Global

variable {ιG : Type} {LG : ιG → Type} {GSpec : ιG → Type} {V : Type}
  {LPg : Fin n × In → Type} {LNg : NetQ → Type} {LAg : AdvQ → Type}

/-- The imports of an adversary, seen among those of `gLiftAdversary`. -/
def liftNetWithG :
    (q : QOp V ⊕ (Σ j : NetQ ⊕ ιG, Sum.elim LNg LG j ↪ V)) →
      ProbOracleComp
        (QPorts V (Sum.elim (Sum.elim LPg LNg) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        ((QPorts V (Sum.elim LNg LG) (netSpec NetQ NetR ⊕ₒ GSpec)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LPg LNg) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inl op)
  | .inr ⟨.inl nq, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LPg LNg) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inl (.inr nq), e⟩)
  | .inr ⟨.inr g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LPg LNg) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inr g, e⟩)

/-- `gLiftAdversary`: the party port and the global port pass by the adversary, re-lent. -/
def QMachine.gLiftAdversary
    (A : QMachine O (Sum.elim LNg LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAg (netSpec AdvQ AdvR)) :
    QMachine O (Sum.elim (Sum.elim LPg LNg) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)
      (Sum.elim (Sum.elim LPg LAg) LG) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) where
  State := A.State
  init := A.init
  handle
    | .inl (.inl p) => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LPg p) (Sum.elim (Sum.elim LPg LNg) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩))
    | .inl (.inr q) => fun s =>
        ProbOracleComp.simulate (liftNetWithG (LPg := LPg) (In := In) (Out := Out) (n := n))
          ((A.handle q).run s)
    | .inr g => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LG g) (Sum.elim (Sum.elim LPg LNg) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩))

/-- `gExecMachine`: the environment, the adversary and the protocol share one `G`. The protocol's
network port is arbitrary, so it may also carry a local oracle: both at once. -/
def qgExecMachine {OG Oπ' OA' : Type}
    (G : QMachine OG (fun _ : Empty => Empty) OracleSpec.empty LG GSpec)
    (π : QMachine Oπ' LG GSpec (Sum.elim LPg LNg) (protocolSpec n In Out NetQ NetR))
    (A : QMachine OA' (Sum.elim (Sum.elim LPg LNg) LG)
      (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ GSpec) LAg (netSpec AdvQ AdvR))
    (C : Finset (Fin n)) :
    QMachine ((OA' ⊕ Oπ') ⊕ OG) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (Sum.elim LPg LAg) LG) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) :=
  ((A.gLiftAdversary (LPg := LPg)).comp (π.routeCorrupt C).shareRight).comp G

/-- A global oracle: a closed machine with one port that lends two wires. The environment calls
it directly, so no simulator stands between them. -/
noncomputable def globalOracle (gate : (Bool → Bool) → Gate 2) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (fun _ : Unit => Fin 2)
      (fun _ : Unit => Unit) where
  State := Bool → Bool
  init := pure fun _ => false
  handle := fun () H => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ Fin 2) (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl ⟨2, Function.Embedding.inr, .unitary (gate H)⟩)
    pure ((), H)

/-- The global execution with that oracle, for any protocol and adversary using it. -/
noncomputable example (gate : (Bool → Bool) → Gate 2) {Oπ' OA' : Type}
    (π : QMachine Oπ' (fun _ : Unit => Fin 2) (fun _ : Unit => Unit) (Sum.elim LPg LNg)
      (protocolSpec n In Out NetQ NetR))
    (A : QMachine OA' (Sum.elim (Sum.elim LPg LNg) (fun _ : Unit => Fin 2))
      (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ (fun _ : Unit => Unit)) LAg
      (netSpec AdvQ AdvR))
    (C : Finset (Fin n)) :=
  qgExecMachine (globalOracle gate) π A C

end Global

end Cslib.Crypto.Protocols.UC.Quantum.Unified
