/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Embedding
import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.DeviceLaws
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# The embedding theorem

Proofs of the obligations stated in `CslibFrontier.Crypto.Protocols.UC.Quantum.Embedding`.

The proof has two levels.

* **Programs.** The world of `A.onWires ι`, linked against an environment, is the world of `A`
  linked against it, with its device calls relabelled along `ι` (`world_onWires_link`). This is
  an equation of programs, proved by machine algebra: relabelling commutes with `front`, with the
  protocol (lifted past the quantum ports) and with the hybrid's `serve`, and `relabel` adds only
  a `PUnit` state.
* **Devices.** Relabelling a device program along an embedding is running it with the other wires
  in the reference (`RunWithRelabelDevice`), and the reference is unobservable
  (`RunWithReference`). The two references that arise, `wireSplit` along the joint embedding and
  `restrictAdv`, have the same reduced state; so do `restrictAdv (padAdv ρ)` and `ρ`.

## Main results

* `EmbeddingLaws.world_onWires_link`: the program-level commutation.
* `qexec_onWires_of`: the embedding theorem, from `RunWithRelabelDevice` and `RunWithReference`.
* `qexec_pad_of`: workspace wires in state `|0⟩`, from the same two obligations.
* `qexec_onWires_refl`: relay invisibility, with no hypothesis.
* `qexec_onWires_trans`: running on wires twice, with no hypothesis.
* `qexec_onWires`, `qexec_pad`: the first two, with the device obligations discharged by
  `runWith_relabelDevice` and `runWith_reference`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped Matrix

namespace EmbeddingLaws

/-! ### Simulation and machines -/

section Generic

variable {ιO ιE ιE₁ ιE₂ ιI₁ ιI₂ : Type} {O : ιO → Type} {E : ιE → Type} {E₁ : ιE₁ → Type}
  {E₂ : ιE₂ → Type} {I₁ : ιI₁ → Type} {I₂ : ιI₂ → Type} {α : Type}

/-- Answering every call by itself changes nothing. -/
theorem simulate_query_self (p : ProbOracleComp E α) :
    ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := E) q) p = p := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]

/-- If translating each call of `O` and running it against `M₁` is running its translation against
`M₂` and then substituting `τ` for `M₂`'s imports, up to the state map `φ`, the same holds for
every program over `O`. -/
theorem runFrom_simulate (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ₁ : (q : ιO) → ProbOracleComp E₁ (O q)) (σ₂ : (q : ιO) → ProbOracleComp E₂ (O q))
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, M₁.runFrom (σ₁ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom (σ₂ q) s))
    (Y : ProbOracleComp O α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ₁ Y) (φ s) =
      Prod.map _root_.id φ <$>
        ProbOracleComp.simulate τ (M₂.runFrom (ProbOracleComp.simulate σ₂ Y) s) := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, map_bind, ih]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind,
      h, bind_map_left, map_bind, ih, Prod.map_fst, Prod.map_snd, id_eq]

/-- `runFrom_simulate` for programs over `M₂`'s own exports. -/
theorem runFrom_simulate_left (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ : (q : ιE₂) → ProbOracleComp E₁ (E₂ q)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, M₁.runFrom (σ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Y : ProbOracleComp E₂ α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ Y) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom Y s) := by
  have := runFrom_simulate M₁ M₂ φ σ (fun q => ProbOracleComp.query q) τ
    (fun q s => by rw [Machine.runFrom_query]; exact h q s) Y s
  rwa [simulate_query_self] at this

/-- `runFrom_simulate` for two machines with the same exports. -/
theorem runFrom_simulate_self (M₁ : Machine I₁ E) (M₂ : Machine I₂ E) (φ : M₂.State → M₁.State)
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, (M₁.handle q).run (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Y : ProbOracleComp E α) (s : M₂.State) :
    M₁.runFrom Y (φ s) = Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom Y s) := by
  have := runFrom_simulate_left M₁ M₂ φ (fun q => ProbOracleComp.query q) τ
    (fun q s => by rw [Machine.runFrom_query]; exact h q s) Y s
  rwa [simulate_query_self] at this

/-- Linking intertwines like running, when the initial states correspond. -/
theorem link_simulate (M₁ : Machine I₁ E) (M₂ : Machine I₂ E) (φ : M₂.State → M₁.State)
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i)) (hinit : M₁.init = φ <$> M₂.init)
    (h : ∀ q s, (M₁.handle q).run (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Z : ProbOracleComp E α) :
    M₁.link Z = ProbOracleComp.simulate τ (M₂.link Z) := by
  simp only [Machine.link, hinit, ProbOracleComp.sample_map, bind_map_left,
    runFrom_simulate_self M₁ M₂ φ τ h, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map, Functor.map_map]
  rfl

/-- One activation of a composition. -/
theorem comp_handle_run {ιJ : Type} {J : ιJ → Type} (A : Machine J E) (P : Machine I₁ J) (q : ιE)
    (sA : A.State) (sP : P.State) :
    ((A.comp P).handle q).run (sA, sP) =
      Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP :=
  rfl

/-- Intertwining the outer machines activation by activation, and the inner machines run by run,
intertwines the compositions. -/
theorem comp_runFrom_simulate {ιJ₁ ιJ₂ : Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type}
    (A₁ : Machine J₁ E₁) (A₂ : Machine J₂ E₂) (P₁ : Machine I₁ J₁) (P₂ : Machine I₂ J₂)
    (ψ : A₂.State → A₁.State) (χ : P₂.State → P₁.State)
    (σE : (q : ιE₂) → ProbOracleComp E₁ (E₂ q))
    (σ : (j : ιJ₂) → ProbOracleComp J₁ (J₂ j)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (hA : ∀ q s, A₁.runFrom (σE q) (ψ s) =
      Prod.map _root_.id ψ <$> ProbOracleComp.simulate σ ((A₂.handle q).run s))
    (hP : ∀ {β : Type} (Y : ProbOracleComp J₂ β) s,
      P₁.runFrom (ProbOracleComp.simulate σ Y) (χ s) =
        Prod.map _root_.id χ <$> ProbOracleComp.simulate τ (P₂.runFrom Y s))
    (q : ιE₂) (s : A₂.State × P₂.State) :
    (A₁.comp P₁).runFrom (σE q) (Prod.map ψ χ s) =
      Prod.map _root_.id (Prod.map ψ χ) <$>
        ProbOracleComp.simulate τ (((A₂.comp P₂).handle q).run s) := by
  rcases s with ⟨sA, sP⟩
  refine (Machine.runFrom_comp A₁ P₁ (σE q) (ψ sA) (χ sP)).trans ?_
  change _ = Prod.map _root_.id (Prod.map ψ χ) <$>
    ProbOracleComp.simulate τ (Equiv.prodAssoc _ _ _ <$> P₂.runFrom ((A₂.handle q).run sA) sP)
  rw [hA, Machine.runFrom_map, hP, ProbOracleComp.simulate_map, Functor.map_map,
    Functor.map_map, Functor.map_map]
  rfl

/-- `comp_runFrom_simulate` for compositions with the same exports, activation by activation. -/
theorem comp_handle_simulate {ιJ₁ ιJ₂ : Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type}
    (A₁ : Machine J₁ E) (A₂ : Machine J₂ E) (P₁ : Machine I₁ J₁) (P₂ : Machine I₂ J₂)
    (ψ : A₂.State → A₁.State) (χ : P₂.State → P₁.State)
    (σ : (j : ιJ₂) → ProbOracleComp J₁ (J₂ j)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (hA : ∀ q s, (A₁.handle q).run (ψ s) =
      Prod.map _root_.id ψ <$> ProbOracleComp.simulate σ ((A₂.handle q).run s))
    (hP : ∀ {β : Type} (Y : ProbOracleComp J₂ β) s,
      P₁.runFrom (ProbOracleComp.simulate σ Y) (χ s) =
        Prod.map _root_.id χ <$> ProbOracleComp.simulate τ (P₂.runFrom Y s))
    (q : ιE) (s : A₂.State × P₂.State) :
    ((A₁.comp P₁).handle q).run (Prod.map ψ χ s) =
      Prod.map _root_.id (Prod.map ψ χ) <$>
        ProbOracleComp.simulate τ (((A₂.comp P₂).handle q).run s) := by
  refine (Machine.runFrom_query (A₁.comp P₁) q _).symm.trans ?_
  exact comp_runFrom_simulate A₁ A₂ P₁ P₂ ψ χ (fun q => ProbOracleComp.query q) σ τ
    (fun q s => (Machine.runFrom_query A₁ q (ψ s)).trans (hA q s)) hP q s

/-- Initialization of compositions related by state maps. -/
theorem comp_init_map {ιJ₁ ιJ₂ : Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type}
    (A₁ : Machine J₁ E₁) (A₂ : Machine J₂ E₂) (P₁ : Machine I₁ J₁) (P₂ : Machine I₂ J₂)
    (ψ : A₂.State → A₁.State) (χ : P₂.State → P₁.State)
    (hA : A₁.init = ψ <$> A₂.init) (hP : P₁.init = χ <$> P₂.init) :
    (A₁.comp P₁).init = Prod.map ψ χ <$> (A₂.comp P₂).init := by
  rw [Machine.comp_init, Machine.comp_init, hA, hP]
  simp only [map_bind, bind_map_left, map_pure, Prod.map_apply]
  rfl

/-- A composition with an inner machine whose initial state is fixed. -/
theorem comp_init_pure {ιJ : Type} {J : ιJ → Type} (A : Machine J E) (P : Machine I₁ J)
    (u : P.State) (h : P.init = pure u) :
    (A.comp P).init = (fun sA => (sA, u)) <$> A.init := by
  rw [Machine.comp_init, h, pure_bind, bind_pure_comp]

end Generic

/-! ### Relabelling ports and devices -/

section Relabel

variable {ιQ ιJ : Type} {W W' W'' : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}
  {α : Type}

/-- Composing embeddings is associative, definitionally. -/
theorem emb_trans_assoc {X : Type} (a : X ↪ W) (f : W ↪ W') (g : W' ↪ W'') :
    (a.trans f).trans g = a.trans (f.trans g) :=
  rfl

/-- The calls `relabel f` makes for each of its exported calls. -/
def portMap (f : W ↪ W') :
    (q : (QOp W ⊕ (Σ i, L i ↪ W)) ⊕ ιJ) →
      ProbOracleComp (QPorts W' L Q ⊕ₒ J) ((QPorts W L Q ⊕ₒ J) q)
  | .inl (.inl op) => ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inl (op.map f)))
  | .inl (.inr ⟨q, e⟩) =>
      ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inr ⟨q, e.trans f⟩))
  | .inr j => ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inr j)

/-- One activation of `relabel f` is the call `portMap f q`. -/
theorem relabel_handle_run (f : W ↪ W') (q : (QOp W ⊕ (Σ i, L i ↪ W)) ⊕ ιJ)
    (s : (relabel (L := L) (Q := Q) (J := J) f).State) :
    ((relabel (L := L) (Q := Q) (J := J) f).handle q).run s =
      (fun a => (a, s)) <$> portMap f q := by
  rcases q with (op | ⟨i, e⟩) | j <;> exact (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- Running against `relabel f` substitutes `portMap f`. -/
theorem runFrom_relabel (f : W ↪ W') (Y : ProbOracleComp (QPorts W L Q ⊕ₒ J) α)
    (s : (relabel (L := L) (Q := Q) (J := J) f).State) :
    (relabel (L := L) (Q := Q) (J := J) f).runFrom Y s =
      (fun a => (a, s)) <$> ProbOracleComp.simulate (portMap f) Y := by
  induction Y using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, map_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
    exact bind_congr fun a => ih a
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, map_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query, relabel_handle_run, bind_map_left]
    exact bind_congr fun a => ih a

/-- The device calls `relabelDevice f` makes. -/
def deviceMap (f : W ↪ W') : (op : QOp W) → ProbOracleComp (QDevice W') (QDevice W op) :=
  fun op => ProbOracleComp.query (spec := QDevice W') (op.map f)

theorem simulate_deviceMap (f : W ↪ W') (p : ProbOracleComp (QDevice W) α) :
    ProbOracleComp.simulate (deviceMap f) p = relabelDevice f p :=
  rfl

theorem relabelDevice_map {β : Type} (f : W ↪ W') (g : α → β) (p : ProbOracleComp (QDevice W) α) :
    relabelDevice f (g <$> p) = g <$> relabelDevice f p :=
  ProbOracleComp.simulate_map _ _ _

theorem relabelDevice_sample (f : W ↪ W') (p : ProbComp α) :
    relabelDevice f (ProbOracleComp.sample (spec := QDevice W) p) = ProbOracleComp.sample p :=
  ProbOracleComp.simulate_sample _ _

/-- Relabelling twice is relabelling along the composite. -/
theorem relabelDevice_relabelDevice (f : W ↪ W') (g : W' ↪ W'')
    (p : ProbOracleComp (QDevice W) α) :
    relabelDevice g (relabelDevice f p) = relabelDevice (f.trans g) p := by
  unfold relabelDevice
  erw [ProbOracleComp.simulate_simulate]
  congr 1

/-- Relabelling along the identity changes nothing. -/
theorem relabelDevice_refl (p : ProbOracleComp (QDevice W) α) :
    relabelDevice (Function.Embedding.refl W) p = p :=
  simulate_query_self p

theorem sumMap_refl_refl (X Y : Type) :
    Function.Embedding.sumMap (Function.Embedding.refl X) (Function.Embedding.refl Y) =
      Function.Embedding.refl (X ⊕ Y) := by
  ext x
  rcases x with a | b <;> rfl

theorem sumMap_trans_sumMap {X Y Y' Y'' : Type} (f : Y ↪ Y') (g : Y' ↪ Y'') :
    (Function.Embedding.sumMap (Function.Embedding.refl X) f).trans
        (Function.Embedding.sumMap (Function.Embedding.refl X) g) =
      Function.Embedding.sumMap (Function.Embedding.refl X) (f.trans g) := by
  ext x
  rcases x with a | b <;> rfl

end Relabel

/-! ### The machines of the world under relabelling -/

section World

variable {ιG ιP ιN : Type} {LG QG : ιG → Type} {P : ιP → Type} {N : ιN → Type}

/-- Running the adversary on the wires `ι` and then resolving its register is resolving it and
then applying `ι` on the adversary block. -/
theorem resolve_sumMap {OA OS LE WZ : Type} (ι : OA ↪ OS) (e : LE ↪ WZ) :
    (Function.Embedding.sumMap ι (Function.Embedding.refl LE)).trans (resolve (O := OS) e) =
      (resolve (O := OA) e).trans (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι) := by
  ext x
  rcases x with a | l <;> rfl

section Front

variable {OA OS LE WZ AQ AR : Type}

/-- `front` commutes with running the adversary on the wires `ι`. -/
theorem front_onWires_handle (A : Machine (QPorts (OA ⊕ LE) LG QG ⊕ₒ N) (netSpec AQ AR))
    (ι : OA ↪ OS) (q : (QOp WZ ⊕ (Σ g, LG g ↪ WZ)) ⊕ (ιP ⊕ (Σ _ : AQ, LE ↪ WZ)))
    (sA : A.State) :
    ((front (P := P) (WZ := WZ) (A.comp (relabel (J := N)
        (Function.Embedding.sumMap ι (Function.Embedding.refl LE))))).handle q).run
        (sA, PUnit.unit) =
      Prod.map _root_.id (fun s => (s, PUnit.unit)) <$>
        ProbOracleComp.simulate
          (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N)
            (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι))
          (((front (P := P) (WZ := WZ) A).handle q).run sA) := by
  rcases q with (op | ⟨g, e⟩) | p | ⟨aq, e⟩
  · rfl
  · -- SPIKE: the environment's call of the setup's port never reaches the adversary.
    rfl
  · rfl
  · change ProbOracleComp.simulate (hostCall (P := P) (resolve e))
        (Equiv.prodAssoc _ _ _ <$> (relabel (L := LG) (Q := QG) (J := N)
          (Function.Embedding.sumMap ι (Function.Embedding.refl LE))).runFrom
            ((A.handle aq).run sA) PUnit.unit) =
      Prod.map _root_.id (fun s => (s, PUnit.unit)) <$>
        ProbOracleComp.simulate
          (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N)
            (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι))
          (ProbOracleComp.simulate (hostCall (P := P) (resolve e)) ((A.handle aq).run sA))
    erw [runFrom_relabel]
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate, Functor.map_map]
    have hH : (fun q => ProbOracleComp.simulate (hostCall (P := P) (resolve (O := OS) e))
          (portMap (L := LG) (Q := QG) (J := N)
            (Function.Embedding.sumMap ι (Function.Embedding.refl LE)) q)) =
        (fun q => ProbOracleComp.simulate
          (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N)
            (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι))
          (hostCall (P := P) (resolve (O := OA) e) q)) := by
      funext q
      rcases q with (op | ⟨g, e'⟩) | j
      · rcases op with ⟨k, w, act⟩
        change ProbOracleComp.query (spec := QPorts (WZ ⊕ OS) LG QG ⊕ₒ (P ⊕ₒ N))
            (.inl (.inl (⟨k, (w.trans (Function.Embedding.sumMap ι
              (Function.Embedding.refl LE))).trans (resolve e), act⟩ : QOp (WZ ⊕ OS)))) =
          ProbOracleComp.query (spec := QPorts (WZ ⊕ OS) LG QG ⊕ₒ (P ⊕ₒ N))
            (.inl (.inl (⟨k, (w.trans (resolve e)).trans
              (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι), act⟩ : QOp (WZ ⊕ OS))))
        rw [emb_trans_assoc, emb_trans_assoc, resolve_sumMap]
      · change ProbOracleComp.query (spec := QPorts (WZ ⊕ OS) LG QG ⊕ₒ (P ⊕ₒ N))
            (.inl (.inr ⟨g, (e'.trans (Function.Embedding.sumMap ι
              (Function.Embedding.refl LE))).trans (resolve e)⟩)) =
          ProbOracleComp.query (spec := QPorts (WZ ⊕ OS) LG QG ⊕ₒ (P ⊕ₒ N))
            (.inl (.inr ⟨g, (e'.trans (resolve e)).trans
              (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι)⟩))
        rw [emb_trans_assoc, emb_trans_assoc, resolve_sumMap]
      · rfl
    rw [hH]
    rfl

end Front

section Backend

variable {ιh : Type} {Ih : ιh → Type} {V V' : Type}

/-- A lifted classical program does not use the quantum ports. -/
theorem simulate_portMap_liftRightProgram (f : V ↪ V') {β : Type} (X : ProbOracleComp Ih β) :
    ProbOracleComp.simulate (portMap (L := LG) (Q := QG) (J := Ih) f)
        (Machine.liftRightProgram (QPorts V LG QG) X) =
      Machine.liftRightProgram (QPorts V' LG QG) X := by
  induction X using ProbOracleComp.induction with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]
    rfl

/-- The protocol, lifted past the quantum ports, commutes with relabelling them. -/
theorem liftRight_portMap {ιE : Type} {E : ιE → Type} (π : Machine Ih E) (f : V ↪ V')
    (q : (QOp V ⊕ (Σ g, LG g ↪ V)) ⊕ ιE)
    (s : (Machine.liftRight (QPorts V LG QG) π).State) :
    (Machine.liftRight (QPorts V' LG QG) π).runFrom
        (portMap (L := LG) (Q := QG) (J := E) f q) (_root_.id s) =
      Prod.map _root_.id _root_.id <$>
        ProbOracleComp.simulate (portMap (L := LG) (Q := QG) (J := Ih) f)
          (((Machine.liftRight (QPorts V LG QG) π).handle q).run s) := by
  rcases q with (op | ⟨g, e⟩) | c
  · rfl
  · rfl
  · refine (Machine.runFrom_query (Machine.liftRight (QPorts V' LG QG) π) _ _).trans ?_
    change Machine.liftRightProgram (QPorts V' LG QG) ((π.handle c).run s) =
      Prod.map _root_.id _root_.id <$>
        ProbOracleComp.simulate (portMap (L := LG) (Q := QG) (J := Ih) f)
          (Machine.liftRightProgram (QPorts V LG QG) ((π.handle c).run s))
    rw [simulate_portMap_liftRightProgram]
    exact (id_map _).symm

/-- The hybrid's `serve` commutes with relabelling, call by call. -/
theorem serve_portMap (G : QFunctionality Ih LG QG) (f : V ↪ V')
    (q : (QOp V ⊕ (Σ g, LG g ↪ V)) ⊕ ιh) (s : (G.serve V).State) :
    (G.serve V').runFrom (portMap (L := LG) (Q := QG) (J := Ih) f q) (_root_.id s) =
      Prod.map _root_.id _root_.id <$>
        ProbOracleComp.simulate (deviceMap f) (((G.serve V).handle q).run s) := by
  rcases q with (op | ⟨g, e⟩) | c
  · rfl
  · refine (Machine.runFrom_query (G.serve V') _ _).trans ?_
    change relabelDevice (e.trans f) ((G.onQuantum g).run s) =
      Prod.map _root_.id _root_.id <$> relabelDevice f (relabelDevice e ((G.onQuantum g).run s))
    rw [relabelDevice_relabelDevice]
    exact (id_map _).symm
  · refine (Machine.runFrom_query (G.serve V') _ _).trans ?_
    change ProbOracleComp.sample ((G.onClassical c).run s) =
      Prod.map _root_.id _root_.id <$>
        relabelDevice f (ProbOracleComp.sample ((G.onClassical c).run s))
    rw [relabelDevice_sample]
    exact (id_map _).symm

/-- The backend commutes with relabelling. -/
theorem backend_runFrom_simulate (π : Machine Ih (P ⊕ₒ N)) (G : QFunctionality Ih LG QG)
    (f : V ↪ V') {β : Type} (Y : ProbOracleComp (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) β)
    (s : (backend π G V).State) :
    (backend π G V').runFrom
        (ProbOracleComp.simulate (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N) f) Y)
        ((Prod.map _root_.id _root_.id : (backend π G V).State → (backend π G V').State) s) =
      Prod.map _root_.id
          (Prod.map _root_.id _root_.id : (backend π G V).State → (backend π G V').State) <$>
        ProbOracleComp.simulate (deviceMap f) ((backend π G V).runFrom Y s) :=
  runFrom_simulate_left (backend π G V') (backend π G V) (Prod.map _root_.id _root_.id)
    (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N) f) (deviceMap f)
    (fun q s => comp_runFrom_simulate (Machine.liftRight (QPorts V' LG QG) π)
      (Machine.liftRight (QPorts V LG QG) π) (G.serve V') (G.serve V) _root_.id _root_.id
      (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N) f) (portMap (L := LG) (Q := QG) (J := Ih) f)
      (deviceMap f) (fun q s => liftRight_portMap π f q s)
      (fun Y s => runFrom_simulate_left (G.serve V') (G.serve V) _root_.id
        (portMap (L := LG) (Q := QG) (J := Ih) f) (deviceMap f)
        (fun q s => serve_portMap G f q s) Y s) q s) Y s

end Backend

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh : Type} {Ih : ιh → Type}
  {kE wA : ℕ → ℕ}

/-- **Program-level commutation.** The world of `A.onWires ι`, linked against an environment, is
the world of `A` linked against it, with its device calls relabelled along `ι` on the adversary
block. -/
theorem world_onWires_link (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    {wS : ℕ → ℕ} (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (C : Finset (Fin n)) (wZ κ : ℕ) {β : Type}
    (Z : ProbOracleComp (qexecSpec n In Out AdvQ AdvR (Fin wZ) (Fin (kE κ)) LG QG) β) :
    (world π G (A.onWires ι) C wZ κ).link Z =
      relabelDevice (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ))
        ((world π G A C wZ κ).link Z) :=
  link_simulate (world π G (A.onWires ι) C wZ κ) (world π G A C wZ κ)
    (Prod.map (fun sA => (sA, PUnit.unit)) (Prod.map _root_.id _root_.id))
    (deviceMap (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)))
    (comp_init_map
      (front (P := partySpec n In Out) (WZ := Fin wZ) ((A.onWires ι) κ C))
      (front (P := partySpec n In Out) (WZ := Fin wZ) (A κ C))
      (backend (corruptRouter C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wS κ)))
      (backend (corruptRouter C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))
      (fun sA => (sA, PUnit.unit)) (Prod.map _root_.id _root_.id)
      (comp_init_pure (A κ C) (relabel (L := LG) (Q := QG)
        (J := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
        (Function.Embedding.sumMap (ι κ) (Function.Embedding.refl (Fin (kE κ))))) PUnit.unit rfl)
      (comp_init_map
        (Machine.liftRight (QPorts (Fin wZ ⊕ Fin (wS κ)) LG QG) (corruptRouter C (π κ C)))
        (Machine.liftRight (QPorts (Fin wZ ⊕ Fin (wA κ)) LG QG) (corruptRouter C (π κ C)))
        ((G κ).serve (Fin wZ ⊕ Fin (wS κ))) ((G κ).serve (Fin wZ ⊕ Fin (wA κ)))
        _root_.id _root_.id (id_map _).symm (id_map _).symm))
    (comp_handle_simulate
      (front (P := partySpec n In Out) (WZ := Fin wZ) ((A.onWires ι) κ C))
      (front (P := partySpec n In Out) (WZ := Fin wZ) (A κ C))
      (backend (corruptRouter C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wS κ)))
      (backend (corruptRouter C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))
      (fun sA => (sA, PUnit.unit)) (Prod.map _root_.id _root_.id)
      (portMap (L := LG) (Q := QG)
        (J := partySpec n In Out ⊕ₒ netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
        (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)))
      (deviceMap (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)))
      (fun q sA => front_onWires_handle (A κ C) (ι κ) q sA)
      (fun Y s => backend_runFrom_simulate (corruptRouter C (π κ C)) (G κ)
        (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)) Y s))
    Z

end World

/-! ### Device level -/

section Device

/-- The joint device handler is the device handler of the relabelled program. -/
theorem runWith_jointHandler {a b : ℕ} {Ref σ α : Type} [Fintype Ref] [DecidableEq Ref]
    (p : ProbOracleComp (QDevice (Fin a ⊕ Fin b)) α) (s : DeviceState (a + b) Ref σ) :
    ProbOracleComp.runWith jointHandler p s =
      ProbOracleComp.runWith qHandler (relabelDevice finSumFinEquiv.toEmbedding p) s := by
  refine ((ProbOracleComp.runWith_simulate (spec' := QDevice (Fin a ⊕ Fin b)) qHandler
    (fun op => ProbOracleComp.query (spec := QDevice (Fin (a + b)))
      (op.map finSumFinEquiv.toEmbedding)) p s).trans ?_).symm
  congr 1
  funext op t
  exact ProbOracleComp.runWith_query _ _ _

/-- If two reindexings of a state differ only by a map of their references, their reduced states
agree. -/
theorem partialTraceRight_reindex_eq {k N : ℕ} {R R₁ R₂ σ : Type} [Fintype R] [Fintype R₁]
    [Fintype R₂] (e₁ : (Fin k → Bool) × R₁ ≃ (Fin N → Bool) × R)
    (e₂ : (Fin k → Bool) × R₂ ≃ (Fin N → Bool) × R) (φ : R₁ → R₂)
    (hφ : ∀ x r, e₁ (x, r) = e₂ (x, φ r)) (s : DeviceState N R σ) :
    partialTraceRight (QInit.reindex e₁ s).density =
      partialTraceRight (QInit.reindex e₂ s).density := by
  have hinj : Function.Injective φ := by
    intro r r' h
    have := hφ (fun _ => false) r
    rw [h, ← hφ] at this
    exact (Prod.ext_iff.mp (e₁.injective this)).2
  have hsurj : Function.Surjective φ := by
    intro r₂
    obtain ⟨⟨x₀, r₁⟩, hp⟩ : ∃ p, e₁ p = e₂ (fun _ => false, r₂) :=
      ⟨_, e₁.apply_symm_apply _⟩
    refine ⟨r₁, ?_⟩
    have : e₂ (x₀, φ r₁) = e₂ (fun _ => false, r₂) := (hφ x₀ r₁).symm.trans hp
    exact (Prod.ext_iff.mp (e₂.injective this)).2
  ext x y
  rw [partialTraceRight_apply, partialTraceRight_apply]
  change ∑ r, s.density (e₁ (x, r)) (e₁ (y, r)) = ∑ r, s.density (e₂ (x, r)) (e₂ (y, r))
  exact Fintype.sum_bijective φ ⟨hinj, hsurj⟩ _ _ fun r => by rw [hφ, hφ]

/-! #### Running on a sub-register -/

/-- The embedding of the joint register that is the identity on the environment's block and `ι`
on the adversary's. -/
def jointEmb (wZ : ℕ) {wA wS : ℕ} (ι : Fin wA ↪ Fin wS) : Fin (wZ + wA) ↪ Fin (wZ + wS) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _) ι)).trans finSumFinEquiv.toEmbedding

variable {wZ wA wS : ℕ}

@[simp] theorem jointEmb_castAdd (ι : Fin wA ↪ Fin wS) (a : Fin wZ) :
    jointEmb wZ ι (Fin.castAdd wA a) = Fin.castAdd wS a := by
  simp [jointEmb]

@[simp] theorem jointEmb_natAdd (ι : Fin wA ↪ Fin wS) (b : Fin wA) :
    jointEmb wZ ι (Fin.natAdd wZ b) = Fin.natAdd wZ (ι b) := by
  simp [jointEmb]

theorem sumMap_trans_finSumFinEquiv (ι : Fin wA ↪ Fin wS) :
    (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) ι).trans
        finSumFinEquiv.toEmbedding =
      finSumFinEquiv.toEmbedding.trans (jointEmb wZ ι) := by
  ext x
  rcases x with a | b <;> simp

theorem natAdd_not_mem_jointEmb {ι : Fin wA ↪ Fin wS} {t : Fin wS} (ht : ¬∃ i, ι i = t) :
    ¬∃ i, jointEmb wZ ι i = Fin.natAdd wZ t := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left a =>
    rw [jointEmb_castAdd] at hi
    have := congrArg Fin.val hi
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := a.isLt
    omega
  | right b =>
    rw [jointEmb_natAdd] at hi
    refine ht ⟨b, Fin.ext ?_⟩
    have := congrArg Fin.val hi
    simp only [Fin.val_natAdd] at this
    omega

theorem wireSplit_apply {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) (x : Fin k → Bool)
    (p : (QInit.Off ι → Bool) × R) :
    QInit.wireSplit ι (x, p) = ((splitEquiv ι).symm (x, p.1), p.2) :=
  rfl

theorem adversarySplit_apply {Ref : Type} (ι : Fin wA ↪ Fin wS) (x : Fin (wZ + wA) → Bool)
    (p : (QInit.Off ι → Bool) × Ref) :
    QInit.adversarySplit ι (x, p) =
      (Fin.append (fun i => x (Fin.castAdd wA i))
        ((splitEquiv ι).symm (fun i => x (Fin.natAdd wZ i), p.1)), p.2) :=
  rfl

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

omit [DecidableEq Ref] in
/-- The reference of `wireSplit` along the joint embedding and that of `restrictAdv` give the same
reduced state. -/
theorem partialTraceRight_onWires (ι : Fin wA ↪ Fin wS) (ρ : QInit wZ wS Ref) :
    partialTraceRight (QInit.reindex (QInit.wireSplit (jointEmb wZ ι)) ρ).density =
      partialTraceRight (ρ.restrictAdv ι).density := by
  refine partialTraceRight_reindex_eq (QInit.wireSplit (jointEmb wZ ι)) (QInit.adversarySplit ι)
    (fun p => (fun t => p.1 ⟨Fin.natAdd wZ t.val, natAdd_not_mem_jointEmb t.property⟩, p.2))
    ?_ ρ
  intro x p
  rw [wireSplit_apply, adversarySplit_apply]
  refine Prod.ext ?_ rfl
  dsimp only
  funext j
  induction j using Fin.addCases with
  | left a =>
    rw [Fin.append_left]
    have := splitEquiv_symm_apply_wire (jointEmb wZ ι) x p.1 (Fin.castAdd wA a)
    rwa [jointEmb_castAdd] at this
  | right b =>
    rw [Fin.append_right]
    by_cases hb : ∃ i, ι i = b
    · obtain ⟨i, rfl⟩ := hb
      rw [splitEquiv_symm_apply_wire]
      have := splitEquiv_symm_apply_wire (jointEmb wZ ι) x p.1 (Fin.natAdd wZ i)
      rwa [jointEmb_natAdd] at this
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ (natAdd_not_mem_jointEmb hb),
        splitEquiv_symm_apply_of_not _ _ _ _ hb]

/-! #### Workspace in state `|0⟩` -/

theorem conj_embedMatrix_apply {X Y : Type} [Fintype X] [DecidableEq Y] {F : X → Y}
    (hF : Function.Injective F) (M : Matrix X X ℂ) (c d : X) :
    (QInit.embedMatrix F * M * (QInit.embedMatrix F)ᴴ) (F c) (F d) = M c d := by
  simp only [QInit.embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single d (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ d) h),
    ite_eq_left rfl,
    Finset.sum_eq_single c (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ c) h),
    ite_eq_left rfl]
  · exact ite_eq_right fun h => hj (hF h).symm
  · exact ite_eq_right fun h => hx (hF h).symm

theorem conj_embedMatrix_apply_of_not {X Y : Type} [Fintype X] [DecidableEq Y] {F : X → Y}
    (M : Matrix X X ℂ) {a : Y} (ha : ∀ c, a ≠ F c) (b : Y) :
    (QInit.embedMatrix F * M * (QInit.embedMatrix F)ᴴ) a b = 0 := by
  simp [QInit.embedMatrix, Matrix.mul_apply, ha]

theorem natAdd_not_mem_castAdd {m : ℕ} (d : Fin m) :
    ¬∃ i, Fin.castAddEmb m i = Fin.natAdd wA d := by
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  have := i.isLt
  omega

/-- With the workspace in state `0`, the adversary's split register is the padded index. -/
theorem append_split_zero {m : ℕ} (x : Fin (wZ + wA) → Bool) :
    Fin.append (fun i => x (Fin.castAdd wA i))
        ((splitEquiv (Fin.castAddEmb m)).symm (fun i => x (Fin.natAdd wZ i), fun _ => false)) =
      QInit.padIndex x := by
  funext j
  induction j using Fin.addCases with
  | left a =>
    rw [Fin.append_left]
    have := a.isLt
    simp only [QInit.padIndex]
    split
    · rfl
    · rename_i h
      exact absurd (by simp only [Fin.val_castAdd]; omega) h
  | right b =>
    rw [Fin.append_right]
    induction b using Fin.addCases with
    | left c =>
      have := c.isLt
      have h := splitEquiv_symm_apply_wire (Fin.castAddEmb m) (fun i => x (Fin.natAdd wZ i))
        (fun _ => false) c
      rw [Fin.castAddEmb_apply] at h
      rw [h]
      simp only [QInit.padIndex]
      split
      · rfl
      · rename_i h'
        exact absurd (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega) h'
    | right d =>
      rw [splitEquiv_symm_apply_of_not _ _ _ _ (natAdd_not_mem_castAdd d)]
      simp only [QInit.padIndex]
      split
      · rename_i h'
        simp only [Fin.val_natAdd] at h'
        omega
      · rfl

/-- With a workspace wire in state `1`, the adversary's split register is not a padded index. -/
theorem append_split_ne {m : ℕ} (x : Fin (wZ + wA) → Bool)
    (o : QInit.Off (Fin.castAddEmb (n := wA) m) → Bool) (ho : o ≠ fun _ => false)
    (c : Fin (wZ + wA) → Bool) :
    Fin.append (fun i => x (Fin.castAdd wA i))
        ((splitEquiv (Fin.castAddEmb m)).symm (fun i => x (Fin.natAdd wZ i), o)) ≠
      QInit.padIndex c := by
  intro h
  obtain ⟨⟨b, hb⟩, hne⟩ := Function.ne_iff.mp ho
  have hbo : o ⟨b, hb⟩ = true := by simpa using hne
  have hval := congrFun h (Fin.natAdd wZ b)
  rw [Fin.append_right, splitEquiv_symm_apply_of_not _ _ _ _ hb, hbo] at hval
  have hbw : wA ≤ (b : ℕ) := by
    by_contra hlt
    exact hb ⟨⟨b, not_le.mp hlt⟩, Fin.ext rfl⟩
  simp only [QInit.padIndex] at hval
  split at hval
  · rename_i h'
    simp only [Fin.val_natAdd] at h'
    omega
  · exact Bool.noConfusion hval

/-- Restricting a padded state to the adversary's original wires gives back the reduced state
of the original. -/
theorem partialTraceRight_restrictAdv_padAdv (ρ : QInit wZ wA Ref) (m : ℕ) :
    partialTraceRight ((ρ.padAdv m).restrictAdv (Fin.castAddEmb m)).density =
      partialTraceRight ρ.density := by
  have hF : Function.Injective (Prod.map (QInit.padIndex (wZ := wZ) (wA := wA) (m := m))
      (_root_.id : Ref → Ref)) :=
    QInit.padIndex_injective.prodMap Function.injective_id
  have hD : (ρ.padAdv m).density =
      QInit.embedMatrix (Prod.map (QInit.padIndex (m := m)) (_root_.id : Ref → Ref)) *
        ρ.density * (QInit.embedMatrix (Prod.map (QInit.padIndex (m := m))
          (_root_.id : Ref → Ref)))ᴴ :=
    densityConj_apply _ _
  ext x y
  rw [partialTraceRight_apply, partialTraceRight_apply]
  change ∑ p : (QInit.Off (Fin.castAddEmb (n := wA) m) → Bool) × Ref,
      (ρ.padAdv m).density (QInit.adversarySplit (Fin.castAddEmb m) (x, p))
        (QInit.adversarySplit (Fin.castAddEmb m) (y, p)) = ∑ r, ρ.density (x, r) (y, r)
  rw [hD, Fintype.sum_prod_type, Finset.sum_eq_single (fun _ => false)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [adversarySplit_apply, adversarySplit_apply, append_split_zero, append_split_zero]
    exact conj_embedMatrix_apply hF ρ.density (x, r) (y, r)
  · intro o _ ho
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [adversarySplit_apply]
    refine conj_embedMatrix_apply_of_not _ (fun c hc => ?_) _
    exact append_split_ne x o ho c.1 (congrArg Prod.fst hc)
  · intro h
    exact absurd (Finset.mem_univ _) h

end Device

end EmbeddingLaws

open EmbeddingLaws

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
  {LG QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-- `qexec` depends on the joint initial state only through its reduced state on the wires. -/
theorem EmbeddingLaws.qexec_congr_reference (h₂ : RunWithReference)
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    {R₁ R₂ : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    (ρ₁ : QInit (wZ κ) (wA κ) R₁) (ρ₂ : QInit (wZ κ) (wA κ) R₂)
    (h : partialTraceRight ρ₁.density = partialTraceRight ρ₂.density) :
    qexec π G A C Z κ z ρ₁ = qexec π G A C Z κ z ρ₂ := by
  unfold qexec
  rw [runWith_jointHandler, runWith_jointHandler]
  exact h₂ _ ρ₁ ρ₂ h rfl

/-- **The embedding theorem**, from device naturality of programs and the unobservability of the
reference. -/
theorem qexec_onWires_of (h₁ : RunWithRelabelDevice) (h₂ : RunWithReference) : QexecOnWires := by
  intro n In Out NetQ NetR AdvQ AdvR ιh ιG Ih LG QG kE wA wS wZ Ref _ _ π G A ι C Z κ z ρ
  have hS : qexec π G (A.onWires ι) C Z κ z ρ =
      qexec π G A C Z κ z (QInit.reindex (QInit.wireSplit (jointEmb (wZ κ) (ι κ))) ρ) := by
    unfold qexec
    rw [world_onWires_link, runWith_jointHandler, runWith_jointHandler,
      relabelDevice_relabelDevice, sumMap_trans_finSumFinEquiv, ← relabelDevice_relabelDevice,
      h₁, PMF.map_comp]
    rfl
  rw [hS]
  exact qexec_congr_reference h₂ π G A C Z κ z _ _ (partialTraceRight_onWires (ι κ) ρ)

/-- **Workspace**: wires in state `|0⟩` appended to the adversary's register change nothing
observable, from the same two device obligations. -/
theorem qexec_pad_of (h₁ : RunWithRelabelDevice) (h₂ : RunWithReference) : QexecPad := by
  intro n In Out NetQ NetR AdvQ AdvR ιh ιG Ih LG QG kE wA wZ Ref _ _ π G A m C Z κ z ρ
  exact (qexec_onWires_of h₁ h₂ π G A (fun κ => Fin.castAddEmb (m κ)) C Z κ z
    (ρ.padAdv (m κ))).trans (qexec_congr_reference h₂ π G A C Z κ z _ _
      (partialTraceRight_restrictAdv_padAdv ρ (m κ)))

/-- **Relay invisibility**: running an adversary behind the identity relabelling changes
nothing. -/
theorem qexec_onWires_refl : QexecOnWiresRefl := by
  intro n In Out NetQ NetR AdvQ AdvR ιh ιG Ih LG QG kE wA wZ Ref _ _ π G A C Z κ z ρ
  unfold qexec
  rw [world_onWires_link, sumMap_refl_refl, relabelDevice_refl]

/-- Running on the wires `ι`, then on the wires `ι'`, is running on the composed wires. -/
theorem qexec_onWires_trans : QexecOnWiresTrans := by
  intro n In Out NetQ NetR AdvQ AdvR ιh ιG Ih LG QG kE wA wS wT wZ Ref _ _ π G A ι ι' C Z κ z ρ
  unfold qexec
  rw [world_onWires_link, world_onWires_link, world_onWires_link, relabelDevice_relabelDevice,
    sumMap_trans_sumMap]

/-- **The embedding theorem**: running an adversary on the wires `ι κ` of a larger register is
running it at top level, with the other wires in the reference. -/
theorem qexec_onWires : QexecOnWires :=
  qexec_onWires_of runWith_relabelDevice runWith_reference

/-- **Workspace**: wires in state `|0⟩` appended to the adversary's register change nothing
observable. -/
theorem qexec_pad : QexecPad :=
  qexec_pad_of runWith_relabelDevice runWith_reference

end Cslib.Crypto.Protocols.UC.Quantum
