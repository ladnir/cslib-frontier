/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Running an adversary on a sub-register

A simulator runs the adversary inside itself on some of its own wires. This is `comp` with the
stateless `relabel` machine (`QAdversary.onWires`); extra workspace wires are `QAdversary.pad`.
A simulator implementing all of the adversary's ports is `Machine.comp` with `implementPorts`.

On the state side, `QInit.restrictAdv` keeps the adversary's part of a larger register and moves
the other wires into the reference, and `QInit.padAdv` appends wires in state `|0⟩` to the
adversary's block.

The embedding theorem is proved on two levels. On programs, the world of `A.onWires ι`, linked
against an environment, is the world of `A` linked against it, with its device calls relabelled
along `ι`: relabelling commutes with `front`, with the protocol (lifted past the quantum ports) and
with `G`'s `serve`, and `relabel` adds only a `PUnit` state. On devices, relabelling a device
program along an embedding is running it with the other wires in the reference
(`runWith_relabelDevice`), and the reference is unobservable (`runWith_reference`). The two
references that arise, `wireSplit` along the joint embedding and `restrictAdv`, have the same
reduced state; so do `restrictAdv (padAdv ρ)` and `ρ`.

## Main definitions

* `QAdversary.onWires`, `QAdversary.pad`.
* `QInit.padAdv`, `QInit.restrictAdv`.

## Main results

* `QInit.embedMatrix_isometry`, `QInit.padIndex_injective`: the padding is an isometry.
* `qexec_congr_reference`: `qexec` depends on the joint initial state only through its reduced
  state on the wires.
* `qexec_onWires`, the **embedding theorem**: running an adversary on the wires `ι` of a larger
  register is running it at top level, with the other wires in the reference.
* `qexec_pad`: workspace wires in state `|0⟩` change nothing observable.
* `qexec_onWires_refl`, **relay invisibility**: relabelling along the identity changes nothing.
* `qexec_onWires_trans`: running on wires twice is running on the composed wires.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder Matrix

/-! ### Adversaries on sub-registers -/

section Adversaries

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {LG : ιG → Type} {QG : ιG → Type}
  {kE wA : ℕ → ℕ}

/-- Run an adversary on the wires `ι κ` of a larger register: `comp` with `relabel`. The lent
environment wires stay lent. This is how a simulator runs the adversary inside itself. -/
@[expose] def QAdversary.onWires (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    {wS : ℕ → ℕ} (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) :
    QAdversary n In Out NetQ NetR AdvQ AdvR kE wS LG QG :=
  fun κ C => (A κ C).comp
    (relabel (J := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (Function.Embedding.sumMap (ι κ) (Function.Embedding.refl _)))

/-- Give an adversary `m κ` extra workspace wires after its own. -/
@[expose] def QAdversary.pad (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (m : ℕ → ℕ) : QAdversary n In Out NetQ NetR AdvQ AdvR kE (fun κ => wA κ + m κ) LG QG :=
  A.onWires fun κ => Fin.castAddEmb (m κ)

end Adversaries

/-! ### Initial states -/

namespace QInit

/-- The `0/1` matrix sending the basis vector of `x` to that of `f x`. -/
@[expose] def embedMatrix {X Y : Type} [DecidableEq Y] (f : X → Y) : Matrix Y X ℂ :=
  fun y x => if y = f x then 1 else 0

open Matrix in
/-- The matrix of an injective map is an isometry. -/
theorem embedMatrix_isometry {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) : (embedMatrix f)ᴴ * embedMatrix f = 1 := by
  ext x x'
  simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp [hf.eq_iff]

/-- Extend a basis index of `wZ + wA` wires by `m` wires in state `0`. -/
@[expose] def padIndex {wZ wA m : ℕ} (x : Fin (wZ + wA) → Bool) : Fin (wZ + (wA + m)) → Bool :=
  fun j => if h : (j : ℕ) < wZ + wA then x ⟨j, h⟩ else false

/-- Padding a basis index is injective. -/
theorem padIndex_injective {wZ wA m : ℕ} :
    Function.Injective (padIndex (wZ := wZ) (wA := wA) (m := m)) := by
  intro x x' h
  funext i
  have := congrFun h ⟨i, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
  simpa [padIndex] using this

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Append `m` wires in state `|0⟩` to the adversary's block: the joint state `ρ ⊗ |0^m⟩⟨0^m|`,
as the conjugation of `ρ` by the isometry `padIndex`. -/
@[expose] noncomputable def padAdv {wZ wA : ℕ} (ρ : QInit wZ wA Ref) (m : ℕ) :
    QInit wZ (wA + m) Ref where
  density := densityConj (embedMatrix (Prod.map (padIndex (m := m)) (id : Ref → Ref))) ρ.density
  isDensityMatrix := ρ.isDensityMatrix.densityConj
    (embedMatrix_isometry (padIndex_injective.prodMap Function.injective_id))
  serviceState := ()

/-- Split the adversary block at `ι`: the wires of `ι` stay with the adversary, the others join
the reference. -/
noncomputable def adversarySplit {wZ wA wS : ℕ} (ι : Fin wA ↪ Fin wS) :
    (Fin (wZ + wA) → Bool) × ((Off ι → Bool) × Ref) ≃ (Fin (wZ + wS) → Bool) × Ref :=
  (Equiv.prodCongr (Fin.appendEquiv wZ wA).symm (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr (Equiv.refl _) (wireSplit ι)).trans <|
        (Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (Fin.appendEquiv wZ wS) (Equiv.refl _))

/-- The adversary's part of a larger register, with the other wires in the reference. -/
noncomputable def restrictAdv {wZ wA wS : ℕ} (ρ : QInit wZ wS Ref) (ι : Fin wA ↪ Fin wS) :
    QInit wZ wA ((Off ι → Bool) × Ref) :=
  reindex (adversarySplit ι) ρ

end QInit

/-! ### Proof of the embedding theorem -/

namespace EmbeddingLaws

/-! ### Relabelling ports and devices -/

section Relabel

variable {ιQ ιJ : Type} {W W' W'' : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}
  {α : Type}

/-- Composing embeddings is associative, definitionally. -/
private theorem emb_trans_assoc {X : Type} (a : X ↪ W) (f : W ↪ W') (g : W' ↪ W'') :
    (a.trans f).trans g = a.trans (f.trans g) :=
  rfl

/-- The calls `relabel f` makes for each of its exported calls. -/
private def portMap (f : W ↪ W') :
    (q : (QOp W ⊕ (Σ i, L i ↪ W)) ⊕ ιJ) →
      ProbOracleComp (QPorts W' L Q ⊕ₒ J) ((QPorts W L Q ⊕ₒ J) q)
  | .inl (.inl op) => ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inl (op.map f)))
  | .inl (.inr ⟨q, e⟩) =>
      ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inr ⟨q, e.trans f⟩))
  | .inr j => ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inr j)

/-- One activation of `relabel f` is the call `portMap f q`. -/
private theorem relabel_handle_run (f : W ↪ W') (q : (QOp W ⊕ (Σ i, L i ↪ W)) ⊕ ιJ)
    (s : (relabel (L := L) (Q := Q) (J := J) f).State) :
    ((relabel (L := L) (Q := Q) (J := J) f).handle q).run s =
      (fun a => (a, s)) <$> portMap f q := by
  rcases q with (op | ⟨i, e⟩) | j <;> exact (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- Running against `relabel f` substitutes `portMap f`. -/
private theorem runFrom_relabel (f : W ↪ W') (Y : ProbOracleComp (QPorts W L Q ⊕ₒ J) α)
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
private def deviceMap (f : W ↪ W') :
    (op : QOp W) → ProbOracleComp (QDevice W') (QDevice W op) :=
  fun op => ProbOracleComp.query (spec := QDevice W') (op.map f)

private theorem relabelDevice_sample (f : W ↪ W') (p : ProbComp α) :
    relabelDevice f (ProbOracleComp.sample (spec := QDevice W) p) = ProbOracleComp.sample p :=
  ProbOracleComp.simulate_sample _ _

/-- Relabelling twice is relabelling along the composite. -/
private theorem relabelDevice_relabelDevice (f : W ↪ W') (g : W' ↪ W'')
    (p : ProbOracleComp (QDevice W) α) :
    relabelDevice g (relabelDevice f p) = relabelDevice (f.trans g) p := by
  unfold relabelDevice
  erw [ProbOracleComp.simulate_simulate]
  congr 1

/-- Relabelling along the identity changes nothing. -/
private theorem relabelDevice_refl (p : ProbOracleComp (QDevice W) α) :
    relabelDevice (Function.Embedding.refl W) p = p :=
  ProbOracleComp.simulate_query_self p

private theorem sumMap_refl_refl (X Y : Type) :
    Function.Embedding.sumMap (Function.Embedding.refl X) (Function.Embedding.refl Y) =
      Function.Embedding.refl (X ⊕ Y) := by
  ext x
  rcases x with a | b <;> rfl

private theorem sumMap_trans_sumMap {X Y Y' Y'' : Type} (f : Y ↪ Y') (g : Y' ↪ Y'') :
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
private theorem resolve_sumMap {OA OS LE WZ : Type} (ι : OA ↪ OS) (e : LE ↪ WZ) :
    (Function.Embedding.sumMap ι (Function.Embedding.refl LE)).trans (resolve (O := OS) e) =
      (resolve (O := OA) e).trans (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι) := by
  ext x
  rcases x with a | l <;> rfl

section Front

variable {OA OS LE WZ AQ AR : Type}

/-- `front` commutes with running the adversary on the wires `ι`. -/
private theorem front_onWires_handle (A : Machine (QPorts (OA ⊕ LE) LG QG ⊕ₒ N) (netSpec AQ AR))
    (ι : OA ↪ OS) (q : QOp WZ ⊕ (ιP ⊕ (Σ _ : AQ, LE ↪ WZ))) (sA : A.State) :
    ((front (P := P) (WZ := WZ) (A.comp (relabel (J := N)
        (Function.Embedding.sumMap ι (Function.Embedding.refl LE))))).handle q).run
        (sA, PUnit.unit) =
      Prod.map _root_.id (fun s => (s, PUnit.unit)) <$>
        ProbOracleComp.simulate
          (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N)
            (Function.Embedding.sumMap (Function.Embedding.refl WZ) ι))
          (((front (P := P) (WZ := WZ) A).handle q).run sA) := by
  rcases q with op | p | ⟨aq, e⟩
  · rfl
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
private theorem simulate_portMap_liftRightProgram (f : V ↪ V') {β : Type}
    (X : ProbOracleComp Ih β) :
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
private theorem liftRight_portMap {ιE : Type} {E : ιE → Type} (π : Machine Ih E) (f : V ↪ V')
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
private theorem serve_portMap (G : QFunctionality Ih LG QG) (f : V ↪ V')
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
private theorem backend_runFrom_simulate (π : Machine Ih (P ⊕ₒ N)) (G : QFunctionality Ih LG QG)
    (f : V ↪ V') {β : Type} (Y : ProbOracleComp (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) β)
    (s : (backend π G V).State) :
    (backend π G V').runFrom
        (ProbOracleComp.simulate (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N) f) Y)
        ((Prod.map _root_.id _root_.id : (backend π G V).State → (backend π G V').State) s) =
      Prod.map _root_.id
          (Prod.map _root_.id _root_.id : (backend π G V).State → (backend π G V').State) <$>
        ProbOracleComp.simulate (deviceMap f) ((backend π G V).runFrom Y s) :=
  Machine.runFrom_simulate_left (backend π G V') (backend π G V) (Prod.map _root_.id _root_.id)
    (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N) f) (deviceMap f)
    (fun q s => Machine.comp_runFrom_simulate (Machine.liftRight (QPorts V' LG QG) π)
      (Machine.liftRight (QPorts V LG QG) π) (G.serve V') (G.serve V) _root_.id _root_.id
      (portMap (L := LG) (Q := QG) (J := P ⊕ₒ N) f) (portMap (L := LG) (Q := QG) (J := Ih) f)
      (deviceMap f) (fun q s => liftRight_portMap π f q s)
      (fun Y s => Machine.runFrom_simulate_left (G.serve V') (G.serve V) _root_.id
        (portMap (L := LG) (Q := QG) (J := Ih) f) (deviceMap f)
        (fun q s => serve_portMap G f q s) Y s) q s) Y s

end Backend

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh : Type} {Ih : ιh → Type}
  {kE wA : ℕ → ℕ}

/-- **Program-level commutation.** The world of `A.onWires ι`, linked against an environment, is
the world of `A` linked against it, with its device calls relabelled along `ι` on the adversary
block. -/
private theorem world_onWires_link (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    {wS : ℕ → ℕ} (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (C : Finset (Fin n)) (wZ κ : ℕ) {β : Type}
    (Z : ProbOracleComp (qexecSpec n In Out AdvQ AdvR (Fin wZ) (Fin (kE κ))) β) :
    (world π G (A.onWires ι) C wZ κ).link Z =
      relabelDevice (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ))
        ((world π G A C wZ κ).link Z) :=
  Machine.link_simulate (world π G (A.onWires ι) C wZ κ) (world π G A C wZ κ)
    (Prod.map (fun sA => (sA, PUnit.unit)) (Prod.map _root_.id _root_.id))
    (deviceMap (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)))
    (Machine.comp_init_map
      (front (P := partySpec n In Out) (WZ := Fin wZ) ((A.onWires ι) κ C))
      (front (P := partySpec n In Out) (WZ := Fin wZ) (A κ C))
      (backend (routeCorrupt C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wS κ)))
      (backend (routeCorrupt C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))
      (fun sA => (sA, PUnit.unit)) (Prod.map _root_.id _root_.id)
      (Machine.comp_init_pure (A κ C) (relabel (L := LG) (Q := QG)
        (J := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
        (Function.Embedding.sumMap (ι κ) (Function.Embedding.refl (Fin (kE κ))))) PUnit.unit rfl)
      (Machine.comp_init_map
        (Machine.liftRight (QPorts (Fin wZ ⊕ Fin (wS κ)) LG QG) (routeCorrupt C (π κ C)))
        (Machine.liftRight (QPorts (Fin wZ ⊕ Fin (wA κ)) LG QG) (routeCorrupt C (π κ C)))
        ((G κ).serve (Fin wZ ⊕ Fin (wS κ))) ((G κ).serve (Fin wZ ⊕ Fin (wA κ)))
        _root_.id _root_.id (id_map _).symm (id_map _).symm))
    (Machine.comp_handle_simulate
      (front (P := partySpec n In Out) (WZ := Fin wZ) ((A.onWires ι) κ C))
      (front (P := partySpec n In Out) (WZ := Fin wZ) (A κ C))
      (backend (routeCorrupt C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wS κ)))
      (backend (routeCorrupt C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))
      (fun sA => (sA, PUnit.unit)) (Prod.map _root_.id _root_.id)
      (portMap (L := LG) (Q := QG)
        (J := partySpec n In Out ⊕ₒ netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
        (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)))
      (deviceMap (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)))
      (fun q sA => front_onWires_handle (A κ C) (ι κ) q sA)
      (fun Y s => backend_runFrom_simulate (routeCorrupt C (π κ C)) (G κ)
        (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) (ι κ)) Y s))
    Z

end World
/-! ### Device level -/

section Device

/-- The joint device handler is the device handler of the relabelled program. -/
private theorem runWith_jointHandler {a b : ℕ} {Ref σ α : Type} [Fintype Ref] [DecidableEq Ref]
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
private theorem partialTraceRight_reindex_eq {k N : ℕ} {R R₁ R₂ σ : Type} [Fintype R] [Fintype R₁]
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
private def jointEmb (wZ : ℕ) {wA wS : ℕ} (ι : Fin wA ↪ Fin wS) :
    Fin (wZ + wA) ↪ Fin (wZ + wS) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _) ι)).trans finSumFinEquiv.toEmbedding

variable {wZ wA wS : ℕ}

@[simp] private theorem jointEmb_castAdd (ι : Fin wA ↪ Fin wS) (a : Fin wZ) :
    jointEmb wZ ι (Fin.castAdd wA a) = Fin.castAdd wS a := by
  simp [jointEmb]

@[simp] private theorem jointEmb_natAdd (ι : Fin wA ↪ Fin wS) (b : Fin wA) :
    jointEmb wZ ι (Fin.natAdd wZ b) = Fin.natAdd wZ (ι b) := by
  simp [jointEmb]

private theorem sumMap_trans_finSumFinEquiv (ι : Fin wA ↪ Fin wS) :
    (Function.Embedding.sumMap (Function.Embedding.refl (Fin wZ)) ι).trans
        finSumFinEquiv.toEmbedding =
      finSumFinEquiv.toEmbedding.trans (jointEmb wZ ι) := by
  ext x
  rcases x with a | b <;> simp

private theorem natAdd_not_mem_jointEmb {ι : Fin wA ↪ Fin wS} {t : Fin wS} (ht : ¬∃ i, ι i = t) :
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

private theorem wireSplit_apply {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) (x : Fin k → Bool)
    (p : (QInit.Off ι → Bool) × R) :
    QInit.wireSplit ι (x, p) = ((splitEquiv ι).symm (x, p.1), p.2) :=
  rfl

private theorem adversarySplit_apply {Ref : Type} (ι : Fin wA ↪ Fin wS) (x : Fin (wZ + wA) → Bool)
    (p : (QInit.Off ι → Bool) × Ref) :
    QInit.adversarySplit ι (x, p) =
      (Fin.append (fun i => x (Fin.castAdd wA i))
        ((splitEquiv ι).symm (fun i => x (Fin.natAdd wZ i), p.1)), p.2) :=
  rfl

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

omit [DecidableEq Ref] in
/-- The reference of `wireSplit` along the joint embedding and that of `restrictAdv` give the same
reduced state. -/
private theorem partialTraceRight_onWires (ι : Fin wA ↪ Fin wS) (ρ : QInit wZ wS Ref) :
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

private theorem conj_embedMatrix_apply {X Y : Type} [Fintype X] [DecidableEq Y] {F : X → Y}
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

private theorem conj_embedMatrix_apply_of_not {X Y : Type} [Fintype X] [DecidableEq Y] {F : X → Y}
    (M : Matrix X X ℂ) {a : Y} (ha : ∀ c, a ≠ F c) (b : Y) :
    (QInit.embedMatrix F * M * (QInit.embedMatrix F)ᴴ) a b = 0 := by
  simp [QInit.embedMatrix, Matrix.mul_apply, ha]

private theorem natAdd_not_mem_castAdd {m : ℕ} (d : Fin m) :
    ¬∃ i, Fin.castAddEmb m i = Fin.natAdd wA d := by
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  have := i.isLt
  omega

/-- With the workspace in state `0`, the adversary's split register is the padded index. -/
private theorem append_split_zero {m : ℕ} (x : Fin (wZ + wA) → Bool) :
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
private theorem append_split_ne {m : ℕ} (x : Fin (wZ + wA) → Bool)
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
private theorem partialTraceRight_restrictAdv_padAdv (ρ : QInit wZ wA Ref) (m : ℕ) :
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

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG ιh : Type} {Ih : ιh → Type}
  {LG : ιG → Type} {QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-- `qexec` depends on the joint initial state only through its reduced state on the wires: the
reference, and how the state is purified into it, are unobservable. -/
theorem qexec_congr_reference (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    {R₁ R₂ : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    (ρ₁ : QInit (wZ κ) (wA κ) R₁) (ρ₂ : QInit (wZ κ) (wA κ) R₂)
    (h : partialTraceRight ρ₁.density = partialTraceRight ρ₂.density) :
    qexec π G A C Z κ z ρ₁ = qexec π G A C Z κ z ρ₂ := by
  unfold qexec
  rw [runWith_jointHandler, runWith_jointHandler]
  exact runWith_reference _ ρ₁ ρ₂ h rfl

/-- **The embedding theorem**: running an adversary on the wires `ι κ` of a larger register gives
the same law as running it at top level, with the other wires (arbitrary, possibly entangled
content) in the reference. -/
theorem qexec_onWires {wS : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wS κ) Ref) :
    qexec π G (A.onWires ι) C Z κ z ρ = qexec π G A C Z κ z (ρ.restrictAdv (ι κ)) := by
  have hS : qexec π G (A.onWires ι) C Z κ z ρ =
      qexec π G A C Z κ z (QInit.reindex (QInit.wireSplit (jointEmb (wZ κ) (ι κ))) ρ) := by
    unfold qexec
    rw [world_onWires_link, runWith_jointHandler, runWith_jointHandler,
      relabelDevice_relabelDevice, sumMap_trans_finSumFinEquiv, ← relabelDevice_relabelDevice,
      runWith_relabelDevice, PMF.map_comp]
    rfl
  rw [hS]
  exact qexec_congr_reference π G A C Z κ z _ _ (partialTraceRight_onWires (ι κ) ρ)

/-- **Workspace**: extra workspace wires in state `|0⟩` appended to the adversary's register
change nothing observable. -/
theorem qexec_pad {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (m : ℕ → ℕ) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π G (A.pad m) C Z κ z (ρ.padAdv (m κ)) = qexec π G A C Z κ z ρ :=
  (qexec_onWires π G A (fun κ => Fin.castAddEmb (m κ)) C Z κ z (ρ.padAdv (m κ))).trans
    (qexec_congr_reference π G A C Z κ z _ _ (partialTraceRight_restrictAdv_padAdv ρ (m κ)))

/-- **Relay invisibility**: running an adversary behind the identity relabelling changes nothing,
the quantum analogue of `run_eq_forwarding`. -/
theorem qexec_onWires_refl {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π G (A.onWires fun κ => Function.Embedding.refl (Fin (wA κ))) C Z κ z ρ =
      qexec π G A C Z κ z ρ := by
  unfold qexec
  rw [world_onWires_link, sumMap_refl_refl, relabelDevice_refl]

/-- Running on the wires `ι`, then on the wires `ι'`, is running on the composed wires. -/
theorem qexec_onWires_trans {wS wT : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (ι' : ∀ κ, Fin (wS κ) ↪ Fin (wT κ))
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wT κ) Ref) :
    qexec π G ((A.onWires ι).onWires ι') C Z κ z ρ =
      qexec π G (A.onWires fun κ => (ι κ).trans (ι' κ)) C Z κ z ρ := by
  unfold qexec
  rw [world_onWires_link, world_onWires_link, world_onWires_link, relabelDevice_relabelDevice,
    sumMap_trans_sumMap]

end Cslib.Crypto.Protocols.UC.Quantum
