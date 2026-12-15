/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution

/-!
# Running an adversary on a sub-register

A simulator runs the adversary inside itself on some of its own wires. This is `comp` with the
stateless `relabel` machine (`QAdversary.onWires`); extra workspace wires are `QAdversary.pad`,
and implementing the adversary's ports is `QAdversary.withShim`.

On the state side, `QInit.restrictAdv` keeps the adversary's part of a larger register and moves
the other wires into the reference, and `QInit.padAdv` appends wires in state `|0⟩` to the
adversary's block.

## Main definitions

* `QAdversary.onWires`, `QAdversary.pad`, `QAdversary.withShim`.
* `QInit.padAdv`, `QInit.restrictAdv`.

## Main results

The statements below are fixed here; their proofs are open obligations.

* `QexecOnWires`, the **embedding theorem**: running an adversary on the wires `ι` of a larger
  register is running it at top level, with the other wires in the reference.
* `QexecPad`: workspace wires in state `|0⟩` change nothing observable.
* `QexecOnWiresRefl`, **relay invisibility**: relabelling along the identity changes nothing.
* `QexecOnWiresTrans`: running on wires twice is running on the composed wires.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG ιh : Type} {Ih : ιh → Type}
  {LG : ιG → Type} {QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-! ### Adversaries on sub-registers -/

/-- Run an adversary on the wires `ι κ` of a larger register: `comp` with `relabel`. The lent
environment wires stay lent. This is how a simulator runs the adversary inside itself. -/
def QAdversary.onWires (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) {wS : ℕ → ℕ}
    (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) : QAdversary n In Out NetQ NetR AdvQ AdvR kE wS LG QG :=
  fun κ C => (A κ C).comp
    (relabel (J := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (Function.Embedding.sumMap (ι κ) (Function.Embedding.refl _)))

/-- Give an adversary `m κ` extra workspace wires after its own. -/
def QAdversary.pad (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (m : ℕ → ℕ) :
    QAdversary n In Out NetQ NetR AdvQ AdvR kE (fun κ => wA κ + m κ) LG QG :=
  A.onWires fun κ => Fin.castAddEmb (m κ)

/-- A simulator that runs the adversary `A` inside itself and implements all of `A`'s ports with
`shim`: `comp`. Typically `shim = implementPorts …` and `A` is first given workspace with `pad`. -/
def QAdversary.withShim {NetQ' NetR' : Type} {ιG' : Type} {LG' : ιG' → Type} {QG' : ιG' → Type}
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (shim : ∀ κ (_ : Finset (Fin n)),
      Machine (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG' QG' ⊕ₒ
          netSpec (RoutedNetQ n In NetQ') (RoutedNetR Out NetR'))
        (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG ⊕ₒ
          netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))) :
    QAdversary n In Out NetQ' NetR' AdvQ AdvR kE wA LG' QG' :=
  fun κ C => (A κ C).comp (shim κ C)

/-! ### Initial states -/

namespace QInit

/-- The `0/1` matrix sending the basis vector of `x` to that of `f x`. -/
def embedMatrix {X Y : Type} [DecidableEq Y] (f : X → Y) : Matrix Y X ℂ :=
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
def padIndex {wZ wA m : ℕ} (x : Fin (wZ + wA) → Bool) : Fin (wZ + (wA + m)) → Bool :=
  fun j => if h : (j : ℕ) < wZ + wA then x ⟨j, h⟩ else false

theorem padIndex_injective {wZ wA m : ℕ} :
    Function.Injective (padIndex (wZ := wZ) (wA := wA) (m := m)) := by
  intro x x' h
  funext i
  have := congrFun h ⟨i, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
  simpa [padIndex] using this

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Append `m` wires in state `|0⟩` to the adversary's block: the joint state `ρ ⊗ |0^m⟩⟨0^m|`,
as the conjugation of `ρ` by the isometry `padIndex`. -/
noncomputable def padAdv {wZ wA : ℕ} (ρ : QInit wZ wA Ref) (m : ℕ) : QInit wZ (wA + m) Ref where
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

/-! ### Open obligations

The statements are fixed. Each `Prop` below is proved by the theorem of the same name in
lower camel case, proved in `CslibFrontier.Crypto.Protocols.UC.Quantum.Laws`. -/

/-- Statement of `qexec_onWires`, the **embedding theorem**: running an adversary on the wires
`ι κ` of a larger register gives the same law as running it at top level, with the other wires
(arbitrary, possibly entangled content) in the reference. -/
def QexecOnWires : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} {kE wA wS wZ : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wS κ) Ref),
    qexec π G (A.onWires ι) C Z κ z ρ = qexec π G A C Z κ z (ρ.restrictAdv (ι κ))

/-- Statement of `qexec_pad`, **workspace**: extra workspace wires in state `|0⟩` change nothing
observable. -/
def QexecPad : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} {kE wA wZ : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (m : ℕ → ℕ) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref),
    qexec π G (A.pad m) C Z κ z (ρ.padAdv (m κ)) = qexec π G A C Z κ z ρ

/-- Statement of `qexec_onWires_refl`, **relay invisibility**: running an adversary behind the
identity relabelling changes nothing, the quantum analogue of `run_eq_forwarding`. -/
def QexecOnWiresRefl : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} {kE wA wZ : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref),
    qexec π G (A.onWires fun κ => Function.Embedding.refl (Fin (wA κ))) C Z κ z ρ =
      qexec π G A C Z κ z ρ

/-- Statement of `qexec_onWires_trans`: running on the wires `ι`, then on the wires `ι'`, is
running on the composed wires. -/
def QexecOnWiresTrans : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} {kE wA wS wT wZ : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (ι' : ∀ κ, Fin (wS κ) ↪ Fin (wT κ))
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wT κ) Ref),
    qexec π G ((A.onWires ι).onWires ι') C Z κ z ρ =
      qexec π G (A.onWires fun κ => (ι κ).trans (ι' κ)) C Z κ z ρ

end Cslib.Crypto.Protocols.UC.Quantum
