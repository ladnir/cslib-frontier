/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Embedding
public import CslibFrontier.Crypto.Protocols.UC.Emulation

/-!
# Quantum UC emulation

Concrete security notions for protocols against quantum environments and adversaries.

* `QEmulatesWithin` is shaped like `EmulatesWithin`: for every budgeted quantum adversary there is
  a budgeted simulator, on the adversary's wires plus `m κ` fresh `|0⟩` wires, such that every
  budgeted quantum environment, on every joint initial state entangled with any reference, has
  advantage at most `ε pA pZ κ`.
* `QSimulatesBy` is a concrete notion with adversary-dependent bounds: a fixed simulator map, and
  an advantage bound `bound A C Z κ z ρ` that may contain the advantage of a reduction built from
  `A` and `Z`, which may depend on the corrupted set, the input and the joint initial state.

The proofs of reflexivity and transitivity follow `UC.EmulatesWithin.refl` and
`UC.EmulatesWithin.trans`. The reflexive simulator is `A.pad 0`. The transitive simulator runs the
second simulator on the wires `wA + m₁ + m₂` realigned to `wA + (m₁ + m₂)` by `onWires` along
`finCongr`; relay invisibility removes that layer, and padding by `m₁ + m₂` wires is padding by
`m₁`, then by `m₂`, up to that realignment. Running an adversary behind one `relabel` layer costs
`2 p + 1` calls per activation.

**Cost model.** Budgets count calls, and one arbitrary unitary is one call, so `QEmulatesWithin`
is a query- and call-bounded notion, not a time-bounded one. A uniform `ε` over all call-bounded
adversaries also covers adversaries that break a computational assumption, so computational
results are stated with `QSimulatesBy`. The asymptotic computational notion (quantum polynomial
time, negligible advantage) needs quantum efficiency and is future work.

## Main definitions

* `qadvantage`, `QEmulatesWithin`, `QRealizesWithin`.
* `QSimulatesBy`: concrete simulation with adversary- and environment-dependent bounds.

## Main results

* `QEmulatesWithin.mono`, `QSimulatesBy.mono`: larger error bounds are still error bounds.
* `QSimulatesBy.qemulatesWithin`: a simulator map with budgeted simulators and a bound uniform in
  the budgets gives `QEmulatesWithin`.
* `QEmulatesWithin.refl`, `QEmulatesWithin.trans`: reflexivity and transitivity.
* `qadvantage_classical`: for classical participants, the quantum advantage is the classical one.
* `QEmulatesWithin.classical_iff`: for classical participants, the quantum notion is exactly
  `EmulatesWithin`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal ComplexOrder

variable {n : ℕ} {In Out AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ}
  {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {ιh₁ ιh₂ ιG₁ ιG₂ : Type} {Ih₁ : ιh₁ → Type}
  {Ih₂ : ιh₂ → Type} {LG₁ QG₁ : ιG₁ → Type} {LG₂ QG₂ : ιG₂ → Type}

/-- The environment's advantage between `(π, G₁, A)` and `(φ, G₂, S)`. The simulator's register
extends the adversary's by `m κ` wires, which start in `|0⟩`. -/
@[expose] noncomputable def qadvantage (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (m : ℕ → ℕ)
    (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG₂ QG₂)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : ℝ≥0 :=
  Game.advantage (qexec π G₁ A C Z κ z ρ) (qexec φ G₂ S C Z κ z (ρ.padAdv (m κ)))

/-- Concrete quantum UC emulation: protocol `π` with the functionality `G₁` emulates `φ` with
`G₂`, with simulator overhead `g` and error `ε`. Every quantum adversary `A` with per-activation
budget `pA` has a quantum simulator `S` on `A`'s wires plus `m` fresh wires in state `|0⟩`, with
per-activation budget `pS ≤ g (κ + pA κ)`, such that for every corruption set, quantum environment
with budget `pZ`, width, reference and joint initial state, the advantage is at most `ε pA pZ κ`.
The simulator is chosen after the adversary and before the corruption set, the environment, the
reference and the joint state; it inherits the adversary's advice wires.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `EmulatesWithin` (UC emulation of [Canetti2020], Definition 15, with the
differences listed there), with these further differences.
* The environment, the adversary and the simulator are quantum machines: each acts on its own
  register of named wires by unitaries and computational-basis measurements, the environment lends
  wires to the adversary on every activation, and the adversary may call the quantum port of `G₁`
  on wires it lends (`QFunctionality`).
* The execution starts from an arbitrary joint state of the environment's and the adversary's
  wires, entangled with a reference that nobody acts on; this models quantum advice.
* Honest parties, the protocols and the functionalities keep classical state.
* An arbitrary unitary is one call: budgets bound interaction, not quantum running time.

*Status.* This notion is novel to this library. For classical participants it reduces to
`EmulatesWithin` (`QEmulatesWithin.classical_iff`, from the exact agreement of the executions
`qexec_classical`). It is reflexive and transitive (`QEmulatesWithin.refl`,
`QEmulatesWithin.trans`). Quantum composition is not established here. -/
@[expose] def QEmulatesWithin (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (m : ℕ → ℕ) (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG₂ QG₂)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (wZ : ℕ → ℕ) (Z : QEnvironment n In Out AdvQ AdvR kE wZ)
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
          (ρ : QInit (wZ κ) (wA κ) Ref),
          qadvantage π G₁ φ G₂ A m S C Z κ z ρ ≤ ε pA pZ κ

/-- Quantum UC realization: `π`, calling the classical port of `G`, emulates the ideal protocol of
`F`, with no functionality on the ideal side. A local random oracle of the simulator lives inside
the simulator.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `RealizesWithin` (UC realization of [Canetti2020], Definition 20), with
`QEmulatesWithin` in place of `EmulatesWithin`.

*Status.* This notion is novel to this library. For classical participants and no functionality
it reduces to `RealizesWithin`, by `QEmulatesWithin.classical_iff`. -/
abbrev QRealizesWithin {NetQ NetR BackQ BackR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) (F : IdealFunctionality n In Out BackQ BackR)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  QEmulatesWithin π G F.toProtocol (fun _ => QFunctionality.none) g ε

/-- A larger error bound is still an error bound. -/
theorem QEmulatesWithin.mono {π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih₁}
    {G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁} {φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih₂}
    {G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂} {g : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QEmulatesWithin π G₁ φ G₂ g ε)
    (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) : QEmulatesWithin π G₁ φ G₂ g ε' := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨m, S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR kE wA A pA hA
  exact ⟨m, S, pS, hS, hSg, fun C wZ Z pZ hZ κ z Ref _ _ ρ =>
    (hadv C wZ Z pZ hZ κ z Ref ρ).trans (hε pA pZ κ)⟩

/-! ### Concrete simulation with adversary-dependent bounds -/

/-- **Concrete simulation.** The map `sim` sends each adversary `A` to a simulator on `m A` extra
wires, and for every corruption set `C`, environment `Z`, input `z`, reference and joint initial
state `ρ` the advantage is at most `bound A C Z κ z ρ`. The bound may depend on `A`, `C`, `Z`, `z`
and `ρ` beyond the budgets, for instance through the advantage of a reduction built from them,
which is how computational results are stated: because budgets bound calls and not time, a bound
uniform over all call-bounded adversaries could not express one. Binders follow
`QEmulatesWithin`.

*Source.* None: there is no source for this definition in `references.bib`. It is the shape of
the conclusion of a concrete simulation-based security proof, with the simulator given
explicitly, for the execution of `QEmulatesWithin`.

*Status.* This notion is novel to this library. With budgeted simulators and a bound that is at
most `ε pA pZ κ` for budgeted adversaries and environments it gives `QEmulatesWithin`
(`QSimulatesBy.qemulatesWithin`), and hence, for classical participants, `EmulatesWithin`. -/
@[expose] def QSimulatesBy (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂)
    (m : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ},
      QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ → ℕ → ℕ)
    (sim : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ}
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁),
      QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m A κ) LG₂ QG₂)
    (bound : ∀ {AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ},
      QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ → Finset (Fin n) →
        QEnvironment n In Out AdvQ AdvR kE wZ → (κ : ℕ) → List Bool →
          ∀ {Ref : Type} [Fintype Ref] [DecidableEq Ref], QInit (wZ κ) (wA κ) Ref → ℝ) :
    Prop :=
  ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (C : Finset (Fin n))
    (wZ : ℕ → ℕ) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (Ref : Type) [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref),
    (qadvantage π G₁ φ G₂ A (m A) (sim A) C Z κ z ρ : ℝ) ≤ bound A C Z κ z ρ

section QSimulatesBy

variable {π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih₁} {G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁}
  {φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih₂} {G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂}
  {m : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ},
    QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ → ℕ → ℕ}
  {sim : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ}
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁),
    QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m A κ) LG₂ QG₂}
  {bound bound' : ∀ {AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ},
    QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ → Finset (Fin n) →
      QEnvironment n In Out AdvQ AdvR kE wZ → (κ : ℕ) → List Bool →
        ∀ {Ref : Type} [Fintype Ref] [DecidableEq Ref], QInit (wZ κ) (wA κ) Ref → ℝ}

/-- A larger bound is still a bound. -/
theorem QSimulatesBy.mono (h : QSimulatesBy π G₁ φ G₂ m sim bound)
    (hb : ∀ (AdvQ AdvR : Type) (kE wA wZ : ℕ → ℕ)
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (C : Finset (Fin n))
      (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool) (Ref : Type)
      [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref),
      bound A C Z κ z ρ ≤ bound' A C Z κ z ρ) :
    QSimulatesBy π G₁ φ G₂ m sim bound' :=
  fun AdvQ AdvR kE wA A C wZ Z κ z Ref _ _ ρ =>
    (h AdvQ AdvR kE wA A C wZ Z κ z Ref ρ).trans (hb AdvQ AdvR kE wA wZ A C Z κ z Ref ρ)

/-- **From concrete simulation to emulation.** If every budgeted adversary's simulator is
budgeted with overhead `g`, and the bound is at most `ε pA pZ κ`, for every corruption set, input
and joint initial state, whenever the adversary and the environment have budgets `pA` and `pZ`,
then `QEmulatesWithin` holds with `g` and `ε`. -/
theorem QSimulatesBy.qemulatesWithin {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QSimulatesBy π G₁ φ G₂ m sim bound)
    (hsim : ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (pA : Polynomial ℕ),
      A.PolyBounded pA → ∃ pS : Polynomial ℕ, (sim A).PolyBounded pS ∧ SimPolyBound g pA pS)
    (hbound : ∀ (AdvQ AdvR : Type) (kE wA wZ : ℕ → ℕ)
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁)
      (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (pA pZ : Polynomial ℕ),
      A.PolyBounded pA → Z.PolyBounded pZ →
      ∀ (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) (Ref : Type) [Fintype Ref]
        [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref), bound A C Z κ z ρ ≤ ε pA pZ κ) :
    QEmulatesWithin π G₁ φ G₂ g ε := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨pS, hS, hSg⟩ := hsim AdvQ AdvR kE wA A pA hA
  refine ⟨m A, sim A, pS, hS, hSg, fun C wZ Z pZ hZ κ z Ref _ _ ρ => ?_⟩
  exact NNReal.coe_le_coe.mp ((h AdvQ AdvR kE wA A C wZ Z κ z Ref ρ).trans
    (hbound AdvQ AdvR kE wA wZ A Z pA pZ hA hZ C κ z Ref ρ))

end QSimulatesBy

/-! ### Reflexivity and transitivity -/

namespace SecurityLaws

variable {NetQ NetR : Type} {ιG ιh : Type} {Ih : ιh → Type} {LG QG : ιG → Type}

private theorem eval_two_mul_add_one (p : Polynomial ℕ) (x : ℕ) :
    (2 * p + 1).eval x = 2 * p.eval x + 1 := by
  simp

/-- The relabelling machine makes one call per activation and none at initialization. -/
private theorem isBounded_relabel {ιQ ιJ W W' : Type} {L Q : ιQ → Type} {J : ιJ → Type}
    (f : W ↪ W') : (relabel (L := L) (Q := Q) (J := J) f).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with (op | ⟨i, e⟩) | j <;>
  · simp only [relabel]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Running an adversary on sub-wires costs one `relabel` layer: `2 p + 1` calls. -/
private theorem polyBounded_onWires {A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG}
    {p : Polynomial ℕ} (hA : A.PolyBounded p) {wS : ℕ → ℕ} (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) :
    (A.onWires ι).PolyBounded (2 * p + 1) := fun κ C =>
  ((hA κ C).comp (isBounded_relabel _)).mono (le_of_eq (by rw [eval_two_mul_add_one]; ring))

/-- One `relabel` layer on top of a simulator budget bounded by `g`. -/
private theorem simPolyBound_two_mul_add_one {g pA pS : Polynomial ℕ} (h : SimPolyBound g pA pS) :
    SimPolyBound ((2 * Polynomial.X + 1).comp g) pA (2 * pS + 1) := fun κ => by
  simp only [Polynomial.eval_comp, eval_two_mul_add_one, Polynomial.eval_X]
  have := h κ
  omega

/-- Reindex a joint state along a propositional equality of widths. -/
private def castEquiv {k N : ℕ} (h : k = N) (R : Type) :
    (Fin k → Bool) × R ≃ (Fin N → Bool) × R :=
  Equiv.prodCongr (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) (Equiv.refl R)

private theorem castEquiv_self {k : ℕ} (h : k = k) (R : Type) : castEquiv h R = Equiv.refl _ :=
  Equiv.ext fun p => Prod.ext (funext fun j => by simp [castEquiv]) (by simp [castEquiv])

private theorem reindex_castEquiv_self {k : ℕ} {R σ : Type} [Fintype R] (h : k = k)
    (s : DeviceState k R σ) : QInit.reindex (castEquiv h R) s = s := by
  refine DeviceState.ext ?_ rfl
  ext i j
  simp [QInit.reindex, castEquiv_self]

/-- Running an adversary along `finCongr` of a pointwise width equality is running it on the
reindexed state. -/
private theorem qexec_onWires_finCongr {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    {a b : ℕ → ℕ} (h : ∀ κ, a κ = b κ) (B : QAdversary n In Out NetQ NetR AdvQ AdvR kE a LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (b κ) Ref) :
    qexec π G (B.onWires fun κ => (finCongr (h κ)).toEmbedding) C Z κ z ρ =
      qexec π G B C Z κ z (QInit.reindex (castEquiv (congrArg (wZ κ + ·) (h κ)) Ref) ρ) := by
  obtain rfl : a = b := funext h
  have hι : (fun κ => (finCongr (h κ)).toEmbedding) =
      fun κ => Function.Embedding.refl (Fin (a κ)) := by
    funext κ
    ext i
    simp
  rw [hι, qexec_onWires_refl π G B C Z κ z ρ, reindex_castEquiv_self]

private theorem embedMatrix_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    QInit.embedMatrix g * QInit.embedMatrix f = QInit.embedMatrix (g ∘ f) := by
  ext z x
  simp [QInit.embedMatrix, Matrix.mul_apply]

private theorem embedMatrix_submatrix {X Y Y' : Type} [DecidableEq Y] [DecidableEq Y']
    (f : X → Y) (e : Y' ≃ Y) :
    (QInit.embedMatrix f).submatrix e id = QInit.embedMatrix (e.symm ∘ f) := by
  ext y x
  simp [QInit.embedMatrix, Equiv.eq_symm_apply]

private theorem submatrix_densityConj {ι ι' ι'' : Type} [Fintype ι] (V : Matrix ι' ι ℂ)
    (M : Matrix ι ι ℂ) (e : ι'' → ι') :
    (densityConj V M).submatrix e e = densityConj (V.submatrix e id) M := by
  ext i j
  simp [densityConj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Padding by `m₁ + m₂` wires is padding by `m₁`, then by `m₂`, up to realignment. -/
private theorem reindex_padAdv_add {wZ wA m₁ m₂ : ℕ} {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (ρ : QInit wZ wA Ref) (h : wZ + (wA + m₁ + m₂) = wZ + (wA + (m₁ + m₂))) :
    QInit.reindex (castEquiv h Ref) (ρ.padAdv (m₁ + m₂)) = (ρ.padAdv m₁).padAdv m₂ := by
  have hfun : ⇑(castEquiv h Ref).symm ∘
        Prod.map (QInit.padIndex (wZ := wZ) (wA := wA) (m := m₁ + m₂)) (id : Ref → Ref) =
      Prod.map (QInit.padIndex (wZ := wZ) (wA := wA + m₁) (m := m₂)) (id : Ref → Ref) ∘
        Prod.map (QInit.padIndex (wZ := wZ) (wA := wA) (m := m₁)) (id : Ref → Ref) := by
    funext p
    rcases p with ⟨x, r⟩
    refine Prod.ext (funext fun j => ?_) (by simp [castEquiv])
    by_cases h1 : (j : ℕ) < wZ + wA
    · have h2 : (j : ℕ) < wZ + (wA + m₁) := by omega
      simp [castEquiv, QInit.padIndex, h1, h2]
    · simp [castEquiv, QInit.padIndex, h1]
  refine DeviceState.ext ?_ rfl
  simp only [QInit.reindex, QInit.padAdv]
  rw [← densityConj_mul, embedMatrix_mul, submatrix_densityConj, embedMatrix_submatrix, hfun]

/-- The joint state of no wires, with the trivial reference. -/
private noncomputable def trivialInit : QInit 0 0 Unit :=
  ⟨1, ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩, ()⟩

end SecurityLaws

open SecurityLaws

/-- Every protocol quantum-emulates itself with error `0`. The simulator is the adversary with no
extra wires (`A.pad 0`), whose `comp` with `relabel` costs `2 pA + 1` calls per activation. -/
theorem QEmulatesWithin.refl {NetQ NetR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) :
    QEmulatesWithin π G π G (2 * Polynomial.X + 1) (fun _ _ _ => 0) := by
  intro AdvQ AdvR kE wA A pA hA
  refine ⟨fun _ => 0, A.pad fun _ => 0, 2 * pA + 1, polyBounded_onWires hA _, fun κ => ?_, ?_⟩
  · simp only [eval_two_mul_add_one, Polynomial.eval_X]
    omega
  · intro C wZ Z pZ hZ κ z Ref _ _ ρ
    exact le_of_eq (by
      change Game.advantage _ _ = 0
      rw [qexec_pad π G A (fun _ => 0) C Z κ z ρ, Game.advantage_self])

/-- Quantum emulation is transitive, with errors adding. As for `EmulatesWithin.trans`, the
second error is taken at the intermediate simulator's budget bound. The composed simulator runs
the second simulator on realigned wires (`wA + m₁ + m₂` to `wA + (m₁ + m₂)`), which may cost one
`relabel` layer, hence the factor `2 X + 1`. -/
theorem QEmulatesWithin.trans {NetQ₃ NetR₃ : Type} {ιh₃ ιG₃ : Type} {Ih₃ : ιh₃ → Type}
    {LG₃ QG₃ : ιG₃ → Type}
    {π₁ : GlobalProtocol n In Out NetQ₁ NetR₁ Ih₁} {G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁}
    {π₂ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih₂} {G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂}
    {π₃ : GlobalProtocol n In Out NetQ₃ NetR₃ Ih₃} {G₃ : ℕ → QFunctionality Ih₃ LG₃ QG₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : QEmulatesWithin π₁ G₁ π₂ G₂ g₁₂ ε₁₂) (h₂₃ : QEmulatesWithin π₂ G₂ π₃ G₃ g₂₃ ε₂₃)
    (hmono : ∀ p p' pZ κ, (∀ κ', p.eval κ' ≤ p'.eval κ') → ε₂₃ p pZ κ ≤ ε₂₃ p' pZ κ) :
    QEmulatesWithin π₁ G₁ π₃ G₃ ((2 * Polynomial.X + 1).comp (g₂₃.comp (Polynomial.X + g₁₂)))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨m₁, S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR kE wA A pA hA
  obtain ⟨m₂, S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ := h₂₃ AdvQ AdvR kE (fun κ => wA κ + m₁ κ) S₂ pS₂ hS₂
  have hw : ∀ κ, wA κ + m₁ κ + m₂ κ = wA κ + (m₁ κ + m₂ κ) := fun κ => Nat.add_assoc _ _ _
  refine ⟨fun κ => m₁ κ + m₂ κ, S₃.onWires fun κ => (finCongr (hw κ)).toEmbedding,
    2 * pS₃ + 1, polyBounded_onWires hS₃ _, simPolyBound_two_mul_add_one (hS₂g.trans hS₃g), ?_⟩
  intro C wZ Z pZ hZ κ z Ref _ _ ρ
  have hS : qexec π₃ G₃ (S₃.onWires fun κ => (finCongr (hw κ)).toEmbedding) C Z κ z
      (ρ.padAdv (m₁ κ + m₂ κ)) = qexec π₃ G₃ S₃ C Z κ z ((ρ.padAdv (m₁ κ)).padAdv (m₂ κ)) := by
    rw [qexec_onWires_finCongr π₃ G₃ hw S₃ C Z κ z, reindex_padAdv_add]
  change Game.advantage _ _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ
  rw [hS]
  exact (Game.advantage_triangle _ (qexec π₂ G₂ S₂ C Z κ z (ρ.padAdv (m₁ κ))) _).trans
    (add_le_add (hadv₁₂ C wZ Z pZ hZ κ z Ref ρ)
      ((hadv₂₃ C wZ Z pZ hZ κ z Ref (ρ.padAdv (m₁ κ))).trans
        (hmono _ _ pZ κ hS₂g.le_eval_comp)))

/-! ### Classical participants -/

/-- For classical participants, and with no functionality, the quantum advantage is the classical
one, for every joint initial state of the (empty) registers. -/
theorem qadvantage_classical (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (ρ : QInit 0 0 Ref) :
    qadvantage π (fun _ => QFunctionality.none) φ (fun _ => QFunctionality.none)
        (ExecAdversary.toQ (kE := fun _ => 0) (wA := fun _ => 0) A) (fun _ => 0)
        (ExecAdversary.toQ S) C (Environment.toQ (wZ := fun _ => 0) Z) κ z ρ =
      UC.advantage π φ A S C Z κ z := by
  have h1 := qexec_classical (wZ := fun _ => 0) (wA := fun _ => 0) π A C Z κ z ρ
  have h2 := qexec_classical (wZ := fun _ => 0) (wA := fun _ => 0 + 0) φ S C Z κ z (ρ.padAdv 0)
  unfold qadvantage UC.advantage
  rw [← h1, ← h2]

/-- **The classical reduction** at the level of the notion: restricted to classical participants,
for every joint initial state of the (empty) registers, the quantum notion is exactly
`EmulatesWithin`. The unrestricted implication `QEmulatesWithin → EmulatesWithin` fails in
general: for a classical adversary `QEmulatesWithin` may provide a quantum simulator, and such a
simulator cannot in general be replaced exactly by a call-bounded classical one (a unitary gives
irrational probabilities, for instance). -/
theorem QEmulatesWithin.classical_iff (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    (∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (pA : Polynomial ℕ),
      A.PolyBounded pA →
      ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
        S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) (Ref : Type) [Fintype Ref]
            [DecidableEq Ref] (ρ : QInit 0 0 Ref),
            qadvantage π (fun _ => QFunctionality.none) φ (fun _ => QFunctionality.none)
              (ExecAdversary.toQ (kE := fun _ => 0) (wA := fun _ => 0) A) (fun _ => 0)
              (ExecAdversary.toQ S) C (Environment.toQ (wZ := fun _ => 0) Z) κ z ρ ≤
              ε pA pZ κ) ↔
      EmulatesWithin π φ g ε := by
  constructor
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qadvantage_classical π φ A S C Z κ z trivialInit).symm.trans_le
        (hadv C Z pZ hZ κ z Unit trivialInit)⟩
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z Ref _ _ ρ =>
      (qadvantage_classical π φ A S C Z κ z ρ).trans_le (hadv C Z pZ hZ κ z)⟩

end Cslib.Crypto.Protocols.UC.Quantum
