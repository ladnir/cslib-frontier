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
  an advantage bound `bound A Z κ` that may contain the advantage of a reduction built from `A`
  and `Z`.

**Cost model.** Budgets count calls, and one arbitrary unitary is one call, so `QEmulatesWithin`
is a query- and call-bounded notion, not a time-bounded one. A uniform `ε` over all call-bounded
adversaries also covers adversaries that break a computational assumption, so computational
results are stated with `QSimulatesBy`. The asymptotic computational notion (quantum polynomial
time, negligible advantage) needs quantum efficiency and is future work.

## Main definitions

* `qadvantage`, `QEmulatesWithin`, `QRealizesWithin`, `QEmulatesWithin.Classical`.
* `QSimulatesBy`: concrete simulation with adversary- and environment-dependent bounds.

## Main results

* `QEmulatesWithin.mono`, `QSimulatesBy.mono`: larger error bounds are still error bounds.
* `QSimulatesBy.qemulatesWithin`: a simulator map with budgeted simulators and a bound uniform in
  the budgets gives `QEmulatesWithin`.

The statements below are fixed here; their proofs are open obligations.

* `QEmulatesWithin.Refl`, `QEmulatesWithin.Trans`: reflexivity and transitivity.
* `QEmulatesWithin.ClassicalIff`: for classical participants and the trivial joint state, the
  quantum notion is exactly `EmulatesWithin`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal ComplexOrder

variable {n : ℕ} {In Out AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ}
  {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {ιh₁ ιh₂ ιG₁ ιG₂ : Type} {Ih₁ : ιh₁ → Type}
  {Ih₂ : ιh₂ → Type} {LG₁ QG₁ : ιG₁ → Type} {LG₂ QG₂ : ιG₂ → Type}

/-- The environment's advantage between `(π, G₁, A)` and `(φ, G₂, S)`. The simulator's register
extends the adversary's by `m κ` wires, which start in `|0⟩`. -/
noncomputable def qadvantage (π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (m : ℕ → ℕ)
    (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG₂ QG₂)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort)
    (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : ℝ≥0 :=
  Game.advantage (qexec π G₁ A C Z.lift κ z ρ) (qexec φ G₂ S C Z.lift κ z (ρ.padAdv (m κ)))

/-- Concrete quantum UC emulation, shaped like `EmulatesWithin`: for every budgeted quantum
adversary there is a budgeted simulator with `m` extra wires such that for every corruption set,
budgeted quantum environment, width, reference and joint initial state, the advantage is at most
`ε pA pZ κ`. The simulator is chosen after the adversary and before the corruption set, the
environment, the reference and the joint state; it inherits the adversary's advice wires.

Budgets count calls, and an arbitrary unitary is one call: this notion is query- and
call-bounded, not time-bounded. -/
def QEmulatesWithin (π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (m : ℕ → ℕ) (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG₂ QG₂)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (wZ : ℕ → ℕ)
        (Z : QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort)
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
          (ρ : QInit (wZ κ) (wA κ) Ref),
          qadvantage π G₁ φ G₂ A m S C Z κ z ρ ≤ ε pA pZ κ

/-- Quantum UC realization: `π` in the hybrid model of `G` emulates the ideal protocol of `F`,
with no hybrid on the ideal side. A local random oracle of the simulator lives inside it. -/
abbrev QRealizesWithin {NetQ NetR BackQ BackR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (F : IdealFunctionality n In Out BackQ BackR)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  QEmulatesWithin π G F.toProtocol (fun _ => QFunctionality.none) g ε

/-- `QEmulatesWithin` with every participant classical and the trivial joint state.

`QEmulatesWithin` does **not** imply `EmulatesWithin` in general: for a classical adversary it may
provide a quantum simulator, and such a simulator cannot in general be replaced exactly by a
call-bounded classical one (a unitary gives irrational probabilities, for instance). The
classical reduction is therefore stated in two layers: the execution recovers the classical law
exactly (`QexecClassical`, `QexecClassicalHybrid`), and the notion restricted to classical
participants is exactly `EmulatesWithin` (`QEmulatesWithin.ClassicalIff`). -/
def QEmulatesWithin.Classical (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (pZ : Polynomial ℕ),
        Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
          qadvantage π (fun _ => QFunctionality.none) φ (fun _ => QFunctionality.none)
            (ExecAdversary.toQ (kE := fun _ => 0) (wA := fun _ => 0) A) (fun _ => 0)
            (ExecAdversary.toQ S) C (Environment.toQ (wZ := fun _ => 0) Z) κ z QInit.trivial ≤
            ε pA pZ κ

/-- A larger error bound is still an error bound. -/
theorem QEmulatesWithin.mono {π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁}
    {G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁} {φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂}
    {G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂} {g : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QEmulatesWithin π G₁ φ G₂ g ε)
    (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) : QEmulatesWithin π G₁ φ G₂ g ε' := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨m, S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR kE wA A pA hA
  exact ⟨m, S, pS, hS, hSg, fun C wZ Z pZ hZ κ z Ref _ _ ρ =>
    (hadv C wZ Z pZ hZ κ z Ref ρ).trans (hε pA pZ κ)⟩

/-! ### Concrete simulation with adversary-dependent bounds -/

/-- **Concrete simulation.** The map `sim` sends each adversary `A` to a simulator on `m A` extra
wires, and for every corruption set, environment `Z`, reference and joint initial state the
advantage is at most `bound A Z κ`. The bound may depend on `A` and `Z` beyond their budgets, for
instance through the advantage of a reduction built from them, which is how computational results
are stated: because budgets bound calls and not time, a bound uniform over all call-bounded
adversaries could not express one. Binders follow `QEmulatesWithin`. -/
def QSimulatesBy (π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂)
    (m : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ},
      QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ → ℕ → ℕ)
    (sim : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ}
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁),
      QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m A κ) LG₂ QG₂)
    (bound : ∀ {AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ},
      QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ →
        QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort → ℕ → ℝ) : Prop :=
  ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (C : Finset (Fin n))
    (wZ : ℕ → ℕ) (Z : QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort)
    (κ : ℕ) (z : List Bool)
    (Ref : Type) [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref),
    (qadvantage π G₁ φ G₂ A (m A) (sim A) C Z κ z ρ : ℝ) ≤ bound A Z κ

section QSimulatesBy

variable {π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁} {G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁}
  {φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂} {G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂}
  {m : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ},
    QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ → ℕ → ℕ}
  {sim : ∀ {AdvQ AdvR : Type} {kE wA : ℕ → ℕ}
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁),
    QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m A κ) LG₂ QG₂}
  {bound bound' : ∀ {AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ},
    QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁ →
      QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort → ℕ → ℝ}

/-- A larger bound is still a bound. -/
theorem QSimulatesBy.mono (h : QSimulatesBy π G₁ φ G₂ m sim bound)
    (hb : ∀ (AdvQ AdvR : Type) (kE wA wZ : ℕ → ℕ)
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁)
      (Z : QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort) (κ : ℕ),
      bound A Z κ ≤ bound' A Z κ) :
    QSimulatesBy π G₁ φ G₂ m sim bound' :=
  fun AdvQ AdvR kE wA A C wZ Z κ z Ref _ _ ρ =>
    (h AdvQ AdvR kE wA A C wZ Z κ z Ref ρ).trans (hb AdvQ AdvR kE wA wZ A Z κ)

/-- **From concrete simulation to emulation.** If every budgeted adversary's simulator is
budgeted with overhead `g`, and the bound is at most `ε pA pZ κ` whenever the adversary and the
environment have budgets `pA` and `pZ`, then `QEmulatesWithin` holds with `g` and `ε`. -/
theorem QSimulatesBy.qemulatesWithin {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QSimulatesBy π G₁ φ G₂ m sim bound)
    (hsim : ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (pA : Polynomial ℕ),
      A.PolyBounded pA → ∃ pS : Polynomial ℕ, (sim A).PolyBounded pS ∧ SimPolyBound g pA pS)
    (hbound : ∀ (AdvQ AdvR : Type) (kE wA wZ : ℕ → ℕ)
      (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁)
      (Z : QEnvironment n In Out AdvQ AdvR kE wZ emptyPort emptyPort) (pA pZ : Polynomial ℕ),
      A.PolyBounded pA → Z.PolyBounded pZ → ∀ κ, bound A Z κ ≤ ε pA pZ κ) :
    QEmulatesWithin π G₁ φ G₂ g ε := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨pS, hS, hSg⟩ := hsim AdvQ AdvR kE wA A pA hA
  refine ⟨m A, sim A, pS, hS, hSg, fun C wZ Z pZ hZ κ z Ref _ _ ρ => ?_⟩
  exact NNReal.coe_le_coe.mp ((h AdvQ AdvR kE wA A C wZ Z κ z Ref ρ).trans
    (hbound AdvQ AdvR kE wA wZ A Z pA pZ hA hZ κ))

end QSimulatesBy

/-! ### Open obligations

The statements are fixed. Each `Prop` below is proved by the theorem of the same name in
lower camel case (`QEmulatesWithin.Refl` by `QEmulatesWithin.refl`), proved in
`CslibFrontier.Crypto.Protocols.UC.Quantum.Laws`. -/

/-- Statement of `QEmulatesWithin.refl`: every protocol emulates itself. The simulator is the
adversary with no extra wires (`A.pad 0`), whose `comp` with `relabel` costs `2 pA + 1` calls per
activation. -/
def QEmulatesWithin.Refl : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR : Type} {ιh ιG : Type} {Ih : ιh → Type} {LG QG : ιG → Type}
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG),
    QEmulatesWithin π G π G (2 * Polynomial.X + 1) (fun _ _ _ => 0)

/-- Statement of `QEmulatesWithin.trans`: emulation is transitive. As for `EmulatesWithin.trans`,
the errors add, the second at the intermediate simulator's budget bound. The composed simulator
runs the second simulator on realigned wires (`wA + m₁ + m₂` to `wA + (m₁ + m₂)`), which may cost
one `relabel` layer, hence the factor `2 X + 1`. -/
def QEmulatesWithin.Trans : Prop :=
  ∀ {n : ℕ} {In Out : Type} {NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
    {ιh₁ ιh₂ ιh₃ ιG₁ ιG₂ ιG₃ : Type} {Ih₁ : ιh₁ → Type} {Ih₂ : ιh₂ → Type} {Ih₃ : ιh₃ → Type}
    {LG₁ QG₁ : ιG₁ → Type} {LG₂ QG₂ : ιG₂ → Type} {LG₃ QG₃ : ιG₃ → Type}
    {π₁ : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁} {G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁}
    {π₂ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂} {G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂}
    {π₃ : OpenProtocol Ih₃ n In Out NetQ₃ NetR₃} {G₃ : ℕ → QFunctionality Ih₃ LG₃ QG₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0},
    QEmulatesWithin π₁ G₁ π₂ G₂ g₁₂ ε₁₂ → QEmulatesWithin π₂ G₂ π₃ G₃ g₂₃ ε₂₃ →
    (∀ p p' pZ κ, (∀ κ', p.eval κ' ≤ p'.eval κ') → ε₂₃ p pZ κ ≤ ε₂₃ p' pZ κ) →
    QEmulatesWithin π₁ G₁ π₃ G₃ ((2 * Polynomial.X + 1).comp (g₂₃.comp (Polynomial.X + g₁₂)))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ)

/-- Statement of `QEmulatesWithin.classical_iff`, the **classical reduction** at the level of the
notion: for classical participants and the trivial joint state, the quantum notion is exactly
`EmulatesWithin`. (`QEmulatesWithin → EmulatesWithin` fails in general; see
`QEmulatesWithin.Classical`.) -/
def QEmulatesWithin.ClassicalIff : Prop :=
  ∀ {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0),
    QEmulatesWithin.Classical π φ g ε ↔ EmulatesWithin π φ g ε

end Cslib.Crypto.Protocols.UC.Quantum
