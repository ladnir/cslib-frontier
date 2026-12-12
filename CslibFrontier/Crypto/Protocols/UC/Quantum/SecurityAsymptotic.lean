/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security

/-!
# Quantum UC emulation with negligible error

The asymptotic counterparts of `QEmulatesWithin` and `QRealizesWithin`, with the definitions of
`CslibFrontier.Crypto.Protocols.UC.Emulation`.

* `QEmulatesWithin.trans_normalized` is transitivity of `QEmulatesWithin` without a monotonicity
  premise on the second error, as `EmulatesWithin.trans`: the intermediate simulator's polynomial
  budget is normalized to `g₁₂.comp (X + pA)`, and the errors add directly via
  `qAdvantage_triangle`.
* `QEmulates π φ` is `Emulates` with the quantum execution `qExec`: every quantum adversary with a
  polynomial budget has a quantum simulator with a polynomial budget such that, for every polynomial
  environment budget `pZ`, one negligible function of `κ` bounds the advantage of every quantum
  environment with budget `pZ`, uniformly in the corrupted parties, the auxiliary input and the
  initial state of the environment's wires. `QRealizes π F` is emulation of the ideal protocol of a
  quantum ideal functionality `F`.

`QEmulatesWithin π φ g ε` implies `QEmulates π φ` whenever every error `ε pA pZ` is negligible
(`QEmulatesWithin.qEmulates`). `QEmulates` is reflexive and transitive, and its transitivity needs
no monotonicity, because the negligible bound for the second step is chosen after the intermediate
simulator.

**Finite lending.** As for `QEmulatesWithin`, every lending type is finite: those of the protocols'
party and network ports, of the ideal functionality's backdoor, and of the adversary's port, which
is quantified with the adversary.

**Cost model.** Budgets count calls, and one arbitrary unitary is one call, so `QEmulates` is a
call-bounded notion against computationally unbounded quantum participants, not UC security against
quantum polynomial-time machines. No implication between `QEmulates π.toQ φ.toQ` and `Emulates π φ`
is proved here, in either direction.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.QEmulates`, `Cslib.Crypto.Protocols.UC.Quantum.QRealizes`:
  quantum UC emulation and realization with negligible error.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.QEmulatesWithin.trans_normalized`: concrete emulation is
  transitive, with no monotonicity premise.
* `Cslib.Crypto.Protocols.UC.Quantum.QEmulatesWithin.qEmulates`: concrete emulation with negligible
  errors is emulation.
* `Cslib.Crypto.Protocols.UC.Quantum.QEmulates.refl`,
  `Cslib.Crypto.Protocols.UC.Quantum.QEmulates.trans`: emulation with negligible error is a
  preorder.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation, and the
  transitivity of UC emulation, read for quantum participants as `QEmulatesWithin` is.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

variable {n : ℕ} {In Out AdvQ AdvR NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
  {O O₁ O₂ O₃ : ℕ → Type} [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)]
  [∀ κ, Wires (O₃ κ)] {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type} {LN₃ : ℕ → NetQ₃ → Type}

namespace QEmulatesWithin

variable [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LN₁ κ q)]
  [∀ κ q, Finite (LN₂ κ q)] [∀ κ q, Finite (LN₃ κ q)]

/-- Transitivity of concrete quantum UC emulation, as `EmulatesWithin.trans`. If `π₁` emulates `π₂`
with overhead `g₁₂` and error `ε₁₂`, and `π₂` emulates `π₃` with overhead `g₂₃` and error `ε₂₃`,
then `π₁` emulates `π₃`: normalizing the intermediate simulator's budget to `g₁₂.comp (X + pA)`
avoids any monotonicity hypothesis on `ε₂₃` and adds the distinguishing errors directly via
`qAdvantage_triangle`. -/
theorem trans_normalized {π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂}
    {π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : QEmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : QEmulatesWithin π₂ π₃ g₂₃ ε₂₃) :
    QEmulatesWithin π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR LAdv A pA hA
  let pMid := g₁₂.comp (Polynomial.X + pA)
  have hMid : SimPolyBound g₁₂ pA pMid := fun κ => by
    simp [pMid, Polynomial.eval_comp]
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ :=
    h₂₃ AdvQ AdvR LAdv S₂ pMid (hS₂.mono hS₂g.le_eval_comp)
  refine ⟨S₃, pS₃, hS₃, hMid.trans hS₃g, fun C Z pZ hZ κ z => ?_⟩
  calc qAdvantage π₁ π₃ A S₃ C Z κ z
      ≤ qAdvantage π₁ π₂ A S₂ C Z κ z + qAdvantage π₂ π₃ S₂ S₃ C Z κ z :=
        qAdvantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z
    _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ :=
        add_le_add (hadv₁₂ C Z pZ hZ κ z)
          (hadv₂₃ C Z pZ hZ κ z)

end QEmulatesWithin

/-! ### Negligible error -/

/-- Quantum UC emulation with negligible error: every quantum adversary with a polynomial budget
has a quantum simulator with a polynomial budget, such that for each polynomial environment budget
one negligible function bounds the advantage of every such quantum environment, for all corrupted
parties and auxiliary inputs.

Every lending type is finite, as in `QEmulatesWithin`: the protocols' party and network ports
(`LP`, `LN₁`, `LN₂`) and the adversary's port (`LAdv`, over which the quantifier ranges).

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `Emulates` (UC emulation of [Canetti2020], Definition 9, with the differences listed
there), with the further differences of `QEmulatesWithin`: the participants and the protocols are
quantum machines whose ports may lend wires, the environment's wires start in an arbitrary state
chosen with the environment, functionalities keep classical state, and an arbitrary unitary is one
call.

*Status.* This notion is novel to this library. It follows from `QEmulatesWithin` with negligible
errors (`QEmulatesWithin.qEmulates`), and it is reflexive and transitive (`QEmulates.refl`,
`QEmulates.trans`). No implication between `QEmulates π.toQ φ.toQ` and `Emulates π φ` is proved, in
either direction. Quantum composition is not established here. -/
-- The `Finite` instances are guards: they restrict the notion to callable ports.
@[expose, nolint unusedArguments]
def QEmulates [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN₁ κ q)] [∀ κ q, Finite (LN₂ κ q)]
    (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁) (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂) :
    Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool), qAdvantage π φ A S C Z κ z ≤ ν κ

/-- Quantum UC realization with negligible error: protocol `π` emulates the ideal protocol of the
quantum ideal functionality `F` (`QIdealFunctionality.toQProtocol`). The backdoor lending `LB` is
finite, as the lending of every port in `QEmulates`.

*Source.* None: there is no source for this definition in `references.bib`. It is the quantum
counterpart of `Realizes` (UC realization of [Canetti2020], Definition 20), with `QEmulates` in
place of `Emulates` and an ideal functionality that may act on lent wires.

*Status.* This notion is novel to this library. Its relation to `Realizes` is that of `QEmulates` to
`Emulates`: no implication between the two notions is proved. -/
abbrev QRealizes {BackQ BackR : Type} {LB : ℕ → BackQ → Type} [∀ κ x, Finite (LP κ x)]
    [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LB κ q)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) : Prop :=
  QEmulates π F.toQProtocol

section Negligible

variable [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LN₁ κ q)]
  [∀ κ q, Finite (LN₂ κ q)] [∀ κ q, Finite (LN₃ κ q)]

/-- Concrete quantum emulation whose errors are negligible for all budgets is emulation. -/
theorem QEmulatesWithin.qEmulates {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QEmulatesWithin π φ g ε)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) : QEmulates π φ := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S, pS, hS, _, hadv⟩ := h AdvQ AdvR LAdv A pA hA
  exact ⟨S, pS, hS, fun pZ => ⟨ε pA pZ, hε pA pZ, fun C Z hZ κ z => hadv C Z pZ hZ κ z⟩⟩

namespace QEmulates

/-- Every protocol emulates itself. -/
theorem refl (π : QProtocol n In Out NetQ NetR O LP LN) : QEmulates π π :=
  (QEmulatesWithin.refl π).qEmulates fun _ _ => negligible_zero

/-- Quantum UC emulation is transitive. -/
theorem trans {π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂}
    {π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃} (h₁₂ : QEmulates π₁ π₂)
    (h₂₃ : QEmulates π₂ π₃) : QEmulates π₁ π₃ := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR LAdv A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR LAdv S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ => ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  refine ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun C Z hZ κ z => ?_⟩
  exact (qAdvantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z).trans
    (add_le_add (h₁ C Z hZ κ z) (h₂ C Z hZ κ z))

end QEmulates

end Negligible

end Cslib.Crypto.Protocols.UC.Quantum
