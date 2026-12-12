/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Quantum.SecurityAsymptotic

/-!
# Concrete quantum UC: the bridge from games to `QEmulates`

The quantum counterpart of `emulates_of_game` of
`CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`, with the quantum execution `qExec` in place
of `exec`.

## Bridge

The concrete view fixes a quantum adversary `A` with an arbitrary call budget `qA : ℕ → ℕ` and
states a `Game.IndistinguishableWithin` bound under `qucWithinCalls` against a simulator of budget
`simOverhead κ (qA κ)`. When `simOverhead` maps polynomial budgets to polynomially bounded ones and
the error is negligible along all polynomial budgets, `qEmulates_of_game` reaches the asymptotic
`QEmulates`, as `emulates_of_game` reaches `Emulates`.

Budgets (`qucWithinCalls`, `QMachine.IsBounded`) count device operations, port calls and private
random samples; one device operation, whatever its unitary, is one call. They bound calls, not
quantum running time.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.qEmulates_of_game`: concrete `Game.IndistinguishableWithin`
  bounds under `qucWithinCalls` with polynomial simulator overhead and negligible error give
  `QEmulates`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Crypto Cslib.Quantum
open scoped NNReal

section Bridges

variable {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {O₁ O₂ : ℕ → Type}
  [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)] {LP : ℕ → Fin n × In → Type}
  {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type}
  [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN₁ κ q)] [∀ κ q, Finite (LN₂ κ q)]

/-- A family of concrete `Game.IndistinguishableWithin` bounds under `qucWithinCalls`, one for each
quantum adversary and call budget `qA`, whose simulator overhead `simOverhead` maps polynomial
budgets to polynomially bounded ones and whose error is negligible along all polynomial budgets
lifts to the asymptotic `QEmulates`, as `emulates_of_game`. -/
theorem qEmulates_of_game {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {simOverhead : ℕ → ℕ → ℕ}
    {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
      (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (qA : ℕ → ℕ),
      (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv,
        (∀ κ C, (S κ C).IsBounded (simOverhead κ (qA κ))) ∧
          Game.IndistinguishableWithin (qucGame π A) (qucGame φ S) qucWithinCalls (ε qA))
    (hpoly : ∀ pA : Polynomial ℕ, ∃ pS : Polynomial ℕ, ∀ κ, simOverhead κ (pA.eval κ) ≤ pS.eval κ)
    (hε : ∀ pA pZ : Polynomial ℕ, Negligible (fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ))) :
    QEmulates π φ := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR LAdv A (fun κ => pA.eval κ) hA
  obtain ⟨pS, hpS⟩ := hpoly pA
  exact ⟨S, pS, fun κ C => (hS κ C).mono (hpS κ),
    fun pZ => ⟨fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ), hε pA pZ,
      fun C Z hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩⟩

end Bridges

end Cslib.Crypto.Protocols.UC.Quantum
