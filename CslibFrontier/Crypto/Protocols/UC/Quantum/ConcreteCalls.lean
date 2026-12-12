/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security

/-!
# Concrete quantum UC: tests, games, call budgets and the bridges with `QEmulatesWithin`

The quantum counterparts of the concrete plain-UC adapters of
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls` and of the bridges of
`CslibFrontier.Crypto.Protocols.UC.EmulationConcrete`, with the quantum execution `qExec` in place
of `exec`.

Shared distinguisher bundle (`QUCTest`), `Game` execution adapter (`qucGame`) and environment
call-budget predicate (`qucWithinCalls`), as `UCTest`, `ucGame` and `ucWithinCalls`.

## Bridges

`QEmulatesWithin π φ g ε` quantifies over polynomially bounded adversaries and environments. The
concrete view fixes an adversary `A` with an arbitrary call budget `qA : ℕ → ℕ` and states a
`Game.IndistinguishableWithin` bound under `qucWithinCalls` against a simulator of budget
`g.eval (κ + qA κ)`. `qEmulatesWithin_to_game` and `qEmulatesWithin_of_game` pass between the two,
as `emulatesWithin_to_game` and `emulatesWithin_of_game`.

The classical proof of `emulatesWithin_to_game` applies `EmulatesWithin` at each `κ` to the
constant adversary `fun _ => A κ`, whose budget is `qA κ` at every security parameter. A quantum
adversary's machine at `κ'` has the lending types `LP κ'`, `LN κ'` and `LAdv κ'` of that security
parameter, so the constant adversary is not well typed. The quantum proof uses instead the
adversary that is `A` at `κ` and answers without calls at every other security parameter; the
answer exists because every call an adversary's activation makes has a reply (a device reply, a
sample, or a routed network reply `Option Out ⊕ NetR`). The environment is fixed at `κ` in the same
way. The statements are those of the classical bridges.

Both `qucWithinCalls` (`OracleComp.IsQueryBounded`) and `QMachine.IsBounded` count **device
operations, port calls and private random samples** on every execution path; one device operation,
whatever its unitary, is one call. They bound calls, not quantum running time. All concrete `Game`
statements built on top hold in the statistical, unbounded-local-computation, fixed-`n`-party,
static-corruption, pull-only quantum UC port model of
`CslibFrontier.Crypto.Protocols.UC.Quantum.Execution`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.QUCTest`: concrete quantum UC distinguisher bundle
  `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.Quantum.qucWithinCalls`: concrete total-call budget predicate on
  `QUCTest`.
* `Cslib.Crypto.Protocols.UC.Quantum.qucGame`: `Game` adapter for the quantum UC execution.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.qEmulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.Quantum.qEmulatesWithin_of_game`: bridges between `QEmulatesWithin`
  and concrete `Game.IndistinguishableWithin` bounds under `qucWithinCalls`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Crypto Cslib.Quantum
open scoped NNReal

/-- A concrete quantum UC distinguisher bundle fixing the static corruption set `C`, interactive
quantum environment `env`, and auxiliary input `aux`, as `UCTest`. The environment holds the
initial state of its wires (`QEnvironmentOn.init`), which may depend on `aux`. -/
structure QUCTest (n : ℕ) (In Out AdvQ AdvR : Type) (LP : ℕ → Fin n × In → Type)
    (LAdv : ℕ → AdvQ → Type) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive quantum UC environment `Z`. -/
  env : QEnvironment n In Out AdvQ AdvR LP LAdv
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `QUCTest`, as `ucWithinCalls`: at security parameter
`κ`, `test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which charges `1` per device
operation, `1` per port call and `1` per private random sample. One device operation, whatever its
unitary, is one call, so this bounds calls, not quantum running time. -/
@[expose] def qucWithinCalls {n : ℕ} {In Out AdvQ AdvR : Type} {LP : ℕ → Fin n × In → Type}
    {LAdv : ℕ → AdvQ → Type} (κ qZ : ℕ) (test : QUCTest n In Out AdvQ AdvR LP LAdv) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of the quantum UC execution `qExec π A`, as `ucGame`. -/
@[expose] noncomputable def qucGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type}
    [∀ κ, Wires (O κ)] {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LAdv : ℕ → AdvQ → Type}
    (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (test : QUCTest n In Out AdvQ AdvR LP LAdv) (κ : ℕ) : Game :=
  qExec π A test.corrupted test.env κ test.aux

/-! ### Fixing a participant at one security parameter -/

section Fix

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- A program all of whose calls have a reply has a result. -/
private theorem nonempty_of_oracleComp {ι : Type} {spec : ι → Type}
    (hspec : ∀ q, Nonempty (spec q)) {α : Type} (p : OracleComp spec α) : Nonempty α := by
  induction p using OracleComp.induction with
  | pure a => exact ⟨a⟩
  | query_bind q _ ih => exact ih (Classical.choice (hspec q))

/-- Every call of a program over a device and ports with inhabited replies has a reply. -/
private theorem nonempty_qPorts_reply {W ιI : Type} {LI : ιI → Type} {I : ιI → Type}
    (hI : ∀ i, Nonempty (I i)) (q : ℕ ⊕ (QOp W ⊕ (Σ i : ιI, LI i ↪ W))) :
    Nonempty (probOracleSpec (QPorts W LI I) q) := by
  rcases q with k | ⟨_, _, _ | _⟩ | ⟨i, _⟩
  · exact ⟨(0 : Fin (k + 1))⟩
  · exact ⟨()⟩
  · exact ⟨fun _ => false⟩
  · exact hI i

/-- An adversary's activation has a reply: the adversary's interface has replies. -/
private theorem nonempty_advR (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (κ : ℕ) (C : Finset (Fin n)) (a : AdvQ) : Nonempty AdvR := by
  obtain ⟨s⟩ := nonempty_of_oracleComp (fun k => ⟨(0 : Fin (k + 1))⟩) (A κ C).init
  obtain ⟨⟨r, _⟩⟩ := nonempty_of_oracleComp
    (nonempty_qPorts_reply (I := netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      fun _ => ⟨Sum.inl none⟩) (((A κ C).handle a).run s)
  exact ⟨r⟩

/-- The adversary that is `A` at security parameter `κ` and answers without calls at every other
one. It stands for the constant adversary `fun _ => A κ` of `emulatesWithin_to_game`, which is not
well typed for quantum adversaries. -/
private noncomputable def advAt (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (κ : ℕ) : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv where
  Reg := A.Reg
  wires := A.wires
  machine κ' C :=
    if κ' = κ then A κ' C else
      { State := Unit
        init := pure ()
        handle := fun a => pure (Classical.choice (nonempty_advR A κ C a)) }

private theorem advAt_self (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (κ : ℕ) (C : Finset (Fin n)) : (advAt A κ).machine κ C = A.machine κ C :=
  ite_eq_left rfl

private theorem isBounded_advAt {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv}
    {κ q : ℕ} (hA : ∀ C, (A κ C).IsBounded q) (κ' : ℕ) (C : Finset (Fin n)) :
    ((advAt A κ) κ' C).IsBounded q := by
  by_cases h : κ' = κ
  · subst h
    rw [advAt_self]
    exact hA C
  · change (if κ' = κ then A κ' C else _).IsBounded q
    rw [ite_eq_right h]
    exact ⟨.pure _ _, fun _ _ => .pure _ _⟩

private theorem qExec_advAt [∀ κ, Wires (O κ)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qExec π (advAt A κ) C Z κ z = qExec π A C Z κ z := by
  unfold qExec qExecMachine
  rw [advAt_self]
  rfl

/-- The environment of `test` fixed at security parameter `κ`: at `κ` it runs `test.env` on
`test.aux`, whatever its input, and at every other security parameter it outputs `false` without
calls. -/
private def envAt (test : QUCTest n In Out AdvQ AdvR LP LAdv) (κ : ℕ) :
    QEnvironment n In Out AdvQ AdvR LP LAdv where
  Reg := test.env.Reg
  wires := test.env.wires
  init κ' _ := test.env.init κ' test.aux
  prog κ' _ := if κ' = κ then test.env κ' test.aux else pure false

private theorem envAt_polyBounded {test : QUCTest n In Out AdvQ AdvR LP LAdv} {κ qZ : ℕ}
    (hZ : qucWithinCalls κ qZ test) : (envAt test κ).PolyBounded (Polynomial.C qZ) := by
  intro κ' _
  rw [Polynomial.eval_C]
  change OracleComp.IsQueryBounded (if κ' = κ then test.env κ' test.aux else pure false) qZ
  split_ifs with h
  · subst h
    exact hZ
  · exact .pure _ _

private theorem qExec_envAt [∀ κ, Wires (O κ)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (test : QUCTest n In Out AdvQ AdvR LP LAdv) (κ : ℕ) :
    qExec π A test.corrupted (envAt test κ) κ test.aux =
      qExec π A test.corrupted test.env κ test.aux := by
  change (qExecMachine π A κ test.corrupted).run
      (if κ = κ then test.env κ test.aux else pure false) (test.env.init κ test.aux) = _
  rw [ite_eq_left rfl]
  rfl

end Fix

/-! ### Bridges between `QEmulatesWithin` and concrete games -/

section Bridges

variable {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {O₁ O₂ : ℕ → Type}
  [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)] {LP : ℕ → Fin n × In → Type}
  {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type}
  [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN₁ κ q)] [∀ κ q, Finite (LN₂ κ q)]

/-- Every `QEmulatesWithin` witness gives, for each quantum adversary `A` with a call budget `qA κ`
that need not be polynomial, a simulator of call budget `g.eval (κ + qA κ)` and a concrete
`Game.IndistinguishableWithin` bound under `qucWithinCalls`, as `emulatesWithin_to_game`. -/
theorem qEmulatesWithin_to_game {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : QEmulatesWithin π φ g ε)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} [∀ κ q, Finite (LAdv κ q)]
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv,
      (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin (qucGame π A) (qucGame φ S) qucWithinCalls
          (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AdvQ AdvR LAdv (advAt A κ) (Polynomial.C (qA κ))
      fun κ' C' => by simpa only [Polynomial.eval_C] using isBounded_advAt (hA κ) κ' C'
  refine ⟨{ Reg := fun κ => (ex κ).choose.Reg κ
            wires := fun κ => (ex κ).choose.wires κ
            machine := fun κ => (ex κ).choose.machine κ },
    fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    exact (hS κ C).mono (by simpa only [Polynomial.eval_C] using hSim κ)
  · obtain ⟨_, _, _, hadv⟩ := (ex κ).choose_spec
    have hle := hadv test.corrupted (envAt test κ) (Polynomial.C qZ) (envAt_polyBounded hZ) κ
      test.aux
    unfold qAdvantage at hle
    rw [qExec_envAt, qExec_envAt, qExec_advAt] at hle
    exact hle

/-- A family of concrete `Game.IndistinguishableWithin` bounds under `qucWithinCalls`, one for each
quantum adversary and call budget `qA`, with simulators of call budget `g.eval (κ + qA κ)`, lifts to
`QEmulatesWithin` with overhead `g`, as `emulatesWithin_of_game`. -/
theorem qEmulatesWithin_of_game {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g : Polynomial ℕ}
    {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
      (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (qA : ℕ → ℕ),
      (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv,
        (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin (qucGame π A) (qucGame φ S) qucWithinCalls (ε qA)) :
    QEmulatesWithin π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR LAdv A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

end Bridges

end Cslib.Crypto.Protocols.UC.Quantum
