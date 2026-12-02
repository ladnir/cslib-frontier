/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Combinators

/-!
# The quantum UC execution

The UC execution of `UC/Execution.lean`, with quantum machines (`QMachine`) in place of machines.
Every participant has a register of wires, and every port may lend wires: a call of a protocol's
party port `(i, x)` lends `LP κ (i, x)` wires of the environment, a call of its network port `q`
lends `LN κ q` wires of the adversary, and a call of the adversary's port `a` lends `LAdv κ a` wires
of the environment. A classical participant has no register and its ports lend nothing
(`Protocol.toQ`, `ExecAdversary.toQ`, `Environment.toQ`).

The execution is built by the classical formulas. `qexecMachine` is `execMachine`: the adversary,
lifted past the party port (`QMachine.liftRight`), composed (`QMachine.comp`) with the protocol
behind static-corruption routing (`QMachine.routeCorrupt`). `qexec` is `exec`: the environment's
program run against that closed machine (`QMachine.run`), where closing the device replaces
`closeProgram`. Local hybrids, reached through the network port, are `QProtocol.compose`, the
formula of `compose`.

The environment holds the initial state: its wires start in a state `Z.init κ z`, which may depend
on the input, and every machine's register starts in `|0⟩`. A mixed state of the environment's
wires is the general case: no one acts on a purifying reference, so the execution depends only on
the reduced state of the wires (`runWith_reference`).

**Cost model.** Budgets (`QExecAdversary.PolyBounded`, `QEnvironment.PolyBounded`) count calls, as
in `UC/Execution.lean`. One device operation, whatever its unitary, is one call, so these budgets
bound queries and calls, not time.

## Main definitions

* `QProtocol`, `QHybridProtocol`, `QExecAdversary`, `QEnvironment`, and their budgets.
* `QProtocol.compose`: subroutine replacement.
* `Protocol.toQ`, `IdealFunctionality.toQ`, `ExecAdversary.toQ`, `Environment.toQ`: classical
  participants as quantum ones.
* `qexecMachine`, `qexec`.

## Main results

* `qexec_ofMachine`: with classical participants, the quantum execution is `UC.exec`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-! ### Participants -/

section Participants

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type)

/-- An `n`-party protocol, as `Protocol`: for every security parameter and set of corrupted
parties, a closed quantum machine with register `O κ`, a party port and a network port. A call of
the party port's `(i, x)` lends `LP κ (i, x)` wires, a call of the network port's `q` lends
`LN κ q` wires. A classical protocol is the case `O = Empty` (`Protocol.toQ`). -/
abbrev QProtocol (O : ℕ → Type) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR)

/-- An `n`-party hybrid protocol, as `HybridProtocol`: a protocol whose machines call the party
port of a subroutine, lending `LS κ`. -/
abbrev QHybridProtocol (SubIn SubOut : Type) (O : ℕ → Type) (LS : ℕ → Fin n × SubIn → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (LS κ) (partySpec n SubIn SubOut) (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR)

/-- An adversary in the execution of a protocol, as `ExecAdversary`: for every security parameter
and set of corrupted parties, a quantum machine with register `Reg κ` that answers the
environment's queries `AdvQ`, each call of `a` lending `LAdv κ a` wires, by calling the protocol's
network port behind static-corruption routing. The register is part of the adversary, as a
machine's state is part of the machine, so a simulator chooses its own. -/
structure QExecAdversary (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (LAdv : ℕ → AdvQ → Type) : Type 1 where
  /-- The register at each security parameter. -/
  Reg : ℕ → Type
  /-- The positions of its wires. -/
  [wires : ∀ κ, Wires (Reg κ)]
  /-- The machine at each security parameter and set of corrupted parties. -/
  machine : (κ : ℕ) → Finset (Fin n) →
    QMachine (Reg κ) (Sum.elim (LP κ) (LN κ))
      (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (LAdv κ) (netSpec AdvQ AdvR)

/-- An environment, as `Environment`: for every security parameter and input, a program over the
device of its wires `Reg κ`, the party port and the adversary, outputting a bit. It holds the
initial state: its wires start in `init κ z`, every machine's register in `|0⟩`. -/
structure QEnvironment (LP : ℕ → Fin n × In → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 where
  /-- The environment's wires at each security parameter. -/
  Reg : ℕ → Type
  /-- The positions of its wires. -/
  [wires : ∀ κ, Wires (Reg κ)]
  /-- The initial state of its wires, the quantum part of its input. -/
  init : (κ : ℕ) → List Bool → DeviceState (Wires.card (Reg κ)) Unit Unit
  /-- The program. -/
  prog : (κ : ℕ) → List Bool →
    ProbOracleComp (QPorts (Reg κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) Bool

end Participants

attribute [instance] QExecAdversary.wires QEnvironment.wires

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

instance : CoeFun (QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv)
    (fun A => (κ : ℕ) → Finset (Fin n) →
      QMachine (A.Reg κ) (Sum.elim (LP κ) (LN κ))
        (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (LAdv κ) (netSpec AdvQ AdvR)) :=
  ⟨QExecAdversary.machine⟩

instance : CoeFun (QEnvironment n In Out AdvQ AdvR LP LAdv)
    (fun Z => (κ : ℕ) → List Bool →
      ProbOracleComp (QPorts (Z.Reg κ) (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR))
        Bool) :=
  ⟨QEnvironment.prog⟩

/-- Subroutine replacement `ρ^σ`, as `compose`: the hybrid protocol `ρ` with its subroutine calls
answered by `σ` behind static-corruption routing. The registers add. The adversary reaches `σ`'s
network port, with its lending, through the routed network port; so a protocol that holds a local
oracle and lets the adversary query it in superposition is a composition. -/
@[expose] def QProtocol.compose {SubIn SubOut NQ NR : Type} {Oρ Oσ : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LNσ : ℕ → NQ → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN)
    (σ : QProtocol n SubIn SubOut NQ NR Oσ LS LNσ) :
    QProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (fun κ => Oρ κ ⊕ Oσ κ) LP (fun κ => Sum.elim (LN κ) (Sum.elim (LS κ) (LNσ κ))) :=
  fun κ C => (ρ κ C).hybridWrap.comp ((σ κ C).routeCorrupt C)

/-! ### Budgets -/

section Budgets

/-- Call budget of every protocol activation, as `Protocol.PolyBounded`. -/
@[expose] def QProtocol.PolyBounded (π : QProtocol n In Out NetQ NetR O LP LN)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (π κ C).IsBounded (p.eval κ)

/-- Call budget of every adversary activation, as `Adversary.PolyBounded`. Every device operation
and every port call is one call; an arbitrary unitary is one call, so this bounds calls, not
time. -/
@[expose] def QExecAdversary.PolyBounded
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

/-- Total call budget of the environment, as `Environment.PolyBounded`. Every device operation
and every port call is one call; an arbitrary unitary is one call, so this bounds calls, not
time. -/
@[expose] def QEnvironment.PolyBounded (Z : QEnvironment n In Out AdvQ AdvR LP LAdv)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ z, (Z κ z).IsQueryBounded (p.eval κ)

theorem QProtocol.PolyBounded.mono {π : QProtocol n In Out NetQ NetR O LP LN}
    {p q : Polynomial ℕ} (h : π.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) :
    π.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

theorem QExecAdversary.PolyBounded.mono
    {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv} {p q : Polynomial ℕ}
    (h : A.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : A.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

theorem QEnvironment.PolyBounded.mono {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    {p q : Polynomial ℕ} (h : Z.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) :
    Z.PolyBounded q :=
  fun κ z => (h κ z).mono (hpq _)

end Budgets

/-! ### Classical participants -/

section Classical

/-- A classical protocol as a quantum one: no register, and its ports ignore the wires they are
lent. -/
@[expose] def Protocol.toQ (π : Protocol n In Out NetQ NetR) :
    QProtocol n In Out NetQ NetR (fun _ => Empty) LP LN :=
  fun κ C => QMachine.ofMachine _ _ (π κ C)

/-- The ideal protocol of a functionality, as a quantum protocol: its machines are
`QFunctionality`s, which ignore the wires the parties lend. -/
abbrev IdealFunctionality.toQ {BackQ BackR : Type} (F : IdealFunctionality n In Out BackQ BackR) :
    QProtocol n In Out BackQ BackR (fun _ => Empty) LP (fun _ _ => Empty) :=
  Protocol.toQ F.toProtocol

/-- A classical adversary as a quantum one: no register, and it lends nothing. -/
@[expose] def ExecAdversary.toQ (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) :
    QExecAdversary n In Out NetQ NetR AdvQ AdvR (fun _ _ => Empty) (fun _ _ => Empty) LAdv where
  Reg _ := Empty
  machine κ C := QMachine.ofMachine _ _ (A κ C)

/-- A classical environment as a quantum one: no wires, and it lends nothing. -/
@[expose] noncomputable def Environment.toQ (Z : Environment n In Out AdvQ AdvR) :
    QEnvironment n In Out AdvQ AdvR (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := noWires
  prog κ z := ProbOracleComp.simulate liftC (Z κ z)

end Classical

/-! ### The execution -/

/-- The closed system the environment talks to, as `execMachine`: the adversary in front of the
corruption-routed protocol. Its register is the adversary's beside the protocol's. -/
@[expose] def qexecMachine (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (κ : ℕ) (C : Finset (Fin n)) :
    QMachine (A.Reg κ ⊕ O κ) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR) :=
  ((A κ C).liftRight (LP κ) (partySpec n In Out)).comp ((π κ C).routeCorrupt C)

/-- The quantum UC execution experiment, as `exec`: the law of the environment's output bit when
it interacts with protocol `π` and adversary `A`, with corrupted parties `C`, security parameter
`κ` and input `z`. The environment's wires start in `Z.init κ z`, and the registers of `A` and `π`
in `|0⟩`. -/
@[expose] noncomputable def qexec [∀ κ, Wires (O κ)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) : PMF Bool :=
  (qexecMachine π A κ C).run (Z κ z) (Z.init κ z)

/-- **Classical agreement**: with a classical protocol, adversary and environment, the quantum
execution is the classical execution `UC.exec`. -/
theorem qexec_ofMachine (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    qexec (Protocol.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty) π)
        (ExecAdversary.toQ (LAdv := fun _ _ => Empty) A) C (Environment.toQ Z) κ z =
      (exec π A C Z κ z).eval := by
  simp only [qexec, qexecMachine, QMachine.run, Protocol.toQ, ExecAdversary.toQ,
    Environment.toQ]
  rw [QMachine.liftRight_ofMachine, QMachine.routeCorrupt_ofMachine, QMachine.host_comp_link,
    Machine.link_comp, QMachine.ofMachine_host_link, QMachine.ofMachine_host_link,
    ProbOracleComp.simulate_simulate, simulate_closed]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_sample _ _ _)).trans ?_
  rw [PMF.map_comp, ← Machine.link_comp]
  exact PMF.map_id _

end Cslib.Crypto.Protocols.UC.Quantum
