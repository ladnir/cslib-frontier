/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Functionality

/-!
# The quantum UC execution

Quantum environments and adversaries over the classical UC execution of `UC/Execution.lean`.
A quantum adversary is a cslib `Machine` whose imports include its device and the quantum port of
the hybrid functionality; a quantum environment is a program over its device, the party port and
the adversary. Each adversary activation lends `kE κ` wires of the environment. Widths are
indexed by the security parameter.

The execution is one machine: `world` composes, with `Machine.comp`, the machine `front` (which
runs the adversary on the joint register) with the protocol and its hybrid (`backend`). The
environment is linked against it with `Machine.link`, and the result, whose only import is the
device of the joint register `environment ⊕ adversary`, is run by `ProbOracleComp.runWith`
against `jointHandler` from an arbitrary joint initial state `ρ`, entangled with an untouched
reference.

**Cost model.** Budgets (`QAdversary.PolyBounded`, `QEnvironment.PolyBounded`) count calls, as in
`UC/Execution.lean`. One device operation, whatever its unitary, is one call, so these budgets
bound queries and calls, not time.

## Main definitions

* `QAdversary`, `QEnvironment`, `qexecSpec`, and their budgets.
* `ExecAdversary.toQ`, `Environment.toQ`: classical actors as quantum ones.
* `hostCall`, `resolve`, `front`, `backend`, `world`: the execution as one machine.
* `QInit`, `QInit.trivial`, `qexec`, `qaccept`.

## Main results

The statements below are fixed here; their proofs are open obligations.

* `QexecClassicalHybrid`: classical actors recover the classical execution of the protocol closed
  by the hybrid's classical port, for every joint initial state.
* `QexecClassical`: with no hybrid, classical actors recover `UC.exec` exactly.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal ComplexOrder

/-! ### Quantum adversaries and environments -/

section Actors

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}

/-- A quantum adversary (or simulator). At `κ` its register has `wA κ` own wires and the
`kE κ` wires lent by the environment's current call. It calls the routed network port and the
quantum port `QG` of the hybrid functionality, whose call of `g` lends `LG g` wires. Widths are
part of the type. -/
abbrev QAdversary (kE wA : ℕ → ℕ) (LG : ιG → Type) (QG : ιG → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    Machine (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG ⊕ₒ
        netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (netSpec AdvQ AdvR)

/-- What a quantum environment with wires `W` calls: its device and the quantum port `QG` of the
setup (SPIKE: new), the party port, and the adversary, lending `L` wires on every activation. -/
abbrev qexecSpec (W L : Type) (LG QG : ιG → Type) :=
  QPorts W LG QG ⊕ₒ (partySpec n In Out ⊕ₒ QCall W (fun _ : AdvQ => L) (netSpec AdvQ AdvR))

/-- A quantum environment with `wZ κ` wires that lends `kE κ` wires on each adversary call, and
may call the quantum port `QG` of the setup (SPIKE: new). A local environment is one at the empty
port, `LG = QG = fun _ : Empty => Empty`. -/
abbrev QEnvironment (kE wZ : ℕ → ℕ) (LG QG : ιG → Type) : Type :=
  (κ : ℕ) → List Bool →
    ProbOracleComp (qexecSpec n In Out AdvQ AdvR (Fin (wZ κ)) (Fin (kE κ)) LG QG) Bool

end Actors

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG ιh : Type} {Ih : ιh → Type}
  {LG : ιG → Type} {QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-- Call budget of every activation, as `Adversary.PolyBounded`. Every device operation and every
port call is one call; an arbitrary unitary is one call, so this bounds calls, not time. -/
def QAdversary.PolyBounded (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

/-- Total call budget of the environment, as `Environment.PolyBounded`. Every device operation
and every port call is one call; an arbitrary unitary is one call, so this bounds calls, not
time. -/
def QEnvironment.PolyBounded (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ z, (Z κ z).IsQueryBounded (p.eval κ)

/-- SPIKE. The empty port: no queries, no lent wires. A local environment is a `QEnvironment` at
`emptyPort emptyPort`. -/
abbrev emptyPort : Empty → Type := fun _ => Empty

/-- A classical adversary as a quantum one that never touches a wire or the hybrid's port. -/
def ExecAdversary.toQ (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) :
    QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG :=
  fun κ C =>
    { State := (A κ C).State
      init := (A κ C).init
      handle q s := Machine.liftRightProgram (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG)
        (((A κ C).handle q).run s) }

/-- How a classical environment's call is made by a quantum environment that lends no wires. -/
def envCall {W : Type} :
    (q : (Fin n × In) ⊕ AdvQ) →
      ProbOracleComp (qexecSpec n In Out AdvQ AdvR W (Fin 0) emptyPort emptyPort)
        (execSpec n In Out AdvQ AdvR q)
  | .inl p => ProbOracleComp.query
      (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0) emptyPort emptyPort) (.inr (.inl p))
  | .inr a => ProbOracleComp.query
      (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0) emptyPort emptyPort)
      (.inr (.inr ⟨a, Function.Embedding.ofIsEmpty⟩))

/-- A classical environment as a quantum one that never touches a wire (a local environment). -/
def Environment.toQ (Z : Environment n In Out AdvQ AdvR) :
    QEnvironment n In Out AdvQ AdvR (fun _ => 0) wZ emptyPort emptyPort :=
  fun κ z => ProbOracleComp.simulate envCall (Z κ z)

/-- SPIKE. A call of an environment at an empty port, made at the port `LG QG`: the device call
goes to the device, the empty port has no calls, every other call is unchanged. -/
def envLift {W L : Type} {LE QE : Empty → Type} :
    (q : (QOp W ⊕ (Σ g : Empty, LE g ↪ W)) ⊕ ((Fin n × In) ⊕ (Σ _ : AdvQ, L ↪ W))) →
      ProbOracleComp (qexecSpec n In Out AdvQ AdvR W L LG QG)
        (qexecSpec n In Out AdvQ AdvR W L LE QE q)
  | .inl (.inl op) => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W L LG QG)
      (.inl (.inl op))
  | .inl (.inr ⟨g, _⟩) => g.elim
  | .inr c => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W L LG QG) (.inr c)

/-- SPIKE. An environment at an empty port as one at the port `LG QG` that never calls it. -/
def QEnvironment.lift {LE QE : Empty → Type} (Z : QEnvironment n In Out AdvQ AdvR kE wZ LE QE) :
    QEnvironment n In Out AdvQ AdvR kE wZ LG QG :=
  fun κ z => ProbOracleComp.simulate envLift (Z κ z)

/-! ### The execution as one machine -/

section World

variable {ιP ιN : Type} {P : ιP → Type} {N : ιN → Type} {WA V : Type}

/-- Translate an activation's imports when its wires are placed by `r` in the namespace `V`. -/
def hostCall (r : WA ↪ V) :
    (q : (QOp WA ⊕ (Σ g : ιG, LG g ↪ WA)) ⊕ ιN) →
      ProbOracleComp (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) ((QPorts WA LG QG ⊕ₒ N) q)
  | .inl (.inl op) =>
      ProbOracleComp.query (spec := QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) (.inl (.inl (op.map r)))
  | .inl (.inr ⟨g, e⟩) =>
      ProbOracleComp.query (spec := QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) (.inl (.inr ⟨g, e.trans r⟩))
  | .inr q => ProbOracleComp.query (spec := QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) (.inr (.inr q))

/-- Where the adversary's register lies in the joint namespace `environment ⊕ adversary`, for a
call lending `e`: own wires on the right, lent wires at `e` on the left. Injective by
construction. -/
def resolve {O LE WZ : Type} (e : LE ↪ WZ) : O ⊕ LE ↪ WZ ⊕ O :=
  (Function.Embedding.sumMap (Function.Embedding.refl O) e).trans (Equiv.sumComm O WZ).toEmbedding

/-- The machine in front of the environment: its device calls go to the left block of the joint
register, its calls `⟨g, e⟩` of the setup's quantum port go to that port with the lent wires on the
left block (SPIKE: this export is new), party calls to the protocol, and each adversary call
`⟨q, e⟩` runs one activation of the adversary, with its wires resolved by `resolve e`. -/
def front {OA LE WZ : Type} {AQ AR : Type}
    (A : Machine (QPorts (OA ⊕ LE) LG QG ⊕ₒ N) (netSpec AQ AR)) :
    Machine (QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
      (QPorts WZ LG QG ⊕ₒ (P ⊕ₒ QCall WZ (fun _ : AQ => LE) (netSpec AQ AR))) where
  State := A.State
  init := A.init
  handle
    | .inl (.inl op) => StateT.lift
        (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
          (.inl (.inl (op.map Function.Embedding.inl))))
    | .inl (.inr ⟨g, e⟩) => StateT.lift
        (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
          (.inl (.inr ⟨g, e.trans Function.Embedding.inl⟩)))
    | .inr (.inl p) => StateT.lift
        (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N)) (.inr (.inl p)))
    | .inr (.inr ⟨q, e⟩) => fun s =>
        ProbOracleComp.simulate (hostCall (resolve e)) ((A.handle q).run s)

/-- The protocol and its hybrid functionality behind the adversary. The quantum port and the
device pass through to the hybrid, which shares its state with the honest parties' calls. -/
def backend (π : Machine Ih (P ⊕ₒ N)) (G : QFunctionality Ih LG QG) (V : Type) :
    Machine (QDevice V) (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) :=
  (Machine.liftRight (QPorts V LG QG) π).comp (G.serve V)

end World

/-- Everything the environment talks to, as one cslib machine whose only import is the device of
the joint register `environment ⊕ adversary`. Initialization runs `G`, then `π`, then `A`. -/
def world (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n)) (wZ κ : ℕ) :
    Machine (QDevice (Fin wZ ⊕ Fin (wA κ)))
      (qexecSpec n In Out AdvQ AdvR (Fin wZ) (Fin (kE κ)) LG QG) :=
  (front (P := partySpec n In Out) (A κ C)).comp
    (backend (corruptRouter C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))

/-! ### The execution -/

/-- The joint initial state: environment wires, adversary wires, and an untouched reference. -/
abbrev QInit (wZ wA : ℕ) (Ref : Type) [Fintype Ref] := DeviceState (wZ + wA) Ref Unit

/-- The trivial joint state: no wires, trivial reference. -/
noncomputable def QInit.trivial : QInit 0 0 Unit :=
  ⟨1, ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩, ()⟩

/-- The quantum UC execution: the environment's output law. The world's initial states are
sampled by `Machine.link`; `ρ` is independent of them. SPIKE: the environment may call `G`'s
quantum port; a local environment `Z` enters as `Z.lift`. -/
noncomputable def qexec (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : PMF Bool :=
  (ProbOracleComp.runWith jointHandler ((world π G A C (wZ κ) κ).link (Z κ z)) ρ).map Prod.fst

/-- Acceptance probability. -/
noncomputable def qaccept (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : ℝ≥0 :=
  Game.succProbability (qexec π G A C Z κ z ρ)

/-! ### Open obligations

The statements are fixed. Each `Prop` below is proved by the theorem of the same name in
lower camel case, proved in `CslibFrontier.Crypto.Protocols.UC.Quantum.Laws`. -/

/-- Statement of `qexec_classical_hybrid`, **classical agreement, hybrid form**: classical actors,
which never use a wire or the hybrid's quantum port, recover the classical execution of the
protocol closed by the hybrid's classical port, for every joint initial state. -/
def QexecClassicalHybrid : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} {wZ wA : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (ρ : QInit (wZ κ) (wA κ) Ref),
    qexec π G (ExecAdversary.toQ (kE := fun _ => 0) A) C (Environment.toQ Z).lift κ z ρ =
      (exec (closeWith π G) A C Z κ z).eval

/-- Statement of `qexec_classical`, **classical agreement**: with no hybrid, classical actors
recover `UC.exec` exactly, for every joint initial state. -/
def QexecClassical : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {wZ wA : ℕ → ℕ} {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (ρ : QInit (wZ κ) (wA κ) Ref),
    qexec π (fun _ => QFunctionality.none) (ExecAdversary.toQ (kE := fun _ => 0) A) C
      (Environment.toQ Z).lift κ z ρ = (exec π A C Z κ z).eval

end Cslib.Crypto.Protocols.UC.Quantum
