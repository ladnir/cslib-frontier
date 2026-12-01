/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (review skeleton; not imported by CslibFrontier.lean, to be deleted)

public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Review skeleton: quantum environments, adversaries and simulators over classical UC

This file exists only to show that the API proposed in `output/quantum-uc-api.md` (accountable_mac)
typechecks against the real cslib types. Definitions have real bodies; the main theorems are
stated with `sorry`. Nothing imports this file.

* Wires are named by a type `W`. A device operation `QOp W` is a `k`-qubit unitary or a
  computational-basis measurement of the wires `Fin k ↪ W`.
* A quantum port call `QCall W L Q` is a query of `Q` together with the caller's wires `L ↪ W`
  lent for the call. The callee acts on them as its own wires `L`.
* A quantum actor is an ordinary `Machine` (or program) that imports `QPorts W L Q`. Running it on
  a sub-register is `comp` with the stateless `relabel` machine.
* The execution is `Machine.link` against one `comp`osed world machine, run by the existing
  `ProbOracleComp.runWith` against one global device handler over `DeviceState`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Skeleton

open Cslib.Quantum
open scoped NNReal ComplexOrder

/-! ### Device operations and quantum ports -/

/-- What one device operation does to its `k` wires. -/
inductive QAction (k : ℕ) : Type where
  /-- Apply a `k`-qubit unitary. -/
  | unitary (U : Gate k)
  /-- Measure the `k` wires in the computational basis. -/
  | measure

/-- A unitary returns nothing; a measurement returns its `k` outcome bits. -/
def QAction.Reply {k : ℕ} : QAction k → Type
  | .unitary _ => Unit
  | .measure => Fin k → Bool

/-- One operation on distinct wires of a register whose wires are named by `W`. -/
structure QOp (W : Type) : Type where
  /-- Number of wires acted on. -/
  arity : ℕ
  /-- The wires, in order. -/
  wires : Fin arity ↪ W
  /-- The operation. -/
  action : QAction arity

/-- The device port of a register with wires `W`. -/
abbrev QDevice (W : Type) : QOp W → Type := fun op => op.action.Reply

/-- Rename the wires of an operation. The reply type is unchanged definitionally. -/
def QOp.map {W W' : Type} (f : W ↪ W') (op : QOp W) : QOp W' :=
  ⟨op.arity, op.wires.trans f, op.action⟩

/-- The caller's view of a quantum port `Q` whose calls lend `L` wires: a query of `Q` with the
caller's wires `e : L ↪ W`. The reply is `Q`'s classical reply. -/
abbrev QCall {ι : Type} (W L : Type) (Q : ι → Type) : ι × (L ↪ W) → Type := fun p => Q p.1

/-- The quantum ports of an actor with wires `W`: its device, and one quantum port `Q` of another
machine whose calls lend `L` wires. -/
abbrev QPorts {ι : Type} (W L : Type) (Q : ι → Type) := QDevice W ⊕ₒ QCall W L Q

variable {ιQ ιJ : Type} {W W' L : Type} {Q : ιQ → Type} {J : ιJ → Type}

/-- The stateless machine running an actor's quantum ports on the wires `f` of a larger register.
Lent wires are renamed with the device. Classical ports `J` pass through unchanged. -/
def relabel (f : W ↪ W') : Machine (QPorts W' L Q ⊕ₒ J) (QPorts W L Q ⊕ₒ J) where
  State := PUnit
  init := pure PUnit.unit
  handle
    | .inl (.inl op) => StateT.lift
        (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inl (op.map f))))
    | .inl (.inr (q, e)) => StateT.lift
        (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inl (.inr (q, e.trans f))))
    | .inr j => StateT.lift (ProbOracleComp.query (spec := QPorts W' L Q ⊕ₒ J) (.inr j))

/-- Rename the device calls of a program that uses only a device. -/
def relabelDevice {α : Type} (f : W ↪ W') (p : ProbOracleComp (QDevice W) α) :
    ProbOracleComp (QDevice W') α :=
  ProbOracleComp.simulate
    (fun (op : QOp W) => ProbOracleComp.query (spec := QDevice W') (op.map f)) p

/-! ### Classical-state functionalities with a quantum port -/

/-- A functionality with classical state. Its classical port `Ih` is called by honest parties; its
quantum port `Q` acts on the `L` wires each call lends, with operations chosen by its state.
A random oracle is an instance (defined outside cslib). -/
structure QFunctionality {ιh : Type} (Ih : ιh → Type) (L : Type) (Q : ιQ → Type) : Type 1 where
  /-- Classical state. -/
  State : Type
  /-- Initial state. -/
  init : ProbComp State
  /-- A classical call. -/
  onClassical : (q : ιh) → StateT State ProbComp (Ih q)
  /-- A quantum call: a classical program over the device of the lent wires. -/
  onQuantum : (q : ιQ) → StateT State (ProbOracleComp (QDevice L)) (Q q)

namespace QFunctionality

variable {ιh : Type} {Ih : ιh → Type}

/-- Implement the functionality's ports for callers with wires `W`. A quantum call lending
`e : L ↪ W` runs `onQuantum` with its operations on `L` sent to `e`. The callers' own device
calls pass through. -/
def serve (G : QFunctionality Ih L Q) (W : Type) : Machine (QDevice W) (QPorts W L Q ⊕ₒ Ih) where
  State := G.State
  init := G.init
  handle
    | .inl (.inl op) => StateT.lift (ProbOracleComp.query (spec := QDevice W) op)
    | .inl (.inr (q, e)) => fun s => relabelDevice e ((G.onQuantum q).run s)
    | .inr c => fun s => ProbOracleComp.sample ((G.onClassical c).run s)

/-- A quantum call runs the functionality's choice on exactly the lent wires. -/
theorem serve_quantum (G : QFunctionality Ih L Q) (W : Type) (q : ιQ) (e : L ↪ W)
    (s : G.State) :
    ((G.serve W).handle (.inl (.inr (q, e)))).run s = relabelDevice e ((G.onQuantum q).run s) :=
  rfl

/-- The classical port alone, as a closed classical machine. -/
def classical (G : QFunctionality Ih L Q) : Machine OracleSpec.empty Ih where
  State := G.State
  init := G.init
  handle c := fun s => ProbOracleComp.sample ((G.onClassical c).run s)

/-- No hybrid functionality. -/
def none : QFunctionality OracleSpec.empty Empty (OracleSpec.empty) where
  State := PUnit
  init := pure PUnit.unit
  onClassical q := q.elim
  onQuantum q := q.elim

end QFunctionality

/-- One machine implementing another's ports, as a simulator does for the adversary it runs.
A quantum call lending `e` runs `onQuantum` on the lent wires (a simulated oracle, for instance);
a classical call runs `onClassical`, which may use the implementer's device and its own classical
ports `J'` (a simulated network port). Device calls pass through. All three share the state `St`.
The implementer's own quantum port `Q'` is unused; a pass-through port is `relabel`. -/
def implementPorts {ιQ' ιJ' : Type} {L' : Type} {Q' : ιQ' → Type} {J' : ιJ' → Type} {St : Type}
    (init : ProbComp St) (onQuantum : (q : ιQ) → StateT St (ProbOracleComp (QDevice L)) (Q q))
    (onClassical : (j : ιJ) → StateT St (ProbOracleComp (QDevice W ⊕ₒ J')) (J j)) :
    Machine (QPorts W L' Q' ⊕ₒ J') (QPorts W L Q ⊕ₒ J) where
  State := St
  init := init
  handle
    | .inl (.inl op) =>
        StateT.lift (ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl op)))
    | .inl (.inr (q, e)) => fun s => ProbOracleComp.simulate
        (fun (op : QOp L) =>
          ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl (op.map e))))
        ((onQuantum q).run s)
    | .inr j => fun s => ProbOracleComp.simulate
        (fun (c : QOp W ⊕ ιJ') => match c with
          | .inl op => ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl op))
          | .inr c => ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inr c))
        ((onClassical j).run s)

/-- A protocol in the hybrid model of `G`, closed by `G`'s classical port: the classical protocol
that honest parties run when nobody uses the quantum port. -/
def closeWith {ιh ιG : Type} {Ih : ιh → Type} {LG : Type} {QG : ιG → Type} {n : ℕ}
    {In Out NetQ NetR : Type} (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) : Protocol n In Out NetQ NetR :=
  fun κ C => (π κ C).comp (G κ).classical

/-! ### Quantum adversaries and environments -/

section Actors

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}

/-- A quantum adversary (or simulator). At `κ` its register has `wA κ` own wires and the
`kE κ` wires lent by the environment's current call. It calls the routed network port and the
quantum port `QG` of the hybrid functionality, lending `LG` wires. Widths are part of the type. -/
abbrev QAdversary (kE wA : ℕ → ℕ) (LG : Type) (QG : ιG → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    Machine (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG ⊕ₒ
        netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (netSpec AdvQ AdvR)

/-- What a quantum environment with wires `W` calls: its device, the party port, and the
adversary, lending `L` wires on every activation. -/
abbrev qexecSpec (W L : Type) :=
  QDevice W ⊕ₒ (partySpec n In Out ⊕ₒ QCall W L (netSpec AdvQ AdvR))

/-- A quantum environment with `wZ κ` wires that lends `kE κ` wires on each adversary call. -/
abbrev QEnvironment (kE wZ : ℕ → ℕ) : Type :=
  (κ : ℕ) → List Bool → ProbOracleComp (qexecSpec n In Out AdvQ AdvR (Fin (wZ κ)) (Fin (kE κ))) Bool

end Actors

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG ιh : Type} {Ih : ιh → Type}
  {LG : Type} {QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-- Call budget of every activation; device operations and port calls count as calls. -/
def QAdversary.PolyBounded (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

/-- Total call budget of the environment, as `Environment.PolyBounded`. -/
def QEnvironment.PolyBounded (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ z, (Z κ z).IsQueryBounded (p.eval κ)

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
def QAdversary.withShim {NetQ' NetR' : Type} {ιG' : Type} {LG' : Type} {QG' : ιG' → Type}
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (shim : ∀ κ (_ : Finset (Fin n)),
      Machine (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG' QG' ⊕ₒ
          netSpec (RoutedNetQ n In NetQ') (RoutedNetR Out NetR'))
        (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG ⊕ₒ
          netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))) :
    QAdversary n In Out NetQ' NetR' AdvQ AdvR kE wA LG' QG' :=
  fun κ C => (A κ C).comp (shim κ C)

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
      ProbOracleComp (qexecSpec n In Out AdvQ AdvR W (Fin 0)) (execSpec n In Out AdvQ AdvR q)
  | .inl p => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0)) (.inr (.inl p))
  | .inr a => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0))
      (.inr (.inr (a, Function.Embedding.ofIsEmpty)))

/-- A classical environment as a quantum one that never touches a wire. -/
def Environment.toQ (Z : Environment n In Out AdvQ AdvR) :
    QEnvironment n In Out AdvQ AdvR (fun _ => 0) wZ :=
  fun κ z => ProbOracleComp.simulate envCall (Z κ z)

/-! ### The execution -/

section World

variable {ιP ιN : Type} {P : ιP → Type} {N : ιN → Type} {WA V : Type}

/-- Translate an activation's imports when its wires are placed by `r` in the namespace `V`. -/
def hostCall (r : WA ↪ V) :
    (q : (QOp WA ⊕ (ιG × (LG ↪ WA))) ⊕ ιN) →
      ProbOracleComp (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) ((QPorts WA LG QG ⊕ₒ N) q)
  | .inl (.inl op) =>
      ProbOracleComp.query (spec := QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) (.inl (.inl (op.map r)))
  | .inl (.inr (q, e)) =>
      ProbOracleComp.query (spec := QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) (.inl (.inr (q, e.trans r)))
  | .inr q => ProbOracleComp.query (spec := QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) (.inr (.inr q))

/-- Where the adversary's register lies in the joint namespace `environment ⊕ adversary`, for a
call lending `e`: own wires on the right, lent wires at `e` on the left. Injective by
construction. -/
def resolve {O LE WZ : Type} (e : LE ↪ WZ) : O ⊕ LE ↪ WZ ⊕ O :=
  (Function.Embedding.sumMap (Function.Embedding.refl O) e).trans (Equiv.sumComm O WZ).toEmbedding

/-- The machine in front of the environment: its device calls go to the left block of the joint
register, party calls to the protocol, and each adversary call `(q, e)` runs one activation of the
adversary, with its wires resolved by `resolve e`. -/
def front {OA LE WZ : Type} {AQ AR : Type}
    (A : Machine (QPorts (OA ⊕ LE) LG QG ⊕ₒ N) (netSpec AQ AR)) :
    Machine (QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
      (QDevice WZ ⊕ₒ (P ⊕ₒ QCall WZ LE (netSpec AQ AR))) where
  State := A.State
  init := A.init
  handle
    | .inl op => StateT.lift (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
        (.inl (.inl (op.map Function.Embedding.inl))))
    | .inr (.inl p) => StateT.lift
        (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N)) (.inr (.inl p)))
    | .inr (.inr (q, e)) => fun s =>
        ProbOracleComp.simulate (hostCall (resolve e)) ((A.handle q).run s)

/-- The protocol and its hybrid functionality behind the adversary. The quantum port and the
device pass through to the hybrid, which shares its state with the honest parties' calls. -/
def backend (π : Machine Ih (P ⊕ₒ N)) (G : QFunctionality Ih LG QG) (V : Type) :
    Machine (QDevice V) (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) :=
  (Machine.liftRight (QPorts V LG QG) π).comp (G.serve V)

end World

/-- Everything the environment talks to, as one cslib machine whose only import is the device of
the joint register `environment ⊕ adversary`. -/
def world (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n)) (wZ κ : ℕ) :
    Machine (QDevice (Fin wZ ⊕ Fin (wA κ)))
      (qexecSpec n In Out AdvQ AdvR (Fin wZ) (Fin (kE κ))) :=
  (front (P := partySpec n In Out) (A κ C)).comp
    (backend (corruptRouter C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))

/-- The device handler of an `N`-wire register entangled with a reference. It reuses the native
`DeviceState.evolve` with `place`, and `DeviceState.measure`. -/
noncomputable def qHandler {N : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref] :
    (op : QOp (Fin N)) → StateT (DeviceState N Ref σ) PMF (QDevice (Fin N) op)
  | ⟨_, w, .unitary U⟩ => fun s => PMF.pure ((), s.evolve (place w U))
  | ⟨k, w, .measure⟩ => fun s => s.measure (Outcome := Fin k → Bool) (fun x => x ∘ w)

/-- The device of the joint register, environment wires first. -/
noncomputable def jointHandler {a b : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (op : QOp (Fin a ⊕ Fin b)) : StateT (DeviceState (a + b) Ref σ) PMF (QDevice _ op) :=
  qHandler (op.map finSumFinEquiv.toEmbedding)

/-- The joint initial state: environment wires, adversary wires, and an untouched reference. -/
abbrev QInit (wZ wA : ℕ) (Ref : Type) [Fintype Ref] := DeviceState (wZ + wA) Ref Unit

/-- The quantum UC execution: the environment's output law. The world's initial states are
sampled by `Machine.link`; `ρ` is independent of them. -/
noncomputable def qexec (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : PMF Bool :=
  (ProbOracleComp.runWith jointHandler ((world π G A C (wZ κ) κ).link (Z κ z)) ρ).map Prod.fst

/-- Acceptance probability. -/
noncomputable def qaccept (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : ℝ≥0 :=
  Game.succProbability (qexec π G A C Z κ z ρ)

/-! ### Initial states -/

namespace QInit

variable {wZ wA m : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The `m` wires after the first `wZ + wA` are all `0`. -/
def tailZero (x : Fin (wZ + (wA + m)) → Bool) : Prop :=
  ∀ j : Fin m, x ⟨wZ + wA + j, by omega⟩ = false

instance (x : Fin (wZ + (wA + m)) → Bool) : Decidable (tailZero (wZ := wZ) (wA := wA) x) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The first `wZ + wA` wires. -/
def head (x : Fin (wZ + (wA + m)) → Bool) : Fin (wZ + wA) → Bool := fun i => x ⟨i, by omega⟩

/-- The density of `ρ ⊗ |0^m⟩⟨0^m|`, the new wires appended to the adversary's block. -/
noncomputable def padDensity (ρ : QInit wZ wA Ref) :
    Matrix ((Fin (wZ + (wA + m)) → Bool) × Ref) ((Fin (wZ + (wA + m)) → Bool) × Ref) ℂ :=
  fun p q => if tailZero (wZ := wZ) (wA := wA) p.1 ∧ tailZero (wZ := wZ) (wA := wA) q.1 then
    ρ.density (head p.1, p.2) (head q.1, q.2) else 0

omit [DecidableEq Ref] in
theorem isDensityMatrix_padDensity (ρ : QInit wZ wA Ref) :
    IsDensityMatrix (padDensity (m := m) ρ) := by
  sorry

/-- Append `m` wires in state `|0⟩` to the adversary's block. -/
noncomputable def padAdv (ρ : QInit wZ wA Ref) (m : ℕ) : QInit wZ (wA + m) Ref :=
  ⟨padDensity ρ, isDensityMatrix_padDensity ρ, ()⟩

/-- Relabel the index of a joint state along an equivalence. -/
def reindex {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R'] {σ : Type}
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    DeviceState k R' σ where
  density := s.density.submatrix e e
  isDensityMatrix :=
    ⟨s.isDensityMatrix.posSemidef.submatrix _,
      (e.sum_comp (fun p => s.density p p)).trans s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

/-- The wires off an embedding. -/
abbrev Off {k N : ℕ} (ι : Fin k ↪ Fin N) := {j : Fin N // ¬∃ i, ι i = j}

/-- Split a register into the wires of `ι` and the rest, and move the rest into the reference. -/
noncomputable def wireSplit {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) :
    (Fin k → Bool) × ((Off ι → Bool) × R) ≃ (Fin N → Bool) × R :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (splitEquiv ι).symm (Equiv.refl R))

/-- Split the adversary block at `ι`: the wires of `ι` stay with the adversary, the others join
the reference. -/
noncomputable def adversarySplit {wS : ℕ} (ι : Fin wA ↪ Fin wS) :
    (Fin (wZ + wA) → Bool) × ((Off ι → Bool) × Ref) ≃ (Fin (wZ + wS) → Bool) × Ref :=
  (Equiv.prodCongr (Fin.appendEquiv wZ wA).symm (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr (Equiv.refl _) (wireSplit ι)).trans <|
        (Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (Fin.appendEquiv wZ wS) (Equiv.refl _))

/-- The adversary's part of a larger register, with the other wires in the reference. -/
noncomputable def restrictAdv {wS : ℕ} (ρ : QInit wZ wS Ref) (ι : Fin wA ↪ Fin wS) :
    QInit wZ wA ((Off ι → Bool) × Ref) :=
  reindex (adversarySplit ι) ρ

end QInit

/-! ### Main theorem statements -/

section Theorems

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Device naturality.** An operation on the wires `ι` of a register is the same operation on a
register of those wires whose reference also holds the other wires. -/
theorem qHandler_map {k N : ℕ} {σ : Type} (ι : Fin k ↪ Fin N) (op : QOp (Fin k))
    (s : DeviceState N Ref σ) :
    qHandler (op.map ι) s =
      (qHandler op (QInit.reindex (QInit.wireSplit ι) s)).map
        (fun p => (p.1, QInit.reindex (QInit.wireSplit ι).symm p.2)) := by
  sorry

/-- **Embedding theorem.** Running an adversary on the wires `ι κ` of a larger register gives the
same law as running it at top level, with the other wires in the reference. -/
theorem qexec_onWires (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) {wS : ℕ → ℕ}
    (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wS κ) Ref) :
    qexec π G (A.onWires ι) C Z κ z ρ = qexec π G A C Z κ z (ρ.restrictAdv (ι κ)) := by
  sorry

/-- **Workspace.** Extra workspace wires in state `|0⟩` change nothing observable. -/
theorem qexec_pad (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (m : ℕ → ℕ) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π G (A.pad m) C Z κ z (ρ.padAdv (m κ)) = qexec π G A C Z κ z ρ := by
  sorry

/-- **Classical agreement, hybrid form.** Classical actors that never use the hybrid's quantum
port recover the classical execution of the protocol closed by the hybrid's classical port, for
every initial joint state. -/
theorem qexec_classical_hybrid (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π G (ExecAdversary.toQ (kE := fun _ => 0) A) C (Environment.toQ Z) κ z ρ =
      (exec (closeWith π G) A C Z κ z).eval := by
  sorry

/-- **Classical agreement.** With no hybrid, classical actors recover `UC.exec` exactly. -/
theorem qexec_classical (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π (fun _ => QFunctionality.none) (ExecAdversary.toQ (kE := fun _ => 0) A) C
      (Environment.toQ Z) κ z ρ = (exec π A C Z κ z).eval := by
  sorry

end Theorems

/-! ### Shape check: a random-oracle-like hybrid

Not exported; the random oracle itself is defined outside cslib. This only checks that a
classical-state functionality with one quantum query port is expressible. -/

noncomputable example (x y : ℕ) (H₀ : (Fin x → Bool) → Fin y → Bool) :
    QFunctionality (fun _ : Fin x → Bool => Fin y → Bool) (Fin (x + y)) (fun _ : Unit => Unit) :=
  { State := (Fin x → Bool) → Fin y → Bool
    init := pure H₀
    onClassical := fun a H => pure (H a, H)
    onQuantum := fun _ H => do
      let g := xorQuery H (Function.Embedding.refl (Fin (x + y)))
      let _ ← ProbOracleComp.query (spec := QDevice (Fin (x + y)))
        ⟨g.arity, g.wires, .unitary g.gate⟩
      pure ((), H) }

/-! ### Security -/

variable {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {ιh₁ ιh₂ ιG₁ ιG₂ : Type} {Ih₁ : ιh₁ → Type}
  {Ih₂ : ιh₂ → Type} {LG₁ LG₂ : Type} {QG₁ : ιG₁ → Type} {QG₂ : ιG₂ → Type}

/-- The environment's advantage between `(π, G₁, A)` and `(φ, G₂, S)`. The simulator's register
extends the adversary's by `m κ` wires, which start in `|0⟩`. -/
noncomputable def qadvantage (π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂)
    (G₂ : ℕ → QFunctionality Ih₂ LG₂ QG₂)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG₁ QG₁) (m : ℕ → ℕ)
    (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG₂ QG₂)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : ℝ≥0 :=
  Game.advantage (qexec π G₁ A C Z κ z ρ) (qexec φ G₂ S C Z κ z (ρ.padAdv (m κ)))

/-- Concrete quantum UC emulation, shaped like `EmulatesWithin`: for every budgeted quantum
adversary there is a budgeted simulator with `m` extra wires such that for every corruption set,
budgeted quantum environment, width, reference and joint initial state, the advantage is at most
`ε pA pZ κ`. -/
def QEmulatesWithin (π : OpenProtocol Ih₁ n In Out NetQ₁ NetR₁)
    (G₁ : ℕ → QFunctionality Ih₁ LG₁ QG₁) (φ : OpenProtocol Ih₂ n In Out NetQ₂ NetR₂)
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

/-- The trivial joint state: no wires, trivial reference. -/
noncomputable def QInit.trivial : QInit 0 0 Unit :=
  ⟨1, ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩, ()⟩

/-- `QEmulatesWithin` with every participant classical and the trivial joint state. -/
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

/-- **Classical reduction.** For classical participants and the trivial state the quantum notion
is exactly `EmulatesWithin`. -/
theorem QEmulatesWithin.classical_iff (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    QEmulatesWithin.Classical π φ g ε ↔ EmulatesWithin π φ g ε := by
  sorry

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

/-- Every protocol emulates itself: the simulator is the adversary with no extra wires
(`A.pad 0`, whose `comp` with `relabel` costs `2 pA + 1` calls per activation). -/
theorem QEmulatesWithin.refl (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) :
    QEmulatesWithin π G π G (2 * Polynomial.X + 1) (fun _ _ _ => 0) := by
  sorry

end Cslib.Crypto.Protocols.UC.Quantum.Skeleton
