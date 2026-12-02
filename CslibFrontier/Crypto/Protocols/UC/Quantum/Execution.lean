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
the functionality `G`; a quantum environment is a program over its device, the party port and the
adversary. Each adversary activation lends `kE κ` wires of the environment. Widths are indexed by
the security parameter.

The execution is one machine: `world` composes, with `Machine.comp`, the machine `front` (which
runs the adversary on the joint register) with the protocol and `G` (`backend`). The protocol sits
behind cslib's static-corruption routing `routeCorrupt`. The environment is linked against the
world with `Machine.link`, and the result, whose only import is the device of the joint register
`environment ⊕ adversary`, is run by `ProbOracleComp.runWith` against `jointHandler` from an
arbitrary joint initial state `ρ`, entangled with an untouched reference.

With a classical adversary and environment (`ExecAdversary.toQ`, `Environment.toQ`) the world
never issues a device call: the linked program is the private sampling of the classical execution
of the protocol closed by `G`'s classical port, so its law, from any joint initial state, is that
execution's law.

**Cost model.** Budgets (`QAdversary.PolyBounded`, `QEnvironment.PolyBounded`) count calls, as in
`UC/Execution.lean`. One device operation, whatever its unitary, is one call, so these budgets
bound queries and calls, not time.

## Main definitions

* `QAdversary`, `QEnvironment`, `qexecSpec`, and their budgets.
* `ExecAdversary.toQ`, `Environment.toQ`: classical actors as quantum ones.
* `hostCall`, `resolve`, `front`, `backend`, `world`: the execution as one machine.
* `QInit`, `qexec`.

## Main results

* `qexec_classical_hybrid`: classical actors recover the classical execution of the protocol
  closed by `G`'s classical port, for every joint initial state.
* `qexec_classical`: with no functionality, classical actors recover `UC.exec` exactly.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal ComplexOrder

/-! ### Quantum adversaries and environments -/

section Actors

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}

/-- A quantum adversary (or simulator). At `κ` its register has `wA κ` own wires and the
`kE κ` wires lent by the environment's current call. It calls the routed network port and the
quantum port `QG` of the functionality, whose call of `g` lends `LG g` wires. Widths are part of
the type. -/
abbrev QAdversary (kE wA : ℕ → ℕ) (LG : ιG → Type) (QG : ιG → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    Machine (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG ⊕ₒ
        netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (netSpec AdvQ AdvR)

/-- What a quantum environment with wires `W` calls: its device, the party port, and the
adversary, lending `L` wires on every activation. -/
abbrev qexecSpec (W L : Type) :=
  QDevice W ⊕ₒ (partySpec n In Out ⊕ₒ QCall W (fun _ : AdvQ => L) (netSpec AdvQ AdvR))

/-- A quantum environment with `wZ κ` wires that lends `kE κ` wires on each adversary call. -/
abbrev QEnvironment (kE wZ : ℕ → ℕ) : Type :=
  (κ : ℕ) → List Bool →
    ProbOracleComp (qexecSpec n In Out AdvQ AdvR (Fin (wZ κ)) (Fin (kE κ))) Bool

end Actors

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG ιh : Type} {Ih : ιh → Type}
  {LG : ιG → Type} {QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-- Call budget of every activation, as `Adversary.PolyBounded`. Every device operation and every
port call is one call; an arbitrary unitary is one call, so this bounds calls, not time. -/
@[expose] def QAdversary.PolyBounded (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

/-- Total call budget of the environment, as `Environment.PolyBounded`. Every device operation
and every port call is one call; an arbitrary unitary is one call, so this bounds calls, not
time. -/
@[expose] def QEnvironment.PolyBounded (Z : QEnvironment n In Out AdvQ AdvR kE wZ)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ z, (Z κ z).IsQueryBounded (p.eval κ)

/-- A classical adversary as a quantum one that never touches a wire or `G`'s port. -/
@[expose] def ExecAdversary.toQ (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) :
    QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG :=
  fun κ C =>
    { State := (A κ C).State
      init := (A κ C).init
      handle q s := Machine.liftRightProgram (QPorts (Fin (wA κ) ⊕ Fin (kE κ)) LG QG)
        (((A κ C).handle q).run s) }

/-- How a classical environment's call is made by a quantum environment that lends no wires. -/
@[expose] def envCall {W : Type} :
    (q : (Fin n × In) ⊕ AdvQ) →
      ProbOracleComp (qexecSpec n In Out AdvQ AdvR W (Fin 0)) (execSpec n In Out AdvQ AdvR q)
  | .inl p => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0)) (.inr (.inl p))
  | .inr a => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0))
      (.inr (.inr ⟨a, Function.Embedding.ofIsEmpty⟩))

/-- A classical environment as a quantum one that never touches a wire. -/
@[expose] def Environment.toQ (Z : Environment n In Out AdvQ AdvR) :
    QEnvironment n In Out AdvQ AdvR (fun _ => 0) wZ :=
  fun κ z => ProbOracleComp.simulate envCall (Z κ z)

/-! ### The execution as one machine -/

section World

variable {ιP ιN : Type} {P : ιP → Type} {N : ιN → Type} {WA V : Type}

/-- Translate an activation's imports when its wires are placed by `r` in the namespace `V`. -/
@[expose] def hostCall (r : WA ↪ V) :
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
@[expose] def resolve {O LE WZ : Type} (e : LE ↪ WZ) : O ⊕ LE ↪ WZ ⊕ O :=
  (Function.Embedding.sumMap (Function.Embedding.refl O) e).trans (Equiv.sumComm O WZ).toEmbedding

/-- The machine in front of the environment: its device calls go to the left block of the joint
register, party calls to the protocol, and each adversary call `⟨q, e⟩` runs one activation of the
adversary, with its wires resolved by `resolve e`. -/
@[expose] def front {OA LE WZ : Type} {AQ AR : Type}
    (A : Machine (QPorts (OA ⊕ LE) LG QG ⊕ₒ N) (netSpec AQ AR)) :
    Machine (QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
      (QDevice WZ ⊕ₒ (P ⊕ₒ QCall WZ (fun _ : AQ => LE) (netSpec AQ AR))) where
  State := A.State
  init := A.init
  handle
    | .inl op => StateT.lift (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N))
        (.inl (.inl (op.map Function.Embedding.inl))))
    | .inr (.inl p) => StateT.lift
        (ProbOracleComp.query (spec := QPorts (WZ ⊕ OA) LG QG ⊕ₒ (P ⊕ₒ N)) (.inr (.inl p)))
    | .inr (.inr ⟨q, e⟩) => fun s =>
        ProbOracleComp.simulate (hostCall (resolve e)) ((A.handle q).run s)

/-- The protocol and the functionality `G` behind the adversary. The quantum port and the device
pass through to `G`, which shares its state with the honest parties' calls. -/
@[expose] def backend (π : Machine Ih (P ⊕ₒ N)) (G : QFunctionality Ih LG QG) (V : Type) :
    Machine (QDevice V) (QPorts V LG QG ⊕ₒ (P ⊕ₒ N)) :=
  (Machine.liftRight (QPorts V LG QG) π).comp (G.serve V)

end World

/-- Everything the environment talks to, as one cslib machine whose only import is the device of
the joint register `environment ⊕ adversary`. Initialization runs `G`, then `π`, then `A`. -/
@[expose] def world (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG) (C : Finset (Fin n)) (wZ κ : ℕ) :
    Machine (QDevice (Fin wZ ⊕ Fin (wA κ)))
      (qexecSpec n In Out AdvQ AdvR (Fin wZ) (Fin (kE κ))) :=
  (front (P := partySpec n In Out) (A κ C)).comp
    (backend (routeCorrupt C (π κ C)) (G κ) (Fin wZ ⊕ Fin (wA κ)))

/-! ### The execution -/

/-- The joint initial state: environment wires, adversary wires, and an untouched reference. -/
abbrev QInit (wZ wA : ℕ) (Ref : Type) [Fintype Ref] := DeviceState (wZ + wA) Ref Unit

/-- The quantum UC execution: the environment's output law. The world's initial states are
sampled by `Machine.link`; `ρ` is independent of them. The reference `Ref` of `ρ` is never acted
on, and the law depends on `ρ` only through its reduced state on the wires
(`qexec_congr_reference`). -/
@[expose] noncomputable def qexec (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) (A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ) (κ : ℕ) (z : List Bool)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) : PMF Bool :=
  (ProbOracleComp.runWith jointHandler ((world π G A C (wZ κ) κ).link (Z κ z)) ρ).map Prod.fst

/-! ### Classical actors -/

namespace ExecutionLaws

variable {α β : Type}

/-- `G` serving callers with wires `V` runs a lifted classical program as its classical port
does, as private sampling. -/
private theorem serve_runFrom_liftRightProgram (G : QFunctionality Ih LG QG) (V : Type)
    (Y : ProbOracleComp Ih β) (s : G.State) :
    (G.serve V).runFrom (Machine.liftRightProgram (QPorts V LG QG) Y) s =
      ProbOracleComp.sample (Machine.closeProgram (G.classical.runFrom Y s)) := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
    erw [Machine.runFrom_bind (G.serve V), Machine.runFrom_sample (G.serve V), bind_map_left,
      Machine.runFrom_bind G.classical, Machine.runFrom_sample G.classical, bind_map_left,
      Machine.closeProgram_bind, Machine.closeProgram_sample, ProbOracleComp.sample_bind]
    exact bind_congr fun a => ih a s
  | query_bind c cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
    erw [Machine.runFrom_bind (G.serve V), Machine.runFrom_query (G.serve V),
      Machine.runFrom_bind G.classical, Machine.runFrom_query G.classical,
      Machine.closeProgram_bind, ProbOracleComp.sample_bind]
    change ProbOracleComp.sample ((G.onClassical c).run s) >>= _ =
      ProbOracleComp.sample
        (Machine.closeProgram (ProbOracleComp.sample ((G.onClassical c).run s))) >>= _
    rw [Machine.closeProgram_sample]
    exact bind_congr fun x => ih x.1 x.2

/-- An adversary activation lifted past its quantum ports, with its imports translated by
`hostCall`, is the activation lifted past the party port and then past the quantum ports. -/
private theorem simulate_hostCall_liftRightProgram {ιP ιN : Type} {P : ιP → Type}
    {N : ιN → Type} {WA V : Type} (r : WA ↪ V) (prog : ProbOracleComp N β) :
    ProbOracleComp.simulate (hostCall (LG := LG) (QG := QG) (P := P) (N := N) r)
        (Machine.liftRightProgram (QPorts WA LG QG) prog) =
      Machine.liftRightProgram (QPorts V LG QG) (Machine.liftRightProgram P prog) := by
  induction prog using ProbOracleComp.induction with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]
    rfl

/-! #### `front` with classical actors -/

section Front

variable (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))

/-- One call of a classical environment, made through `envCall`, is answered by the machine in
front of a classical adversary as by the classical adversary lifted past the quantum ports. -/
private theorem front_runFrom_envCall (q : (Fin n × In) ⊕ AdvQ) (sA : (A κ C).State) :
    (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
        ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)).runFrom
        (envCall q) sA =
      Machine.liftRightProgram (QPorts (Fin (wZ κ) ⊕ Fin (wA κ)) LG QG)
        (((liftAdversary (In := In) (Out := Out) (A κ C)).handle q).run sA) := by
  rcases q with p | a
  · refine (Machine.runFrom_query (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
      ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)) _ sA).trans
      ?_
    rfl
  · refine (Machine.runFrom_query (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
      ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)) _ sA).trans
      ?_
    exact simulate_hostCall_liftRightProgram _ (((A κ C).handle a).run sA)

/-- A classical environment run against the machine in front of a classical adversary is the
classical adversary's run, lifted past the quantum ports. -/
private theorem front_runFrom_simulate (Zp : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA : (A κ C).State) :
    (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
        ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)).runFrom
        (ProbOracleComp.simulate envCall Zp) sA =
      Machine.liftRightProgram (QPorts (Fin (wZ κ) ⊕ Fin (wA κ)) LG QG)
        ((liftAdversary (In := In) (Out := Out) (A κ C)).runFrom Zp sA) := by
  induction Zp using ProbOracleComp.induction generalizing sA with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_sample]
    exact bind_congr fun a => ih a sA
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.liftRightProgram_bind, front_runFrom_envCall]
    exact bind_congr fun x => ih x.1 x.2

end Front

variable (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))

/-- With classical actors, a classical environment run against the world, from any state, is the
private sampling of its run against the classical execution machine of the protocol closed by
`G`'s classical port. -/
private theorem world_runFrom_simulate (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) (Zp : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (s : (world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).State) :
    (world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).runFrom
        (ProbOracleComp.simulate envCall Zp) s =
      ProbOracleComp.sample (Machine.closeProgram
        (((liftAdversary (A κ C)).comp ((routeCorrupt C (π κ C)).comp (G κ).classical)).runFrom
          Zp s)) := by
  rcases s with ⟨sA, sπ, sG⟩
  conv_lhs =>
    unfold world backend
    erw [Machine.runFrom_comp, front_runFrom_simulate, Machine.runFrom_comp,
      Machine.runFrom_liftRight_liftRightProgram, serve_runFrom_liftRightProgram]
  conv_rhs =>
    erw [Machine.runFrom_comp, Machine.runFrom_comp, Machine.closeProgram_map,
      Machine.closeProgram_map, ProbOracleComp.sample_map, ProbOracleComp.sample_map]
  rfl

/-- With classical actors, the linked world is the private sampling of the classical execution of
the protocol closed by `G`'s classical port. -/
private theorem world_link_simulate (π : GlobalProtocol n In Out NetQ NetR Ih)
    (G : ℕ → QFunctionality Ih LG QG) (Zp : ProbOracleComp (execSpec n In Out AdvQ AdvR) α) :
    (world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).link
        (ProbOracleComp.simulate envCall Zp) =
      ProbOracleComp.sample (Machine.closeProgram
        (((liftAdversary (A κ C)).comp ((routeCorrupt C (π κ C)).comp (G κ).classical)).link
          Zp)) := by
  simp only [Machine.link, world_runFrom_simulate, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_map]
  rfl

/-- The classical port of no functionality leaves every program unchanged and keeps its state. -/
private theorem none_classical_runFrom (X : ProbOracleComp OracleSpec.empty β)
    (s : QFunctionality.none.classical.State) :
    QFunctionality.none.classical.runFrom X s = (fun b => (b, s)) <$> X := by
  induction X using ProbOracleComp.induction generalizing s with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, ih, map_bind]
  | query_bind q cont ih => exact q.elim

/-- Linking a program against the classical port of no functionality leaves it unchanged. -/
private theorem none_classical_link (X : ProbOracleComp OracleSpec.empty β) :
    QFunctionality.none.classical.link X = X := by
  simp only [Machine.link, none_classical_runFrom, Functor.map_map, id_map']
  rfl

end ExecutionLaws

open ExecutionLaws

/-- **Classical agreement, with a functionality**: classical actors, which never use a wire or `G`'s
quantum port, recover the classical execution of the protocol closed by `G`'s classical port, for
every joint initial state. -/
theorem qexec_classical_hybrid {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π G (ExecAdversary.toQ (kE := fun _ => 0) A) C (Environment.toQ Z) κ z ρ =
      (exec (fun κ C => (π κ C).comp (G κ).classical) A C Z κ z).eval := by
  change (ProbOracleComp.runWith jointHandler
    ((world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).link
      (ProbOracleComp.simulate envCall (Z κ z))) ρ).map Prod.fst =
    ProbComp.eval (Machine.closeProgram (((liftAdversary (A κ C)).comp
      (corruptRouter C ((π κ C).comp (G κ).classical))).link (Z κ z)))
  rw [world_link_simulate, ProbOracleComp.runWith_sample, PMF.map_comp, corruptRouter_comp]
  exact PMF.map_id _

/-- **Classical agreement**: with no functionality, classical actors recover `UC.exec` exactly,
for every joint initial state. -/
theorem qexec_classical {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref) :
    qexec π (fun _ => QFunctionality.none) (ExecAdversary.toQ (kE := fun _ => 0) A) C
      (Environment.toQ Z) κ z ρ = (exec π A C Z κ z).eval := by
  rw [qexec_classical_hybrid π (fun _ => QFunctionality.none) A C Z κ z ρ]
  change ProbComp.eval (((liftAdversary (A κ C)).comp
      (corruptRouter C ((π κ C).comp QFunctionality.none.classical))).run (Z κ z)) =
    ProbComp.eval (((liftAdversary (A κ C)).comp (routeCorrupt C (π κ C))).run (Z κ z))
  rw [corruptRouter_comp]
  simp only [Machine.run_comp]
  rw [Machine.run, none_classical_link, ← Machine.run]

end Cslib.Crypto.Protocols.UC.Quantum
