/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedSetup
public import CslibFrontierTests.Crypto.UCQuantumAuthenticated

/-!
# A measurement-dependent write in the authenticated global execution

The caller evaluates the oracle on its two lent wires and measures the answer. An authenticated
foreign controller writes the measured bit to its entry. The caller evaluates again, then runs
an arbitrary continuation that receives the measured bit and can use the global resource.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammingTest.Adaptive

open Cslib.Quantum

/-- Lend only the answer wire, leaving the address and third caller wire untouched. -/
def answerWire : Fin 1 ↪ Word := ⟨fun _ => .inl 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Read the answer in the computational basis after the first coherent evaluation. -/
def observe : ProbOracleComp publicPort (Fin 1 → Bool) :=
  ProbOracleComp.query (spec := publicPort) (.inl ⟨1, answerWire, .measure⟩)

/-- The table after an accepted foreign write of the observed bit. -/
def after (g : S) (b : Bool) : S := update true (entry b) g

/-- The chosen bit is written to the foreign row alone. -/
theorem after_entries (g : S) (b : Bool) :
    (after g b).lookup (true, ()) = b ∧ (after g b).lookup (false, ()) = g.lookup (false, ()) :=
  ⟨rfl, rfl⟩

/-- The write value depends on the reply of the intermediate measurement. -/
def schedule : ProbOracleComp publicPort Bool := do
  read
  let x ← observe
  let _ ← put other (entry (x 0))
  read
  return x 0

/-- Put the measurement on the corresponding wire in the complete execution. -/
def measureAnswer : ProbOracleComp closed (Fin 1 → Bool) :=
  ProbOracleComp.query (spec := closed)
    (.inl ⟨1, answerWire.trans Function.Embedding.inl, .measure⟩)

theorem observe_run (d : Bool) (g : S) :
    bound observe (line d g) = (fun x => (x, line d g)) <$> measureAnswer := rfl

theorem schedule_bound (d : Bool) (g : S) :
    bound schedule (line d g) = (do
      gate g
      let x ← measureAnswer
      gate (after g (x 0))
      return (x 0, line d (after g (x 0)))) := by
  simp only [schedule, bound_bind, bound_pure, read_run, observe_run, other_run,
    bind_map_left, pure_bind, after]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Measure the answer in the joint register while retaining the full post-measurement state. -/
def outcome (ρ : DeviceState (Wires.card joint) Ref Unit) :
    PMF ((Fin 1 → Bool) × DeviceState (Wires.card joint) Ref Unit) :=
  ρ.measure (fun x => x ∘ ((answerWire.trans Function.Embedding.inl).trans
    (Wires.equiv (W := joint)).toEmbedding))

theorem measureAnswer_law (ρ : DeviceState (Wires.card joint) Ref Unit) :
    ProbOracleComp.runWith (closedHandler joint) measureAnswer ρ = outcome ρ := by
  rw [measureAnswer, ProbOracleComp.runWith_query]
  rfl

/-- The second coherent evaluation uses the table written on each measurement branch, on the
post-measurement state of that branch with its reference retained. -/
theorem schedule_law (d : Bool) (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit) :
    ProbOracleComp.runWith (closedHandler joint) (bound schedule (line d g)) ρ =
      (outcome (evolve g ρ)).map fun (x, ρ') =>
        let g' := after g (x 0)
        ((x 0, line d g'), evolve g' ρ') := by
  rw [schedule_bound]
  simp only [ProbOracleComp.runWith_bind, gate_law, measureAnswer_law, PMF.pure_bind,
    ProbOracleComp.runWith_pure]
  rfl

/-- After the write and second evaluation, an arbitrary continuation can use the bit, the
entangled state, and the updated setup. -/
theorem continue_law (d : Bool) (g : S) (ρ : DeviceState (Wires.card joint) Ref Unit)
    (f : Bool → ProbOracleComp publicPort Bool) :
    ProbOracleComp.runWith (closedHandler joint)
      (Prod.fst <$> bound (schedule >>= f) (line d g)) ρ =
      (outcome (evolve g ρ)).bind fun (x, ρ') =>
        let g' := after g (x 0)
        ProbOracleComp.runWith (closedHandler joint)
          (Prod.fst <$> bound (f (x 0)) (line d g')) (evolve g' ρ') := by
  rw [bound_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, schedule_law,
    PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun (x, ρ') => ?_)
  exact (ProbOracleComp.runWith_map _ _ _ _).symm

/-- The mixed-session caller, with an arbitrary initial state and continuation. -/
def client (ρ : Input) (f : Bool → ProbOracleComp publicPort Bool) :
    QGlobalEnvironment 1 Unit Unit Cmd Result
      (fun _ => UC.GlobalPort.Inside scope (LG 0)) (UC.GlobalPort.Inside scope G) LP LC where
  Reg _ := Word
  init _ _ := ρ
  prog _ _ := schedule >>= f

/-- The native authenticated execution draws the setup once, then runs the adaptive schedule
and its continuation. -/
theorem execution (ρ : Input) (f : Bool → ProbOracleComp publicPort Bool) :
    Quantum.GlobalPort.exec (LG := LG) (B := G) setup target relay ∅ (client ρ f) 0 [] =
      (setup 0).init.eval.bind fun g =>
        let σ := zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty))
        ((outcome (evolve g σ)).bind fun (x, σ') =>
          let g' := after g (x 0)
          ProbOracleComp.runWith (closedHandler joint)
            (Prod.fst <$> bound (f (x 0)) (line false g')) (evolve g' σ')).map Prod.fst := by
  unfold Quantum.GlobalPort.exec
  erw [qgExec_of_init_map _ _ _ _ _ _ _ ((setup 0).init) (line false) (by
    erw [qgExecMachine_init]
    change (do
      let g ← (setup 0).init
      let d ← pure false
      let a ← pure ()
      pure ((a, d), g)) = _
    simp only [bind_pure_comp]
    rfl)]
  exact congrArg (PMF.bind (setup 0).init.eval) (funext fun g =>
    congrArg (PMF.map Prod.fst) (continue_law false g (zeroExtend ρ
      (Wires.card ((Empty ⊕ Empty) ⊕ Empty))) f))

/-- The same initialized law holds for the split tables and sparse logs. The second
read sees the measured value and the continuation can keep using the setup. -/
theorem routed_execution (ρ : Input) (f : Bool → ProbOracleComp publicPort Bool) :
    Quantum.GlobalPort.exec (LG := LG) (B := G)
        (fun _ => ProgrammableRO.Routing.routed false (fun _ => 0) 1 enc addr)
        target relay ∅ (client ρ f) 0 [] =
      (setup 0).init.eval.bind fun g =>
        let σ := zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty))
        ((outcome (evolve g σ)).bind fun (x, σ') =>
          let g' := after g (x 0)
          ProbOracleComp.runWith (closedHandler joint)
            (Prod.fst <$> bound (f (x 0)) (line false g')) (evolve g' σ')).map Prod.fst := by
  exact (ProgrammableRO.Routing.exec_eq false (fun _ => 0) 1 enc addr target relay ∅
    (client ρ f) 0 []).trans (execution ρ f)

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammingTest.Adaptive
