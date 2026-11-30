/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.SharedOracle
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-! The honest endpoint reads two addresses of the same Boolean oracle that both controllers
query coherently. A Hadamard pair straddles the endpoint call and tests the survival of phase. -/

public section

namespace CslibFrontierTests.Crypto.UCQuantumRouting

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages
open scoped Kronecker

abbrev W := Fin 2 → Bool
abbrev Bits := Fin 1 → Bool
abbrev Table := Bits → Bits
def wires (addr value : Bool) : W := ![addr, value]

noncomputable def basis (z a : W) : JointRegisters 2 2 Unit Unit :=
  ⟨pureState (ket (z, a, ())), isDensityMatrix_pureState (norm_ket _), ()⟩

private theorem swap_basis (z a : W) : (basis z a).swap = basis a z := by
  apply DeviceState.ext
  · ext ⟨i, j, _⟩ ⟨k, l, _⟩
    rw [JointRegisters.swap_density_apply]
    simp only [basis, pureState_apply, ket_apply, Prod.mk.injEq, and_true]
    grind
  · simp [basis]

private theorem read_basis (z a : W) (i : Fin 2) :
    (basis z a).measure (fun w => w i) = PMF.pure (z i, basis z a) := by
  apply DeviceState.measure_eq_pure_of_branch
  ext ⟨u,v,_⟩ ⟨w,r,_⟩
  rw [classicalDensityBranch_apply]
  simp only [basis, pureState_apply, ket_apply, Function.comp_apply, Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

abbrev gateHad : PhaseGateCode := (false, true, 0, [])

private theorem had_twice (H : Table) (s : JointRegisters 2 2 Unit Unit) :
    (s.instruction H (.gate gateHad)).instruction H (.gate gateHad) = s := by
  let placement : Fin 1 ↪ Fin 2 := ⟨![0], fun i j _ => Subsingleton.elim i j⟩
  let h : PlacedGate 2 := ⟨1, Gate.hadamard, placement⟩
  have decode : (OracleGateCode.gate gateHad).toPlacedGate? 2 H = some h := by
    simp [OracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, h,
      placement]
  simp only [DeviceState.instruction_apply, decode]
  rw [← DeviceState.evolve_mul]
  have square : h.matrix * h.matrix = 1 := by
    change place placement Gate.hadamard * place placement Gate.hadamard = 1
    rw [← map_mul, Gate.hadamard_mul_self, map_one]
  rw [square, DeviceState.evolve_one]

private theorem query_basis (H : Table) (addr value : Bool) (a : W) :
    (basis (wires addr value) a).instruction H .query =
      basis (wires addr (value ^^ H (fun _ => addr) 0)) a := by
  let A : Fin (1 + 1) ↪ Fin 2 := Fin.castLEEmb (by decide)
  let x : Bits := fun _ => addr
  let y : Bits := fun _ => value
  let w : {j // ¬∃ i, A i = j} → Bool := fun j => False.elim (j.property ⟨j.val, rfl⟩)
  have combine (r : Bits) : (queryRegisters A).symm (x, r, w) = wires addr (r 0) := by
    funext i
    fin_cases i
    · exact queryRegisters_symm_query A x r w 0
    · exact queryRegisters_symm_response A x r w 0
  have q := xorQuery_eval_ket H A x y w
  rw [combine, combine] at q
  have placed : OracleGateCode.query.toPlacedGate? 2 H = some (xorQuery H A) := by
    simp [OracleGateCode.toPlacedGate?, A]
  rw [DeviceState.instruction_apply, placed]
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    change densityConj _ (pureState (ket (_, (a, ())))) = pureState (ket (_, (a, ())))
    rw [← prodState_ket, densityConj_kronecker_pureState]
    rw [← prodState_ket (wires addr (value ^^ H (fun _ => addr) 0)) (a, ())]
    exact congrArg (fun ψ => pureState (prodState ψ (ket (a, ())))) q
  · simp [basis]

abbrev Msg : Unit → Type := fun _ => List Bool
abbrev Control : Bool → Type := fun _ => List Bool

abbrev service : Machine (SharedOracle.Lookup 1 1) (Msg ⊕ₒ Msg) where
  State := Unit
  init := pure ()
  handle
    | .inl () => fun _ => pure ([], ())
    | .inr () => fun _ => do
      let v₀ ← ProbOracleComp.query (spec := SharedOracle.Lookup 1 1) (fun _ => false)
      let v₁ ← ProbOracleComp.query (spec := SharedOracle.Lookup 1 1) (fun _ => true)
      return ([v₀ 0, v₁ 0], ())

/-- A ping returns the service's reply. An oracle request reads the actor's response wire. -/
abbrev actor : Machine (LocalPort Msg) Control where
  State := Unit
  init := pure ()
  handle cmd := fun _ => do
    if cmd then
      let _ ← ProbOracleComp.query (spec := LocalPort Msg) (.inl (.query, []))
      let val ← ProbOracleComp.query (spec := LocalPort Msg) (.inl (.measure, encUnary 1))
      return (val, ())
    else
      let ack ← ProbOracleComp.query (spec := LocalPort Msg) (.inr ())
      return (ack, ())

abbrev EnvSpec := LocalPort Msg ⊕ₒ Control

def caller : ProbOracleComp EnvSpec (List Bool × List Bool × List Bool × List Bool) := do
  let _ ← ProbOracleComp.query (spec := EnvSpec) (.inl (.inl (.gate, encPhaseGateCode gateHad)))
  let ack ← ProbOracleComp.query (spec := EnvSpec) (.inr false)
  let _ ← ProbOracleComp.query (spec := EnvSpec) (.inl (.inl (.gate, encPhaseGateCode gateHad)))
  let phase ← ProbOracleComp.query (spec := EnvSpec) (.inl (.inl (.measure, encUnary 0)))
  let _ ← ProbOracleComp.query (spec := EnvSpec) (.inl (.inl (.query, [])))
  let first ← ProbOracleComp.query (spec := EnvSpec) (.inl (.inl (.measure, encUnary 1)))
  let second ← ProbOracleComp.query (spec := EnvSpec) (.inr true)
  return (ack, phase, first, second)

private abbrev closedService (H : Table) : Machine OracleSpec.empty (Msg ⊕ₒ Msg) where
  State := Unit
  init := service.init
  handle := (SharedOracle.withTable service H).handle

private noncomputable abbrev step (H : Table) :=
  separateHandler (z := 2) (a := 2) (Ref := Unit) (closedService H) H actor

private theorem had_step (H : Table) (s : JointRegisters 2 2 Unit Unit) :
    step H (.inl (.inl (.gate, encPhaseGateCode gateHad))) ((), s) =
      PMF.pure ([], (), s.instruction H (.gate gateHad)) := by
  unfold step
  erw [separateHandler_direct (closedService H) H actor _ (), environmentPort_device,
    JointRegisters.firstWord_gate, PMF.pure_map]

private theorem ping_step (H : Table) (s : JointRegisters 2 2 Unit Unit) :
    step H (.inr false) ((), s) =
      PMF.pure ([H (fun _ => false) 0, H (fun _ => true) 0], (), s) := by
  unfold step
  erw [separateHandler_activate (closedService H) H actor _ ()]
  simp only [actor, StateT.run, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, adversaryPort_endpoint,
    closedService]
  erw [SharedOracle.withTable_handle service H (.inr ()) s.serviceState]
  simp only [service, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]

private theorem measure_step (H : Table) (z a : W) (i : Fin 2) :
    step H (.inl (.inl (.measure, encUnary i.val))) ((), basis z a) =
      PMF.pure ([z i], (), basis z a) := by
  unfold step
  erw [separateHandler_direct (closedService H) H actor _ (), environmentPort_device,
    JointRegisters.firstWord_measure, read_basis,
    PMF.pure_map, PMF.pure_map]

private theorem first_query (H : Table) (a : W) :
    step H (.inl (.inl (.query, []))) ((), basis (wires false false) a) =
      PMF.pure ([], (), basis (wires false (H (fun _ => false) 0)) a) := by
  unfold step
  erw [separateHandler_direct (closedService H) H actor _ (), environmentPort_device,
    JointRegisters.firstWord_query, query_basis,
    PMF.pure_map, Bool.false_xor]

private theorem second_read (H : Table) (z : W) :
    step H (.inr true) ((), basis z (wires true false)) =
      PMF.pure ([H (fun _ => true) 0], (), basis z (wires true (H (fun _ => true) 0))) := by
  unfold step
  erw [separateHandler_activate (closedService H) H actor _ ()]
  simp only [actor, StateT.run, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, adversaryPort_device,
    JointRegisters.secondWord_query, swap_basis, query_basis, Bool.false_xor, PMF.pure_bind]
  erw [JointRegisters.secondWord_measure H (1 : Fin 2)]
  simp only [swap_basis, read_basis, PMF.pure_map, PMF.pure_bind]
  rfl

/-- The Hadamard readout remains zero after an adversary activation and an endpoint call.
Both coherent reads match the honest endpoint's two classical lookups. -/
theorem phase_and_shared_table (H : Table) :
    let initial := basis (wires false false) (wires true false)
    SharedOracle.runFixed (z := 0) (a := 0) H service actor caller initial =
      PMF.pure ([H (fun _ => false) 0, H (fun _ => true) 0], [false],
        [H (fun _ => false) 0], [H (fun _ => true) 0]) := by
  change (PMF.pure ()).bind _ = _
  erw [PMF.pure_bind]
  change (PMF.pure ()).bind _ = _
  erw [PMF.pure_bind]
  change (ProbOracleComp.runWith (step H) caller
    ((), basis (wires false false) (wires true false))).map Prod.fst = _
  simp only [caller, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  erw [had_step H _]
  rw [PMF.pure_bind]
  erw [ping_step H _]
  rw [PMF.pure_bind]
  erw [had_step H _]
  rw [PMF.pure_bind, had_twice]
  erw [measure_step H _ _ (0 : Fin 2)]
  rw [PMF.pure_bind, first_query, PMF.pure_bind]
  erw [measure_step H _ _ (1 : Fin 2)]
  rw [PMF.pure_bind, second_read, PMF.pure_bind, PMF.pure_map]
  rfl

/-- Under uniform sampling all three views have the joint law of a single Boolean table. -/
theorem sampled_three_way_agreement :
    SharedOracle.runRandom (z := 0) (a := 0) service actor caller
        (basis (wires false false) (wires true false)) =
      (Probability.PMF.uniformOfFintype Table).map (fun H =>
        ([H (fun _ => false) 0, H (fun _ => true) 0], [false],
          [H (fun _ => false) 0], [H (fun _ => true) 0])) := by
  unfold SharedOracle.runRandom
  simp_rw [phase_and_shared_table]
  rfl

end CslibFrontierTests.Crypto.UCQuantumRouting
