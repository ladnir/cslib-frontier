/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages

/-! A scheduler measures its private qubit to release or abort the library's ideal OT.
The receiver's output distribution depends on that measurement even when the qubit is entangled
with the environment or a reference. -/

namespace CslibFrontierTests.Crypto.UCQuantumTransfer
open Cslib Cslib.Crypto.Protocols.UC Cslib.Quantum Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

private abbrev Party := partySpec 2 (OTInput Bool) (OTOutput Bool)
private abbrev Network := netSpec OTBackdoor OTBackdoorReply
private abbrev Control := netSpec Unit Unit
private abbrev idealOT : Machine OracleSpec.empty (Party ⊕ₒ Network) :=
  { (fot Bool).toProtocol 0 ∅ with State := OTState Bool }

private abbrev scheduler : Machine (LocalPort Network) Control where
  State := Unit
  init := pure ()
  handle _ := fun _ => do
    let word ← ProbOracleComp.query (spec := LocalPort Network)
      (.inl (.measure, encUnary 0))
    let cmd : OTBackdoor := if word.headD false then .deliver else .abort
    let _ ← ProbOracleComp.query (spec := LocalPort Network) (.inr cmd)
    return ((), ())

private def transfer (choice : Bool) : ProbOracleComp (LocalPort Party ⊕ₒ Control)
    (Option (OTOutput Bool)) := do
  let _ ← ProbOracleComp.query (spec := LocalPort Party ⊕ₒ Control)
    (.inl (.inr (0, .send ⟨false, true⟩)))
  let _ ← ProbOracleComp.query (spec := LocalPort Party ⊕ₒ Control)
    (.inl (.inr (1, .choose choice)))
  let _ ← ProbOracleComp.query (spec := LocalPort Party ⊕ₒ Control) (.inr ())
  ProbOracleComp.query (spec := LocalPort Party ⊕ₒ Control) (.inl (.inr (1, .query)))

private def ready (b : Bool) : OTState Bool :=
  { senderMsgs := some ⟨false, true⟩, receiverChoice := some b }

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref] {z x y : ℕ}

private theorem envEndpoint (H : (Fin x → Bool) → Fin y → Bool) (q : Fin 2 × OTInput Bool)
    (s : JointRegisters z 1 Ref idealOT.State) :
    separateHandler idealOT H scheduler (.inl (.inr q)) ((), s) =
    (Machine.closeEval ((idealOT.handle (.inl q)).run s.serviceState)).map
      (fun r => (r.1, (), {s with serviceState := r.2})) := by
  rw [separateHandler_direct, environmentPort_endpoint, PMF.map_comp]
  rfl

private theorem advMeasure (H : (Fin x → Bool) → Fin y → Bool)
    (s : JointRegisters z 1 Ref idealOT.State) :
    adversaryPort idealOT H (.inl (.measure, encUnary 0)) s =
    ((JointRegisters.swap s).measure (fun w => w 0)).map
      (fun v => ([v.1], JointRegisters.swap v.2)) :=
  JointRegisters.secondWord_measure H (0 : Fin 1) s

private theorem sender :
    Machine.closeEval ((idealOT.handle (.inl (0, OTInput.send ⟨false, true⟩))).run {}) =
      PMF.pure (none, {senderMsgs := some ⟨false, true⟩}) := by
  simp [idealOT, IdealFunctionality.toProtocol, fot, StateT.run]

private theorem receiver (b : Bool) :
    Machine.closeEval ((idealOT.handle (.inl (1, OTInput.choose b))).run
      {senderMsgs := some ⟨false, true⟩}) = PMF.pure (none, ready b) := by
  simp [idealOT, IdealFunctionality.toProtocol, fot, StateT.run, ready]

private def outcome (b bit : Bool) : Option (OTOutput Bool) :=
  if bit then some (.delivered b) else some .aborted

private theorem release (H : (Fin x → Bool) → Fin y → Bool) (b bit : Bool)
    (t : JointRegisters z 1 Ref idealOT.State) (h : t.serviceState = ready b) :
    (adversaryPort idealOT H (.inr (if [bit].headD false then .deliver else .abort)) t).bind
      (fun r => (separateHandler idealOT H scheduler (.inl (.inr (1, OTInput.query)))
        ((), r.2)).map Prod.fst) = PMF.pure (outcome b bit) := by
  erw [adversaryPort_endpoint idealOT H]
  rw [h, PMF.bind_map]
  simp only [Function.comp_def]
  have hp (s' : JointRegisters z 1 Ref idealOT.State) :=
    envEndpoint H (1, OTInput.query) s'
  simp_rw [hp]
  cases bit <;> cases b <;>
    simp [IdealFunctionality.toProtocol, fot, StateT.run, ready, OTState.receiverOutput,
      OTMessages.select, outcome]

/-- The receiver gets its selected bit exactly on the scheduler's one branch. -/
private theorem transferFrom (H : (Fin x → Bool) → Fin y → Bool) (choice : Bool)
    (s : JointRegisters z 1 Ref idealOT.State) :
    (ProbOracleComp.runWith (separateHandler idealOT H scheduler) (transfer choice)
      ((), {s with serviceState := {}})).map Prod.fst =
      (POVM.basis.measureDensity (JointRegisters.swap s).density
        (JointRegisters.swap s).isDensityMatrix).map fun i =>
        if i.1 0 then some (.delivered choice) else some .aborted := by
  unfold transfer
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  erw [envEndpoint H (0, .send ⟨false, true⟩)]
  rw [sender, PMF.pure_map, PMF.pure_bind]
  erw [envEndpoint H (1, .choose choice)]
  rw [receiver, PMF.pure_map, PMF.pure_bind]
  erw [separateHandler_activate idealOT H scheduler () ()]
  simp only [scheduler, StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  erw [advMeasure H]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.pure_bind]
  rw [DeviceState.measure, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.pure_bindOnSupport]
  let d := POVM.basis.measureDensity (JointRegisters.swap s).density
    (JointRegisters.swap s).isDensityMatrix
  let read := fun p : (Fin 1 → Bool) × (Fin z → Bool) × Ref => p.1 0
  change _ = d.map (outcome choice ∘ read)
  conv_rhs => rw [← PMF.map_comp]
  conv_rhs => rw [← PMF.bind_pure_comp, ← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (d.map read))
  funext bit hb
  apply release H choice bit _ rfl

/-- Starting with the native ideal OT and scheduler initialization gives the same readout law. -/
example (H : (Fin x → Bool) → Fin y → Bool) (choice : Bool)
    (s : JointRegisters z 1 Ref Unit) :
    run idealOT H scheduler (transfer choice) s.density s.isDensityMatrix =
      (POVM.basis.measureDensity (JointRegisters.swap s).density
        (JointRegisters.swap s).isDensityMatrix).map fun i =>
        if i.1 0 then some (.delivered choice) else some .aborted := by
  change (PMF.pure ({} : OTState Bool)).bind _ = _
  rw [PMF.pure_bind]
  change (PMF.pure ()).bind _ = _
  rw [PMF.pure_bind]
  exact transferFrom H choice ⟨s.density, s.isDensityMatrix, {}⟩

end CslibFrontierTests.Crypto.UCQuantumTransfer
