/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages

/-! A scheduler measures its private qubit to release or abort the library's ideal OT.
The receiver's output distribution depends on that measurement even when the qubit is entangled
with the environment or a reference. -/

set_option linter.privateModule false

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
      (fun v => ([v.1], JointRegisters.swap v.2)) := by
  rw [adversaryPort_device]
  exact JointRegisters.secondWord_measure H (0 : Fin 1) s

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

private theorem readout_congr {S T : Type} (s : JointRegisters z 1 Ref S)
    (t : JointRegisters z 1 Ref T) (h : s.density = t.density) :
    POVM.basis.measureDensity (JointRegisters.swap s).density
      (JointRegisters.swap s).isDensityMatrix =
      POVM.basis.measureDensity (JointRegisters.swap t).density
        (JointRegisters.swap t).isDensityMatrix := by
  have hd : (JointRegisters.swap s).density = (JointRegisters.swap t).density := by
    ext ⟨a, z, r⟩ ⟨b, w, e⟩
    simp only [JointRegisters.swap_density_apply, h]
  ext i
  simp only [POVM.measureDensity_apply, hd]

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
  let t : JointRegisters z 1 Ref idealOT.State := { s with serviceState := ready choice }
  let measure := (JointRegisters.swap t).measure (fun w => w (0 : Fin 1))
  trans measure.map (fun p => outcome choice p.1)
  · rw [← PMF.bind_pure_comp]
    conv_lhs => rw [← PMF.bindOnSupport_eq_bind]
    conv_rhs => rw [← PMF.bindOnSupport_eq_bind]
    apply congrArg measure.bindOnSupport
    funext result hr
    apply release H choice result.1
    have hs : ([result.1], JointRegisters.swap result.2) ∈
        (JointRegisters.secondWord H (.measure, encUnary 0) t).support := by
      erw [JointRegisters.secondWord_measure H (0 : Fin 1) t]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨result, hr, rfl⟩
    exact JointRegisters.secondWord_serviceState H _ t _ _ hs
  · change measure.map (outcome choice ∘ Prod.fst) = _
    rw [← PMF.map_comp, DeviceState.measure_map_fst, PMF.map_comp, readout_congr t s rfl]
    rfl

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
  let t : JointRegisters z 1 Ref idealOT.State := ⟨s.density, s.isDensityMatrix, {}⟩
  rw [← readout_congr t s rfl]
  exact transferFrom H choice t

end CslibFrontierTests.Crypto.UCQuantumTransfer
