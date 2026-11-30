/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Reference

/-!
# Two local quantum registers

Each of two controllers can act on its own register. They may share entanglement with each other
and with an external reference. One density matrix records all three registers. Changing their
index order lets each controller use the native gate, coherent query and measurement semantics.
The classical state belongs to the surrounding service.

The reference readout laws average over the reply to a local command. An individual measurement
outcome can change the conditional state of the other controller.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder

/-- A shared density matrix in first-controller, second-controller, reference order. -/
abbrev JointRegisters (z a : ℕ) (Ref State : Type) [Fintype Ref] :=
  DeviceState z ((Fin a → Bool) × Ref) State

namespace JointRegisters

variable {z a u v : ℕ} {Ref State : Type} [Fintype Ref]

/-- Exchange the two controller indices and keep the reference index. -/
private def swapIndex (X Y R : Type) : X × Y × R ≃ Y × X × R where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- View the second controller as active by permuting the indices of the same joint state. -/
def swap (s : JointRegisters z a Ref State) : JointRegisters a z Ref State where
  density := s.density.submatrix (swapIndex _ _ _) (swapIndex _ _ _)
  isDensityMatrix :=
    ⟨s.isDensityMatrix.posSemidef.submatrix _, by
      exact ((swapIndex _ _ _).sum_comp (fun p => s.density p p)).trans
        s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

/-- Every matrix coefficient survives the change of active controller, including off-diagonals. -/
@[simp] theorem swap_density_apply (s : JointRegisters z a Ref State)
    (a₁ a₂ : Fin a → Bool) (z₁ z₂ : Fin z → Bool) (r₁ r₂ : Ref) :
    (swap s).density (a₁, z₁, r₁) (a₂, z₂, r₂) = s.density (z₁, a₁, r₁) (z₂, a₂, r₂) :=
  by simp [swap, swapIndex, Matrix.submatrix]

@[simp] theorem swap_serviceState (s : JointRegisters z a Ref State) :
    (swap s).serviceState = s.serviceState := by simp [swap]

@[simp] theorem swap_swap (s : JointRegisters z a Ref State) : swap (swap s) = s :=
  DeviceState.ext rfl rfl

variable [DecidableEq Ref]

/-- Interpret a device word with the first controller active. Its reference is the entire
second register together with the external reference. -/
@[expose] noncomputable def firstWord (H : (Fin u → Bool) → Fin v → Bool)
    (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) : PMF (List Bool × JointRegisters z a Ref State) :=
  deviceWordHandler H
    (fun (q : Empty × List Bool) (_ : State) => (q.1.elim : PMF ((Fin 0 → Bool) × State)))
    (.inl q.1, q.2) s

/-- Interpret a device word with the second controller active, returning every conditional state
in the original register order. -/
@[expose] noncomputable def secondWord (H : (Fin u → Bool) → Fin v → Bool)
    (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) : PMF (List Bool × JointRegisters z a Ref State) :=
  (firstWord H q (swap s)).map (fun p => (p.1, swap p.2))

/-- A canonical gate word runs the native instruction on the first register. -/
theorem firstWord_gate (H : (Fin u → Bool) → Fin v → Bool) (code : PhaseGateCode)
    (s : JointRegisters z a Ref State) :
    firstWord H (.gate, encPhaseGateCode code) s = PMF.pure ([], s.instruction H (.gate code)) := by
  change deviceWordHandler H _ (DeviceRequest.encode (.gate code : DeviceRequest z Empty)) s = _
  rw [deviceWordHandler_encode, deviceHandler_gate]

/-- A canonical gate word runs on the second register and returns to the original register order. -/
theorem secondWord_gate (H : (Fin u → Bool) → Fin v → Bool) (code : PhaseGateCode)
    (s : JointRegisters z a Ref State) :
    secondWord H (.gate, encPhaseGateCode code) s =
      PMF.pure ([], swap ((swap s).instruction H (.gate code))) := by
  rw [secondWord, firstWord_gate, PMF.pure_map]

/-- A coherent query uses the supplied function on the first register. -/
theorem firstWord_query (H : (Fin u → Bool) → Fin v → Bool) (s : JointRegisters z a Ref State) :
    firstWord H (.query, []) s = PMF.pure ([], s.instruction H .query) := by
  change deviceWordHandler H _ (DeviceRequest.encode (.query : DeviceRequest z Empty)) s = _
  rw [deviceWordHandler_encode, deviceHandler_query]

/-- A coherent query uses the same function on the second register. -/
theorem secondWord_query (H : (Fin u → Bool) → Fin v → Bool) (s : JointRegisters z a Ref State) :
    secondWord H (.query, []) s = PMF.pure ([], swap ((swap s).instruction H .query)) := by
  rw [secondWord, firstWord_query, PMF.pure_map]

theorem firstWord_measure (H : (Fin u → Bool) → Fin v → Bool) (wire : Fin z)
    (s : JointRegisters z a Ref State) :
    firstWord H (.measure, Turing.MultiTapeTM.encUnary wire.val) s =
      (s.measure (fun x => x wire)).map (fun p => ([p.1], p.2)) := by
  change deviceWordHandler H _ (DeviceRequest.encode (.measure wire : DeviceRequest z Empty)) s = _
  rw [deviceWordHandler_encode, deviceHandler_measure]

theorem secondWord_measure (H : (Fin u → Bool) → Fin v → Bool) (wire : Fin a)
    (s : JointRegisters z a Ref State) :
    secondWord H (.measure, Turing.MultiTapeTM.encUnary wire.val) s =
      ((swap s).measure (fun x => x wire)).map (fun p => ([p.1], swap p.2)) := by
  rw [secondWord, firstWord_measure, PMF.map_comp]
  rfl

/-- A word rejected by the first device's decoder returns an empty reply and preserves the state. -/
theorem firstWord_of_invalid (H : (Fin u → Bool) → Fin v → Bool) (q : DeviceOperation × List Bool)
    (h : (DeviceRequest.codec z Empty).decodeQuery (.inl q.1, q.2) = none)
    (s : JointRegisters z a Ref State) :
    firstWord H q s = PMF.pure ([], s) :=
  deviceWordHandler_of_invalid H _ _ h s

/-- A word rejected at the second register's width also leaves the entire state intact. -/
theorem secondWord_of_invalid (H : (Fin u → Bool) → Fin v → Bool) (q : DeviceOperation × List Bool)
    (h : (DeviceRequest.codec a Empty).decodeQuery (.inl q.1, q.2) = none)
    (s : JointRegisters z a Ref State) :
    secondWord H q s = PMF.pure ([], s) := by
  simp only [secondWord, firstWord_of_invalid H q h, PMF.pure_map, swap_swap]

private theorem instruction_preserves_state (H : (Fin u → Bool) → Fin v → Bool)
    (code : OracleGateCode) (s : JointRegisters z a Ref State) :
    (s.instruction H code).serviceState = s.serviceState := by
  rw [DeviceState.instruction_apply]
  split <;> simp

private theorem measure_preserves_state (wire : Fin z) (s : JointRegisters z a Ref State)
    (bit : Bool) (t : JointRegisters z a Ref State)
    (ht : (bit, t) ∈ (s.measure (fun x => x wire)).support) :
    t.serviceState = s.serviceState := by
  let obs : Bool × JointRegisters z a Ref State → State := fun p => p.2.serviceState
  have hmap : (s.measure (fun x => x wire)).map obs = PMF.pure s.serviceState := by
    rw [← PMF.bind_pure_comp]
    exact (DeviceState.measure_bind (fun x => x wire) s (fun _ t => PMF.pure t.serviceState)).trans
      ((PMF.bindOnSupport_eq_bind _ (fun _ => PMF.pure s.serviceState)).trans (PMF.bind_const _ _))
  have hm := (PMF.mem_support_map_iff obs _ t.serviceState).mpr ⟨(bit, t), ht, rfl⟩
  simpa only [hmap, PMF.mem_support_pure_iff] using hm

/-- Every supported first-register reply retains the endpoint's private classical state. -/
theorem firstWord_serviceState (H : (Fin u → Bool) → Fin v → Bool)
    (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) (reply : List Bool) (t : JointRegisters z a Ref State)
    (ht : (reply, t) ∈ (firstWord H q s).support) : t.serviceState = s.serviceState := by
  cases h : (DeviceRequest.codec z Empty).decodeQuery (.inl q.1, q.2) with
  | none =>
    rw [firstWord_of_invalid H q h s, PMF.mem_support_pure_iff] at ht
    exact congrArg (fun p => p.2.serviceState) ht
  | some r =>
    have he := ((DeviceRequest.codec z Empty).decodeQuery_eq_some_iff _ _).mp h
    rw [DeviceRequest.codec_encodeQuery] at he
    rw [firstWord, ← he, deviceWordHandler_encode] at ht
    cases r with
    | gate code =>
      rw [deviceHandler_gate, PMF.mem_support_pure_iff] at ht
      exact (congrArg (fun v => v.2.serviceState) ht).trans (instruction_preserves_state H _ s)
    | query =>
      rw [deviceHandler_query, PMF.mem_support_pure_iff] at ht
      exact (congrArg (fun v => v.2.serviceState) ht).trans (instruction_preserves_state H _ s)
    | measure wire =>
      rw [deviceHandler_measure] at ht
      obtain ⟨⟨b, t'⟩, h', hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      cases hpair
      exact measure_preserves_state wire s b t' h'
    | service op _ => exact op.elim

/-- Every supported second-register reply retains the same endpoint state. -/
theorem secondWord_serviceState (H : (Fin u → Bool) → Fin v → Bool)
    (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) (reply : List Bool) (t : JointRegisters z a Ref State)
    (ht : (reply, t) ∈ (secondWord H q s).support) : t.serviceState = s.serviceState := by
  rw [secondWord] at ht
  obtain ⟨⟨word, t'⟩, h', hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  cases hpair
  simpa only [swap_serviceState] using firstWord_serviceState H q (swap s) word t' h'

/-- A word sent to the first controller preserves every averaged joint readout of the second
controller's register and the external reference, including malformed words. -/
theorem firstWord_referenceMeasure {B : Type} [Fintype B] (M : POVM B ((Fin a → Bool) × Ref))
    (H : (Fin u → Bool) → Fin v → Bool) (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) :
    (firstWord H q s).bind (fun p => p.2.referenceMeasure M) = s.referenceMeasure M :=
  deviceWordHandler_referenceMeasure _ _ _ _ _

/-- The analogous law for the second controller protects the first register and the reference.
It allows conditional correlations with the reported reply. -/
theorem secondWord_referenceMeasure {B : Type} [Fintype B] (M : POVM B ((Fin z → Bool) × Ref))
    (H : (Fin u → Bool) → Fin v → Bool) (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) :
    (secondWord H q s).bind (fun p => (swap p.2).referenceMeasure M) =
      (swap s).referenceMeasure M := by
  simp only [secondWord, PMF.bind_map, Function.comp_def, swap_swap]
  exact firstWord_referenceMeasure M H q (swap s)

end JointRegisters

end Cslib.Crypto.Protocols.UC.Quantum
