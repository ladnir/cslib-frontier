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
noncomputable def firstWord (H : (Fin u → Bool) → Fin v → Bool) (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) : PMF (List Bool × JointRegisters z a Ref State) :=
  deviceWordHandler H
    (fun (q : Empty × List Bool) (_ : State) => (q.1.elim : PMF ((Fin 0 → Bool) × State)))
    (.inl q.1, q.2) s

/-- Interpret a device word with the second controller active, returning every conditional state
in the original register order. -/
noncomputable def secondWord (H : (Fin u → Bool) → Fin v → Bool) (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref State) : PMF (List Bool × JointRegisters z a Ref State) :=
  (firstWord H q (swap s)).map (fun p => (p.1, swap p.2))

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
