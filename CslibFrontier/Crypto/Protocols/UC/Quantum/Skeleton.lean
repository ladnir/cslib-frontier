/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (open obligations; not imported by CslibFrontier.lean, to be deleted)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security

/-!
# Open obligations of the quantum UC modules

The modules `Quantum.Device`, `Functionality`, `Execution`, `Embedding` and `Security` are
`sorry`-free. Each of their unproved results is stated there as a `Prop` named in upper camel
case, and proved here, with `sorry`, by the theorem of the same name in lower camel case. This
file collects every `sorry` of the quantum UC development. A proof replaces its theorem here by a
theorem in the module that states the `Prop`; the statements themselves are fixed.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

/-! ### `Device` (T1) -/

theorem qHandler_map : QHandlerMap := by sorry

theorem runWith_relabelDevice : RunWithRelabelDevice := by sorry

theorem runWith_reference : RunWithReference := by sorry

/-! ### `Functionality` (T2) -/

theorem corruptRouter_comp : CorruptRouterComp := by sorry

theorem relabel_comp : RelabelComp := by sorry

/-! ### `Execution` (T3) -/

theorem qexec_classical_hybrid : QexecClassicalHybrid := by sorry

theorem qexec_classical : QexecClassical := by sorry

/-! ### `Embedding` (T4) -/

theorem qexec_onWires : QexecOnWires := by sorry

theorem qexec_pad : QexecPad := by sorry

theorem qexec_onWires_refl : QexecOnWiresRefl := by sorry

theorem qexec_onWires_trans : QexecOnWiresTrans := by sorry

/-! ### `Security` (T5) -/

theorem QEmulatesWithin.refl : QEmulatesWithin.Refl := by sorry

theorem QEmulatesWithin.trans : QEmulatesWithin.Trans := by sorry

theorem QEmulatesWithin.classical_iff : QEmulatesWithin.ClassicalIff := by sorry

end Cslib.Crypto.Protocols.UC.Quantum
