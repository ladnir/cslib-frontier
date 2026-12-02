/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.DeviceLaws
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.FunctionalityLaws
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.ExecutionLaws
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.EmbeddingLaws
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.SecurityLaws

/-!
# Laws of the quantum UC execution

This module collects the proved laws of quantum UC execution. They are:

* device naturality (`qHandler_map`, `runWith_relabelDevice`, `runWith_reference`);
* the router and relabelling laws (`corruptRouter_comp`, `relabel_comp`);
* exact agreement with the classical execution (`qexec_classical`, `qexec_classical_hybrid`);
* the embedding theorem and its corollaries (`qexec_onWires`, `qexec_pad`,
  `qexec_onWires_refl`, `qexec_onWires_trans`);
* reflexivity, transitivity and the classical form of `QEmulatesWithin`.

The last three are stated here without hypotheses. Their proofs in `Proofs/SecurityLaws.lean`
take the embedding or execution law they need as a hypothesis.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.QEmulatesWithin.refl`
* `Cslib.Crypto.Protocols.UC.Quantum.QEmulatesWithin.trans`
* `Cslib.Crypto.Protocols.UC.Quantum.QEmulatesWithin.classical_iff`
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

/-- Every protocol quantum-emulates itself with error `0`. -/
theorem QEmulatesWithin.refl : QEmulatesWithin.Refl :=
  QEmulatesWithin.refl_of qexec_pad

/-- Quantum emulation composes, with errors adding. -/
theorem QEmulatesWithin.trans : QEmulatesWithin.Trans :=
  QEmulatesWithin.trans_of qexec_onWires_refl

/-- Restricted to classical participants and the trivial quantum state, `QEmulatesWithin` is
cslib's `EmulatesWithin`. -/
theorem QEmulatesWithin.classical_iff : QEmulatesWithin.ClassicalIff :=
  QEmulatesWithin.classical_iff_of qexec_classical

end Cslib.Crypto.Protocols.UC.Quantum
