/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import Lean.Elab.Command

/-! Classical clients can use computational UC and ideal OT independently of quantum execution. -/

open Lean Elab Command in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`CslibFrontier.Crypto.Protocols.UC.Quantum).isPrefixOf name ||
        (`CslibFrontier.Crypto.Protocols.UC.QuantumExecution).isPrefixOf name ||
        (`CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller).isPrefixOf name then
      throwError "classical UC imports the quantum execution dependency {name}"
