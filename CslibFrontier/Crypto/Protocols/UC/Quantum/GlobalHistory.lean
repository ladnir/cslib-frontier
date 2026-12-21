/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Exact setup replacement in quantum global executions

A setup can record a history or change its state representation without changing any native
execution, provided the state projection commutes with initialization and each transition.
The comparison includes setup calls made by the environment and both linked machines.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-- A state projection preserving the initial law and each activation preserves every run,
including runs on caller wires entangled with a reference. -/
theorem QMachine.RunEq.of_stateMap {ι O : Type} {L S : ι → Type} [Wires O]
    {M N : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S}
    (project : M.State → N.State) (init : N.init.eval = M.init.eval.map project)
    (step : ∀ q s, Prod.map id project <$> (M.handle q).run s =
      (N.handle q).run (project s)) : RunEq M N :=
  fun Z ρ => QMachine.run_eq_of_map M N project init step Z ρ

section Native

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
  {LG : ℕ → ιG → Type} {GSpec : ιG → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LA : ℕ → AdvQ → Type}

/-- Any equivalence of the shared setup at `κ` persists under the whole global wiring, for
arbitrary adaptive programs and initial states of the caller and its reference. -/
theorem qgExecMachine_runEq_of_setup_runEq {κ : ℕ} [Wires (O κ)] {G G' : QGlobalSetup LG GSpec}
    (h : QMachine.RunEq (G κ) (G' κ))
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LA)
    (C : Finset (Fin n)) : QMachine.RunEq (qgExecMachine G π A κ C) (qgExecMachine G' π A κ C) :=
  h.comp (((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
    ((π κ C).routeCorrupt C).shareRight)

/-- An equivalent setup gives the same native global execution for every environment. -/
theorem qgExec_eq_of_setup_runEq [∀ κ, Wires (O κ)] {G G' : QGlobalSetup LG GSpec} {κ : ℕ}
    (h : QMachine.RunEq (G κ) (G' κ))
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LA)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LA)
    (z : List Bool) : qgExec G π A C Z κ z = qgExec G' π A C Z κ z :=
  qgExecMachine_runEq_of_setup_runEq h π A C (Z κ z) (Z.init κ z)

end Native

namespace GlobalPort

open Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- Replacing the setup by an equivalent implementation preserves the authenticated execution.
The same origin-stamping handlers and wire embeddings are used for each call. -/
theorem exec_eq_of_setup_runEq [∀ κ, Wires (O κ)]
    {G G' : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B)} {κ : ℕ}
    (h : QMachine.RunEq (G κ) (G' κ))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA) (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (z : List Bool) : exec G π A C Z κ z = exec G' π A C Z κ z :=
  qgExec_eq_of_setup_runEq h (bindTarget (LG := LG) (B := B) (D := D) π) (routeAccess A) C
    (bindEnv (LG := LG) (B := B) (outside D owner C) Z) z

end GlobalPort

end Cslib.Crypto.Protocols.UC.Quantum
