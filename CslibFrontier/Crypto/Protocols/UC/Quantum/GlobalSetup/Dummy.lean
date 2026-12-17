/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Attach
public import CslibFrontier.Crypto.Protocols.UC.Quantum.DummyAdversary

/-!
# Dummy adversary for an authenticated shared setup

The environment can run the adversary internally because its view includes every origin
available to that adversary. Direct requests retain their origin and their wire embedding.
Both executions use the same absorbed environment, including its initial quantum state.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- The routed adversary, passing party and direct setup queries through. -/
abbrev outer (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n)) (κ : ℕ) :=
  ((routeAccess A) κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)

/-- The stamped and corruption-routed endpoint, with direct setup calls passed to its imports. -/
abbrev front
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (C : Finset (Fin n)) (κ : ℕ) :=
  (((bindTarget (D := D) (LG := LG) (B := B) π) κ C).routeCorrupt C).shareRight

section Absorb

variable (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)

/-- Give the absorbed adversary the same origins through the environment's broader view. -/
abbrev scopedOuter (C : Finset (Fin n)) (κ : ℕ) :=
  (Ambient.bind (Inside (outside D owner C) B) (Inside (outside D owner C) (LG κ))
    (Ambient.widen D owner C) (A.machine κ C)).gLiftAdversary
      (LP := LP κ) (In := In) (Out := Out)

/-- The joint caller, carrying its setup origins as members of the original outside scope. -/
@[expose] def scopedJoint (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) :
    QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP
      (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg κ := Z.Reg κ ⊕ A.Reg κ
  prog κ z := ((scopedOuter A C κ).host (Z.Reg κ)).link (Z κ z)
  init κ z := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))

/-- Absorbing before stamping gives the same program as stamping independently before
absorption. This preserves direct foreign writes with arbitrary adaptive continuations. -/
theorem bindEnv_scopedJoint (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    bindEnv (LG := LG) (B := B) (outside D owner C) (scopedJoint A C Z) κ z =
      ((outer A C κ).host (Z.Reg κ)).link
        (bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) := by
  have h := Ambient.authenticated (LP := LP κ) (Out := Out) B (LG κ) (A.machine κ C) (Z κ z)
  have ha : Ambient.bind (Stamped I B) (Stamped I (LG κ)) (install (access D owner C))
      (A.machine κ C) = (routeAccess A) κ C := by
    refine congrArg (QMachine.mk (A.machine κ C).State (A.machine κ C).init)
      (funext fun q => funext fun s => ?_)
    rw [Ambient.stamp_eq]
    rfl
  rw [ha] at h
  exact h.symm

end Absorb

/-- Forward the routed network on its original wires. The dummy has no setup behavior of its own. -/
@[expose] def dummy (D : Set I) (owner : I → Option (Fin n)) (LG : ℕ → Q → Type) (B : Q → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NQ → Type) :
    ScopedAdv n D owner In Out NQ NR (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      LG B LP LN (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg _ := Empty
  machine κ C := {
    State := Unit
    init := pure ()
    handle q := StateT.lift (ProbOracleComp.query (spec := QPorts
      (Empty ⊕ Sum.elim (LP κ) (LN κ) q)
      (Sum.elim (Sum.elim (LP κ) (LN κ)) (Inside (access D owner C) (LG κ)))
      (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Inside (access D owner C) B))
      (.inr ⟨.inl q, Function.Embedding.inr⟩)) }

/-- Stamping the dummy gives the forwarder on the entire authenticated interface. -/
theorem outer_dummy (κ : ℕ) (C : Finset (Fin n)) :
    outer (dummy D owner LG B LP LN (Out := Out) (NR := NR)) C κ =
      QMachine.forward (Sum.elim (Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ))) (Stamped I (LG κ)))
        (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Stamped I B) := by
  refine congrArg (QMachine.mk Unit (pure ())) (funext fun q => ?_)
  funext s
  rcases q with (p | j) | g
  · rfl
  · simp only [dummy, routeAccess, StateT.run, StateT.lift]
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rfl
  · rfl

/-- The native real dummy exposes precisely the routed endpoint and the same live setup. -/
theorem exec_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B)
      LP (fun κ => Sum.elim (LP κ) (LN κ))) (κ : ℕ) (z : List Bool) :
    exec G π (dummy D owner LG B LP LN) C Z κ z =
      ((front π C κ).comp (G κ)).run
        (bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) (Z.init κ z) := by
  let Y := bindEnv (LG := LG) (B := B) (outside D owner C) Z
  change (((outer (dummy D owner LG B LP LN) C κ).comp (front π C κ)).comp (G κ)).run
    (Y κ z) (Y.init κ z) = _
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  rw [outer_dummy]
  exact QMachine.forward_run _ _ _

/-- Real native execution with an arbitrary scoped adversary equals native execution with the
forwarding adversary against the linked outside caller. -/
theorem exec_eq_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (κ : ℕ) (z : List Bool) :
    exec G π A C Z κ z =
      exec G π (dummy D owner LG B LP LN) C (scopedJoint A C Z) κ z := by
  rw [exec_dummy, bindEnv_scopedJoint A C Z]
  change (((outer A C κ).comp (front π C κ)).comp (G κ)).run _ _ = _
  exact (QMachine.run_comp_assoc _ _ _ _ _).trans (QMachine.run_comp _ _ _ _)

section Attach

variable {IQ IR : Type} {LI : ℕ → IQ → Type}

variable (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))

/-- Running the attached simulator natively gives the core simulator's native experiment against
the same scoped joint caller used by the real execution. -/
theorem exec_compSim [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    exec G φ (compSim A S) C Z κ z =
      exec G φ S C (scopedJoint A C Z) κ z := by
  unfold exec qgExec qgExecMachine
  let Y := bindEnv (LG := LG) (B := B) (outside D owner C) Z
  change (((outer (compSim A S) C κ).comp (front φ C κ)).comp (G κ)).run (Y κ z) (Y.init κ z) = _
  have hf : outer (compSim A S) C κ = (outer A C κ).comp (outer S C κ) := by
    unfold outer
    rw [routeAccess_compSim]
    exact QMachine.gLiftAdversary_comp ((routeAccess A) κ C) ((routeAccess S) κ C)
  rw [hf, bindEnv_scopedJoint]
  let J := (front φ C κ).comp (G κ)
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  refine (QMachine.run_comp_assoc (outer A C κ) (outer S C κ) J _ _).trans ?_
  exact (QMachine.run_comp _ _ _ _).trans
    (QMachine.run_comp_assoc (outer S C κ) (front φ C κ) (G κ) _ _).symm

/-- Attaching the forwarding adversary preserves the core simulator's execution. -/
theorem exec_compSim_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B)
      LP (fun κ => Sum.elim (LP κ) (LN κ))) (κ : ℕ) (z : List Bool) :
    exec G φ (compSim (dummy D owner LG B LP LN) S) C Z κ z = exec G φ S C Z κ z := by
  let Y := bindEnv (LG := LG) (B := B) (outside D owner C) Z
  let A := dummy D owner LG B LP LN (Out := Out) (NR := NR)
  change (((outer (compSim A S) C κ).comp (front φ C κ)).comp (G κ)).run (Y κ z) (Y.init κ z) = _
  have hf : outer (compSim A S) C κ = (outer A C κ).comp (outer S C κ) := by
    unfold outer
    rw [routeAccess_compSim]
    exact QMachine.gLiftAdversary_comp ((routeAccess A) κ C) ((routeAccess S) κ C)
  rw [hf]
  let J := (front φ C κ).comp (G κ)
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  refine (QMachine.run_comp_assoc (outer A C κ) (outer S C κ) J _ _).trans ?_
  unfold A
  rw [outer_dummy]
  exact (QMachine.forward_run _ _ _).trans
    (QMachine.run_comp_assoc (outer S C κ) (front φ C κ) (G κ) _ _).symm

end Attach

/-- The two native experiments for an arbitrary adversary are the real dummy and core simulator
experiments for one scoped caller. The caller carries exactly the environment's original advice,
with the adversary's private wires appended at zero. The attached simulator is fixed before the
environment, its input, and its advice. -/
theorem exec_pair_eq_dummy {IQ IR : Type} {OI : ℕ → Type} {LI : ℕ → IQ → Type}
    [∀ κ, Wires (O κ)] [∀ κ, Wires (OI κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) OI LP LI)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (S : ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
      (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (κ : ℕ) (z : List Bool) :
    (exec G π A C Z κ z,
      exec G φ (compSim A S) C Z κ z) =
    (exec G π (dummy D owner LG B LP LN) C (scopedJoint A C Z) κ z,
      exec G φ S C (scopedJoint A C Z) κ z) :=
  Prod.ext (exec_eq_dummy G π A C Z κ z) (exec_compSim A S G φ C Z κ z)

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
