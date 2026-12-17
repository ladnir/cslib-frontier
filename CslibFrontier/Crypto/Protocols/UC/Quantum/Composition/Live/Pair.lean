/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Context

/-!
# The two initialized laws with one shared setup
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

variable [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]

theorem real (hd : Disjoint D E) (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    GlobalPort.exec G (deploy ρ π) (dummy (D ∪ E) owner LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))) C Z k z =
    GlobalPort.exec G π (dummy D owner LG B LS L₁) C (context hd ρ C Z) k z := by
  rw [exec_dummy, exec_dummy, bind_context, front_deploy]
  exact (QMachine.run_comp_assoc _ _ _ _ _).trans (QMachine.run_comp _ _ _ _)

theorem ideal (hd : Disjoint D E) (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂)
    (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    GlobalPort.exec G (deploy ρ φ) (lifted E LP LN Out NetR S) C Z k z =
    GlobalPort.exec G φ S C (context hd ρ C Z) k z := by
  let Y := GlobalPort.bindEnv (LG := LG) (B := B) (outside (D ∪ E) owner C) Z
  let T := GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) (context hd ρ C Z)
  have hs : GlobalPort.routeAccess S k C =
      Ambient.bind (Stamped I B) (Stamped I (LG k)) (install (access D owner C))
        (S.machine k C) := by
    refine congrArg (QMachine.mk (S.machine k C).State (S.machine k C).init)
      (funext fun q => funext fun s => ?_)
    rw [Ambient.stamp_eq]
    rfl
  change (((outer (lifted E LP LN Out NetR S) C k).comp (front (deploy ρ φ) C k)).comp
    (G k)).run (Y k z) (Z.init k z) =
    (((outer S C k).comp (front φ C k)).comp (G k)).run (T k z) ((context hd ρ C Z).init k z)
  unfold T outer
  rw [access_lifted, front_deploy, hs, bind_context]
  erw [QMachine.run_comp_assoc, QMachine.run_comp, QMachine.run_comp_assoc,
    ← QMachine.run_comp, ← QMachine.run_comp_assoc]
  refine (slide_run (f := inside E) (g := install (access D owner C))
    (LG := Stamped I (LG k)) (B := Stamped I B) C (ρ k C) (S.machine k C)
    ((front φ C k).comp (G k)) (Y k z) (Z.init k z)).trans ?_
  erw [QMachine.run_comp_assoc, QMachine.run_comp]
  exact (run_comp_assoc _ _ _ _ _).symm

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- Both worlds use the same context, with the original caller's register and advice. -/
theorem pair (hd : Disjoint D E) (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂)
    (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (A : ScopedAdv n (D ∪ E) owner In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AQ AR LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP LA)
    (k : ℕ) (z : List Bool) :
    (GlobalPort.exec G (deploy ρ π) A C Z k z,
      GlobalPort.exec G (deploy ρ φ) (GlobalPort.compSim A (lifted E LP LN Out NetR S)) C Z k z) =
    (GlobalPort.exec G π (dummy D owner LG B LS L₁) C (context hd ρ C (scopedJoint A C Z)) k z,
      GlobalPort.exec G φ S C (context hd ρ C (scopedJoint A C Z)) k z) := by
  rw [exec_pair_eq_dummy]
  exact Prod.ext (real hd G ρ π C _ k z) (ideal hd G ρ φ S C _ k z)

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
