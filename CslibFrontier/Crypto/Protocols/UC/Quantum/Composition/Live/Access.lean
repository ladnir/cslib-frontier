/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Front

/-!
# Disjoint reservations and the native authenticated controller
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

/-- The ambient port contains only positions assigned to the outer protocol. -/
abbrev Hybrid (E : Set I) (LG : ℕ → Q → Type) (B : Q → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (LS : ℕ → Fin n × SubIn → Type)
    (O : ℕ → Type) (Out NetR SubOut : Type) :=
  ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (Inside E (LG k)))
    (partySpec n SubIn SubOut ⊕ₒ Inside E B) (Sum.elim (LP k) (LN k))
    (protocolSpec n In Out NetQ NetR)

abbrev leftView (D E : Set I) (r : D × Q) : ↥(D ∪ E) × Q :=
  (⟨r.1, Or.inl r.1.property⟩, r.2)

abbrev rightView (D E : Set I) (r : E × Q) : ↥(D ∪ E) × Q :=
  (⟨r.1, Or.inr r.1.property⟩, r.2)

/-- Both components use one backend. The child and outer views are fixed independently. -/
@[expose] def deploy (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁) :
    QGlobalProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁)
      (fun k => Inside (D ∪ E) (LG k)) (Inside (D ∪ E) B) (fun k => O k ⊕ O₁ k) LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) :=
  fun k C => (wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Inside (D ∪ E) (LG k))
    (Inside (D ∪ E) B) (rightView D E) (ρ k C)).comp
      (QMachine.shareRight
        ((port (Inside (D ∪ E) (LG k)) (Inside (D ∪ E) B) (leftView D E)
        (π k C)).routeCorrupt C))

/-- The child simulator keeps its original authority under the larger reservation. -/
@[expose] def lifted (E : Set I) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (Out NetR : Type) (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k))) :
    ScopedAdv n (D ∪ E) owner In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
      (NetR ⊕ RoutedNetR SubOut NR₂) (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₂ k)))
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))) where
  Reg := S.Reg
  machine k C := controller (LP k) (LN k) Out NetR (Inside (access (D ∪ E) owner C) (LG k))
    (Inside (access (D ∪ E) owner C) B) (accessUnionMap D E owner C) (S.machine k C)

theorem port_target
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (k : ℕ) (C : Finset (Fin n)) :
    GlobalPort.bindTarget (D := D) (LG := LG) (B := B) π k C =
      port (Stamped I (LG k)) (Stamped I B) (inside D) (π k C) := by
  refine congrArg (QMachine.mk (π k C).State (π k C).init) (funext fun q => funext fun s => ?_)
  refine congrArg (fun h => ProbOracleComp.simulate h (((π k C).handle q).run s))
    (funext fun i => ?_)
  rcases i with op | ⟨j, e⟩ <;> rfl

theorem access_lifted (E : Set I) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (Out NetR : Type) (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (k : ℕ) (C : Finset (Fin n)) :
    GlobalPort.routeAccess (lifted E LP LN Out NetR S) k C =
      controller (LP k) (LN k) Out NetR (Stamped I (LG k)) (Stamped I B)
        (install (access D owner C)) (S.machine k C) := by
  let A := lifted E LP LN Out NetR S
  have he : GlobalPort.routeAccess A k C =
      right (Stamped I (LG k)) (Stamped I B) (install (access (D ∪ E) owner C))
        (A.machine k C) := by
    refine congrArg (QMachine.mk (A.machine k C).State (A.machine k C).init)
      (funext fun q => funext fun s => ?_)
    rw [Ambient.stamp_eq]
    rfl
  exact he.trans (right_controller (LP k) (LN k) Out NetR (Stamped I (LG k)) (Stamped I B)
    (install (access (D ∪ E) owner C)) (accessUnionMap D E owner C) (S.machine k C))

theorem front_deploy (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (C : Finset (Fin n)) (k : ℕ) :
    front (deploy ρ π) C k =
      ((wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Stamped I (LG k)) (Stamped I B) (inside E)
        (ρ k C)).routeCorrupt C).passRight.comp (front π C k) := by
  unfold front
  rw [port_target, port_target]
  unfold deploy
  erw [port_comp, right_wrap, route_port, port_twice, QMachine.routeCorrupt_comp, share_comp]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
