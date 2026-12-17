/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Security
import CslibFrontier.Tactic.RealizePPT

/-!
# Standard party encodings and a forwarding check
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

open Computational

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type}
  {O O₁ O₂ : ℕ → Type} [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ} {cs : ℕ → Fin n × SubIn → ℕ}
  {c₁ : ℕ → NQ₁ → ℕ} {c₂ : ℕ → NQ₂ → ℕ}
  {lp : ∀ k x, LP k x ≃ Fin (cp k x)} {ln : ∀ k x, LN k x ≃ Fin (cn k x)}
  {ls : ∀ k x, LS k x ≃ Fin (cs k x)}
  {l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)} {l₂ : ∀ k x, L₂ k x ≃ Fin (c₂ k x)}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {a : WordPort NQ₁ NR₁} {b : WordPort NQ₂ NR₂}
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
  {π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁}
  {φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂}

variable {U V : ℕ → Type} {L : (k : ℕ) → ℕ → U k → Type}
  (ctl : Presentation (fun k => L k k) (fun k => netSpec (U k) (V k)))

omit [∀ k, Wires (O₁ k)] in
theorem routed_card (hπ : π.IsQPT sub a ls l₁) :
    HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun k => Sum.elim (cs k) (c₁ k)) := by
  obtain ⟨cert⟩ := hπ
  let X := PPTParam n × (Unit × List Bool)
  apply sum_card
  · exact cert.lendCard.comp (g := fun x : X => (x.1, (Sum.inl () : Unit ⊕ Unit), x.2.2))
      (by realize_ppt)
  · exact cert.lendCard.comp (g := fun x : X => (x.1, (Sum.inr () : Unit ⊕ Unit), x.2.2))
      (by realize_ppt)

variable [NeZero n] {i : WordPort In Out} {j : WordPort SubIn SubOut}

/-- For standard party presentations the child protocol's own certificate suffices
for all lending counts. Routing and malformed-reply handling are automatic. -/
theorem compose_party
    (hq : ρ.IsQPT (WordPort.party i) net (WordPort.party j) lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net (WordPort.party j))
      (WordInterface.protocol (WordPort.party i) net) ls)
    (hπ : π.IsQPT (WordPort.party j) a ls l₁)
    (child : EmulatesOn (core (RoutedPort.const (WordPort.party j) ((WordPort.party j).sum a) ls
        (lendSum ls l₁) a l₁))
      (core (RoutedPort.const (WordPort.party j) ((WordPort.party j).sum a) ls
        (lendSum ls l₁) b l₂))
      (Family.const π (WordPort.party j) ((WordPort.party j).sum a) ls (lendSum ls l₁))
      (Family.const φ (WordPort.party j) ((WordPort.party j).sum a) ls (lendSum ls l₁))) :
    EmulatesOn (Profile.importBounded (routed (L := L) (WordPort.party i) lp ctl
        net ln (WordPort.party j) ls a l₁))
      (Profile.importBounded (routed (L := L) (WordPort.party i) lp ctl
        net ln (WordPort.party j) ls b l₂))
      (Family.withControl (L := L) (QProtocol.compose ρ π) (WordPort.party i) lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ φ) (WordPort.party i) lp ctl) := by
  exact compose (L := L) ctl (WordPort.computable_partyIndex i) hq hr rfl
    (routed_card hπ) child

-- Exercise the reduction with the actual child forwarder.
example
    (hq : ρ.IsQPT (WordPort.party i) net (WordPort.party j) lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net (WordPort.party j))
      (WordInterface.protocol (WordPort.party i) net) ls)
    (hπ : π.IsQPT (WordPort.party j) a ls l₁) :
    EmulatesOn (Profile.importBounded (routed (L := L) (WordPort.party i) lp ctl
        net ln (WordPort.party j) ls a l₁))
      (Profile.importBounded (routed (L := L) (WordPort.party i) lp ctl
        net ln (WordPort.party j) ls a l₁))
      (Family.withControl (L := L) (QProtocol.compose ρ π) (WordPort.party i) lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ π) (WordPort.party i) lp ctl) := by
  let w := RoutedPort.const (WordPort.party j) ((WordPort.party j).sum a) ls
    (lendSum ls l₁) a l₁
  have he := eligible_dummy (w := w) (UniformNormalization.const _) (routed_card hπ)
  apply compose_dummy (L := L) ctl (D := Computational.dummyAdversary w)
    (WordPort.computable_partyIndex i) hq hr rfl
  exact ⟨he, fun _ _ h => h, fun _ _ _ => Close.of_eval_eq (fun _ _ => rfl)⟩

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
