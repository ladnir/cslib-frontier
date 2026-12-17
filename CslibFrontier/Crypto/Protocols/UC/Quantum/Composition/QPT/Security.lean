/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Core
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Endpoints

/-!
# Local strict quantum computational replacement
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

/-- The composed protocol has a fixed party port and a possibly growing control port. -/
abbrev routed (party : WordPort (Fin n × In) (Option Out))
    (lp : ∀ k x, LP k x ≃ Fin (cp k x))
    (ctl : Presentation (fun k => L k k) (fun k => netSpec (U k) (V k)))
    (net : WordPort NetQ NetR) (ln : ∀ k x, LN k x ≃ Fin (cn k x))
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (ls : ∀ k x, LS k x ≃ Fin (cs k x))
    (a : WordPort NQ₁ NR₁) (l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)) :
    RoutedPort (Boundary.withControl (L := L) party lp ctl)
      (Network.const (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))
        (NetR ⊕ RoutedNetR SubOut NR₁)) :=
  ⟨.const (WordInterface.net (party.sum (net.sum (sub.sum a)))),
    fun k => Sum.elim (cp k) (Sum.elim (cn k) (Sum.elim (cs k) (c₁ k))),
    lendSum lp (lendSum ln (lendSum ls l₁))⟩

variable {D : Computational.Adversary (Boundary.const sub (sub.sum a) ls (lendSum ls l₁))
  (Network.const L₂ NR₂)}

omit [∀ k, Wires (O k)] in
/-- The lifted child controller meets the inner profile at the composite boundary. -/
theorem lift_core
    (hz : (sub.sum b).replyDecoder.decode [] = .inl none)
    (h : (core (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) b l₂)).Eligible D)
    (hq : ρ.IsQPT party net sub lp ln ls) :
    (core (B := dummyBoundary (routed (L := L) party lp ctl net ln sub ls a l₁))
      (routed (L := L) party lp ctl net ln sub ls b l₂)).Eligible
        (fun k => qHybridSim LP LN Out NetR (D k)) := by
  obtain ⟨_, ⟨hr, p, hb⟩, cert, hg⟩ := h
  obtain ⟨hp, hn⟩ := counts hq
  have hc := sum_card hp (sum_card hn (show HasLendCard n
    (.const (WordInterface.net (sub.sum a))) (fun k => Sum.elim (cs k) (c₁ k))
    from cert.lendCard))
  let m : QPTCertificate (LI := fun k => Sum.elim (LS k) (L₂ k))
      (LE := fun k => Sum.elim (LS k) (L₁ k))
      (fun k C => D k k C) (WordInterface.net (sub.sum b)) (WordInterface.net (sub.sum a))
      (lendSum ls l₂) (lendSum ls l₁) := cert
  let t := liftCert party net lp ln m hz hc
  refine ⟨⟨t⟩, ⟨?_, p + 1, ?_⟩, t, lift_growth party net lp ln m hc hz hg⟩
  · exact lift_reply party net lp ln (S := fun k C => D k k C)
      (a := sub.sum a) (b := sub.sum b) (l₂ := lendSum ls l₂) hz hr
  · intro k C
    rw [Polynomial.eval_add, Polynomial.eval_one]
    exact imported (S := fun k C => D k k C) (k := k) (C := C) (hb k C)

/-- Local replacement needs only the inner dummy witness and its simulator budgets. -/
theorem compose_dummy
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hq : ρ.IsQPT party net sub lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net sub)
      (WordInterface.protocol party net) ls)
    (hz : (sub.sum b).replyDecoder.decode [] = .inl none)
    (child : Witness (core (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁))
      (core (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) b l₂))
      (Family.const π sub (sub.sum a) ls (lendSum ls l₁))
      (Family.const φ sub (sub.sum a) ls (lendSum ls l₁))
      (Computational.dummyAdversary (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁)) D) :
    EmulatesOn (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls a l₁))
      (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls b l₂))
      (Family.withControl (L := L) (QProtocol.compose ρ π) party lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ φ) party lp ctl) := by
  have he := lift_core (L := L) ctl hz child.eligible hq
  apply promote (D := fun k => qHybridSim LP LN Out NetR (D k)) _
    (UniformNormalization.const (WordInterface.net party)) (counts hq).1
  refine child.transport he (fun _ _ h => h) ?_
  intro C Z hZ
  have hc : HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun k => Sum.elim (cs k) (c₁ k)) := by
    obtain ⟨m⟩ := child.eligible.1
    exact m.lendCard
  have ht := tester (l₁ := l₁) hp hq hr hc C Z hZ.1
  refine ⟨C, fun k => qAbsorbHybrid C ρ (Z k), ⟨ht, trivial⟩, ?_, ?_⟩
  · funext k z
    exact qExec_compose_dummy ρ π C (Z k) k z
  · funext k z
    exact qExec_compose_hybridSim ρ φ (D k) C (Z k) k z

/-- Replace a single child at fixed party and network message types. The external
control family, private registers and wire loans may grow with security. Computational
testers start with zero-initialized wires. -/
theorem compose
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hq : ρ.IsQPT party net sub lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net sub)
      (WordInterface.protocol party net) ls)
    (hz : (sub.sum b).replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun k => Sum.elim (cs k) (c₁ k)))
    (child : EmulatesOn (core (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁))
      (core (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) b l₂))
      (Family.const π sub (sub.sum a) ls (lendSum ls l₁))
      (Family.const φ sub (sub.sum a) ls (lendSum ls l₁))) :
    EmulatesOn (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls a l₁))
      (Profile.importBounded (routed (L := L) party lp ctl net ln sub ls b l₂))
      (Family.withControl (L := L) (QProtocol.compose ρ π) party lp ctl)
      (Family.withControl (L := L) (QProtocol.compose ρ φ) party lp ctl) := by
  have hd := eligible_dummy (w := (RoutedPort.const sub (sub.sum a) ls (lendSum ls l₁) a l₁))
    (UniformNormalization.const (WordInterface.net (sub.sum a))) hc
  obtain ⟨D, hD⟩ := child _ hd
  exact compose_dummy (L := L) ctl hp hq hr hz hD

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
