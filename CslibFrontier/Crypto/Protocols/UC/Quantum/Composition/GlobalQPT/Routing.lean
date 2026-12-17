/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.OuterCert
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Pass
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Routing
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform routing and reply bounds for the outer tester
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → RoutedNetQ n SubIn NQ → Type}
    {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}
  {ρ : ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (LG k))
    (partySpec n SubIn SubOut ⊕ₒ GS k) (Sum.elim (LP k) (LN k))
    (protocolSpec n In Out NetQ NetR)}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → RoutedNetQ n SubIn NQ → ℕ}
    {nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)}
    {lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q)}

/-- The outer hybrid is certified on its actual stamped imports. -/
abbrev Ready (ρ : ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (LG k))
    (partySpec n SubIn SubOut ⊕ₒ GS k) (Sum.elim (LP k) (LN k))
    (protocolSpec n In Out NetQ NetR)) (iG : DepWordInterface GS)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    (lendN : ∀ κ x, LN κ x ≃ Fin (cardN κ x))
    (lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x))
    (lG : ∀ k x, LG k x ≃ Fin (cG k x)) :=
  QMachine.IsDepQPTFamily (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
    ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
    (.const (WordInterface.protocol party net)) (lendSum lendS lG) (lendSum lendP lendN)

/-- This machine runs inside the tester and shares the child's setup. -/
abbrev layer (LNQ : ℕ → RoutedNetQ n SubIn NQ → Type) (NR : Type)
    (ρ : ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (LG k))
      (partySpec n SubIn SubOut ⊕ₒ GS k) (Sum.elim (LP k) (LN k))
      (protocolSpec n In Out NetQ NetR)) :=
  fun k (C : Finset (Fin n)) =>
    ((Live.wrap (LNQ k) NR (LG k) (GS k) id (ρ k C)).routeCorrupt C).passRight

theorem certify_layer (h : Ready ρ iG party net subParty lendP lendN lendS lG)
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hn : iG.UniformNormalization) (hc : HasLendCard n iG cG)
    (hw : HasLendCard n (.const (WordInterface.net nq)) cardNQ) :
    QMachine.IsDepQPTFamily (layer LNQ NR ρ)
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      ((DepWordInterface.const (WordInterface.protocol party (party.sum (net.sum nq)))).sum iG)
      (lendSum (lendSum lendS lendNQ) lG)
      (lendSum (lendSum lendP (lendSum lendP (lendSum lendN lendNQ))) lG) := by
  obtain ⟨cert⟩ := h
  obtain ⟨b⟩ := Outer.wrap cert nq lendNQ (hw.comp
    (g := fun x : PPTParam n × List Bool => (x.1, (), x.2)) (by realize_ppt))
  exact ⟨Pass.certificate (DepQPTCertificate.routeCorrupt _ b
    (DepRoute.Encoding.fixed party (net.sum nq) hp)) hn hc⟩

theorem layer_reply
    (hn : iG.UniformNormalization)
    (b : Polynomial ℕ)
    (hb : ∀ k q r, ((WordInterface.protocol party (party.sum (net.sum nq))).reply q r).length ≤
      b.eval k) :
    QMachine.IsDepReplyBounded (layer LNQ NR ρ)
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      ((DepWordInterface.const (WordInterface.protocol party (party.sum (net.sum nq)))).sum iG)
      (lendSum (lendSum lendS lendNQ) lG) := by
  have hs : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact Pass.reply (S := fun k C =>
    (Live.wrap (LNQ k) NR (LG k) (GS k) id (ρ k C)).routeCorrupt C)
    ⟨fun p => b.eval p.secParam, ((ComputableInPolyTime.unary_eval b).comp hs).polyBounded,
      fun p q _ _ x _ => hb p.secParam q x.1⟩ hn

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
