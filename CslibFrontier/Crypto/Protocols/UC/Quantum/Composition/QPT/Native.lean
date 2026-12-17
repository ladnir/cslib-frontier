/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Reply
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Routing
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform admission of the absorbed tester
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

/-- Absorb the outer wrapper into a security-dependent family of testers. -/
theorem tester
    (hp : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hq : ρ.IsQPT party net sub lp ln ls)
    (hr : QMachine.IsReplyBounded ρ (WordInterface.net sub)
      (WordInterface.protocol party net) ls)
    (hc : HasLendCard n (.const (WordInterface.net (sub.sum a)))
      (fun k => Sum.elim (cs k) (c₁ k)))
    (C : Corruptions n)
    (Z : Tester (Boundary.const party (party.sum (net.sum (sub.sum a))) lp
      (lendSum lp (lendSum ln (lendSum ls l₁)))))
    (hz : (DepQEnvironmentOn.diagonal Z).IsQPT
      (.const (WordInterface.protocol party (party.sum (net.sum (sub.sum a)))))
      (lendSum lp (lendSum lp (lendSum ln (lendSum ls l₁))))) :
    (DepQEnvironmentOn.diagonal (fun k => qAbsorbHybrid C ρ (Z k))).IsQPT
      (.const (WordInterface.protocol sub (sub.sum a))) (lendSum ls (lendSum ls l₁)) := by
  have hh := QHybridProtocol.IsQPT.hybridWrap (nq := sub.sum a)
    (lendSum ls l₁) (hc.comp (g := fun x : PPTParam n × List Bool =>
      (x.1, (), x.2)) (by realize_ppt)) hq
  have hm := QMachine.IsQPTFamily.routeCorrupt hp hh
  have hb := (hybrid_reply (sub.sum a) (lendSum ls l₁) hr).routeCorrupt
  exact DepQEnvironmentOn.IsQPT.link (Z := DepQEnvironmentOn.diagonal Z)
    (I := fun _ => protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))
    (iI := .const (WordInterface.protocol sub (sub.sum a)))
    (iS := .const (WordInterface.protocol party (party.sum (net.sum (sub.sum a)))))
    (lendI := lendSum ls (lendSum ls l₁))
    (lendS := lendSum lp (lendSum lp (lendSum ln (lendSum ls l₁))))
    (M := fun k D => ((ρ k D).hybridWrap (LNQ := Sum.elim (LS k) (L₁ k))
      (NQ := RoutedNetQ n SubIn NQ₁) (NR := RoutedNetR SubOut NR₁)).routeCorrupt D)
    hz hm hb C

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
