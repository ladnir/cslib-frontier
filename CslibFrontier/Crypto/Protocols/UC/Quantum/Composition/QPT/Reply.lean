/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Limits
-- Use the existing lowering equation in the wrapper certificate.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.HybridWrap
import CslibFrontier.Tactic.RealizePPT

/-!
# Tester reply bounds and common-channel loan counts
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → NQ → ℕ}

/-- Wrap a hybrid while preserving a polynomial bound on the reply words. -/
theorem hybrid_reply (nq : WordPort NQ NR) (lendNQ : ∀ k q, LNQ k q ≃ Fin (cardNQ k q))
    (h : QMachine.IsReplyBounded ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) lendS) :
    QMachine.IsReplyBounded (LI := fun k => Sum.elim (LS k) (LNQ k))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (LNQ k)))
      (fun k C => (ρ k C).hybridWrap (LNQ := LNQ k) (NQ := NQ) (NR := NR))
      (WordInterface.protocol subParty nq) (WordInterface.protocol party (net.sum nq))
      (lendSum lendS lendNQ) := by
  obtain ⟨g, hg, hb⟩ := h
  obtain ⟨f, hf, hu⟩ :=
    (UniformNormalization.const (WordInterface.net nq)).exists_reply_take_bound n
  refine ⟨fun p => g p + f p + 1, (hg.add hf).add (.const _), ?_⟩
  intro p q pos s x hx
  change (ρ p.secParam p.corrupted).State at s
  rcases q with t | y | j
  · erw [Hybrid.lower_liftSub subParty nq lendS lendNQ] at hx
    exact (hb p (.inl t) pos s _ (ProbOracleComp.support_simulate_subset _ _ hx)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · erw [Hybrid.lower_liftSub subParty nq lendS lendNQ] at hx
    have ht := ProbOracleComp.support_simulate_subset _ _ hx
    erw [StateT.run_map (m := ProbOracleComp _), qLowerWith_map,
      OracleComp.mem_supportWith_map_iff] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    exact Nat.succ_le_succ ((hb p (.inr y) pos s v hv).trans (Nat.le_add_right _ _))
  · erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map,
      qLowerWith_query_inr] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    exact Nat.succ_le_succ ((hu p j w).trans (Nat.le_add_left _ _))

/-- One channel, with a leading branch bit in the word. -/
theorem sum_card {α β γ δ : Type} {a : WordPort α β} {b : WordPort γ δ}
    {ca : ℕ → α → ℕ} {cb : ℕ → γ → ℕ}
    (ha : HasLendCard n (.const (WordInterface.net a)) ca)
    (hb : HasLendCard n (.const (WordInterface.net b)) cb) :
    HasLendCard n (.const (WordInterface.net (a.sum b)))
      (fun k => Sum.elim (ca k) (cb k)) := by
  let X := PPTParam n × (Unit × List Bool)
  let e := encProd (encPPTParam n) (encProd (encFinite Unit) encBits)
  have h : ComputableInPolyTime
      (fun x : X => if x.2.2.headD false then
          cb x.1.secParam (b.queryDecoder.decode x.2.2.tail)
        else ca x.1.secParam (a.queryDecoder.decode x.2.2.tail))
      e encUnary := by
    exact ComputableInPolyTime.ite (by unfold e; realize_ppt)
      (hb.comp (g := fun x : X => (x.1, (), x.2.2.tail)) (by unfold e; realize_ppt))
      (ha.comp (g := fun x : X => (x.1, (), x.2.2.tail)) (by unfold e; realize_ppt))
  unfold HasLendCard
  convert! h using 1
  apply funext
  rintro ⟨p, ⟨⟩, _ | ⟨_ | _, w⟩⟩ <;> rfl

theorem counts (h : ρ.IsQPT party net subParty lendP lendN lendS) :
    HasLendCard n (.const (WordInterface.net party)) cardP ∧
    HasLendCard n (.const (WordInterface.net net)) cardN := by
  obtain ⟨cert⟩ := h
  let X := PPTParam n × (Unit × List Bool)
  exact ⟨cert.lendCard.comp (g := fun x : X => (x.1, (Sum.inl () : Unit ⊕ Unit), x.2.2))
    (by realize_ppt), cert.lendCard.comp (g := fun x : X =>
      (x.1, (Sum.inr () : Unit ⊕ Unit), x.2.2)) (by realize_ppt)⟩

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
