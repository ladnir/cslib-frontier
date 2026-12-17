/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Execution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Imported calls and capped replies of the lifted simulator
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L₁ : ℕ → RoutedNetQ n SubIn NQ₁ → Type} {L₂ : ℕ → RoutedNetQ n SubIn NQ₂ → Type}
  {D : ℕ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ}
  {c₁ : ℕ → RoutedNetQ n SubIn NQ₁ → ℕ} {c₂ : ℕ → RoutedNetQ n SubIn NQ₂ → ℕ}
  {l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)} {l₂ : ∀ k x, L₂ k x ≃ Fin (c₂ k x)}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {S : ∀ k, Finset (Fin n) →
    QMachine (D k) (L₂ k) (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (L₁ k) (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (lp : ∀ k x, LP k x ≃ Fin (cp k x)) (ln : ∀ k x, LN k x ≃ Fin (cn k x))
  (cert : QPTCertificate S (WordInterface.net b) (WordInterface.net a) l₂ l₁)

open OracleComp (IsCostBounded)

theorem lift_cost {k : ℕ} {V α : Type}
    {program : ProbOracleComp (QPorts V (L₂ k)
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))) α}
    {m : ℕ} (h : IsCostBounded (portCost (WZ := V) (fun _ => 1)) program m) :
    IsCostBounded (portCost (WZ := V) (fun _ => 1))
      (ProbOracleComp.simulate (liftChild (LP k) (LN k) Out NetR) program) m := by
  let spec := probOracleSpec (QPorts V (Sum.elim (LP k) (Sum.elim (LN k) (L₂ k)))
    (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine h.interpret fun q => ?_
  rcases q with i | op | ⟨q, e⟩
  · exact IsCostBounded.query (spec := spec) (.inl i)
  · exact IsCostBounded.query (spec := spec) (.inr (.inl op))
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (IsCostBounded.query (spec := spec) (.inr (.inr ⟨.inr (.inr q), e⟩)))

theorem imported {k : ℕ} {C : Finset (Fin n)} {m : ℕ} (h : ImportedBound (S k C) m) :
    ImportedBound (qHybridSimMachine (LP k) (LN k) Out NetR (S k C)) (m + 1) := by
  rintro (x | q | j) s
  case inr.inr =>
    erw [OracleComp.isCostBounded_map_iff]
    exact (lift_cost (h j s)).mono (Nat.le_succ m)
  all_goals
    erw [StateT.run_lift, bind_pure_comp, OracleComp.isCostBounded_map_iff,
      OracleComp.isCostBounded_map_iff]
    exact (IsCostBounded.query _).mono (Nat.le_add_left 1 m)

theorem lift_reply (hz : b.replyDecoder.decode [] = .inl none)
    (h : QMachine.IsReplyBounded S (WordInterface.net b) (WordInterface.net a) l₂) :
    QMachine.IsReplyBounded
      (LI := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₂ k)))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
      (fun k C => qHybridSimMachine (LP k) (LN k) Out NetR (S k C))
      (WordInterface.net (party.sum (net.sum b))) (WordInterface.net (party.sum (net.sum a)))
      (lendSum lp (lendSum ln l₂)) := by
  obtain ⟨g, hg, hb⟩ := h
  have hn := UniformNormalization.const (WordInterface.net (party.sum (net.sum a)))
  obtain ⟨f, hf, hu⟩ := hn.exists_reply_take_bound n
  refine ⟨fun p => g p + 2 + f p + (party.reply none).length + 1,
    (((hg.add (.const _)).add hf).add (.const _)).add (.const _), ?_⟩
  intro p q pos s x hx
  change (S p.secParam p.corrupted).State at s
  have hr (w : List Bool) :
      (outerNorm party net a (w.take p.replyBound)).length ≤
        g p + 2 + f p + (party.reply none).length + 1 := by
    have ht : ((WordInterface.net (party.sum (net.sum a))).replyNormalize ()
        (w.take p.replyBound)).length ≤ f p := hu p q w
    unfold outerNorm
    split
    · rw [List.length_cons]; omega
    · omega
  rcases q with x | q | j
  case inr.inr =>
    erw [qLowerWith_map, OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    erw [lower_child party net b lp ln l₂ hz] at hy
    have ht := hb p j pos s y (ProbOracleComp.support_simulate_subset _ _ hy)
    exact (Nat.succ_le_succ (Nat.succ_le_succ ht)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  all_goals
    erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map,
      qLowerWith_query_inr] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    have ht := hr w
    rw [← norm_eq party net (b := b)] at ht
    exact ht

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
