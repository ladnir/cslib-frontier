/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Lowering

/-!
# An activation of the stamped child controller
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open ReplacementQPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L₁ : ℕ → RoutedNetQ n SubIn NQ₁ → Type} {L₂ : ℕ → RoutedNetQ n SubIn NQ₂ → Type}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}
  {D : ℕ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ}
  {c₁ : ℕ → RoutedNetQ n SubIn NQ₁ → ℕ} {c₂ : ℕ → RoutedNetQ n SubIn NQ₂ → ℕ}
  {l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)} {l₂ : ∀ k x, L₂ k x ≃ Fin (c₂ k x)}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {S : ∀ k, Finset (Fin n) →
    QMachine (D k) (Sum.elim (L₂ k) (LG k))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ GS k)
      (L₁ k) (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (lp : ∀ k x, LP k x ≃ Fin (cp k x)) (ln : ∀ k x, LN k x ≃ Fin (cn k x))
  (cert : DepQPTCertificate S ((DepWordInterface.const (WordInterface.net b)).sum iG)
    (.const (WordInterface.net a)) (lendSum l₂ lG) l₁)

abbrev step (p : PPTParam n) (w s : List Bool) :=
  qWordHandleDep (LI := fun k => Sum.elim (Sum.elim (LP k) (Sum.elim (LN k) (L₂ k))) (LG k))
    (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
    (fun k C => Live.controller (LP k) (LN k) Out NetR (LG k) (GS k) id (S k C))
    ((DepWordInterface.const (WordInterface.net (party.sum (net.sum b)))).sum iG)
    (.const (WordInterface.net (party.sum (net.sum a))))
    (lendSum (lendSum lp (lendSum ln l₂)) lG) (lendSum lp (lendSum ln l₁))
    cert.own cert.codec p ((), w) s

theorem step_at (p : PPTParam n) (w s : List Bool)
    (q : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (hq : (party.sum (net.sum a)).queryDecoder.decode w = q) :
    step party net lp ln cert p w s =
      (fun r => ((party.sum (net.sum a)).reply r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$>
      qLowerWith (((DepWordInterface.const (WordInterface.net (party.sum (net.sum b)))).sum
          iG).atParam p.secParam) (lendSum (lendSum lp (lendSum ln l₂)) lG p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cp p.secParam) (Sum.elim (cn p.secParam) (c₁ p.secParam)) q)
          (lendSum lp (lendSum ln l₁) p.secParam q)) p.replyBound
        (((Live.controller (LP p.secParam) (LN p.secParam) Out NetR
          (LG p.secParam) (GS p.secParam) id
          (S p.secParam p.corrupted)).handle q).run
            ((cert.codec p.secParam p.corrupted).decode s)) := by
  subst q
  rfl

abbrev original (p : PPTParam n) (w s : List Bool) :=
  ProbOracleComp.simulate (dispatch (CG := iG.Channel) p.replyBound)
    (qWordHandleDep S ((DepWordInterface.const (WordInterface.net b)).sum iG)
      (.const (WordInterface.net a)) (lendSum l₂ lG) l₁ cert.own cert.codec
      p ((), w.tail.tail) s)

theorem child_eq (hz : b.replyDecoder.decode [] = .inl none)
    (p : PPTParam n) (w s : List Bool) (hb : isChild w = true) :
    step party net lp ln cert p w s =
      (fun r => (true :: true :: r.1, r.2)) <$> original cert p w s := by
  have hq : (party.sum (net.sum a)).queryDecoder.decode w =
      Sum.inr (Sum.inr (a.queryDecoder.decode w.tail.tail)) := by
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> first | rfl | contradiction
  rw [step_at party net lp ln cert p w s _ hq]
  simp only [original, qWordHandleDep, qWordHandle]
  erw [qLowerWith_map, lower_child party net b lp ln l₂ (iG := iG) (lG := lG) hz,
    ProbOracleComp.simulate_map]
  erw [Functor.map_map, Functor.map_map]
  rfl

abbrev forwarded (p : PPTParam n) (w s : List Bool) :=
  (fun r => (outerNorm party net a r,
    (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query
        (spec := fun _ : (DeviceOperation ⊕ (Unit ⊕ iG.Channel)) × List Bool => List Bool)
        (.inr (.inl ()), passWord (.const (WordInterface.net (party.sum (net.sum a))))
          (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))) p.secParam () w))

theorem forward_eq (p : PPTParam n) (w s : List Bool) (hb : isChild w = false) :
    step party net lp ln cert p w s =
      forwarded party net (cp := cp) (cn := cn) cert p w s := by
  have hpass : passWord (.const (WordInterface.net (party.sum (net.sum a))))
      (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))) p.secParam () w =
      encProd encBits (encList encUnary) ((party.sum (net.sum a)).query
        ((party.sum (net.sum a)).queryDecoder.decode w),
        List.range (Sum.elim (cp p.secParam) (Sum.elim (cn p.secParam) (c₁ p.secParam))
          ((party.sum (net.sum a)).queryDecoder.decode w))) := by rfl
  unfold forwarded
  rw [hpass]
  generalize hq : (party.sum (net.sum a)).queryDecoder.decode w = q
  rw [step_at party net lp ln cert p w s q hq]
  rcases q with x | x | j
  case inr.inr =>
    have h : isChild w = true := by
      change (if w.headD false then Sum.inr _ else Sum.inl _) = _ at hq
      split at hq
      case isFalse => contradiction
      rw [Sum.inr.injEq] at hq
      rename_i he
      unfold isChild
      rw [he]
      cases ht : w.tail.headD false
      · change (if w.tail.headD false then Sum.inr _ else Sum.inl _) = _ at hq
        rw [ht] at hq
        contradiction
      · rfl
    rw [h] at hb
    contradiction
  all_goals
    erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map, qLowerWith_query_inr]
    first
    | erw [lentPositions_frame_inr (cert.own p.secParam) (lp p.secParam x)]
    | erw [lentPositions_frame_inr (cert.own p.secParam) (ln p.secParam x)]
    erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun v => ?_)
    exact congrArg (fun u => (u, _)) (norm_eq party net (a := a) (b := b) (v.take p.replyBound))

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
