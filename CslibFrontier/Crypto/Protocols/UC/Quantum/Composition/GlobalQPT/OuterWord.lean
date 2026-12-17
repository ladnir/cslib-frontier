/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Channels

/-!
# Authenticated requests in the wrapped outer program
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

namespace Outer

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

abbrev tags {J : Type} : Unit ⊕ J → (Unit ⊕ Unit) ⊕ J :=
  Sum.map Sum.inl id

theorem lower_feed {V α : Type} (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q)) (κ : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (Sum.elim (LS κ) (LG κ))
      (partySpec n SubIn SubOut ⊕ₒ GS κ)) α) :
    qLowerWith (((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG).atParam κ)
        (lendSum (lendSum lendS lendNQ) lG κ) pos cap
        (ProbOracleComp.simulate (Live.feed (LNQ κ) NR (LG κ) (GS κ) id) prog) =
      ProbOracleComp.simulate (importWord tags cap)
        (qLowerWith (((DepWordInterface.const (WordInterface.net subParty)).sum iG).atParam κ)
          (lendSum lendS lG κ) pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  erw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun handler => ProbOracleComp.simulate handler prog)
  funext q
  rcases q with op | ⟨r | g, e⟩
  · simp only [Live.feed, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (importWord (tags (J := iG.Channel)) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [Live.feed, qLowerQuery, ProbOracleComp.simulate_query,
      Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    simp only [List.take_take, min_self]
    rfl
  · simp only [Live.feed, qLowerQuery, ProbOracleComp.simulate_query,
      Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    change _ = iG.decodeReply κ g ((w.take cap).take cap)
    rw [List.take_take, min_self]
    rfl

variable (cert : DepQPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
    ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
    (.const (WordInterface.protocol party net)) (lendSum lendS lG) (lendSum lendP lendN))
    (nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))

abbrev step (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  qWordHandleDep
    (LI := fun κ => Sum.elim (Sum.elim (LS κ) (LNQ κ)) (LG κ))
    (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
    (fun κ C => Live.wrap (LNQ κ) NR (LG κ) (GS κ) id (ρ κ C))
    ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
    (.const (WordInterface.protocol party (WordPort.sum net nq)))
    (lendSum (lendSum lendS lendNQ) lG) (lendSum lendP (lendSum lendN lendNQ))
    cert.own cert.codec p (ch, w) s

abbrev original (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  ProbOracleComp.simulate (importWord (tags (J := iG.Channel)) p.replyBound)
    (qWordHandleDep (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
      (.const (WordInterface.protocol party net)) (lendSum lendS lG) (lendSum lendP lendN)
      cert.own cert.codec p (ch, w) s)

theorem party_eq (p : PPTParam n) (w s : List Bool) :
    step cert nq lendNQ p (.inl ()) w s = original cert p (.inl ()) w s := by
  simp only [step, original, qWordHandleDep, qWordHandle]
  erw [lower_feed subParty nq lendS lendNQ (lG := lG) (iG := iG),
    ProbOracleComp.simulate_map]
  rfl

theorem step_network (p : PPTParam n) (w s : List Bool)
    (q : Fin n × In ⊕ NetQ ⊕ RoutedNetQ n SubIn NQ)
    (hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w = q) :
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => ((WordInterface.protocol party (net.sum nq)).reply q r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$>
      qLowerWith (((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG).atParam
        p.secParam) (lendSum (lendSum lendS lendNQ) lG p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cardP p.secParam) (Sum.elim (cardN p.secParam) (cardNQ p.secParam)) q)
          (lendSum lendP (lendSum lendN lendNQ) p.secParam q)) p.replyBound
        (((Live.wrap (LNQ p.secParam) NR (LG p.secParam) (GS p.secParam) id
          (ρ p.secParam p.corrupted)).handle q).run
            ((cert.codec p.secParam p.corrupted).decode s)) := by
  subst q
  rfl

theorem network_eq (p : PPTParam n) (w s : List Bool) (hb : w.headD false = false) :
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => (false :: r.1, r.2)) <$> original cert p (.inr ()) w.tail s := by
  have hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w =
      Sum.inr (Sum.inl (net.queryDecoder.decode w.tail)) := by
    change Sum.inr (if w.headD false = true then _ else _) = _
    rw [hb]
    rfl
  rw [step_network cert nq lendNQ p w s _ hq]
  simp only [original, qWordHandleDep, qWordHandle]
  erw [qLowerWith_map, lower_feed subParty nq lendS lendNQ (lG := lG) (iG := iG),
    ProbOracleComp.simulate_map]
  erw [Functor.map_map, Functor.map_map]
  rfl

abbrev forwarded (p : PPTParam n) (w s : List Bool) :=
  (fun r => (true :: (WordInterface.net nq).replyNormalize () r,
    (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query
        (spec := fun _ : (DeviceOperation ⊕ ((Unit ⊕ Unit) ⊕ iG.Channel)) ×
          List Bool => List Bool)
        (.inr (.inl (.inr ())), passWord (.const (WordInterface.net nq)) cardNQ p.secParam () w))

theorem forward_eq (p : PPTParam n) (w s : List Bool) (hb : w.headD false = true) :
    step cert nq lendNQ p (.inr ()) w s = forwarded cert nq (cardNQ := cardNQ) p w.tail s := by
  have hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w =
      Sum.inr (Sum.inr (nq.queryDecoder.decode w.tail)) := by
    change Sum.inr (if w.headD false = true then _ else _) = _
    rw [ite_eq_left hb]
  rw [step_network cert nq lendNQ p w s _ hq]
  erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map, qLowerWith_query_inr]
  erw [lentPositions_frame_inr (cert.own p.secParam) (lendNQ p.secParam _)]
  unfold forwarded
  erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]

end Outer

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
