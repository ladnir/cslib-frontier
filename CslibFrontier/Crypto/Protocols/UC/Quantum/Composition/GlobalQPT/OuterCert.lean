/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.OuterWord
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Uniform admission of the outer machine and child forwarder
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

variable (cert : DepQPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
    ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
    (.const (WordInterface.protocol party net)) (lendSum lendS lG) (lendSum lendP lendN))
    (nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))

private abbrev Call (n : ℕ) := Input n (Unit ⊕ Unit)
private abbrev enc (n : ℕ) := inputEnc n (Unit ⊕ Unit)

variable (hcard : ComputableInPolyTime
    (fun x : PPTParam n × List Bool => cardNQ x.1.secParam (nq.queryDecoder.decode x.2))
    (encProd (encPPTParam n) encBits) encUnary)

private theorem cap_ppt :
    ComputableInPolyTime (fun x : Call n => x.1.replyBound) (enc n) encUnary := by
  unfold enc inputEnc encHandlerCall
  realize_ppt

private theorem original_ppt (ch : Unit ⊕ Unit)
    {word : Call n → List Bool} (hw : ComputableInPolyTime word (enc n) encBits) :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => original cert x.1 ch (word x) x.2.2) := by
  have hprep : ComputableInPolyTime (fun x : Call n => (x.1, (ch, word x), x.2.2))
      (enc n) (enc n) := by
    unfold enc inputEnc encHandlerCall at *
    realize_ppt
  exact cert.handle.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ (Unit ⊕ iG.Channel)))
    (handler := fun x : Call n => importWord (tags (J := iG.Channel)) x.1.replyBound)
    hprep (importWord_ppt tags cap_ppt)

include hcard in
private theorem forward_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => forwarded cert nq (cardNQ := cardNQ) x.1 x.2.1.2.tail x.2.2) := by
  have hregular : HasLendCard n (.const (WordInterface.net nq)) cardNQ :=
    hcard.comp (g := fun x : PPTParam n × (Unit × List Bool) => (x.1, x.2.2)) (by realize_ppt)
  have htail : ComputableInPolyTime
      (fun x : Call n => (x.1, (x.2.1.1, x.2.1.2.tail), x.2.2)) (enc n) (enc n) := by
    unfold enc inputEnc encHandlerCall
    realize_ppt
  have hreq := (passWord_ppt (Unit ⊕ Unit) (.const _) hregular ()).comp htail
  have hquery := IsOraclePPTOn.query_take
    (Sum.inr (.inl (.inr ())) : DeviceOperation ⊕ ((Unit ⊕ Unit) ⊕ iG.Channel))
    hreq cap_ppt
  have hpost : ComputableInPolyTime
      (fun x : Call n × List Bool => (true :: (WordInterface.net nq).replyNormalize () x.2,
        (cert.codec x.1.1.secParam x.1.1.corrupted).enc
          ((cert.codec x.1.1.secParam x.1.1.corrupted).decode x.1.2.2)))
      (encProd (enc n) encBits) (encProd encBits encBits) := by
    have hr := (WordInterface.net nq).computable_replyNormalize
    have hs := cert.normalize
    unfold enc inputEnc encHandlerCall
    realize_ppt
  exact hquery.map_with hpost

include hcard in
private theorem handle_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => step cert nq lendNQ x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  refine IsOraclePPTOn.finite_cases (input := enc n) (tagEncoding := encFinite _)
    (tag := fun x : Call n => x.2.1.1)
    (branch := fun ch x => step cert nq lendNQ x.1 ch x.2.1.2 x.2.2)
    (by unfold enc inputEnc encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · exact (original_ppt cert (.inl ()) (word := fun x => x.2.1.2)
      (by unfold enc inputEnc encHandlerCall; realize_ppt)).of_eq
        (fun _ => (party_eq cert nq lendNQ _ _ _).symm)
  have hown := original_ppt cert (.inr ()) (word := fun x => x.2.1.2.tail)
    (by unfold enc inputEnc encHandlerCall; realize_ppt)
  have htag : ComputableInPolyTime (fun x : List Bool × List Bool => (false :: x.1, x.2))
      (encProd encBits encBits) (encProd encBits encBits) := by realize_ppt
  have hb : ComputableInPolyTime (fun x : Call n => x.2.1.2.headD false) (enc n) encBool := by
    unfold enc inputEnc encHandlerCall
    realize_ppt
  refine (IsOraclePPTOn.cond hb (forward_ppt cert nq hcard) (hown.map htag)).of_eq ?_
  intro x
  cases h : x.2.1.2.headD false
  · exact (network_eq cert nq lendNQ _ _ _ h).symm
  · exact (forward_eq cert nq lendNQ _ _ _ h).symm

include hcard cert in
private theorem width :
    HasLendCard n (.const (WordInterface.protocol party (net.sum nq)))
      (fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ))) := by
  let X := PPTParam n × (Unit × List Bool)
  let e := encProd (encPPTParam n) (encProd (encFinite Unit) encBits)
  have hL := cert.lendCard
  have hp : HasLendCard n (.const (WordInterface.net party)) cardP :=
    hL.comp (g := fun x : X => (x.1, (Sum.inl () : Unit ⊕ Unit), x.2.2)) (by realize_ppt)
  have hn : HasLendCard n (.const (WordInterface.net (net.sum nq)))
      (fun κ => Sum.elim (cardN κ) (cardNQ κ)) := by
    have h : ComputableInPolyTime
        (fun x : X => if x.2.2.headD false then
            cardNQ x.1.secParam (nq.queryDecoder.decode x.2.2.tail)
          else cardN x.1.secParam (net.queryDecoder.decode x.2.2.tail))
        e encUnary := by
      refine ComputableInPolyTime.ite (by unfold e; realize_ppt)
        (hcard.comp (g := fun x : X => (x.1, x.2.2.tail)) (by unfold e; realize_ppt))
        (hL.comp (g := fun x : X => (x.1, (Sum.inr () : Unit ⊕ Unit), x.2.2.tail))
          (by unfold e; realize_ppt))
    unfold HasLendCard
    convert! h using 1
    apply funext
    rintro ⟨p, ⟨⟩, _ | ⟨_ | _, w⟩⟩ <;> rfl
  exact hp.sum hn

private theorem elementary {κ : ℕ} {V α : Type}
    {program : ProbOracleComp (QPorts V (Sum.elim (LS κ) (LG κ))
      (partySpec n SubIn SubOut ⊕ₒ GS κ)) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (Live.feed (SubOut := SubOut) (LNQ κ) NR (LG κ) (GS κ) id)
        program) := by
  refine ProbOracleComp.QueriesSatisfy.simulate (handler := Live.feed _ _ _ _ id) h ?_
  rintro (op | ⟨g | j, e⟩) hq
  · rw [Live.feed]
    rcases op with ⟨_, _, _ | _⟩ <;> exact ProbOracleComp.QueriesSatisfy.query hq
  · rw [Live.feed]
    exact ProbOracleComp.QueriesSatisfy.query trivial
  · rw [Live.feed]
    exact ProbOracleComp.QueriesSatisfy.query trivial

include cert hcard in
/-- A uniform outer machine can forward the routed child port. -/
theorem wrap :
    QMachine.IsDepQPTFamily
      (LI := fun κ => Sum.elim (Sum.elim (LS κ) (LNQ κ)) (LG κ))
      (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
      (fun κ C => Live.wrap (LNQ κ) NR (LG κ) (GS κ) id (ρ κ C))
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      (.const (WordInterface.protocol party (WordPort.sum net nq)))
      (lendSum (lendSum lendS lendNQ) lG) (lendSum lendP (lendSum lendN lendNQ)) := by
  refine ⟨{ codec := cert.codec
            own := cert.own
            init := cert.init
            handle := handle_ppt cert nq lendNQ hcard
            normalize := cert.normalize
            lendCard := width cert nq hcard
            growth := fun p w => cert.growth p w + cert.growth p w.tail
            growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
            preserve := ?_
            elementary := ?_ }⟩
  · rintro p ⟨ch, w⟩ s result hresult
    change (ρ p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (step cert nq lendNQ p ch w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    rcases ch with ⟨⟩ | ⟨⟩
    · erw [party_eq] at hresult
      exact (cert.preserve p (.inl (), w) s result
        (ProbOracleComp.support_simulate_subset _ _ hresult)).trans
          (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    cases hb : w.headD false
    · erw [network_eq cert nq lendNQ p w _ hb, OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨r, hr, rfl⟩ := hresult
      exact (cert.preserve p (.inr (), w.tail) s r
        (ProbOracleComp.support_simulate_subset _ _ hr)).trans
          (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    · erw [forward_eq cert nq lendNQ p w _ hb, forwarded, WordCodec.decode_enc,
        OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨_, _, rfl⟩ := hresult
      exact Nat.le_add_right _ _
  · rintro κ C (x | q | q) s
    · exact elementary (cert.elementary κ C (.inl x) s)
    · erw [OracleComp.queriesSatisfy_map_iff]
      exact elementary (cert.elementary κ C (.inr q) s)
    · erw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff,
        OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial

end Outer

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
