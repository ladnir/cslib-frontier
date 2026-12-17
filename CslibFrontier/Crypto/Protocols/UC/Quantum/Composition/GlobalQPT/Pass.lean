/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Reply
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Wrap
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Tactic.RealizePPT

/-!
# Setup forwarding with dependent replies on both ordinary interfaces

The ordinary port has dependent replies, as required by the routed controller.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT.Pass

open Cslib.Quantum
open Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {O N K : ℕ → Type} {R : ∀ k, K k → Type} {E : ∀ k, N k → Type} {G : ℕ → Type}
  {LG GS : ∀ k, G k → Type} {LK : ∀ k, K k → Type} {LE : ∀ k, N k → Type}
  {S : (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (Sum.elim (LK k) (LG k)) (R k ⊕ₒ GS k)
      (LE k) (E k)}
  {iK : DepWordInterface R} {iG : DepWordInterface GS}
  {iE : DepWordInterface E}
  {cK : ∀ k, K k → ℕ} {cG : ∀ k, G k → ℕ} {cE : ∀ k, N k → ℕ}
  {lK : ∀ k q, LK k q ≃ Fin (cK k q)} {lG : ∀ k q, LG k q ≃ Fin (cG k q)}
  {lE : ∀ k q, LE k q ≃ Fin (cE k q)}

private abbrev Input (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool
private abbrev inEnc (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private def forwardWord (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (ch : iG.Channel) (p : PPTParam n) (word st : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (iK.sum iG).Channel) (List Bool × List Bool) :=
  let q := iG.decodeQuery p.secParam ch word
  let codec := b.codec p.secParam p.corrupted
  (fun r => (iG.reply p.secParam q (iG.decodeReply p.secParam q r),
    codec.enc (codec.decode st))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query (.inr (.inr ch), (encProd encBits (encList encUnary))
        (iG.requestNormalize p.secParam ch word, List.range (cG p.secParam q))))

private theorem forwardWord_eq (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (ch : iG.Channel) (p : PPTParam n) (word st : List Bool) :
    qWordHandleDep (fun k C => (S k C).passRight) (iK.sum iG) (iE.sum iG) (lendSum lK lG)
      (lendSum lE lG) b.own b.codec p (.inr ch, word) st =
    forwardWord b ch p word st := by
  let q := iG.decodeQuery p.secParam ch word
  have hq := (iG.atParam p.secParam).request_decodeQuery ch word
  change iG.channel p.secParam q = ch ∧
    iG.request p.secParam q = iG.requestNormalize p.secParam ch word at hq
  unfold qWordHandleDep qWordHandle forwardWord
  change _ <$> qLowerWith ((iK.sum iG).atParam p.secParam) (lendSum lK lG p.secParam)
    (WirePos.frame (b.own p.secParam) (cG p.secParam q) (lG p.secParam q)) p.replyBound
    ((((S p.secParam p.corrupted).passRight).handle (.inr q)).run _) = _
  erw [Live.pass_setup, qLowerWith_map, qLowerWith_query_inr]
  have hp : lentPositions (WirePos.frame (b.own p.secParam) (cG p.secParam q)
      (lG p.secParam q)) (lG p.secParam q) Function.Embedding.inr =
        List.range (cG p.secParam q) := by
    apply List.ext_getElem <;> simp [lentPositions]
  simp only [DepWordInterface.atParam, DepWordInterface.sum, WordInterface.sum,
    DepWordInterface.lendSum, hp, Sum.map_inr, Sum.elim_inr, hq.1, hq.2, Functor.map_map]
  rfl

private theorem ownWord_eq (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (ch : iE.Channel) (p : PPTParam n) (word st : List Bool) :
    qWordHandleDep (fun k C => (S k C).passRight) (iK.sum iG) (iE.sum iG) (lendSum lK lG)
      (lendSum lE lG) b.own b.codec p (.inl ch, word) st =
    qWordHandleDep S (iK.sum iG) iE (lendSum lK lG) lE b.own b.codec p (ch, word) st := rfl

private theorem forwardWord_ppt (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (hn : iG.UniformNormalization) (hcard : HasLendCard n iG cG)
    (ch : iG.Channel) :
    IsOraclePPTOn (inEnc n (iE.sum iG).Channel) (encProd encBits encBits)
      (fun x : Input n (iE.sum iG).Channel => forwardWord b ch x.1 x.2.1.2 x.2.2) := by
  let I := inEnc n (iE.sum iG).Channel
  let X := Input n (iE.sum iG).Channel
  have hreq := DepLift.passWord_ppt (iE.sum iG).Channel hn hcard ch
  have hlimit : ComputableInPolyTime (fun x : X => x.1.replyBound) I encUnary := by
    unfold I X Input inEnc encHandlerCall
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ (iK.sum iG).Channel)
    (.inr (.inr ch)) hreq hlimit
  have hreply := hn.reply.comp (g := fun x : X × List Bool => (x.1.1.secParam, ch, x.2))
    (show ComputableInPolyTime _ (encProd I encBits) _ from by
      unfold I X Input inEnc encHandlerCall DepWordInterface.normInput
      realize_ppt)
  have hstate := b.normalize.comp
    (by unfold I X Input inEnc encHandlerCall; fun_prop :
      ComputableInPolyTime (fun x : X × List Bool => (x.1.1, x.1.2.2)) (encProd I encBits) _)
  refine (hq.map_with (f := fun (x : X) r =>
    (iG.replyNormalize x.1.secParam ch r,
      (b.codec x.1.secParam x.1.corrupted).enc ((b.codec x.1.secParam x.1.corrupted).decode x.2.2)))
    (hreply.prod hstate)).of_eq fun x => ?_
  simp only [forwardWord, DepLift.passWord, iG.reply_decodeReply,
    (iG.request_decodeQuery x.1.secParam ch x.2.1.2).1]

/-- The controller's ordinary port is unchanged. The extra branch forwards
the whole normalized setup request and its lent wires. Its work is therefore
polynomial in the input word length, even for arbitrary-length writes. -/
def certificate (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (hn : iG.UniformNormalization) (hcard : HasLendCard n iG cG) :
    DepQPTCertificate (fun k C => (S k C).passRight) (iK.sum iG) (iE.sum iG)
      (lendSum lK lG) (lendSum lE lG) where
  codec := b.codec
  own := b.own
  init := b.init
  normalize := b.normalize
  lendCard := b.lendCard.sum hcard
  growth := b.growth
  growth_poly := b.growth_poly
  handle := by
    refine IsOraclePPTOn.finite_cases (tag := fun x : Input n (iE.sum iG).Channel => x.2.1.1)
      (tagEncoding := encFinite (iE.sum iG).Channel)
      (branch := fun ch (x : Input n (iE.sum iG).Channel) =>
        qWordHandleDep (fun k C => (S k C).passRight) (iK.sum iG) (iE.sum iG) (lendSum lK lG)
          (lendSum lE lG) b.own b.codec x.1 (ch, x.2.1.2) x.2.2)
      (input := inEnc n (iE.sum iG).Channel) (by unfold inEnc encHandlerCall Input; fun_prop) ?_
    rintro (ch | ch)
    · exact (b.handle.preprocess (by unfold encHandlerCall Input; fun_prop :
        ComputableInPolyTime (fun x : Input n (iE.sum iG).Channel =>
          (x.1, (ch, x.2.1.2), x.2.2)) _ _)).of_eq fun x => (ownWord_eq b ch x.1 x.2.1.2 x.2.2).symm
    · exact (forwardWord_ppt b hn hcard ch).of_eq fun x =>
        (forwardWord_eq b ch x.1 x.2.1.2 x.2.2).symm
  preserve := by
    rintro p ⟨ch | ch, word⟩ s out hout
    · rw [ownWord_eq] at hout
      exact b.preserve p (ch, word) s out hout
    · change (S p.secParam p.corrupted).State at s
      rw [forwardWord_eq, forwardWord, OracleComp.mem_supportWith_map_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      let c := b.codec p.secParam p.corrupted
      exact (congrArg (fun z => (c.enc z).length) (c.decode_enc s)).trans_le (Nat.le_add_right _ _)
  elementary k C q s := by
    rcases q with q | q
    · exact b.elementary k C q s
    · erw [Live.pass_setup, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial

/-- The extra setup branch returns a normalized prefix of the imported reply. -/
theorem reply
    (h : QMachine.IsDepReplyBounded S (iK.sum iG) iE (lendSum lK lG))
    (hg : iG.UniformNormalization) :
    QMachine.IsDepReplyBounded (fun k C => (S k C).passRight)
      (iK.sum iG) (iE.sum iG) (lendSum lK lG) := by
  obtain ⟨b, hb, hfit⟩ := h
  obtain ⟨g, hpoly, hg⟩ := hg.exists_reply_take_bound n
  refine ⟨fun p => b p + g p, hb.add hpoly, fun p q pos s x hx => ?_⟩
  change (S p.secParam p.corrupted).State at s
  rcases q with j | j
  · exact (hfit p j pos s x hx).trans (Nat.le_add_right _ _)
  · erw [Live.pass_setup, qLowerWith_map, qLowerWith_query_inr] at hx
    erw [Functor.map_map, Functor.map_map] at hx
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact (hg p j w).trans (Nat.le_add_left _ _)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT.Pass
end
