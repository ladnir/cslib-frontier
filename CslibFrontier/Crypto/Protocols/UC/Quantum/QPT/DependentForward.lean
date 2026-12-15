/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentParallel
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict quantum PPT for dependent port forwarding

## Main definitions

`DepQPTCertificate.keepRight` certifies a closed backend serving a security-dependent right port
while forwarding the left port with the supplied uniform normalization and lending certificates.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum
namespace DepForward
open FullParallel

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open QMachine.Parallel (Closed keepRight)

variable {n : ℕ} {OB : ℕ → Type} {ιA ιB : ℕ → Type} {LA : ∀ κ, ιA κ → Type} {LB : ∀ κ, ιB κ → Type}
  {EA : ∀ κ, ιA κ → Type} {EB : ∀ κ, ιB κ → Type}
  {B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)}
  {iA : DepWordInterface EA} {iB : DepWordInterface EB}
  {ca : ∀ κ, ιA κ → ℕ} {cb : ∀ κ, ιB κ → ℕ}
  {la : ∀ κ q, LA κ q ≃ Fin (ca κ q)} {lb : ∀ κ q, LB κ q ≃ Fin (cb κ q)}

private abbrev rightMachine (B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)) :=
  fun κ C => keepRight (B κ C) (LA κ) (EA κ)

private abbrev In := PPTParam n × ((iA.sum iB).Channel × List Bool) × List Bool

private abbrev inEnc (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private def forwardWord (b : DepQPTCertificate B
  (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
    (ch : iA.Channel) (p : PPTParam n) (word st : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iA.Channel) (List Bool × List Bool) :=
  let q := iA.decodeQuery p.secParam ch word
  let codec := b.codec p.secParam p.corrupted
  (fun r => (iA.reply p.secParam q (iA.decodeReply p.secParam q r), codec.enc (codec.decode st)))
    <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query (.inr ch, (encProd encBits (encList encUnary))
        (iA.requestNormalize p.secParam ch word, List.range (ca p.secParam q))))

private theorem forwardWord_eq (b : DepQPTCertificate B
  (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
    (ch : iA.Channel) (p : PPTParam n) (word st : List Bool) :
    qWordHandleDep (rightMachine (LA := LA) (EA := EA) B) iA (iA.sum iB) la
      (DepWordInterface.lendSum la lb)
        b.own b.codec p (.inl ch, word) st =
      forwardWord (ca := ca) b ch p word st := by
  let q := iA.decodeQuery p.secParam ch word
  have hq := (iA.atParam p.secParam).request_decodeQuery ch word
  unfold qWordHandleDep qWordHandle forwardWord
  change _ <$> qLowerWith (iA.atParam p.secParam) (la p.secParam) (WirePos.frame (b.own p.secParam)
    (ca p.secParam q) (la p.secParam q)) p.replyBound
    ((StateT.lift (ProbOracleComp.query (.inr ⟨q, Function.Embedding.inr⟩))).run _) = _
  rw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_query_inr]
  have hp : lentPositions (WirePos.frame (b.own p.secParam) (ca p.secParam q)
      (la p.secParam q)) (la p.secParam q) Function.Embedding.inr = List.range (ca p.secParam q) :=
        by
    apply List.ext_getElem <;> simp [lentPositions]
  rw [hp, hq.1, hq.2]
  simp only [Functor.map_map]
  rfl

private theorem rightWord_eq (b : DepQPTCertificate B
  (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
    (ch : iB.Channel) (p : PPTParam n) (word st : List Bool) :
    qWordHandleDep (rightMachine (LA := LA) (EA := EA) B) iA (iA.sum iB) la
      (DepWordInterface.lendSum la lb)
        b.own b.codec p (.inr ch, word) st =
      ProbOracleComp.simulate (renameQuery addChannels)
        (qWordHandleDep B (DepWordInterface.const WordInterface.empty) iB emptyLend lb b.own b.codec
          p (ch, word) st) := by
  unfold qWordHandleDep qWordHandle
  rw [ProbOracleComp.simulate_map]
  let q := iB.decodeQuery p.secParam ch word
  let pos := WirePos.frame (b.own p.secParam) (cb p.secParam q) (lb p.secParam q)
  let prog := ((B p.secParam p.corrupted).handle q).run ((b.codec p.secParam p.corrupted).decode st)
  let out (r : EB p.secParam q × (B p.secParam p.corrupted).State) :=
    (iB.reply p.secParam q r.1, (b.codec p.secParam p.corrupted).enc r.2)
  change out <$> qLowerWith (iA.atParam p.secParam) (la p.secParam) pos p.replyBound
    (ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _)) prog) =
    out <$> ProbOracleComp.simulate (renameQuery addChannels)
      (qLowerWith WordInterface.empty (emptyLend p.secParam) pos p.replyBound prog)
  rw [qLowerWith_deviceAt]
  rfl

private theorem forwardWord_ppt (b : DepQPTCertificate B
  (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
    (hn : iA.UniformNormalization)
    (hcardA : ComputableInPolyTime
      (fun x : PPTParam n × (iA.Channel × List Bool) =>
        ca x.1.secParam (iA.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite iA.Channel) encBits)) encUnary)
    (ch : iA.Channel) :
    IsOraclePPTOn (inEnc n (iA.sum iB).Channel) (encProd encBits encBits)
      (fun x : In (n := n) (iA := iA) (iB := iB) =>
        forwardWord (ca := ca) b ch x.1 x.2.1.2 x.2.2) := by
  let I := inEnc n (iA.sum iB).Channel
  let pack (x : List Bool × List ℕ) := (encProd encBits (encList encUnary)) x
  have hpack : ComputableInPolyTime pack (encProd encBits (encList encUnary)) encBits :=
    .of_eq fun _ => rfl
  have hcard := hcardA.comp (by unfold I inEnc encHandlerCall; fun_prop :
    ComputableInPolyTime (fun x : In (n := n) (iA := iA) (iB := iB) => (x.1, ch, x.2.1.2))
      I _)
  have hnorm := hn.request.comp
    (by unfold I inEnc encHandlerCall DepWordInterface.normInput; realize_ppt :
      ComputableInPolyTime (fun x : In (n := n) (iA := iA) (iB := iB) =>
        (x.1.secParam, ch, x.2.1.2)) I _)
  have hlimit : ComputableInPolyTime (fun x : In (n := n) (iA := iA) (iB := iB) => x.1.replyBound)
      I encUnary := by unfold I inEnc encHandlerCall; fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ iA.Channel) (.inr ch)
    (hpack.comp (hnorm.prod (ComputableInPolyTime.range.comp hcard))) hlimit
  have hreply := hn.reply.comp
    (g := fun x : In (n := n) (iA := iA) (iB := iB) × List Bool =>
      (x.1.1.secParam, ch, x.2))
    (show ComputableInPolyTime _ (encProd I encBits) _ from by
      unfold I inEnc encHandlerCall DepWordInterface.normInput
      realize_ppt)
  have hstate := b.normalize.comp
    (by unfold I inEnc encHandlerCall; fun_prop :
      ComputableInPolyTime (fun x : In (n := n) (iA := iA) (iB := iB) × List Bool =>
        (x.1.1, x.1.2.2)) (encProd I encBits) _)
  refine (hq.map_with (f := fun (x : In (n := n) (iA := iA) (iB := iB)) r =>
    (iA.replyNormalize x.1.secParam ch r,
    (b.codec x.1.secParam x.1.corrupted).enc ((b.codec x.1.secParam x.1.corrupted).decode x.2.2)))
    (hreply.prod hstate)).of_eq fun x => ?_
  simp only [forwardWord, Function.comp_apply, pack, iA.reply_decodeReply,
    (iA.request_decodeQuery x.1.secParam ch x.2.1.2).1]

private theorem right_lendCard (b : DepQPTCertificate B
  (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
    (hcardA : ComputableInPolyTime
      (fun x : PPTParam n × (iA.Channel × List Bool) =>
        ca x.1.secParam (iA.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite iA.Channel) encBits)) encUnary) :
    ComputableInPolyTime
      (fun x : PPTParam n × ((iA.sum iB).Channel × List Bool) =>
        Sum.elim (ca x.1.secParam) (cb x.1.secParam) ((iA.sum iB).decodeQuery x.1.secParam x.2.1
          x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite (iA.sum iB).Channel) encBits)) encUnary := by
  refine finite_cases (tag := fun x : PPTParam n × ((iA.sum iB).Channel × List Bool) => x.2.1)
    (tagEncoding := encFinite (iA.sum iB).Channel)
    (branch := fun ch (x : PPTParam n × ((iA.sum iB).Channel × List Bool)) =>
      Sum.elim (ca x.1.secParam) (cb x.1.secParam) ((iA.sum iB).decodeQuery x.1.secParam ch x.2.2))
    (by fun_prop) ?_
  rintro (ch | ch)
  · exact hcardA.comp (g := fun x : PPTParam n × ((iA.sum iB).Channel × List Bool) =>
    (x.1, ch, x.2.2)) (by fun_prop)
  · exact b.lendCard.comp (g := fun x : PPTParam n × ((iA.sum iB).Channel × List Bool) =>
    (x.1, ch, x.2.2)) (by fun_prop)

end DepForward
open DepForward

open FullParallel Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open QMachine.Parallel (Closed keepRight)

variable {n : ℕ} {OB : ℕ → Type} {ιA ιB : ℕ → Type} {LA : ∀ κ, ιA κ → Type} {LB : ∀ κ, ιB κ → Type}
  {EA : ∀ κ, ιA κ → Type} {EB : ∀ κ, ιB κ → Type}
  {B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)}
  {iA : DepWordInterface EA} {iB : DepWordInterface EB}
  {ca : ∀ κ, ιA κ → ℕ} {cb : ∀ κ, ιB κ → ℕ}
  {la : ∀ κ q, LA κ q ≃ Fin (ca κ q)} {lb : ∀ κ q, LB κ q ≃ Fin (cb κ q)}

/-- A strict QPT backend can serve the right summand while forwarding the left summand in its
original lending order. Forwarded replies are charged to the activation's unary reply limit. -/
def DepQPTCertificate.keepRight (b : DepQPTCertificate B
  (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
    (hn : iA.UniformNormalization)
    (hcardA : ComputableInPolyTime
      (fun x : PPTParam n × (iA.Channel × List Bool) =>
        ca x.1.secParam (iA.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite iA.Channel) encBits)) encUnary) :
    DepQPTCertificate (fun κ C => keepRight (B κ C) (LA κ) (EA κ)) iA (iA.sum iB) la
      (DepWordInterface.lendSum la lb) where
  codec := b.codec
  own := b.own
  init := b.init
  normalize := b.normalize
  lendCard := right_lendCard b hcardA
  growth := b.growth
  growth_poly := b.growth_poly
  handle := by
    refine IsOraclePPTOn.finite_cases (tag := fun x : PPTParam n × ((iA.sum iB).Channel × List Bool)
      × List Bool =>
        x.2.1.1) (tagEncoding := encFinite (iA.sum iB).Channel)
      (branch := fun ch (x : PPTParam n × ((iA.sum iB).Channel × List Bool) × List Bool) =>
        qWordHandleDep (fun κ C => QMachine.Parallel.keepRight (B κ C) (LA κ) (EA κ))
        iA (iA.sum iB) la (DepWordInterface.lendSum la lb) b.own b.codec x.1 (ch, x.2.1.2) x.2.2)
      (input := inEnc n (iA.sum iB).Channel) (by unfold inEnc encHandlerCall; fun_prop) ?_
    rintro (ch | ch)
    · exact (forwardWord_ppt b hn hcardA ch).of_eq fun x =>
      (forwardWord_eq b ch x.1 x.2.1.2 x.2.2).symm
    · exact (renameQuery_ppt (b.handle.preprocess (by unfold encHandlerCall; fun_prop :
          ComputableInPolyTime
            (fun x : PPTParam n × ((iA.sum iB).Channel × List Bool) × List Bool =>
              (x.1, (ch, x.2.1.2), x.2.2)) _ _)) addChannels).of_eq fun x =>
        (rightWord_eq b ch x.1 x.2.1.2 x.2.2).symm
  preserve := by
    rintro p ⟨ch | ch, word⟩ s out hout
    · change (B p.secParam p.corrupted).State at s
      rw [forwardWord_eq, forwardWord, OracleComp.mem_supportWith_map_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      let c := b.codec p.secParam p.corrupted
      exact (congrArg (fun z => (c.enc z).length) (c.decode_enc s)).trans_le (Nat.le_add_right _ _)
    · rw [rightWord_eq] at hout
      exact b.preserve p (ch, word) s out (support_renameQuery_subset _ _ hout)
  elementary κ C q s := by
    rcases q with q | q
    · change OracleComp.QueriesSatisfy IsElementaryReq
        ((StateT.lift (ProbOracleComp.query _)).run s)
      rw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial
    · exact elementary_deviceAt _ _ (b.elementary κ C q s)

end Cslib.Crypto.Protocols.UC.Quantum
