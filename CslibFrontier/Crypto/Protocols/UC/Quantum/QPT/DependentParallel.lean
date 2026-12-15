/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ParallelRight
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict quantum PPT for dependent parallel families

## Main definitions

`DepQPTCertificate.parallelPair` certifies independent parallel composition with typed ports
and lent registers that depend on the security parameter.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum
namespace DepParallel
open FullParallel

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open QMachine.Parallel (Closed pair leftWires rightWires)

private def parShift (right : Bool) (L p : ℕ) : ℕ :=
  if p < L then p else L + 2 * (p - L) + right.toNat

private theorem parShift_left {A B L : Type} (a : WirePos A) (b : WirePos B)
    {k : ℕ} (e : L ≃ Fin k) (v : A ⊕ L) :
    ((leftWires A B L).trans (WirePos.frame (WirePos.interleave a b) k e)) v =
      parShift false k (WirePos.frame a k e v) := by
  cases v with
  | inl v =>
    change k + (2 * a v) = parShift false k (k + a v)
    simp [parShift, show ¬ k + a v < k by omega]
  | inr v =>
    change (e v).val = parShift false k (e v).val
    simp [parShift, (e v).isLt]

private theorem parShift_right {A B L : Type} (a : WirePos A) (b : WirePos B)
    {k : ℕ} (e : L ≃ Fin k) (v : B ⊕ L) :
    ((rightWires A B L).trans (WirePos.frame (WirePos.interleave a b) k e)) v =
      parShift true k (WirePos.frame b k e v) := by
  cases v with
  | inl v =>
    change k + (2 * b v + 1) = parShift true k (k + b v)
    simp [parShift, show ¬ k + b v < k by omega, Nat.add_assoc]
  | inr v =>
    change (e v).val = parShift true k (e v).val
    simp [parShift, (e v).isLt]

private def pack (x : List Bool × List Bool) : List Bool := encProd encBits encBits x

private theorem pack_ppt : ComputableInPolyTime pack (encProd encBits encBits) encBits :=
  .of_eq fun _ => rfl

private def updateWord (right : Bool) (r : List Bool × List Bool) (other : List Bool) :
    List Bool × List Bool :=
  (r.1, if right then pack (other, r.2) else pack (r.2, other))

private theorem branch_ppt {X : Type} {input : X ↪ List Bool} (right : Bool)
    {prog : X → FunctionOracleComp (DeviceOperation ⊕
      (DepWordInterface.const WordInterface.empty).Channel) (List Bool × List Bool)}
    {length : X → ℕ} {other : X → List Bool}
    (hprog : IsOraclePPTOn input (encProd encBits encBits) prog)
    (hl : ComputableInPolyTime length input encUnary) (ho : ComputableInPolyTime other input
      encBits) :
    IsOraclePPTOn input (encProd encBits encBits)
      (fun x => (fun r => updateWord right r (other x)) <$>
        ProbOracleComp.simulate (remapQuery (parShift right (length x))) (prog x)) := by
  have hrs := IsOraclePPTOn.simulate_remapQuery hprog (φ := fun x k => parShift right (length x) k)
    (by
      have hlen := hl.comp (fst input encUnary)
      cases right <;> polytime [parShift])
  cases right <;> apply hrs.map_with <;> unfold updateWord <;>
    have hx := ho.comp (fst input (encProd encBits encBits)) <;>
    have hp := pack_ppt <;> realize_ppt

variable {n : ℕ} {OA OB : ℕ → Type} {ιA ιB : ℕ → Type}
  {LA : ∀ κ, ιA κ → Type} {LB : ∀ κ, ιB κ → Type} {EA : ∀ κ, ιA κ → Type} {EB : ∀ κ, ιB κ → Type}
  {A : (κ : ℕ) → Finset (Fin n) → Closed (OA κ) (LA κ) (EA κ)}
  {B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)}
  {iA : DepWordInterface EA} {iB : DepWordInterface EB}
  {ca : ∀ κ, ιA κ → ℕ} {cb : ∀ κ, ιB κ → ℕ}
  {la : ∀ κ q, LA κ q ≃ Fin (ca κ q)} {lb : ∀ κ q, LB κ q ≃ Fin (cb κ q)}

private abbrev pairMachine (A : (κ : ℕ) → Finset (Fin n) → Closed (OA κ) (LA κ) (EA κ))
    (B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)) :=
  fun κ C => pair (A κ C) (B κ C)

private abbrev pairOwn (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb) :=
  fun κ => WirePos.interleave (a.own κ) (b.own κ)

private abbrev pairCodec (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb) :
    DepQStateCodec (pairMachine A B) :=
  fun κ C => (a.codec κ C).qprod (b.codec κ C)

private def normalState {M : (κ : ℕ) → Finset (Fin n) → Closed (OA κ) (LA κ) (EA κ)}
    (a : DepQPTCertificate M (DepWordInterface.const WordInterface.empty) iA emptyLend la)
      (p : PPTParam n)
    (state : List Bool) : List Bool :=
  (a.codec p.secParam p.corrupted).enc ((a.codec p.secParam p.corrupted).decode state)

private theorem pairLeft_word (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
      (p : PPTParam n)
    (ch : iA.Channel) (word state : List Bool) :
    qWordHandleDep (pairMachine A B) (DepWordInterface.const WordInterface.empty) (iA.sum iB)
      emptyLend (DepWordInterface.lendSum la lb)
        (pairOwn a b) (pairCodec a b) p (.inl ch, word) state =
      (fun r => updateWord false r (normalState b p (dropDelimited state))) <$>
        ProbOracleComp.simulate (remapQuery (parShift false (ca p.secParam (iA.decodeQuery
          p.secParam ch word))))
          (qWordHandleDep A (DepWordInterface.const WordInterface.empty) iA emptyLend la a.own
            a.codec p (ch, word) (undelimit state)) := by
  let q := iA.decodeQuery p.secParam ch word
  let st := (a.codec p.secParam p.corrupted).decode (undelimit state)
  let other := (b.codec p.secParam p.corrupted).decode (dropDelimited state)
  let prog := ((A p.secParam p.corrupted).handle q).run st
  let pos := WirePos.frame (a.own p.secParam) (ca p.secParam q) (la p.secParam q)
  let dest := WirePos.frame (pairOwn a b p.secParam) (ca p.secParam q) (la p.secParam q)
  let out (r : EA p.secParam q × ((A p.secParam p.corrupted).State × (B p.secParam
    p.corrupted).State)) :=
    (iA.reply p.secParam q r.1, (pairCodec a b p.secParam p.corrupted).enc r.2)
  unfold qWordHandleDep qWordHandle
  change out <$> qLowerWith WordInterface.empty _ dest p.replyBound
    ((fun r : EA p.secParam q × (A p.secParam p.corrupted).State => (r.1, r.2, other)) <$>
      ProbOracleComp.simulate (wireMap (leftWires _ _ (LA p.secParam q))) prog) =
    _ <$> ProbOracleComp.simulate _ (_ <$> qLowerWith WordInterface.empty _ pos p.replyBound prog)
  rw [qLowerWith_map, qLowerWith_simulate_wireMap, ProbOracleComp.simulate_map,
    simulate_remapQuery_qLowerWith _ _ pos _
      (parShift false (ca p.secParam q)) (parShift_left (a.own p.secParam) (b.own p.secParam) (la
        p.secParam q))]
  simp only [Functor.map_map]
  rfl

private theorem pairRight_word (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb)
      (p : PPTParam n)
    (ch : iB.Channel) (word state : List Bool) :
    qWordHandleDep (pairMachine A B) (DepWordInterface.const WordInterface.empty) (iA.sum iB)
      emptyLend (DepWordInterface.lendSum la lb)
        (pairOwn a b) (pairCodec a b) p (.inr ch, word) state =
      (fun r => updateWord true r (normalState a p (undelimit state))) <$>
        ProbOracleComp.simulate (remapQuery (parShift true (cb p.secParam (iB.decodeQuery p.secParam
          ch word))))
          (qWordHandleDep B (DepWordInterface.const WordInterface.empty) iB emptyLend lb b.own
            b.codec p (ch, word) (dropDelimited state)) := by
  let q := iB.decodeQuery p.secParam ch word
  let st := (b.codec p.secParam p.corrupted).decode (dropDelimited state)
  let other := (a.codec p.secParam p.corrupted).decode (undelimit state)
  let prog := ((B p.secParam p.corrupted).handle q).run st
  let pos := WirePos.frame (b.own p.secParam) (cb p.secParam q) (lb p.secParam q)
  let dest := WirePos.frame (pairOwn a b p.secParam) (cb p.secParam q) (lb p.secParam q)
  let out (r : EB p.secParam q × ((A p.secParam p.corrupted).State × (B p.secParam
    p.corrupted).State)) :=
    (iB.reply p.secParam q r.1, (pairCodec a b p.secParam p.corrupted).enc r.2)
  unfold qWordHandleDep qWordHandle
  change out <$> qLowerWith WordInterface.empty _ dest p.replyBound
    ((fun r : EB p.secParam q × (B p.secParam p.corrupted).State => (r.1, other, r.2)) <$>
      ProbOracleComp.simulate (wireMap (rightWires _ _ (LB p.secParam q))) prog) =
    _ <$> ProbOracleComp.simulate _ (_ <$> qLowerWith WordInterface.empty _ pos p.replyBound prog)
  rw [qLowerWith_map, qLowerWith_simulate_wireMap, ProbOracleComp.simulate_map,
    simulate_remapQuery_qLowerWith _ _ pos _
      (parShift true (cb p.secParam q)) (parShift_right (a.own p.secParam) (b.own p.secParam) (lb
        p.secParam q))]
  simp only [Functor.map_map]
  rfl

private abbrev PairInput (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool
private abbrev pairInputEnc (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private theorem pairHandle_ppt (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb) :
    IsOraclePPTOn (pairInputEnc n (iA.sum iB).Channel) (encProd encBits encBits)
      (fun x => qWordHandleDep (pairMachine A B) (DepWordInterface.const WordInterface.empty)
        (iA.sum iB)
        emptyLend (DepWordInterface.lendSum la lb) (pairOwn a b) (pairCodec a b) x.1 x.2.1 x.2.2) :=
          by
  let I := pairInputEnc n (iA.sum iB).Channel
  refine IsOraclePPTOn.finite_cases
    (tag := fun x : PairInput n (iA.sum iB).Channel => x.2.1.1)
    (tagEncoding := encFinite (iA.sum iB).Channel)
    (branch := fun ch (x : PairInput n (iA.sum iB).Channel) =>
      qWordHandleDep (pairMachine A B) (DepWordInterface.const WordInterface.empty) (iA.sum iB)
        emptyLend (DepWordInterface.lendSum la lb) (pairOwn a b) (pairCodec a b) x.1 (ch, x.2.1.2)
          x.2.2)
    (input := I) (by unfold I pairInputEnc encHandlerCall; fun_prop) ?_
  rintro (ch | ch)
  · have hprog := a.handle.preprocess (by unfold I pairInputEnc encHandlerCall; realize_ppt :
      ComputableInPolyTime (fun x : PairInput n (iA.sum iB).Channel =>
        (x.1, (ch, x.2.1.2), undelimit x.2.2)) I _)
    have hlen := a.lendCard.comp (by unfold I pairInputEnc encHandlerCall; fun_prop :
      ComputableInPolyTime (fun x : PairInput n (iA.sum iB).Channel => (x.1, ch, x.2.1.2)) I _)
    have hs := b.normalize.comp (by unfold I pairInputEnc encHandlerCall; realize_ppt :
      ComputableInPolyTime (fun x : PairInput n (iA.sum iB).Channel =>
        (x.1, dropDelimited x.2.2)) I _)
    exact (branch_ppt false hprog hlen hs).of_eq fun x =>
      (pairLeft_word a b x.1 ch x.2.1.2 x.2.2).symm
  · have hprog := b.handle.preprocess (by unfold I pairInputEnc encHandlerCall; realize_ppt :
      ComputableInPolyTime (fun x : PairInput n (iA.sum iB).Channel =>
        (x.1, (ch, x.2.1.2), dropDelimited x.2.2)) I _)
    have hlen := b.lendCard.comp (by unfold I pairInputEnc encHandlerCall; fun_prop :
      ComputableInPolyTime (fun x : PairInput n (iA.sum iB).Channel => (x.1, ch, x.2.1.2)) I _)
    have hs := a.normalize.comp (by unfold I pairInputEnc encHandlerCall; realize_ppt :
      ComputableInPolyTime (fun x : PairInput n (iA.sum iB).Channel => (x.1, undelimit x.2.2)) I _)
    exact (branch_ppt true hprog hlen hs).of_eq fun x =>
      (pairRight_word a b x.1 ch x.2.1.2 x.2.2).symm

private theorem pairInit_ppt (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb) :
    IsPPTOn (encPPTParam n) encBits (fun p =>
      (pairCodec a b p.secParam p.corrupted).enc <$>
        (pairMachine A B p.secParam p.corrupted).init) := by
  let input := encPPTParam n
  let pA (p : PPTParam n) : ProbComp (List Bool) :=
    (a.codec p.secParam p.corrupted).enc <$> (A p.secParam p.corrupted).init
  let pB (p : PPTParam n) : ProbComp (List Bool) :=
    (b.codec p.secParam p.corrupted).enc <$> (B p.secParam p.corrupted).init
  have ha : IsPPTOn input encBits pA := a.init
  have hb : IsPPTOn input encBits pB := b.init
  have hpack : ComputableInPolyTime
      (fun x : (PPTParam n × List Bool) × List Bool => pack (x.2, x.1.2))
      (encProd (encProd input encBits) encBits) encBits :=
    pack_ppt.comp ((snd _ _).prod ((snd input encBits).comp (fst _ _)))
  have ha' : IsPPTOn (encProd input encBits) encBits (fun x : PPTParam n × List Bool => pA x.1) :=
    IsPPTOn.preprocess (prepare := fun x : PPTParam n × List Bool => x.1) ha
      (ComputableInPolyTime.fst input encBits)
  have hmap : IsPPTOn (encProd input encBits) encBits
      (fun x : PPTParam n × List Bool => (fun va => pack (va, x.2)) <$> pA x.1) :=
    IsPPTOn.map_with (input := encProd input encBits) (left := encBits) (right := encBits)
      (program := fun x : PPTParam n × List Bool => pA x.1)
      (f := fun x va => pack (va, x.2)) ha' hpack
  have hp := IsPPTOn.bind (IsPPTOn.keep_input hb) hmap
  refine hp.congr fun p => ?_
  rw [bind_map_left]
  let encA := (a.codec p.secParam p.corrupted).enc
  let encB := (b.codec p.secParam p.corrupted).enc
  let initA := (A p.secParam p.corrupted).init
  let initB := (B p.secParam p.corrupted).init
  change ProbComp.eval ((encB <$> initB) >>= fun vb =>
      (fun va => pack (va, vb)) <$> (encA <$> initA)) =
    ProbComp.eval ((fun z => pack (encA z.1, encB z.2)) <$>
      (initB >>= fun t => initA >>= fun s => pure (s, t)))
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
  simp only [← PMF.bind_pure_comp]
  rfl

private theorem pairNormalize_ppt (a : DepQPTCertificate A
  (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb) :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      let codec := pairCodec a b x.1.secParam x.1.corrupted
      codec.enc (codec.decode x.2)) (encProd (encPPTParam n) encBits) encBits := by
  have h := pack_ppt
  exact (by realize_ppt : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
    pack ((a.codec x.1.secParam x.1.corrupted).enc
        ((a.codec x.1.secParam x.1.corrupted).decode (undelimit x.2)),
      (b.codec x.1.secParam x.1.corrupted).enc
        ((b.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2))))
    (encProd (encPPTParam n) encBits) encBits).of_enc_eq fun _ => rfl

/-- Independent strict QPT closed machines retain their state codecs and lend orders when paired. -/
def _root_.Cslib.Crypto.Protocols.UC.Quantum.DepQPTCertificate.parallelPair
    (a : DepQPTCertificate A (DepWordInterface.const WordInterface.empty) iA emptyLend la)
    (b : DepQPTCertificate B (DepWordInterface.const WordInterface.empty) iB emptyLend lb) :
    DepQPTCertificate (fun κ C => pair (A κ C) (B κ C))
      (DepWordInterface.const WordInterface.empty) (iA.sum iB) emptyLend
        (DepWordInterface.lendSum la lb) where
  codec := pairCodec a b
  own := pairOwn a b
  init := pairInit_ppt a b
  handle := pairHandle_ppt a b
  normalize := pairNormalize_ppt a b
  lendCard := by
    let X := PPTParam n × ((iA.Channel ⊕ iB.Channel) × List Bool)
    let enc := encProd (encPPTParam n) (encProd (encFinite (iA.Channel ⊕ iB.Channel)) encBits)
    refine ComputableInPolyTime.finite_cases (input := enc) (tagEncoding := encFinite _)
      (tag := fun x : X => x.2.1)
      (branch := fun ch x => Sum.elim (ca x.1.secParam) (cb x.1.secParam)
        ((iA.sum iB).decodeQuery x.1.secParam ch x.2.2)) (by unfold enc; realize_ppt) ?_
    rintro (ch | ch)
    · exact a.lendCard.comp (g := fun x : X => (x.1, ch, x.2.2)) (by unfold enc; realize_ppt)
    · exact b.lendCard.comp (g := fun x : X => (x.1, ch, x.2.2)) (by unfold enc; realize_ppt)
  growth p w := 2 * a.growth p w + b.growth p w
  growth_poly := by
    have ha := a.growth_poly
    have hb := b.growth_poly
    growth_poly
  preserve := by
    have splitL (u v : List Bool) : undelimit (pack (u, v)) = u :=
      undelimit_delimit_append _ _
    have splitR (u v : List Bool) : dropDelimited (pack (u, v)) = v :=
      dropDelimited_delimit_append _ _
    have plen (u v : List Bool) : (pack (u, v)).length = 2 * u.length + 1 + v.length := by
      exact length_encProd encBits encBits (u, v)
    rintro p ⟨ch | ch, word⟩ ⟨s, t⟩ out hout
    · let u := (a.codec p.secParam p.corrupted).enc s
      let v := (b.codec p.secParam p.corrupted).enc t
      rw [pairLeft_word, OracleComp.mem_supportWith_map_iff] at hout
      obtain ⟨r, hr, rfl⟩ := hout
      have hr' := support_simulate_remapQuery_subset _ _ hr
      change r ∈ OracleComp.support
        (qWordHandleDep A (DepWordInterface.const WordInterface.empty) iA emptyLend la a.own a.codec
          p (ch, word)
          (undelimit (pack (u, v)))) at hr'
      rw [splitL] at hr'
      have ha := a.preserve p (ch, word) s r hr'
      have hv : normalState b p (dropDelimited (pack (u, v))) = v := by
        rw [splitR, normalState]
        exact congrArg _ ((b.codec p.secParam p.corrupted).decode_enc t)
      change (pack (r.2, normalState b p (dropDelimited (pack (u, v))))).length ≤
        (pack (u, v)).length + (2 * a.growth p word + b.growth p word)
      rw [hv, plen, plen]
      change r.2.length ≤ u.length + a.growth p word at ha
      omega
    · let u := (a.codec p.secParam p.corrupted).enc s
      let v := (b.codec p.secParam p.corrupted).enc t
      rw [pairRight_word, OracleComp.mem_supportWith_map_iff] at hout
      obtain ⟨r, hr, rfl⟩ := hout
      have hr' := support_simulate_remapQuery_subset _ _ hr
      change r ∈ OracleComp.support
        (qWordHandleDep B (DepWordInterface.const WordInterface.empty) iB emptyLend lb b.own b.codec
          p (ch, word)
          (dropDelimited (pack (u, v)))) at hr'
      rw [splitR] at hr'
      have hb := b.preserve p (ch, word) t r hr'
      have hu : normalState a p (undelimit (pack (u, v))) = u := by
        rw [splitL, normalState]
        exact congrArg _ ((a.codec p.secParam p.corrupted).decode_enc s)
      change (pack (normalState a p (undelimit (pack (u, v))), r.2)).length ≤
        (pack (u, v)).length + (2 * a.growth p word + b.growth p word)
      rw [hu, plen, plen]
      change r.2.length ≤ v.length + b.growth p word at hb
      omega
  elementary κ C q s := by
    change (A κ C).State × (B κ C).State at s
    rcases q with q | q
    · let packLeft (x : EA κ q × (A κ C).State) : EA κ q × ((A κ C).State × (B κ C).State) :=
        (x.1, x.2, s.2)
      change OracleComp.QueriesSatisfy IsElementaryReq (packLeft <$> ProbOracleComp.simulate
        (wireMap (leftWires (OA κ) (OB κ) (LA κ q))) (((A κ C).handle q).run s.1))
      rw [OracleComp.queriesSatisfy_map_iff]
      exact queriesSatisfy_simulate_wireMap _ _ (a.elementary κ C q s.1)
    · let packRight (x : EB κ q × (B κ C).State) : EB κ q × ((A κ C).State × (B κ C).State) :=
        (x.1, s.1, x.2)
      change OracleComp.QueriesSatisfy IsElementaryReq (packRight <$> ProbOracleComp.simulate
        (wireMap (rightWires (OA κ) (OB κ) (LB κ q))) (((B κ C).handle q).run s.2))
      rw [OracleComp.queriesSatisfy_map_iff]
      exact queriesSatisfy_simulate_wireMap _ _ (b.elementary κ C q s.2)

end DepParallel
end Cslib.Crypto.Protocols.UC.Quantum
