/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.FiniteLower
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Strict quantum PPT certificates for fixed finite controllers

## Main definitions

`fixedFiniteQPTCertificate` uses finite dispatch for a controller that varies only with the
corruption set. Its uniform program takes the imported reply limit as a run-time input.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Probability Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime

section Certificate

variable {n : ℕ} {O ιI ιE : Type} {LI I : ιI → Type} {LE E : ιE → Type}
  [Finite ιE] [∀ i, Finite (I i)] [∀ q, Finite (E q)]
  (M : Finset (Fin n) → QMachine O LI I LE E) [∀ C, Finite (M C).State]
  (iI : WordInterface I) (iE : WordInterface E)
  {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i))
  {cardE : ιE → ℕ} (lendE : ∀ q, LE q ≃ Fin (cardE q)) (own : WirePos O)

omit [Finite ιE] [∀ i, Finite (I i)] [∀ q, Finite (E q)] [∀ C, Finite (M C).State] in
private theorem stateNonempty (C : Finset (Fin n)) : Nonempty (M C).State :=
  let ⟨s, _⟩ := (M C).init.eval.support_nonempty
  ⟨s⟩

private def controllerCodec (C : Finset (Fin n)) : WordCodec (M C).State :=
  let _ := stateNonempty M C
  fixedFiniteStateCodec (M C).State

omit [Finite ιE] [∀ i, Finite (I i)] [∀ q, Finite (E q)] in
private theorem controllerDecode (C : Finset (Fin n)) :
    ComputableInPolyTime (controllerCodec M C).decode encBits (encFinite (M C).State) :=
  let _ := stateNonempty M C
  computable_fixedFiniteStateDecode (M C).State

private abbrev HandlerData (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool

private abbrev HandlerInput (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private def controllerBranch (C : Finset (Fin n)) (x : PPTParam n ×
    (iE.Channel × List Bool) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  let q := iE.decodeQuery x.2.1.1 x.2.1.2
  (fun result => (iE.reply q result.1, (controllerCodec M C).enc result.2)) <$>
    qLowerWith iI lendI (WirePos.frame own (cardE q) (lendE q)) x.1.replyBound
      (((M C).handle q).run ((controllerCodec M C).decode x.2.2))

private theorem controllerBranch_ppt
    (hD : ∀ C q s, AreDyadicDraws (((M C).handle q).run s))
    (hE : ∀ C q s, OracleComp.QueriesSatisfy IsElementaryReq (((M C).handle q).run s))
    (C : Finset (Fin n)) :
    IsOraclePPTOn (HandlerInput n iE.Channel) (encProd encBits encBits)
      (controllerBranch M iI iE lendI lendE own C) := by
  let input := HandlerInput n iE.Channel
  have htag : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (iE.decodeQuery x.2.1.1 x.2.1.2, (controllerCodec M C).decode x.2.2))
      input (encProd (encFinite ιE) (encFinite (M C).State)) :=
    ((computable_fixedDecodeQuery iE).comp ((fst _ _).comp (snd _ _))).prod
      ((controllerDecode M C).comp ((snd _ _).comp (snd _ _)))
  have hlimit : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.replyBound)
      input encUnary := by
    dsimp only [input, HandlerInput, encHandlerCall]
    fun_prop
  unfold controllerBranch
  refine IsOraclePPTOn.finite_cases (tag := fun x : HandlerData n iE.Channel =>
    (iE.decodeQuery x.2.1.1 x.2.1.2,
      (controllerCodec M C).decode x.2.2))
    (branch := fun (r : ιE × (M C).State) (x : HandlerData n iE.Channel) =>
      (fun out => (iE.reply r.1 out.1, (controllerCodec M C).enc out.2)) <$>
        qLowerWith iI lendI (WirePos.frame own (cardE r.1) (lendE r.1)) x.1.replyBound
          (((M C).handle r.1).run r.2)) htag ?_
  rintro ⟨q, s⟩
  have hact := isOraclePPTOn_fixedLower (output := encFinite (E q × (M C).State))
    iI lendI (WirePos.frame own (cardE q) (lendE q)) hlimit (((M C).handle q).run s)
    (hD C q s) (hE C q s)
  exact hact.map (of_finite fun out : E q × (M C).State =>
    (iE.reply q out.1, (controllerCodec M C).enc out.2))

/-- A quantum UC family that varies only with the fixed finite set of corruptions admits
a native strict QPT certificate. The imported reply length cap is part of the runtime input.
The typed activations are fixed trees with finite response types and are compiled by finite
dispatch, including at private draws; the certificate introduces no asymptotic claim
about profiles whose types or activation programs vary with the security parameter. -/
def fixedFiniteQPTCertificate
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw (M C).init)
    (hD : ∀ C q s, AreDyadicDraws (((M C).handle q).run s))
    (hE : ∀ C q s, OracleComp.QueriesSatisfy IsElementaryReq (((M C).handle q).run s)) :
    QPTCertificate (fun (_ : ℕ) C => M C) iI iE (fun _ => lendI) (fun _ => lendE) where
  codec := fun _ => controllerCodec M
  own := fun _ => own
  init := by
    refine isPPTOn_fixedDispatch (tag := PPTParam.corrupted)
      (branch := fun C (_ : PPTParam n) => (controllerCodec M C).enc <$> (M C).init)
      (etag := encFinite (Finset (Fin n))) (by fun_prop) ?_
    intro C
    have hdraw := isPPTOn_fixedDyadic (encPPTParam n) (encFinite (M C).State) (M C).init (hinit C)
    simpa only [controllerCodec, fixedFiniteStateCodec_enc, Function.comp_apply] using
      hdraw.map (id' (encIn := encFinite (M C).State)).encoding_comp
  handle := by
    refine IsOraclePPTOn.finite_cases (tag := fun x : HandlerData n iE.Channel => x.1.corrupted)
      (tagEncoding := encFinite (Finset (Fin n)))
      (branch := controllerBranch M iI iE lendI lendE own) (by
        dsimp only [HandlerInput, encHandlerCall]
        fun_prop)
      (controllerBranch_ppt M iI iE lendI lendE own hD hE)
  normalize := by
    refine finite_cases (tag := fun x : PPTParam n × List Bool => x.1.corrupted)
      (tagEncoding := encFinite (Finset (Fin n)))
      (branch := fun C (x : PPTParam n × List Bool) =>
        (controllerCodec M C).enc ((controllerCodec M C).decode x.2))
      (by fun_prop) ?_
    intro C
    simpa only [controllerCodec, fixedFiniteStateCodec_enc, Function.comp_apply] using
      ((controllerDecode M C).comp (snd _ _)).encoding_comp
  lendCard := (of_finite cardE).comp ((computable_fixedDecodeQuery iE).comp (snd _ _))
  growth := fun _ _ => Finset.univ.sup fun C => Nat.card (M C).State
  growth_poly := .const _
  preserve := by
    intro p request s result hr
    rw [qWordHandleDep, qWordHandle, OracleComp.mem_supportWith_map_iff] at hr
    obtain ⟨out, _, rfl⟩ := hr
    have hlen := length_encFinite_lt out.2
    have hcap := Finset.le_sup (f := fun C => Nat.card (M C).State) (Finset.mem_univ p.corrupted)
    simpa only [controllerCodec, fixedFiniteStateCodec_enc] using hlen.le.trans
      (hcap.trans (Nat.le_add_left _ _))
  elementary := fun _ => hE

end Certificate
end Cslib.Crypto.Protocols.UC.Quantum
