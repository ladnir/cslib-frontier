/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.HybridWrap
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import CslibFrontier.Tactic.RealizePPT

/-!
# Word operations for the lifted child simulator
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

/-- Two true bits select the child's routed network. Short requests use the
ordinary default of the sum decoder at each missing position. -/
@[expose] def isChild (w : List Bool) : Bool := w.headD false && w.tail.headD false

/-- Insert the two tags into the request field, preserving every loan position. -/
@[expose] def embed (w : List Bool) : List Bool :=
  let x := callDecoder.decode w
  encProd encBits (encList encUnary) (true :: true :: x.1, x.2)

/-- Read the child payload after truncation. An unexpected branch decodes as rejection. -/
@[expose] def project (w : List Bool) : List Bool := if isChild w then w.tail.tail else []

theorem isChild_ppt : ComputableInPolyTime isChild encBits encBool := by
  unfold isChild
  realize_ppt

theorem embed_ppt : ComputableInPolyTime embed encBits encBits := by
  have _ := callDecoder.computableInPolyTime
  polytime [embed]

theorem project_ppt : ComputableInPolyTime project encBits encBits := by
  exact ComputableInPolyTime.ite isChild_ppt (by realize_ppt) (.const [])

/-- A device operation keeps its placement. A child call is retagged without
changing the order of the unary wire positions or reading beyond the caller's cap. -/
@[expose] def relay (cap : ℕ) :
    (DeviceOperation ⊕ Unit) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ Unit) (List Bool)
  | (.inl d, w) => List.take 1 <$> remapQuery id (.inl d, w)
  | (.inr _, w) => project <$> (List.take cap <$> ProbOracleComp.query (.inr (), embed w))

theorem relay_ppt {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} (hcap : ComputableInPolyTime cap input encUnary) :
    IsOraclePPTOn
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Unit)) encBits)) encBits
      (fun x => relay (cap x.1) x.2) := by
  let enc := encProd input (encProd (encFinite (DeviceOperation ⊕ Unit)) encBits)
  let X := α × ((DeviceOperation ⊕ Unit) × List Bool)
  have hw : ComputableInPolyTime (fun x : X => x.2.2) enc encBits := by
    unfold enc X
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc)
    (tagEncoding := encFinite (DeviceOperation ⊕ Unit)) (tag := fun x : X => x.2.1)
    (branch := fun ch (x : X) => relay (cap x.1) (ch, x.2.2))
    (by unfold enc X; realize_ppt) ?_
  rintro (d | _)
  · have hreq : ComputableInPolyTime (fun x : X => remapWord (Ch := Unit) id (.inl d, x.2.2))
        enc encBits :=
      (computable_remapWord (α := X) (Ch := Unit) (φ := fun _ => id)
        (ComputableInPolyTime.snd enc encUnary)).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ Unit)).prod hw))
    simpa only [relay, remapQuery] using
      IsOraclePPTOn.query_take (Sum.inl d : DeviceOperation ⊕ Unit)
        hreq (ComputableInPolyTime.const 1)
  · exact (IsOraclePPTOn.query_take (Sum.inr () : DeviceOperation ⊕ Unit) (embed_ppt.comp hw)
      (hcap.comp (ComputableInPolyTime.fst _ _))).map project_ppt

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (child : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))

/-- Truncating before removing the tags handles caps zero and one as well. -/
theorem project_decode (hz : child.replyDecoder.decode [] = .inl none) (w : List Bool)
    (cap : ℕ) :
    subReply ((party.sum (net.sum child)).replyDecoder.decode (w.take cap)) =
      child.replyDecoder.decode ((project (w.take cap)).take cap) := by
  have h : (project (w.take cap)).length ≤ cap := by
    unfold project
    split <;> simp
    omega
  rw [List.take_of_length_le h]
  generalize w.take cap = v
  rcases v with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> first | rfl | exact hz.symm

section

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)

abbrev outerNorm (a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))
    (r : List Bool) :=
  if isChild r then false :: party.reply none
  else (WordInterface.net (party.sum (net.sum a))).replyNormalize () r

theorem norm_eq (r : List Bool) :
    (party.sum (net.sum a)).reply
      (outerReply ((party.sum (net.sum b)).replyDecoder.decode r)) = outerNorm party net a r := by
  rcases r with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> rfl

abbrev Call (n : ℕ) := Input n Unit
abbrev enc (n : ℕ) := inputEnc n Unit

theorem cap_ppt :
    ComputableInPolyTime (fun x : Call n => x.1.replyBound) (enc n) encUnary := by
  unfold enc inputEnc encHandlerCall
  realize_ppt

end

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
