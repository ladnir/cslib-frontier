/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftWord
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-! # Strict QPT certificates for the actual global adversary lift -/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalLift

open Cslib.Quantum Cslib.Probability
open Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NQ NR AQ AR G O : ℕ → Type}
  {LP : (k : ℕ) → Fin n × In k → Type} {LN : (k : ℕ) → NQ k → Type}
  {LA : (k : ℕ) → AQ k → Type} {LG GS : (k : ℕ) → G k → Type}
  {iP : DepWordInterface (fun k => partySpec n (In k) (Out k))}
  {iN : DepWordInterface (fun k => netSpec (NQ k) (NR k))}
  {iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))}
  {iG : DepWordInterface GS}
  {cP : ∀ k, Fin n × In k → ℕ} {cN : ∀ k, NQ k → ℕ}
  {cA : ∀ k, AQ k → ℕ} {cG : ∀ k, G k → ℕ}
  {lP : ∀ k q, LP k q ≃ Fin (cP k q)}
  {lN : ∀ k q, LN k q ≃ Fin (cN k q)}
  {lA : ∀ k q, LA k q ≃ Fin (cA k q)}
  {lG : ∀ k q, LG k q ≃ Fin (cG k q)}

variable {M : Base (O := O) (n := n) (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR)
  (LN := LN) (LA := LA) (LG := LG) (GS := GS)}

variable (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)
variable (normP : iP.UniformNormalization) (normG : iG.UniformNormalization)
  (cardP : HasLendCard n iP cP) (cardG : HasLendCard n iG cG)

/-- Channels for the three branches of the lifted handler. -/
abbrev Ch (iP : DepWordInterface (fun k => partySpec n (In k) (Out k)))
    (iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))) (iG : DepWordInterface GS) :=
  (iP.Channel ⊕ iA.Channel) ⊕ iG.Channel

section Pass

variable {ι : ℕ → Type} {R : (k : ℕ) → ι k → Type}
  {iR : DepWordInterface R} {cR : ∀ k, ι k → ℕ}

private theorem pass_ppt (normal : iR.UniformNormalization) (card : HasLendCard n iR cR)
    (op : DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) (ch : iR.Channel) :
    IsOraclePPTOn (DepLift.inputEnc n (Ch iP iA iG)) (encProd encBits encBits)
      (fun x : DepLift.Input n (Ch iP iA iG) =>
        (fun r => (iR.replyNormalize x.1.secParam ch r,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          (List.take x.1.replyBound <$>
            ProbOracleComp.query
              (op, DepLift.passWord iR cR x.1.secParam ch x.2.1.2))) := by
  let Call := DepLift.Input n (Ch iP iA iG)
  let enc := DepLift.inputEnc n (Ch iP iA iG)
  have hcap : ComputableInPolyTime (fun x : Call => x.1.replyBound) enc encUnary := by
    unfold enc DepLift.inputEnc encHandlerCall
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun x : Call × List Bool => (iR.replyNormalize x.1.1.secParam ch x.2,
        (cert.codec x.1.1.secParam x.1.1.corrupted).enc
          ((cert.codec x.1.1.secParam x.1.1.corrupted).decode x.1.2.2)))
      (encProd enc encBits) (encProd encBits encBits) := by
    have hr := normal.reply
    have hs := cert.normalize
    unfold enc DepLift.inputEnc encHandlerCall normInput at *
    realize_ppt
  exact (IsOraclePPTOn.query_take op (DepLift.passWord_ppt _ normal card ch) hcap).map_with hpost

end Pass

include normP normG cardP cardG in
private theorem handle_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel))
      (DepLift.inputEnc n (Ch iP iA iG)) (encProd encBits encBits)
      (fun x => Step (lP := lP) cert x.1 x.2.1 x.2.2) := by
  let Call := DepLift.Input n (Ch iP iA iG)
  let enc := DepLift.inputEnc n (Ch iP iA iG)
  have hcap : ComputableInPolyTime (fun x : Call => x.1.replyBound) enc encUnary := by
    unfold enc DepLift.inputEnc encHandlerCall
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : Call => x.2.1.1)
    (branch := fun ch x => Step (lP := lP) cert x.1 (ch, x.2.1.2) x.2.2)
    (by unfold enc DepLift.inputEnc encHandlerCall; realize_ppt) ?_
  rintro ((ch | ch) | ch)
  · exact (pass_ppt cert normP cardP (Sum.inr (.inl (.inl ch))) ch).of_eq
      (fun x => (step_party (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)
  · have hprepare : ComputableInPolyTime (fun x : Call => (x.1, (ch, x.2.1.2), x.2.2))
        enc (DepLift.inputEnc n iA.Channel) := by
      unfold enc DepLift.inputEnc encHandlerCall
      realize_ppt
    have hbase := cert.handle.preprocess hprepare
    exact (hbase.isOraclePPTOn_simulate
      (operationEncoding := encFinite (DeviceOperation ⊕ (iN.Channel ⊕ iG.Channel)))
      (handler := fun x : Call => retag (CP := iP.Channel) (CN := iN.Channel) (CG := iG.Channel)
        x.1.replyBound)
      (prepare := id) ComputableInPolyTime.id' (retag_ppt hcap)).of_eq
      (fun x => (step_adv (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)
  · exact (pass_ppt cert normG cardG (Sum.inr (.inr ch)) ch).of_eq
      (fun x => (step_setup (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)

private theorem lift_elementary {k : ℕ} {V α : Type}
    {program : ProbOracleComp (QPorts V (Sum.elim (LN k) (LG k))
      (netSpec (NQ k) (NR k) ⊕ₒ GS k)) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP k) (Out := Out k)) program) := by
  induction program using ProbOracleComp.induction with
  | pure => exact .pure _
  | sample_bind m f ih =>
    rw [ProbOracleComp.sample_unifFin] at h
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.sample_unifFin]
    exact (OracleComp.QueriesSatisfy.query (p := IsElementaryReq) (q := .inl m) trivial).bind
      (fun r => ih r ((OracleComp.QueriesSatisfy.liftBind_iff.mp h).2 r))
  | query_bind q f ih =>
    obtain ⟨hq, hf⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    apply OracleComp.QueriesSatisfy.bind
    · rcases q with ⟨n, w, a⟩ | ⟨q | g, w⟩
      · cases a <;> exact .query hq
      · exact .query trivial
      · exact .query trivial
    · exact fun r => ih r (hf r)

/-- The original adversary may use a shared setup itself. Adding pass-through
party and setup ports preserves strict QPT for the actual native lift. -/
def certificate :
    DepQPTCertificate (machine (LP := LP) (Out := Out) M) (input iP iN iG) (output iP iA iG)
      (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact handle_ppt cert normP normG cardP cardG
  normalize := cert.normalize
  lendCard := (cardP.sum cert.lendCard).sum cardG
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p := by
    rintro ⟨(ch | ch) | ch, w⟩ s result hs
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (Step (lP := lP) cert p (.inl (.inl ch), w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hs
      rw [step_party, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at hs
      obtain ⟨_, _, rfl⟩ := hs
      exact Nat.le_add_right _ _
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (Step (lP := lP) cert p (.inl (.inr ch), w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hs
      rw [step_adv] at hs
      exact cert.preserve p (ch, w) s result (support_retag _ _ hs)
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (Step (lP := lP) cert p (.inr ch, w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hs
      rw [step_setup, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at hs
      obtain ⟨_, _, rfl⟩ := hs
      exact Nat.le_add_right _ _
  elementary k C q s := by
    rcases q with (p | q) | g
    · erw [QMachine.gLiftAdversary_handle_party, OracleComp.queriesSatisfy_map_iff]
      exact .query trivial
    · erw [QMachine.gLiftAdversary_handle_adv]
      exact lift_elementary (cert.elementary k C q s)
    · erw [QMachine.gLiftAdversary_handle_setup, OracleComp.queriesSatisfy_map_iff]
      exact .query trivial

/-- Efficiently forwarding both ports preserves strict uniform quantum polynomial time. -/
theorem isDepQPTFamily
    (h : QMachine.IsDepQPTFamily M (iN.sum iG) iA (lendSum lN lG) lA)
    (normP : iP.UniformNormalization) (normG : iG.UniformNormalization)
    (cardP : HasLendCard n iP cP) (cardG : HasLendCard n iG cG) :
    QMachine.IsDepQPTFamily (machine (LP := LP) (Out := Out) M)
      (input iP iN iG) (output iP iA iG)
      (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) :=
  h.map fun cert => certificate cert normP normG cardP cardG

end Cslib.Crypto.Protocols.UC.Quantum.GlobalLift
