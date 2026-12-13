/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentWord
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompWord
import CslibFrontier.Tactic.RealizePPT

/-!
# Word programs for quantum-machine composition with dependent ports

`AsymComp.stage` runs the outer handler with the inner word interpreter and
the supplied reply limit. `AsymComp.stage_ppt` certifies this intermediate
program when the reply limit is computable in polynomial time.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum
open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

namespace AsymComp

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ} {ce : ∀ κ, ιE κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

open FullComp (Input inputEnc rebase finish finish_ppt)

/-- Compose the outer and inner machine for each security parameter and corruption set. -/
abbrev joined (A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ))
    (B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)) :=
  fun κ C => (A κ C).comp (B κ C)

/-- Use the two component codecs to represent the composed state. -/
abbrev codec (ca : DepQStateCodec A) (cb : DepQStateCodec B) : DepQStateCodec (joined A B) :=
  fun κ C => (ca κ C).qprod (cb κ C)

private def pack (x : List Bool × List Bool) : List Bool := encProd encBits encBits x

private theorem pack_ppt : ComputableInPolyTime pack (encProd encBits encBits) encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Normalize both components of the encoded state in polynomial time. -/
theorem normalize_ppt (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj) :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      let c := codec a.codec b.codec x.1.secParam x.1.corrupted
      c.enc (c.decode x.2)) (encProd (encPPTParam n) encBits) encBits := by
  have ha := a.normalize
  have hb := b.normalize
  have hp := pack_ppt
  exact (by realize_ppt : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
    pack ((a.codec x.1.secParam x.1.corrupted).enc
        ((a.codec x.1.secParam x.1.corrupted).decode (undelimit x.2)),
      (b.codec x.1.secParam x.1.corrupted).enc
        ((b.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2))))
    (encProd (encPPTParam n) encBits) encBits).of_enc_eq fun _ => rfl

/-- Decode and normalize the inner component before running the outer handler. -/
def start (cb : DepQStateCodec B) (x : Input n iE.Channel) : List Bool :=
  (cb x.1.secParam x.1.corrupted).enc ((cb x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))

private theorem start_ppt (b : DepQPTCertificate B iI iJ li lj) :
    ComputableInPolyTime (start (iE := iE) b.codec) (inputEnc n iE.Channel) encBits := by
  have hb := b.normalize
  unfold start inputEnc encHandlerCall
  realize_ppt

/-- Interpret the outer word handler with the inner word handler. -/
def stage (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (x : Input n iE.Channel) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) ((List Bool × List Bool) × List Bool) :=
  (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec x.1))
    (qWordHandleDep A iJ iE lj le a.own a.codec (rebase x.1 (cap x.1.secParam)) x.2.1
      (undelimit x.2.2))).run (start (iE := iE) b.codec x)

private theorem stage_preserve (b : DepQPTCertificate B iI iJ li lj) (p : PPTParam n)
    (req : (DeviceOperation ⊕ iJ.Channel) × List Bool) (state : List Bool)
    (hstate : state ∈ Set.range (b.codec p.secParam p.corrupted).enc)
    (result : List Bool × List Bool)
    (hr : result ∈ OracleComp.support
      (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec p req state)) :
    result.2 ∈ Set.range (b.codec p.secParam p.corrupted).enc ∧
      result.2.length ≤ state.length + b.growth p (callDecoder.decode req.2).1 := by
  rcases req with ⟨d | c, w⟩
  · change result ∈ OracleComp.support ((·, state) <$> _) at hr
    obtain ⟨r, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact ⟨hstate, Nat.le_add_right _ _⟩
  · exact b.preserve_qWordHandle p (c, (callDecoder.decode w).1) state hstate result
      (support_simulate_remapQuery_subset _ _ hr)

/-- The word interpreter for the composed activation is strict oracle PPT. -/
theorem stage_ppt (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPTOn (inputEnc n iE.Channel) (encProd (encProd encBits encBits) encBits)
      (stage a b cap) := by
  let enc := inputEnc n iE.Channel
  let prepare (x : Input n iE.Channel) : Input n iE.Channel :=
    (rebase x.1 (cap x.1.secParam), x.2.1, undelimit x.2.2)
  have hp : ComputableInPolyTime prepare enc (inputEnc n iE.Channel) := by
    unfold prepare rebase enc inputEnc encHandlerCall
    realize_ppt
  let handler (x : Input n iE.Channel) :=
    qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec x.1
  have hh := isOraclePPTOn_qLinkHandleDep_take_one b (input := enc)
    (param := fun x : Input n iE.Channel => x.1) (by unfold enc inputEnc encHandlerCall; fun_prop)
  let growth (x : Input n iE.Channel) (w : List Bool) := b.growth x.1 (callDecoder.decode w).1
  have hg : ComputableInPolyTime
      (fun x : Input n iE.Channel × List Bool => (x.1.1, (callDecoder.decode x.2).1))
      (encProd enc encBits) (encProd (encPPTParam n) encBits) := by
    have hd := callDecoder.computableInPolyTime
    unfold enc inputEnc encHandlerCall
    realize_ppt
  unfold stage
  apply IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (program := fun x : Input n iE.Channel =>
      qWordHandleDep A iJ iE lj le a.own a.codec x.1 x.2.1 x.2.2)
    (prepare := prepare) (initial := start (iE := iE) b.codec)
    (operationEncoding := encFinite (DeviceOperation ⊕ iJ.Channel))
    (stateEncoding := encBits) a.handle hp
    (handler := handler) hh (start_ppt (iE := iE) b)
    (fun x state => state ∈ Set.range (b.codec x.1.secParam x.1.corrupted).enc)
    (fun _ => ⟨_, rfl⟩) (growth := growth) (b.growth_poly.comp hg.polyBounded_length)
    (fun x => stage_preserve b x.1)

end AsymComp
end
end Cslib.Crypto.Protocols.UC.Quantum
