/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Strict-QPT closure for UC routing and lifting wrappers

Adapting an imported port changes its classical request and reply words and preserves its lent
wire positions. The preservation theorem takes a bound on the translated reply length.
Corruption routing, adversary lifting, and hybrid wrapping use this theorem to transport
strict-QPT activation certificates. Forwarded calls use the port's unary wire-count certificate.

These are library constructions for the word model of `QPTCertificate`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Port maps on quantum ports -/

/-- Library construction (no cited definition): adapt a quantum `J`-port program into a `K`-port
program through a `WordInterface.PortMap`, as `WordInterface.PortMap.adapt`: device calls pass
through; a call of `j` lending `e` becomes a call of `m.queryMap j` lending the same wires, its
reply
translated by `replyBack`. The `J` side lends what the `K` port takes, `LK ∘ m.queryMap`. -/
noncomputable def _root_.Cslib.Crypto.Protocols.UC.WordInterface.PortMap.qAdapt
    {ιJ ιK α V : Type} {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K} (m : WordInterface.PortMap iJ iK)
    {LK : ιK → Type} (program : ProbOracleComp (QPorts V (fun j => LK (m.queryMap j)) J) α) :
    ProbOracleComp (QPorts V LK K) α :=
  ProbOracleComp.simulate
    (fun
      | .inl op => ProbOracleComp.query (spec := QPorts V LK K) (.inl op)
      | .inr ⟨j, e⟩ => m.replyBack j <$>
          ProbOracleComp.query (spec := QPorts V LK K) (.inr ⟨m.queryMap j, e⟩))
    program

section AdaptWords

variable {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type}
  {iJ : WordInterface J} {iK : WordInterface K}

/-- The word of a lowered port call, `encProd encBits (encList encUnary) (query word, positions)`,
with its query word translated by `wordMap` and its positions kept. -/
private noncomputable def qWordMap (m : WordInterface.PortMap iJ iK) (c : iJ.Channel)
    (w : List Bool) : List Bool :=
  encProd encBits (encList encUnary)
    (m.wordMap c ((Decoder.pair Decoder.bits (Decoder.list Decoder.unary)).decode w).1,
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.unary)).decode w).2)

private theorem qWordMap_encProd (m : WordInterface.PortMap iJ iK) (c : iJ.Channel)
    (u : List Bool) (ps : List ℕ) :
    qWordMap m c (encProd encBits (encList encUnary) (u, ps)) =
      encProd encBits (encList encUnary) (m.wordMap c u, ps) := by
  simp only [qWordMap, (Decoder.pair Decoder.bits (Decoder.list Decoder.unary)).decode_enc]

private theorem computable_qWordMap (m : WordInterface.PortMap iJ iK) (c : iJ.Channel) :
    ComputableInPolyTime (qWordMap m c) encBits encBits := by
  have hdec := (Decoder.pair Decoder.bits (Decoder.list Decoder.unary)).computableInPolyTime
  have hmap : ComputableInPolyTime (fun w : List Bool => m.wordMap c w) encBits encBits :=
    m.wordMap_poly.comp ((ComputableInPolyTime.const c).prod ComputableInPolyTime.id')
  have henc : ComputableInPolyTime (fun x => encProd encBits (encList encUnary) x)
      (encProd encBits (encList encUnary)) encBits := .of_eq fun _ => rfl
  exact henc.comp ((hmap.comp ((ComputableInPolyTime.fst _ _).comp hdec)).prod
    ((ComputableInPolyTime.snd _ _).comp hdec))

/-- The word handler of `PortMap.qAdapt`: a device request is passed on, its reply read to one bit
(all that a lowered device operation reads); a port request goes to `channelMap` with its query
word translated by `wordMap`, its reply truncated to `limit` and translated by `replyMap`. -/
private noncomputable def qAdaptHandler (m : WordInterface.PortMap iJ iK) (limit : ℕ)
    (req : (DeviceOperation ⊕ iJ.Channel) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool) :=
  Sum.elim
    (fun d => List.take 1 <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iK.Channel) × List Bool =>
        List Bool) (.inl d, req.2))
    (fun c => m.replyMap c <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iK.Channel) × List Bool =>
        List Bool) (.inr (m.channelMap c), qWordMap m c req.2)))
    req.1

end AdaptWords

section DevicePass

variable {Ch Ch' : Type}
  (h : (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))

private theorem simulate_requestBit_devicePass
    (hh : ∀ d w, h (.inl d, w) = List.take 1 <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch') × List Bool => List Bool)
        (.inl d, w))
    (d : DeviceOperation) (w : List Bool) :
    ProbOracleComp.simulate h (DeviceProgram.requestBit (Operation := Ch) (.inl d) w) =
      DeviceProgram.requestBit (Operation := Ch') (.inl d) w := by
  simp only [DeviceProgram.requestBit, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    hh, Functor.map_map]
  refine congrArg (fun f => f <$> _) (funext fun u => ?_)
  simp [List.take_take]

private theorem simulate_measureBits_devicePass
    (hh : ∀ d w, h (.inl d, w) = List.take 1 <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch') × List Bool => List Bool)
        (.inl d, w)) :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      ProbOracleComp.simulate h (measureBits (Ch := Ch) k p) = measureBits (Ch := Ch') k p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [measureBits, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      simulate_requestBit_devicePass h hh, simulate_measureBits_devicePass hh k]

/-- A word handler that passes device requests on, reading one reply bit, leaves a lowered device
operation unchanged. -/
private theorem simulate_lowerOp_devicePass
    (hh : ∀ d w, h (.inl d, w) = List.take 1 <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch') × List Bool => List Bool)
        (.inl d, w))
    {V : Type} (pos : WirePos V) (op : QOp V) :
    ProbOracleComp.simulate h (lowerOp (Ch := Ch) pos op) = lowerOp (Ch := Ch') pos op := by
  obtain ⟨k, w, a⟩ := op
  cases a with
  | unitary U =>
    simp only [lowerOp]
    split_ifs
    · simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, hh, Functor.map_map]
    · rfl
  | measure => exact simulate_measureBits_devicePass h hh k _

end DevicePass

/-- The word handler passing device requests on (one reply bit) and answering every other request
with the empty word. -/
private noncomputable def devicePass (Ch Ch' : Type)
    (req : (DeviceOperation ⊕ Ch) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool) :=
  Sum.elim
    (fun d => List.take 1 <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch') × List Bool => List Bool)
        (.inl d, req.2))
    (fun _ => pure []) req.1

private theorem support_lowerOp_subset {V Ch Ch' : Type} (pos : WirePos V) (op : QOp V) :
    OracleComp.support (lowerOp (Ch := Ch') pos op) ⊆
      OracleComp.support (lowerOp (Ch := Ch) pos op) := by
  rw [← simulate_lowerOp_devicePass (devicePass Ch Ch') (fun _ _ => rfl) pos op,
    ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _

/-- The results of a lowered device operation do not depend on the other channels. -/
private theorem support_lowerOp {V Ch Ch' : Type} (pos : WirePos V) (op : QOp V) :
    OracleComp.support (lowerOp (Ch := Ch') pos op) =
      OracleComp.support (lowerOp (Ch := Ch) pos op) :=
  (support_lowerOp_subset pos op).antisymm (support_lowerOp_subset pos op)

/-- **Lowering an adapted program** is lowering the program and sending each word call through
`qAdaptHandler`, when every translated truncated reply fits the inner cap. -/
private theorem qLowerWith_qAdapt {ιJ ιK α V : Type} {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K} (m : WordInterface.PortMap iJ iK)
    {LK : ιK → Type} {cardK : ιK → ℕ} (lendK : ∀ k, LK k ≃ Fin (cardK k)) (pos : WirePos V)
    {b b' : ℕ} (hfit : ∀ c w, (m.replyMap c (List.take b w)).length ≤ b')
    (program : ProbOracleComp (QPorts V (fun j => LK (m.queryMap j)) J) α) :
    qLowerWith iK lendK pos b (m.qAdapt program) =
      ProbOracleComp.simulate (qAdaptHandler m b)
        (qLowerWith iJ (fun j => lendK (m.queryMap j)) pos b' program) := by
  rw [qLowerWith, qLowerWith, WordInterface.PortMap.qAdapt, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rcases q with op | ⟨j, e⟩
  · simp only [ProbOracleComp.simulate_query, qLowerQuery]
    exact (simulate_lowerOp_devicePass _ (fun _ _ => rfl) pos op).symm
  · simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, qLowerQuery,
      qAdaptHandler, Sum.elim_inr, m.channelMap_channel j, qWordMap_encProd, m.wordMap_request j,
      Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun u => ?_)
    simp only [List.take_of_length_le (hfit (iJ.channel j) u), m.decodeReply_replyMap j]

/-- Library infrastructure (no cited result): adapting a lowered strict oracle-PPT quantum program
through a `WordInterface.PortMap` preserves `IsOraclePPTOn`, provided every translated
`r a`-truncated reply fits inside the inner reply cap `capIn a`, as
`WordInterface.isOraclePPTOn_lowerWith_adapt`. The register and its positions are the same on both
sides. -/
theorem _root_.Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_qLowerWith_adapt
    {ιJ ιK α β : Type} {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K} (m : WordInterface.PortMap iJ iK)
    {V : α → Type} {LK : α → ιK → Type} {cardK : α → ιK → ℕ}
    (lendK : ∀ a k, LK a k ≃ Fin (cardK a k)) (pos : ∀ a, WirePos (V a))
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : (a : α) → ProbOracleComp (QPorts (V a) (fun j => LK a (m.queryMap j)) J) β}
    {r capIn : α → ℕ}
    (hprogram : IsOraclePPTOn input output
      (fun a => qLowerWith iJ (fun j => lendK a (m.queryMap j)) (pos a) (capIn a) (program a)))
    (hr : ComputableInPolyTime r input encUnary)
    (hfit : ∀ a c w, (m.replyMap c (List.take (r a) w)).length ≤ capIn a) :
    IsOraclePPTOn input output
      (fun a => qLowerWith iK (lendK a) (pos a) (r a) (m.qAdapt (program a))) := by
  have hhandler : IsOraclePPTOn
      (encProd input (encProd (encFinite (DeviceOperation ⊕ iJ.Channel)) encBits)) encBits
      (fun pair => qAdaptHandler m (r pair.1) pair.2) := by
    refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (DeviceOperation ⊕ iJ.Channel))
      (tag := fun pair : α × ((DeviceOperation ⊕ iJ.Channel) × List Bool) => pair.2.1)
      (branch := fun t pair => qAdaptHandler m (r pair.1) (t, pair.2.2)) (by realize_ppt) ?_
    rintro (d | c)
    · exact IsOraclePPTOn.query_take _ (by realize_ppt) (.const 1)
    · have hw := computable_qWordMap m c
      have hrep : ComputableInPolyTime (fun w : List Bool => m.replyMap c w) encBits encBits :=
        m.replyMap_poly.comp ((ComputableInPolyTime.const c).prod ComputableInPolyTime.id')
      exact (IsOraclePPTOn.query_take _ (hw.comp (by realize_ppt))
        (hr.comp (by realize_ppt))).map hrep
  refine (hprogram.isOraclePPTOn_simulate (operationEncoding := encFinite _)
      (handler := fun a => qAdaptHandler m (r a)) (prepare := id) ComputableInPolyTime.id'
      hhandler).of_eq fun a => ?_
  exact (qLowerWith_qAdapt m (lendK a) (pos a) (hfit a) (program a)).symm

/-- Library infrastructure (no cited result): adapting through a `PortMap` maps the support of a
lowered quantum program into the inner lowered support whenever every `b`-truncated reply maps
within `b'` bits, as `support_lowerWith_portMap_subset`. -/
theorem support_qLowerWith_portMap_subset {ιJ ιK α V : Type}
    {J : ιJ → Type} {K : ιK → Type} {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) {LK : ιK → Type} {cardK : ιK → ℕ}
    (lendK : ∀ k, LK k ≃ Fin (cardK k)) (pos : WirePos V) {b b' : ℕ}
    (hfit : ∀ c w, (m.replyMap c (List.take b w)).length ≤ b')
    (prog : ProbOracleComp (QPorts V (fun j => LK (m.queryMap j)) J) α) :
    OracleComp.support (qLowerWith iK lendK pos b (m.qAdapt prog)) ⊆
      OracleComp.support (qLowerWith iJ (fun j => lendK (m.queryMap j)) pos b' prog) := by
  rw [qLowerWith_qAdapt m lendK pos hfit prog, ProbOracleComp.simulate, OracleComp.support,
    OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _

/-- Library infrastructure (no cited result): adapting through a `PortMap` whose word-level reply
translation is the identity leaves the support of the lowered quantum program unchanged, as
`WordInterface.PortMap.support_lowerWith_adapt`. -/
theorem _root_.Cslib.Crypto.Protocols.UC.WordInterface.PortMap.support_qLowerWith_adapt
    {ιJ ιK α V : Type} {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) (hreply : ∀ c w, m.replyMap c w = w)
    {LK : ιK → Type} {cardK : ιK → ℕ} (lendK : ∀ k, LK k ≃ Fin (cardK k)) (pos : WirePos V)
    (limit : ℕ) (program : ProbOracleComp (QPorts V (fun j => LK (m.queryMap j)) J) α) :
    OracleComp.support (qLowerWith iK lendK pos limit (m.qAdapt program)) =
      OracleComp.support (qLowerWith iJ (fun j => lendK (m.queryMap j)) pos limit program) := by
  rw [qLowerWith, qLowerWith, WordInterface.PortMap.qAdapt, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate, ProbOracleComp.simulate]
  unfold OracleComp.support
  rw [OracleComp.supportWith_substitute, OracleComp.supportWith_substitute]
  refine congrArg (OracleComp.supportWith · program)
    (funext fun | .inl _ => rfl | .inr (.inl op) => ?_ | .inr (.inr ⟨j, e⟩) => ?_)
  · simp only [OracleComp.sumHandler, ProbOracleComp.simulate_query, qLowerQuery]
    exact support_lowerOp pos op
  · simp only [OracleComp.sumHandler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      qLowerQuery, Functor.map_map]
    ext v
    simp only [OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
      Set.mem_univ, true_and, ← m.decodeReply_replyMap j, hreply]

/-! ### Certified word-level handler steps -/

/-- The lent wires of a frame, re-lent in the frame's own lending order, are at `0 … L - 1`. -/
private theorem lentPositions_frame_inr {O Λ : Type} (own : WirePos O) {L : ℕ}
    (lend : Λ ≃ Fin L) :
    lentPositions (WirePos.frame own L lend) lend Function.Embedding.inr = List.range L := by
  apply List.ext_getElem <;> simp [lentPositions]

/-- A lowered port call is its channel request, as `qLowerQuery`. -/
private theorem qLowerWith_query_inr {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (i : ιI) (e : LI i ↪ V) :
    qLowerWith iI lend pos limit
        (ProbOracleComp.query (spec := QPorts V LI I) (.inr ⟨i, e⟩)) =
      iI.decodeReply i <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool =>
          List Bool)
          (.inr (iI.channel i),
            encProd encBits (encList encUnary) (iI.request i, lentPositions pos (lend i) e))) := by
  simp only [qLowerWith, ProbOracleComp.simulate_query]
  rfl

private abbrev HandlerCall (n : ℕ) (chOut : Type) : Type :=
  PPTParam n × (chOut × List Bool) × List Bool

section QCertifiedStep

variable {n : ℕ} {O : ℕ → Type} {ιJ ιK ιE : Type} {LJ : ℕ → ιJ → Type} {J : ιJ → Type}
  {K : ιK → Type} {LE : ℕ → ιE → Type} {E : ιE → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LJ κ) J (LE κ) E}
  {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
  {cardJ : ℕ → ιJ → ℕ} {lendJ : ∀ κ j, LJ κ j ≃ Fin (cardJ κ j)}
  {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
  {chOut : Type} [Finite chOut]

/-- A word-level handler branch over the device channels and `iK.Channel` that is both strict
oracle PPT and obeys the additive encoded-state growth bound `g` relative to `cert.codec`, as the
classical `CertifiedStep`. -/
private structure QCertifiedStep (cert : QPTCertificate M iJ iE lendJ lendE)
    (iK : WordInterface K) {chOut : Type} [Finite chOut] (g : PPTParam n → List Bool → ℕ)
    (step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)) : Prop where
  ppt : IsOraclePPTOn (Operation := DeviceOperation ⊕ iK.Channel)
    (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) (encProd encBits encBits)
    (fun x : HandlerCall n chOut => step x.1 x.2.1.1 x.2.1.2 x.2.2)
  preserve : ∀ (p : PPTParam n) (ch : chOut) (w : List Bool)
    (s : (M p.secParam p.corrupted).State),
    ∀ result ∈ OracleComp.support (step p ch w ((cert.codec p.secParam p.corrupted).enc s)),
      result.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length + g p w

variable {cert : QPTCertificate M iJ iE lendJ lendE} {g : PPTParam n → List Bool → ℕ}

private theorem QCertifiedStep.congr
    {step step' : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)}
    (h : QCertifiedStep cert iK g step)
    (heq : ∀ p ch w state, step' p ch w state = step p ch w state) :
    QCertifiedStep cert iK g step'
  where
  ppt := h.ppt.congr fun x _ _ _ => by rw [heq]
  preserve p ch w s result hresult :=
    h.preserve p ch w s result (heq p ch w _ ▸ hresult)

private theorem QCertifiedStep.byChannel
    {step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)}
    (h : ∀ ch : chOut, QCertifiedStep cert iK (chOut := chOut) g
      (fun p _ w state => step p ch w state)) :
    QCertifiedStep cert iK g step
  where
  ppt := IsOraclePPTOn.finite_cases (Operation := DeviceOperation ⊕ iK.Channel) (Tag := chOut)
    (tagEncoding := encFinite chOut) (tag := fun x : HandlerCall n chOut => x.2.1.1)
    (branch := fun ch (x : HandlerCall n chOut) => step x.1 ch x.2.1.2 x.2.2)
    (by unfold encHandlerCall; realize_ppt)
    fun ch => (h ch).ppt
  preserve p ch := (h ch).preserve p ch

private theorem QCertifiedStep.cond
    (b : PPTParam n → List Bool → Bool)
    (hb : ComputableInPolyTime (fun x : PPTParam n × List Bool => b x.1 x.2)
      (encProd (encPPTParam n) encBits) encBool)
    {stepT stepF : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)}
    (hT : QCertifiedStep cert iK g stepT) (hF : QCertifiedStep cert iK g stepF) :
    QCertifiedStep cert iK g
      (fun p ch w state => if b p w then stepT p ch w state else stepF p ch w state)
  where
  ppt := IsOraclePPTOn.cond (by unfold encHandlerCall; realize_ppt) hT.ppt hF.ppt
  preserve p ch w s result hresult := by
    by_cases hbw : b p w = true
    · simp only [hbw, ↓reduceIte] at hresult; exact hT.preserve p ch w s result hresult
    · simp only [hbw] at hresult; exact hF.preserve p ch w s result hresult

private theorem QCertifiedStep.condHead
    {stepT stepF : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)}
    (hT : QCertifiedStep cert iK g stepT) (hF : QCertifiedStep cert iK g stepF) :
    QCertifiedStep cert iK g
      (fun p ch w state => if w.headD false then stepT p ch w state else stepF p ch w state)
  :=
  QCertifiedStep.cond (fun _ w => w.headD false) (by polytime) hT hF

private theorem QCertifiedStep.mapReply
    (f : List Bool → List Bool) (hf : ComputableInPolyTime f encBits encBits)
    {step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)}
    (h : QCertifiedStep cert iK g step) :
    QCertifiedStep cert iK g
      (fun p ch w state => (fun out : List Bool × List Bool => (f out.1, out.2)) <$>
        step p ch w state)
  where
  ppt := h.ppt.map (by realize_ppt)
  preserve p ch w s result hresult := by
    obtain ⟨out, hout, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact h.preserve p ch w s out hout

private theorem QCertifiedStep.tagReply
    {step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iK.Channel) (List Bool × List Bool)}
    (b : Bool) (h : QCertifiedStep cert iK g step) :
    QCertifiedStep cert iK g
      (fun p ch w state => (fun out : List Bool × List Bool => (b :: out.1, out.2)) <$>
        step p ch w state)
  :=
  h.mapReply (fun u => b :: u) (by polytime)

private theorem QCertifiedStep.pureReply (cert : QPTCertificate M iJ iE lendJ lendE)
    (iK : WordInterface K) (replyWord : List Bool) :
    QCertifiedStep cert iK (chOut := chOut) g
      (fun p _ _ state => pure (replyWord,
        (cert.codec p.secParam p.corrupted).enc
          ((cert.codec p.secParam p.corrupted).decode state)))
  where
  ppt := by
    have := cert.normalize
    unfold encHandlerCall
    realize_ppt
  preserve p _ _ s result hresult := by
    rw [(cert.codec p.secParam p.corrupted).decode_enc] at hresult
    rw [OracleComp.eq_of_mem_supportWith_pure hresult]
    exact Nat.le_add_right _ _

private theorem QCertifiedStep.pass (cert : QPTCertificate M iJ iE lendJ lendE)
    (cE : iE.Channel) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hgrow : ∀ p w, cert.growth p (reqMap w) ≤ g p w) :
    QCertifiedStep cert iJ (chOut := chOut) g
      (fun p _ w state =>
        qWordHandle M iJ iE lendJ lendE cert.own cert.codec p (cE, reqMap w) state)
  where
  ppt := cert.handle.preprocess
    (prepare := fun x : HandlerCall n chOut => (x.1, (cE, reqMap x.2.1.2), x.2.2))
    (by unfold encHandlerCall; realize_ppt)
  preserve p _ w s result hresult :=
    (cert.preserve p (cE, reqMap w) s result hresult).trans (Nat.add_le_add_left (hgrow p w) _)

/-- `CertifiedStep.adapt`: the activation of `M` for `iE.decodeQuery cE (reqMap w)`, its imports
adapted through `m`, lowered over `iK` with the lending order `lendK`. The certificate's import
lending is `lendK ∘ m.queryMap`, forced by `PortMap.qAdapt`. -/
private theorem QCertifiedStep.adapt {LK : ℕ → ιK → Type} {cardK : ℕ → ιK → ℕ}
    (lendK : ∀ κ k, LK κ k ≃ Fin (cardK κ k)) (m : WordInterface.PortMap iJ iK)
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (fun j => LK κ (m.queryMap j)) J (LE κ) E}
    (cert : QPTCertificate M iJ iE (fun κ j => lendK κ (m.queryMap j)) lendE)
    (paramShift : PPTParam n → PPTParam n)
    (hparam : ComputableInPolyTime paramShift (encPPTParam n) (encPPTParam n))
    (hsec : ∀ p, (paramShift p).secParam = p.secParam)
    (hcor : ∀ p, (paramShift p).corrupted = p.corrupted)
    (hfit : ∀ p c w, (m.replyMap c (List.take p.replyBound w)).length ≤ (paramShift p).replyBound)
    (cE : iE.Channel) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hgrow : ∀ p w, cert.growth (paramShift p) (reqMap w) ≤ g p w) :
    QCertifiedStep cert iK (chOut := chOut) g
      (fun p _ w state =>
        (fun result => (iE.reply (iE.decodeQuery cE (reqMap w)) result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
          qLowerWith iK (lendK p.secParam)
            (WirePos.frame (cert.own p.secParam) (cardE p.secParam (iE.decodeQuery cE (reqMap w)))
              (lendE p.secParam (iE.decodeQuery cE (reqMap w))))
            p.replyBound
            (m.qAdapt (((M p.secParam p.corrupted).handle (iE.decodeQuery cE (reqMap w))).run
              ((cert.codec p.secParam p.corrupted).decode state))))
  where
  ppt := by
    let V : HandlerCall n chOut → Type := fun x =>
      O x.1.secParam ⊕ LE x.1.secParam (iE.decodeQuery cE (reqMap x.2.1.2))
    let pos : ∀ x, WirePos (V x) := fun x =>
      WirePos.frame (cert.own x.1.secParam)
        (cardE x.1.secParam (iE.decodeQuery cE (reqMap x.2.1.2)))
        (lendE x.1.secParam (iE.decodeQuery cE (reqMap x.2.1.2)))
    let prog : (x : HandlerCall n chOut) →
        ProbOracleComp (QPorts (V x) (fun j => LK x.1.secParam (m.queryMap j)) J)
          (List Bool × List Bool) := fun x =>
      (fun result => (iE.reply (iE.decodeQuery cE (reqMap x.2.1.2)) result.1,
        (cert.codec x.1.secParam x.1.corrupted).enc result.2)) <$>
        (((M x.1.secParam x.1.corrupted).handle (iE.decodeQuery cE (reqMap x.2.1.2))).run
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))
    have hwh : ∀ (κ₁ κ₂ : ℕ) (C₁ C₂ : Finset (Fin n)), κ₁ = κ₂ → C₁ = C₂ →
        ∀ rb c req st,
          qWordHandle M iJ iE (fun κ j => lendK κ (m.queryMap j)) lendE cert.own cert.codec
              ⟨κ₁, rb, C₁⟩ (c, req) st =
            qLowerWith iJ (fun j => lendK κ₂ (m.queryMap j))
              (WirePos.frame (cert.own κ₂) (cardE κ₂ (iE.decodeQuery c req))
                (lendE κ₂ (iE.decodeQuery c req))) rb
              ((fun result => (iE.reply (iE.decodeQuery c req) result.1,
                  (cert.codec κ₂ C₂).enc result.2)) <$>
                (((M κ₂ C₂).handle (iE.decodeQuery c req)).run
                  ((cert.codec κ₂ C₂).decode st))) := by
      rintro κ₁ κ₂ C₁ C₂ rfl rfl rb c req st
      simp only [qWordHandle, qLowerWith, ProbOracleComp.simulate_map]
    have hprep : ComputableInPolyTime
        (fun x : HandlerCall n chOut => (paramShift x.1, (cE, reqMap x.2.1.2), x.2.2))
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
        (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) := by
      unfold encHandlerCall; realize_ppt
    have hprog : IsOraclePPTOn (Operation := DeviceOperation ⊕ iJ.Channel)
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
        (encProd encBits encBits)
        (fun x => qLowerWith iJ (fun j => lendK x.1.secParam (m.queryMap j)) (pos x)
          (paramShift x.1).replyBound (prog x)) :=
      (cert.handle.preprocess hprep).congr fun x _ o t =>
        congrArg (fun p => ProbOracleComp.runWith o p t)
          (hwh (paramShift x.1).secParam x.1.secParam (paramShift x.1).corrupted x.1.corrupted
            (hsec x.1) (hcor x.1) (paramShift x.1).replyBound cE (reqMap x.2.1.2) x.2.2)
    refine (WordInterface.isOraclePPTOn_qLowerWith_adapt m (fun x k => lendK x.1.secParam k) pos
      hprog (by unfold encHandlerCall; realize_ppt) fun x c w => hfit x.1 c w).congr
      fun x _ _ _ => ?_
    simp only [prog, pos, WordInterface.PortMap.qAdapt, qLowerWith, ProbOracleComp.simulate_map]
    rfl
  preserve p _ w s result hresult := by
    obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hsub := support_qLowerWith_portMap_subset m (lendK p.secParam)
      (WirePos.frame (cert.own p.secParam) (cardE p.secParam (iE.decodeQuery cE (reqMap w)))
        (lendE p.secParam (iE.decodeQuery cE (reqMap w))))
      (b := p.replyBound) (b' := (paramShift p).replyBound) (fun c u => hfit p c u) _ hx
    have hstep : ∀ (κ₁ κ₂ : ℕ) (C₁ C₂ : Finset (Fin n)), κ₁ = κ₂ → C₁ = C₂ →
        ∀ (rb : ℕ) (st : (M κ₂ C₂).State)
          (y : E (iE.decodeQuery cE (reqMap w)) × (M κ₂ C₂).State),
          y ∈ OracleComp.support (qLowerWith iJ (fun j => lendK κ₂ (m.queryMap j))
            (WirePos.frame (cert.own κ₂) (cardE κ₂ (iE.decodeQuery cE (reqMap w)))
              (lendE κ₂ (iE.decodeQuery cE (reqMap w)))) rb
            (((M κ₂ C₂).handle (iE.decodeQuery cE (reqMap w))).run
              ((cert.codec κ₂ C₂).decode ((cert.codec κ₂ C₂).enc st)))) →
          ((cert.codec κ₂ C₂).enc y.2).length ≤
            ((cert.codec κ₂ C₂).enc st).length + cert.growth ⟨κ₁, rb, C₁⟩ (reqMap w) := by
      rintro κ₁ κ₂ C₁ C₂ rfl rfl rb st y hy
      have hmem : (iE.reply (iE.decodeQuery cE (reqMap w)) y.1, (cert.codec κ₁ C₁).enc y.2) ∈
          OracleComp.support (qWordHandle M iJ iE (fun κ j => lendK κ (m.queryMap j)) lendE
            cert.own cert.codec ⟨κ₁, rb, C₁⟩ (cE, reqMap w) ((cert.codec κ₁ C₁).enc st)) := by
        rw [qWordHandle, OracleComp.mem_supportWith_map_iff]
        exact ⟨y, hy, rfl⟩
      exact cert.preserve ⟨κ₁, rb, C₁⟩ (cE, reqMap w) st _ hmem
    exact (hstep (paramShift p).secParam p.secParam (paramShift p).corrupted p.corrupted
      (hsec p) (hcor p) (paramShift p).replyBound s x hsub).trans
      (Nat.add_le_add_left (hgrow p w) _)

/-- `CertifiedStep.forward`: the request is forwarded to the port `iK.decodeQuery cK (reqMap w)`,
re-lending the lent wires (at positions `0 … cardK - 1` of the frame, in the order `lendK`); the
state word is normalized. The number of lent wires is computed in unary (`hcard`). -/
private theorem QCertifiedStep.forward (cert : QPTCertificate M iJ iE lendJ lendE)
    (iK : WordInterface K) {LK : ℕ → ιK → Type} {cardK : ℕ → ιK → ℕ}
    (lendK : ∀ κ k, LK κ k ≃ Fin (cardK κ k))
    (cK : iK.Channel) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hcard : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardK x.1.secParam (iK.decodeQuery cK (reqMap x.2)))
      (encProd (encPPTParam n) encBits) encUnary) :
    QCertifiedStep cert iK (chOut := chOut) g
      (fun p _ w state =>
        (fun r => (r,
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode state))) <$>
          (iK.reply (iK.decodeQuery cK (reqMap w)) <$>
            qLowerWith iK (lendK p.secParam)
              (WirePos.frame (cert.own p.secParam)
                (cardK p.secParam (iK.decodeQuery cK (reqMap w)))
                (lendK p.secParam (iK.decodeQuery cK (reqMap w))))
              p.replyBound
              (ProbOracleComp.query
                (spec := QPorts (O p.secParam ⊕ LK p.secParam (iK.decodeQuery cK (reqMap w)))
                  (LK p.secParam) K)
                (.inr ⟨iK.decodeQuery cK (reqMap w), Function.Embedding.inr⟩))))
  where
  ppt := by
    have heq : ∀ (x : HandlerCall n chOut),
        (fun r => (r,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          (iK.reply (iK.decodeQuery cK (reqMap x.2.1.2)) <$>
            qLowerWith iK (lendK x.1.secParam)
              (WirePos.frame (cert.own x.1.secParam)
                (cardK x.1.secParam (iK.decodeQuery cK (reqMap x.2.1.2)))
                (lendK x.1.secParam (iK.decodeQuery cK (reqMap x.2.1.2))))
              x.1.replyBound
              (ProbOracleComp.query
                (spec := QPorts (O x.1.secParam ⊕
                    LK x.1.secParam (iK.decodeQuery cK (reqMap x.2.1.2)))
                  (LK x.1.secParam) K)
                (.inr ⟨iK.decodeQuery cK (reqMap x.2.1.2), Function.Embedding.inr⟩))) =
        (fun u => (iK.replyNormalize cK u,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          (List.take x.1.replyBound <$>
            ProbOracleComp.query
              (spec := fun _ : (DeviceOperation ⊕ iK.Channel) × List Bool => List Bool)
              ((.inr cK : DeviceOperation ⊕ iK.Channel),
                encProd encBits (encList encUnary)
                  (iK.requestNormalize cK (reqMap x.2.1.2),
                    List.range (cardK x.1.secParam (iK.decodeQuery cK (reqMap x.2.1.2)))))) := by
      intro x
      have hcq := iK.request_decodeQuery cK (reqMap x.2.1.2)
      rw [qLowerWith_query_inr, lentPositions_frame_inr, hcq.1, hcq.2, Functor.map_map,
        Functor.map_map]
      refine congrArg (fun f => f <$> _) (funext fun u => ?_)
      simp only [iK.reply_decodeReply, hcq.1]
    have hpw : ComputableInPolyTime (fun x : HandlerCall n chOut => (x.1, x.2.1.2))
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
        (encProd (encPPTParam n) encBits) := by unfold encHandlerCall; realize_ppt
    have hw : ComputableInPolyTime (fun x : HandlerCall n chOut => reqMap x.2.1.2)
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) encBits :=
      hreq.comp (by unfold encHandlerCall; realize_ppt)
    have hreqN : ComputableInPolyTime
        (fun x : HandlerCall n chOut => iK.requestNormalize cK (reqMap x.2.1.2))
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) encBits :=
      iK.computable_requestNormalize.comp ((ComputableInPolyTime.const cK).prod hw)
    have hrange : ComputableInPolyTime
        (fun x : HandlerCall n chOut =>
          List.range (cardK x.1.secParam (iK.decodeQuery cK (reqMap x.2.1.2))))
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp (hcard.comp hpw)
    have henc : ComputableInPolyTime (fun x => encProd encBits (encList encUnary) x)
        (encProd encBits (encList encUnary)) encBits := .of_eq fun _ => rfl
    have hq := IsOraclePPTOn.query_take_with (Operation := DeviceOperation ⊕ iK.Channel)
      (opEncoding := encFinite _) (op := fun _ : HandlerCall n chOut => .inr cK)
      (ComputableInPolyTime.const _) (henc.comp (hreqN.prod hrange))
      (limit := fun x => x.1.replyBound) (by unfold encHandlerCall; realize_ppt)
    have hrep := iK.computable_replyNormalize
    have hnorm := cert.normalize
    refine (hq.map_with (f := fun (x : HandlerCall n chOut) u => (iK.replyNormalize cK u,
        (cert.codec x.1.secParam x.1.corrupted).enc
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      (by unfold encHandlerCall; realize_ppt)).congr fun x _ _ _ => ?_
    rw [heq x]
    rfl
  preserve p _ w s result hresult := by
    rw [(cert.codec p.secParam p.corrupted).decode_enc] at hresult
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact Nat.le_add_right _ _

end QCertifiedStep

/-- `qWordHandle` at a request whose decoded query is known. -/
private theorem qWordHandle_eq_of_decodeQuery {n : ℕ} {O : ℕ → Type} {ιI ιE : Type}
    {LI : ℕ → ιI → Type} {I : ιI → Type} {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E}
    {iI : WordInterface I} {iE : WordInterface E} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} {cardE : ℕ → ιE → ℕ}
    {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)} {own : ∀ κ, WirePos (O κ)}
    {codec : QStateCodec M} {p : PPTParam n} {c : iE.Channel} {w state : List Bool}
    (q : ιE) (hq : iE.decodeQuery c w = q) :
    qWordHandle M iI iE lendI lendE own codec p (c, w) state =
      (fun result => (iE.reply q result.1, (codec p.secParam p.corrupted).enc result.2)) <$>
        qLowerWith iI (lendI p.secParam)
          (WirePos.frame (own p.secParam) (cardE p.secParam q) (lendE p.secParam q)) p.replyBound
          (((M p.secParam p.corrupted).handle q).run
            ((codec p.secParam p.corrupted).decode state)) := by
  subst hq
  rfl

private theorem polyBounded_add_tail {n : ℕ} {g : PPTParam n → List Bool → ℕ}
    (hg : PolyBounded (fun pair : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits pair).length) (fun pair => g pair.1 pair.2)) :
    PolyBounded (fun pair : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits pair).length)
      (fun pair => g pair.1 pair.2 + g pair.1 pair.2.tail) := by
  growth_poly [List.length_tail]

/-! ### Static-corruption routing -/

private theorem qCertifiedStep_routeCorrupt
    {n : ℕ} {O : ℕ → Type} {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {In Out NetQ NetR : Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : QPTCertificate M iI (WordInterface.protocol party netPort) lendI
      (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q)) :
    QCertifiedStep cert iI
      (chOut := (WordInterface.protocol party (WordPort.sum party netPort)).Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p ch w state =>
        qWordHandle (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
          (fun κ C => (M κ C).routeCorrupt C)
          iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
          (cardE := fun κ => Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)))
          (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)) q ≃
            Fin (Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)) q)) (lendP κ)
            (fun r => Sum.rec (motive := fun r => Sum.elim (LP κ) (LN κ) r ≃
              Fin (Sum.elim (cardP κ) (cardN κ) r)) (lendP κ) (lendN κ) r) q)
          cert.own cert.codec p (ch, w) state) := by
  have hcorrupt (reqMap : List Bool → List Bool)
      (hreq : ComputableInPolyTime reqMap encBits encBits) :
      ComputableInPolyTime
        (fun x : PPTParam n × List Bool =>
          decide ((party.queryDecoder.decode (reqMap x.2)).1 ∈ x.1.corrupted))
        (encProd (encPPTParam n) encBits) encBool := by realize_ppt
  refine QCertifiedStep.byChannel fun ch => ?_
  rcases ch with c | c
  · refine (QCertifiedStep.cond
        (fun p w => decide ((party.queryDecoder.decode w).1 ∈ p.corrupted))
        (hcorrupt id ComputableInPolyTime.id')
        (QCertifiedStep.pureReply cert iI (party.reply none))
        (QCertifiedStep.pass cert (.inl ()) id ComputableInPolyTime.id'
          (fun _ _ => Nat.le_add_right _ _))).congr fun p _ w state => ?_
    refine (qWordHandle_eq_of_decodeQuery (.inl (party.queryDecoder.decode w))
      (by exact rfl)).trans ?_
    by_cases hi : (party.queryDecoder.decode w).1 ∈ p.corrupted
    · rw [ite_eq_left (decide_eq_true hi)]
      generalize party.queryDecoder.decode w = d at hi ⊢
      obtain ⟨i, x⟩ := d
      simp only [QMachine.routeCorrupt_handle_inl_of_mem _ _ hi, StateT.run_pure, qLowerWith,
        ProbOracleComp.simulate_pure, map_pure]
      rfl
    · rw [ite_eq_right fun h => hi (of_decide_eq_true h)]
      refine Eq.trans ?_ (qWordHandle_eq_of_decodeQuery (.inl (party.queryDecoder.decode w))
        (by exact rfl)).symm
      generalize party.queryDecoder.decode w = d at hi ⊢
      obtain ⟨i, x⟩ := d
      simp only [QMachine.routeCorrupt_handle_inl_of_notMem _ _ hi]
      rfl
  · refine (QCertifiedStep.condHead
        ((QCertifiedStep.pass cert (.inr ()) List.tail ComputableInPolyTime.bitsTail
          (fun _ _ => Nat.le_add_left _ _)).tagReply true)
        (QCertifiedStep.cond
          (fun p w => decide ((party.queryDecoder.decode w.tail).1 ∈ p.corrupted))
          (hcorrupt List.tail ComputableInPolyTime.bitsTail)
          ((QCertifiedStep.pass cert (.inl ()) List.tail ComputableInPolyTime.bitsTail
            (fun _ _ => Nat.le_add_left _ _)).tagReply false)
          (QCertifiedStep.pureReply cert iI
            ((WordPort.sum party netPort).reply (.inl none))))).congr fun p _ w state => ?_
    cases hb : w.headD false
    · rw [ite_eq_right Bool.false_ne_true]
      refine (qWordHandle_eq_of_decodeQuery (.inr (.inl (party.queryDecoder.decode w.tail)))
        (by
          change Sum.inr (if w.headD false = true then _ else _) = _
          rw [hb]
          rfl)).trans ?_
      by_cases hi : (party.queryDecoder.decode w.tail).1 ∈ p.corrupted
      · rw [ite_eq_left (decide_eq_true hi)]
        refine Eq.trans ?_ (congrArg
          (fun z => (fun out : List Bool × List Bool => (false :: out.1, out.2)) <$> z)
          (qWordHandle_eq_of_decodeQuery (.inl (party.queryDecoder.decode w.tail))
            (by exact rfl))).symm
        generalize party.queryDecoder.decode w.tail = d at hi ⊢
        obtain ⟨i, x⟩ := d
        rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi]
        erw [StateT.run_map (m := ProbOracleComp _)]
        simp only [qLowerWith]
        erw [ProbOracleComp.simulate_map, Functor.map_map]
        simp only [Functor.map_map]
        rfl
      · rw [ite_eq_right fun h => hi (of_decide_eq_true h)]
        generalize party.queryDecoder.decode w.tail = d at hi ⊢
        obtain ⟨i, x⟩ := d
        simp only [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi, StateT.run_pure,
          qLowerWith, ProbOracleComp.simulate_pure, map_pure]
        rfl
    · rw [ite_eq_left rfl]
      refine (qWordHandle_eq_of_decodeQuery (.inr (.inr (netPort.queryDecoder.decode w.tail)))
        (by
          change Sum.inr (if w.headD false = true then _ else _) = _
          rw [hb]
          rfl)).trans (Eq.trans ?_ (congrArg
          (fun z => (fun out : List Bool × List Bool => (true :: out.1, out.2)) <$> z)
          (qWordHandle_eq_of_decodeQuery (.inr (netPort.queryDecoder.decode w.tail))
            (by exact rfl))).symm)
      rw [QMachine.routeCorrupt_handle_inr_inr]
      erw [StateT.run_map (m := ProbOracleComp _)]
      simp only [qLowerWith]
      erw [ProbOracleComp.simulate_map, Functor.map_map]
      simp only [Functor.map_map]
      rfl

/-- Library construction (no cited definition): lift a `QPTCertificate` through
`QMachine.routeCorrupt`, as `PPTCertificate.routeCorrupt`, preserving the state codec and the
register positions and adding `cert.growth p w.tail` to cover tag-stripped routed requests. The
routed network port lends, for a corrupted party's input, what the party port lends, in the same
order. -/
noncomputable def QPTCertificate.routeCorrupt
    {n : ℕ} {O : ℕ → Type} {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {In Out NetQ NetR : Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : QPTCertificate M iI (WordInterface.protocol party netPort) lendI
      (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q)) :
    QPTCertificate (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
      (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
      (cardE := fun κ => Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)) q ≃
        Fin (Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)) q)) (lendP κ)
        (fun r => Sum.rec (motive := fun r => Sum.elim (LP κ) (LN κ) r ≃
          Fin (Sum.elim (cardP κ) (cardN κ) r)) (lendP κ) (lendN κ) r) q) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact (qCertifiedStep_routeCorrupt hparty cert).ppt
  normalize := cert.normalize
  lendCard := by
    have hL := cert.lendCard
    refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) => x.2.1)
      (branch := fun ch x => Sum.elim (cardP x.1.secParam)
        (Sum.elim (cardP x.1.secParam) (cardN x.1.secParam))
        ((WordInterface.protocol party (WordPort.sum party netPort)).decodeQuery ch x.2.2))
      (by realize_ppt) ?_
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · have hprep : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) =>
            (x.1, ((Sum.inl () : Unit ⊕ Unit), x.2.2)))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
        realize_ppt
      exact hL.comp hprep
    · have hT : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) =>
            (x.1, ((Sum.inr () : Unit ⊕ Unit), x.2.2.tail)))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
        realize_ppt
      have hF : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) =>
            (x.1, ((Sum.inl () : Unit ⊕ Unit), x.2.2.tail)))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
        realize_ppt
      have hhead : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) => x.2.2.headD false)
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) encBool := by
        realize_ppt
      refine cast (congrArg (fun f => ComputableInPolyTime f _ encUnary) (funext fun x => ?_))
        (ComputableInPolyTime.ite hhead (hL.comp hT) (hL.comp hF))
      change _ = Sum.elim (cardP x.1.secParam) (cardN x.1.secParam)
        (if x.2.2.headD false = true then Sum.inr (netPort.queryDecoder.decode x.2.2.tail)
          else Sum.inl (party.queryDecoder.decode x.2.2.tail))
      by_cases hb : x.2.2.headD false = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        rfl
      · rw [ite_eq_right hb, ite_eq_right hb]
        rfl
  growth p w := cert.growth p w + cert.growth p w.tail
  growth_poly := by exact polyBounded_add_tail cert.growth_poly
  preserve p req := by exact (qCertifiedStep_routeCorrupt hparty cert).preserve p req.1 req.2
  elementary κ C q s := by
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · by_cases hi : i ∈ C
      · rw [QMachine.routeCorrupt_handle_inl_of_mem _ _ hi]
        exact OracleComp.QueriesSatisfy.pure _
      · rw [QMachine.routeCorrupt_handle_inl_of_notMem _ _ hi]
        exact cert.elementary κ C (.inl (i, x)) s
    · by_cases hi : i ∈ C
      · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi]
        erw [StateT.run_map (m := ProbOracleComp _), OracleComp.queriesSatisfy_map_iff]
        exact cert.elementary κ C (.inl (i, x)) s
      · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
        exact OracleComp.QueriesSatisfy.pure _
    · rw [QMachine.routeCorrupt_handle_inr_inr]
      erw [StateT.run_map (m := ProbOracleComp _), OracleComp.queriesSatisfy_map_iff]
      exact cert.elementary κ C (.inr q) s

/-- Library infrastructure (no cited result): static-corruption routing (`QMachine.routeCorrupt`)
preserves `QMachine.IsQPTFamily` whenever the party port exposes the decoded party index in
polynomial time, as `Machine.IsPPTFamily.routeCorrupt`. -/
theorem QMachine.IsQPTFamily.routeCorrupt
    {n : ℕ} {O : ℕ → Type} {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {In Out NetQ NetR : Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : QMachine.IsQPTFamily M iI (WordInterface.protocol party netPort) lendI
      (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q)) :
    QMachine.IsQPTFamily (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
      (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
      (cardE := fun κ => Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)) q ≃
        Fin (Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)) q)) (lendP κ)
        (fun r => Sum.rec (motive := fun r => Sum.elim (LP κ) (LN κ) r ≃
          Fin (Sum.elim (cardP κ) (cardN κ) r)) (lendP κ) (lendN κ) r) q) :=
  let ⟨cert⟩ := h
  ⟨cert.routeCorrupt hparty⟩

/-- Library infrastructure (no cited result): static-corruption routing preserves
`QProtocol.IsQPT` whenever the party port exposes the decoded party index in polynomial time, as
`Protocol.IsPPT.corruptRouter`. The routed protocol is `QMachine.routeCorrupt` with no imports (the
quantum layer has no separate `corruptRouter`; `qExecMachine` uses `routeCorrupt`). Its routed
network port lends as the party port and the network port do. -/
theorem QProtocol.IsQPT.routeCorrupt {n : ℕ} {In Out NetQ NetR : Type} {O : ℕ → Type}
    {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : π.IsQPT party netPort lendP lendN) :
    QProtocol.IsQPT (LN := fun κ => Sum.elim (LP κ) (LN κ))
      (fun κ C => (π κ C).routeCorrupt C) party (WordPort.sum party netPort) lendP
      (cardN := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q) :=
  QMachine.IsQPTFamily.routeCorrupt hparty h

/-- Library infrastructure (no cited result): the number of wires a party-port request lends is
computable in polynomial time, in unary, from the parameter and the request word, for any
strict-QPT protocol: the `lendCard` of its certificate on the party channel. This is the hypothesis
`hcardP` of `QPTCertificate.liftAdversary`. -/
theorem QProtocol.IsQPT.lendCard_party {n : ℕ} {In Out NetQ NetR : Type} {O : ℕ → Type}
    {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (h : π.IsQPT party netPort lendP lendN) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary := by
  obtain ⟨cert⟩ := h
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1, ((Sum.inl () : Unit ⊕ Unit), x.2)))
      (encProd (encPPTParam n) encBits)
      (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
    realize_ppt
  exact cert.lendCard.comp hprep

/-! ### Machine lifting -/

/-- An activation's elementarity as a predicate on its external queries. -/
private theorem queriesSatisfy_isElementaryReq_iff {V ιI α : Type} {LI I : ιI → Type}
    (prog : ProbOracleComp (QPorts V LI I) α) :
    OracleComp.QueriesSatisfy IsElementaryReq prog ↔
      ProbOracleComp.QueriesSatisfy (fun r => IsElementaryReq (.inr r)) prog := by
  constructor
  · intro h
    refine OracleComp.QueriesSatisfy.mono h fun r hr => ?_
    rcases r with k | r
    · trivial
    · exact hr
  · intro h
    refine OracleComp.QueriesSatisfy.mono h fun r hr => ?_
    rcases r with k | r
    · trivial
    · exact hr

/-- Substitution keeps a query predicate when the handler of every query satisfying `p` satisfies
`p'` and every handler makes at most one query. -/
private theorem queriesSatisfy_simulate_of {Query Query' α : Type} {spec : Query → Type}
    {spec' : Query' → Type} {p : Query → Prop} {p' : Query' → Prop}
    {handler : (q : Query) → ProbOracleComp spec' (spec q)}
    (hhandler : ∀ q, p q → (handler q).QueriesSatisfy p')
    (hone : ∀ q, (handler q).IsQueryBounded 1)
    {program : ProbOracleComp spec α} (h : program.QueriesSatisfy p) :
    (ProbOracleComp.simulate handler program).QueriesSatisfy p' := by
  classical
  have h' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun q => if p q then 0 else 1))
      program 0 :=
    OracleComp.IsCostBounded.of_le h fun r => by
      rcases r with _ | r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
        simp_all
  refine OracleComp.IsCostBounded.of_le (ProbOracleComp.isCostBounded_simulate
    (coinCost := fun _ => 0) (cost := fun q => if p q then 0 else 1)
    (cost' := fun q' => if p' q' then 0 else 1) (fun q => ?_) h') fun r => by
      rcases r with _ | r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
        simp_all
  by_cases hq : p q
  · simp only [hq, ↓reduceIte]
    exact OracleComp.IsCostBounded.of_le (hhandler q hq) fun r => by
      rcases r with _ | r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
        simp_all
  · simp only [hq, ↓reduceIte]
    exact OracleComp.IsCostBounded.of_le (hone q) fun r => by
      rcases r with _ | r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
        simp_all

/-- `liftImports` keeps elementarity. -/
private theorem queriesSatisfy_simulate_liftImports {ιL ιR V α : Type} {LL L : ιL → Type}
    {LR R : ιR → Type} {program : ProbOracleComp (QPorts V LR R) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (liftImports LL L) program) := by
  rw [queriesSatisfy_isElementaryReq_iff] at h ⊢
  refine queriesSatisfy_simulate_of (fun q hq => ?_) (fun q => ?_) h
  · rcases q with op | ⟨g, e⟩
    · refine ProbOracleComp.QueriesSatisfy.query ?_
      rcases op with ⟨k, wires, action | _⟩
      · exact hq
      · trivial
    · exact ProbOracleComp.QueriesSatisfy.query trivial
  · rcases q with op | ⟨g, e⟩
    · exact ProbOracleComp.IsQueryBounded.query _
    · exact ProbOracleComp.IsQueryBounded.query _

/-- `PortMap.qAdapt` of the right injection is `liftImports`. -/
private theorem qAdapt_portMap_inr {ιL ιR α V : Type} {L : ιL → Type} {R : ιR → Type}
    {LL : ιL → Type} {LR : ιR → Type}
    (iL : WordInterface L) (iR : WordInterface R) (program : ProbOracleComp (QPorts V LR R) α) :
    (WordInterface.PortMap.inr iL iR).qAdapt (LK := Sum.elim LL LR) program =
      ProbOracleComp.simulate (liftImports LL L) program :=
  congrArg (ProbOracleComp.simulate · program)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

private theorem qCertifiedStep_liftRight {n : ℕ} {O : ℕ → Type} {ιL ιR ιE : Type}
    {LL : ℕ → ιL → Type} {L : ιL → Type} {LR : ℕ → ιR → Type} {R : ιR → Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) R (LE κ) E}
    {iR : WordInterface R} {iE : WordInterface E}
    {cardR : ℕ → ιR → ℕ} {lendR : ∀ κ i, LR κ i ≃ Fin (cardR κ i)}
    {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (iL : WordInterface L) {cardL : ℕ → ιL → ℕ} (lendL : ∀ κ p, LL κ p ≃ Fin (cardL κ p))
    (hcardL : ComputableInPolyTime
      (fun x : PPTParam n × (iL.Channel × List Bool) =>
        cardL x.1.secParam (iL.decodeQuery x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite iL.Channel) encBits)) encUnary)
    (cert : QPTCertificate M iR iE lendR lendE) :
    QCertifiedStep cert (iL.sum iR) (chOut := (iL.sum iE).Channel) cert.growth
      (fun p ch w state =>
        qWordHandle (LI := fun κ => Sum.elim (LL κ) (LR κ))
          (LE := fun κ => Sum.elim (LL κ) (LE κ))
          (fun κ C => (M κ C).liftRight (LL κ) L) (iL.sum iR) (iL.sum iE)
          (cardI := fun κ => Sum.elim (cardL κ) (cardR κ))
          (fun κ i => Sum.rec (motive := fun i => Sum.elim (LL κ) (LR κ) i ≃
            Fin (Sum.elim (cardL κ) (cardR κ) i)) (lendL κ) (lendR κ) i)
          (cardE := fun κ => Sum.elim (cardL κ) (cardE κ))
          (fun κ q => Sum.rec (motive := fun q => Sum.elim (LL κ) (LE κ) q ≃
            Fin (Sum.elim (cardL κ) (cardE κ) q)) (lendL κ) (lendE κ) q)
          cert.own cert.codec p (ch, w) state) := by
  refine QCertifiedStep.byChannel fun ch => ?_
  rcases ch with cL | cE
  · have hprep : ComputableInPolyTime (fun x : PPTParam n × List Bool => (x.1, (cL, x.2)))
        (encProd (encPPTParam n) encBits)
        (encProd (encPPTParam n) (encProd (encFinite iL.Channel) encBits)) := by
      realize_ppt
    refine (QCertifiedStep.forward cert (iL.sum iR)
        (fun κ k => Sum.rec (motive := fun k => Sum.elim (LL κ) (LR κ) k ≃
          Fin (Sum.elim (cardL κ) (cardR κ) k)) (lendL κ) (lendR κ) k)
        (.inl cL) id ComputableInPolyTime.id' (hcardL.comp hprep)).congr
      fun p _ w state => ?_
    refine (qWordHandle_eq_of_decodeQuery (.inl (iL.decodeQuery cL w)) (by exact rfl)).trans ?_
    simp only [qLowerWith,
      Functor.map_map]
    rfl
  · refine (QCertifiedStep.adapt
        (fun κ k => Sum.rec (motive := fun k => Sum.elim (LL κ) (LR κ) k ≃
          Fin (Sum.elim (cardL κ) (cardR κ) k)) (lendL κ) (lendR κ) k)
        (WordInterface.PortMap.inr iL iR) cert id ComputableInPolyTime.id' (fun _ => rfl)
        (fun _ => rfl) (fun p _ w => List.length_take_le p.replyBound w) cE id
        ComputableInPolyTime.id' (fun _ _ => le_rfl)).congr fun p _ w state => ?_
    refine (qWordHandle_eq_of_decodeQuery (.inr (iE.decodeQuery cE w)) (by exact rfl)).trans ?_
    erw [qAdapt_portMap_inr]
    rfl

/-- Library construction (no cited definition): lift a `QPTCertificate` through
`QMachine.liftRight`, as `PPTCertificate.liftRight`, preserving the state codec, the register
positions and the additive growth bound. The passed-through port `L` lends `LL` in one order
`lendL` on both sides (its calls re-lend the same wires), and its number of lent wires is computable
in unary (`hcardL`, the `lendCard` of the lifted certificate on the left channels). -/
noncomputable def QPTCertificate.liftRight {n : ℕ} {O : ℕ → Type} {ιL ιR ιE : Type}
    {LL : ℕ → ιL → Type} {L : ιL → Type} {LR : ℕ → ιR → Type} {R : ιR → Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) R (LE κ) E}
    {iR : WordInterface R} {iE : WordInterface E}
    {cardR : ℕ → ιR → ℕ} {lendR : ∀ κ i, LR κ i ≃ Fin (cardR κ i)}
    {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (iL : WordInterface L) {cardL : ℕ → ιL → ℕ} (lendL : ∀ κ p, LL κ p ≃ Fin (cardL κ p))
    (hcardL : ComputableInPolyTime
      (fun x : PPTParam n × (iL.Channel × List Bool) =>
        cardL x.1.secParam (iL.decodeQuery x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite iL.Channel) encBits)) encUnary)
    (cert : QPTCertificate M iR iE lendR lendE) :
    QPTCertificate (LI := fun κ => Sum.elim (LL κ) (LR κ)) (LE := fun κ => Sum.elim (LL κ) (LE κ))
      (fun κ C => (M κ C).liftRight (LL κ) L) (iL.sum iR) (iL.sum iE)
      (cardI := fun κ => Sum.elim (cardL κ) (cardR κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LL κ) (LR κ) i ≃
        Fin (Sum.elim (cardL κ) (cardR κ) i)) (lendL κ) (lendR κ) i)
      (cardE := fun κ => Sum.elim (cardL κ) (cardE κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LL κ) (LE κ) q ≃
        Fin (Sum.elim (cardL κ) (cardE κ) q)) (lendL κ) (lendE κ) q) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact (qCertifiedStep_liftRight iL lendL hcardL cert).ppt
  normalize := cert.normalize
  lendCard := by
    refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite (iL.Channel ⊕ iE.Channel))
      (tag := fun x : PPTParam n × ((iL.Channel ⊕ iE.Channel) × List Bool) => x.2.1)
      (branch := fun ch x => Sum.elim (cardL x.1.secParam) (cardE x.1.secParam)
        ((iL.sum iE).decodeQuery ch x.2.2))
      (by realize_ppt) ?_
    rintro (cL | cE)
    · have hprep : ComputableInPolyTime
          (fun x : PPTParam n × ((iL.Channel ⊕ iE.Channel) × List Bool) => (x.1, (cL, x.2.2)))
          (encProd (encPPTParam n) (encProd (encFinite (iL.Channel ⊕ iE.Channel)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite iL.Channel) encBits)) := by
        realize_ppt
      exact hcardL.comp hprep
    · have hprep : ComputableInPolyTime
          (fun x : PPTParam n × ((iL.Channel ⊕ iE.Channel) × List Bool) => (x.1, (cE, x.2.2)))
          (encProd (encPPTParam n) (encProd (encFinite (iL.Channel ⊕ iE.Channel)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite iE.Channel) encBits)) := by
        realize_ppt
      exact cert.lendCard.comp hprep
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p req := by exact (qCertifiedStep_liftRight iL lendL hcardL cert).preserve p req.1 req.2
  elementary κ C q s := by
    rcases q with l | e
    · rw [QMachine.liftRight_handle_inl, OracleComp.queriesSatisfy_map_iff,
        queriesSatisfy_isElementaryReq_iff]
      exact ProbOracleComp.QueriesSatisfy.query trivial
    · rw [QMachine.liftRight_handle_inr]
      exact queriesSatisfy_simulate_liftImports (cert.elementary κ C e s)

/-- Library infrastructure (no cited result): lifting a strict-QPT machine family past an arbitrary
left word interface preserves `QMachine.IsQPTFamily`, as `Machine.IsPPTFamily.liftRight`, given
the lending order and the lendCard of the passed-through port. -/
theorem QMachine.IsQPTFamily.liftRight {n : ℕ} {O : ℕ → Type} {ιL ιR ιE : Type}
    {LL : ℕ → ιL → Type} {L : ιL → Type} {LR : ℕ → ιR → Type} {R : ιR → Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) R (LE κ) E}
    {iL : WordInterface L} {iR : WordInterface R} {iE : WordInterface E}
    {cardR : ℕ → ιR → ℕ} {lendR : ∀ κ i, LR κ i ≃ Fin (cardR κ i)}
    {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    {cardL : ℕ → ιL → ℕ} (lendL : ∀ κ p, LL κ p ≃ Fin (cardL κ p))
    (hcardL : ComputableInPolyTime
      (fun x : PPTParam n × (iL.Channel × List Bool) =>
        cardL x.1.secParam (iL.decodeQuery x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite iL.Channel) encBits)) encUnary)
    (h : QMachine.IsQPTFamily M iR iE lendR lendE) :
    QMachine.IsQPTFamily (LI := fun κ => Sum.elim (LL κ) (LR κ))
      (LE := fun κ => Sum.elim (LL κ) (LE κ))
      (fun κ C => (M κ C).liftRight (LL κ) L) (iL.sum iR) (iL.sum iE)
      (cardI := fun κ => Sum.elim (cardL κ) (cardR κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LL κ) (LR κ) i ≃
        Fin (Sum.elim (cardL κ) (cardR κ) i)) (lendL κ) (lendR κ) i)
      (cardE := fun κ => Sum.elim (cardL κ) (cardE κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LL κ) (LE κ) q ≃
        Fin (Sum.elim (cardL κ) (cardE κ) q)) (lendL κ) (lendE κ) q) :=
  let ⟨cert⟩ := h
  ⟨cert.liftRight iL lendL hcardL⟩

/-- Library construction (no cited definition): lift an adversary's `QPTCertificate` past the
party port, as `PPTCertificate.liftAdversary`: `QPTCertificate.liftRight` at `L := partySpec`,
with the party port's lending order `lendP` and its lendCard `hcardP`. This is the adversary half of
`qExecMachine`. -/
noncomputable def QPTCertificate.liftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv}
    {netPort : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardA : ℕ → AdvQ → ℕ} {lendA : ∀ κ a, LAdv κ a ≃ Fin (cardA κ a)}
    (party : WordPort (Fin n × In) (Option Out)) {LP : ℕ → Fin n × In → Type}
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    (hcardP : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (cert : QPTCertificate (O := A.Reg) A.machine (WordInterface.net netPort)
      (WordInterface.net adv) lendN lendA) :
    QPTCertificate (O := A.Reg) (LI := fun κ => Sum.elim (LP κ) (LN κ))
      (LE := fun κ => Sum.elim (LP κ) (LAdv κ))
      (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out))
      (WordInterface.protocol party netPort) (WordInterface.exec party adv)
      (cardI := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LP κ) (LN κ) i ≃
        Fin (Sum.elim (cardP κ) (cardN κ) i)) (lendP κ) (lendN κ) i)
      (cardE := fun κ => Sum.elim (cardP κ) (cardA κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LAdv κ) q ≃
        Fin (Sum.elim (cardP κ) (cardA κ) q)) (lendP κ) (lendA κ) q) :=
  cert.liftRight (WordInterface.net party) lendP (by
    have h : ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) => (x.1, x.2.2))
        (encProd (encPPTParam n) (encProd (encFinite Unit) encBits))
        (encProd (encPPTParam n) encBits) := by realize_ppt
    exact hcardP.comp h)

/-- Library infrastructure (no cited result): lifting a strict-QPT adversary past the party port
preserves strict QPT, as `Adversary.IsPPT.liftAdversary`, given the party port's lending order and
lendCard. -/
theorem QAdversary.IsQPT.liftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv}
    {party : WordPort (Fin n × In) (Option Out)}
    {netPort : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardA : ℕ → AdvQ → ℕ} {lendA : ∀ κ a, LAdv κ a ≃ Fin (cardA κ a)}
    {LP : ℕ → Fin n × In → Type} {cardP : ℕ → Fin n × In → ℕ}
    (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    (hcardP : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (h : A.IsQPT (WordInterface.net netPort) adv lendN lendA) :
    QMachine.IsQPTFamily (O := A.Reg) (LI := fun κ => Sum.elim (LP κ) (LN κ))
      (LE := fun κ => Sum.elim (LP κ) (LAdv κ))
      (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out))
      (WordInterface.protocol party netPort) (WordInterface.exec party adv)
      (cardI := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LP κ) (LN κ) i ≃
        Fin (Sum.elim (cardP κ) (cardN κ) i)) (lendP κ) (lendN κ) i)
      (cardE := fun κ => Sum.elim (cardP κ) (cardA κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LAdv κ) q ≃
        Fin (Sum.elim (cardP κ) (cardA κ) q)) (lendP κ) (lendA κ) q) :=
  let ⟨cert⟩ := h
  ⟨cert.liftAdversary party lendP hcardP⟩

/-! ### Ideal functionalities -/

/-- A program run through `lentOp` has no more results than the program. -/
private theorem support_simulate_lentOp_subset {O L ι α : Type} {LI Q : ι → Type}
    (prog : ProbOracleComp (QDevice L) α) :
    OracleComp.support (ProbOracleComp.simulate (lentOp (O := O) (LI := LI) (Q := Q)) prog) ⊆
      OracleComp.support prog := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

/-- Library infrastructure (no cited result): a strict-QPT quantum ideal functionality induces a
strict-QPT protocol via `QIdealFunctionality.toQProtocol`, as `IdealFunctionality.IsPPT.toProtocol`,
over the same lending orders. -/
theorem QIdealFunctionality.IsQPT.toQProtocol {n : ℕ} {In Out BackQ BackR : Type}
    {LP : ℕ → Fin n × In → Type} {LB : ℕ → BackQ → Type}
    {F : QIdealFunctionality n In Out BackQ BackR LP LB}
    {party : WordPort (Fin n × In) (Option Out)} {back : WordPort BackQ BackR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardB : ℕ → BackQ → ℕ} {lendB : ∀ κ q, LB κ q ≃ Fin (cardB κ q)}
    (h : F.IsQPT party back lendP lendB) :
    F.toQProtocol.IsQPT party back lendP lendB := by
  obtain ⟨cert⟩ := h
  have hq : ∀ (V : Type) (pos : WirePos V) (l : ℕ),
      qLowerQuery (V := V) (LI := fun _ : Empty => Empty) WordInterface.empty
          (lendCard := fun _ => 0) (fun e => e.elim) pos l =
        qLowerQuery (V := V) (LI := fun _ : Empty => Empty) WordInterface.empty
          (lendCard := fun _ => 0) (fun e => e.elim) pos 0 := by
    intro V pos l
    funext q
    rcases q with op | ⟨i, _⟩
    · rfl
    · exact i.elim
  let iP := WordInterface.protocol party back
  refine ⟨{
    codec := fun _ _ => cert.stateCodec
    own := fun _ => Function.Embedding.ofIsEmpty
    init := cert.init.preprocess
      (prepare := fun p : PPTParam n => (p.secParam, p.corrupted)) (by realize_ppt)
    handle := ?_
    normalize := cert.normalize.comp (ComputableInPolyTime.snd (encPPTParam n) encBits)
    lendCard := ?_
    growth := fun p w => cert.growth p.secParam w
    growth_poly := by growth_poly [cert.growth_poly]
    preserve := ?_
    elementary := ?_ }⟩
  · have hreqState : ComputableInPolyTime
        (fun x : PPTParam n × (iP.Channel × List Bool) × List Bool =>
          (x.1.secParam, (x.2.1.2, x.2.2)))
        (encHandlerCall (encPPTParam n) (encFinite iP.Channel) encBits)
        (encProd encUnary (encProd encBits encBits)) := by
      realize_ppt [encHandlerCall]
    refine (IsOraclePPTOn.finite_cases
        (Operation := DeviceOperation ⊕ WordInterface.empty.Channel)
        (Tag := iP.Channel) (tagEncoding := encFinite iP.Channel)
        (tag := fun x : PPTParam n × (iP.Channel × List Bool) × List Bool => x.2.1.1)
        (branch := fun c x => Sum.elim
          (fun _ => QIdealFunctionality.qWordStep party cert.stateCodec (lendP x.1.secParam)
            (fun q => F.onInput x.1.secParam q.1 q.2) (x.2.1.2, x.2.2))
          (fun _ => QIdealFunctionality.qWordStep back cert.stateCodec (lendB x.1.secParam)
            (F.onBackdoor x.1.secParam) (x.2.1.2, x.2.2)) c)
        (by realize_ppt [encHandlerCall]) ?_).congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
    · rintro (c | c)
      · exact cert.onInput.preprocess hreqState
      · exact cert.onBackdoor.preprocess hreqState
    · rcases x with ⟨p, ⟨ch, w⟩, state⟩
      rcases ch with c | c <;>
        simp only [qWordHandleDep, qWordHandle, QIdealFunctionality.qWordStep, qLowerWith,
          Sum.elim_inl, Sum.elim_inr] <;>
        rw [hq _ _ p.replyBound] <;>
        rfl
  · refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite iP.Channel)
      (tag := fun x : PPTParam n × (iP.Channel × List Bool) => x.2.1)
      (branch := fun c x => Sum.elim (cardP x.1.secParam) (cardB x.1.secParam)
        (iP.decodeQuery c x.2.2))
      (by realize_ppt) ?_
    have hprep : ComputableInPolyTime
        (fun x : PPTParam n × (iP.Channel × List Bool) => (x.1.secParam, x.2.2))
        (encProd (encPPTParam n) (encProd (encFinite iP.Channel) encBits))
        (encProd encUnary encBits) := by
      realize_ppt
    rintro (c | c)
    · exact cert.lendCard_onInput.comp hprep
    · exact cert.lendCard_onBackdoor.comp hprep
  · intro p request s result hresult
    rcases request with ⟨ch, w⟩
    simp only [qWordHandleDep, qWordHandle] at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hy' := support_qLowerWith_subset _ _ _ _ _ hy
    rcases ch with c | c
    · have hy'' := support_simulate_lentOp_subset _ hy'
      have hgrow := cert.preserve_onInput p.secParam w _ y hy''
      exact le_of_le_of_eq hgrow (congrArg
        (fun t => (cert.stateCodec.enc t).length + cert.growth p.secParam w)
        (cert.stateCodec.decode_enc s))
    · have hy'' := support_simulate_lentOp_subset _ hy'
      have hgrow := cert.preserve_onBackdoor p.secParam w _ y hy''
      exact le_of_le_of_eq hgrow (congrArg
        (fun t => (cert.stateCodec.enc t).length + cert.growth p.secParam w)
        (cert.stateCodec.decode_enc s))
  · intro κ C q s
    rcases q with ⟨i, x⟩ | q
    · exact cert.elementary_onInput κ i x s
    · exact cert.elementary_onBackdoor κ q s

/-! ### Hybrid wrapper -/

/-- Library construction (no cited definition; follows `HybridProtocol.IsPPT`, not Definition 6 of
[Canetti2020]): a quantum hybrid protocol is strict QPT in this library's word model for its party
port `party`, network port `net`, the party port `subParty` of its subroutine, and the lending
orders `lendP`, `lendN`, `lendS` of the three ports, when it admits a `QPTCertificate` over
`WordInterface.net subParty` (lending `lendS`) and `WordInterface.protocol party net`. -/
def QHybridProtocol.IsQPT {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    {cardN : ℕ → NetQ → ℕ} (lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q))
    {cardS : ℕ → Fin n × SubIn → ℕ} (lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)) : Prop :=
  QMachine.IsQPTFamily (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ (WordInterface.net subParty)
    (WordInterface.protocol party net) lendS
    (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
    (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
      Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q)

/-- `PortMap.qAdapt` of the left injection of the subroutine's party port is `liftSub`. -/
private theorem qAdapt_portMap_inl {n : ℕ} {SubIn SubOut NQ NR α V : Type}
    {LS : Fin n × SubIn → Type} {LNQ : NQ → Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (program : ProbOracleComp (QPorts V LS (partySpec n SubIn SubOut)) α) :
    (WordInterface.PortMap.inl (WordInterface.net subParty) (WordInterface.net nq)).qAdapt
        (LK := Sum.elim LS LNQ) program =
      ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR)) program :=
  congrArg (ProbOracleComp.simulate · program)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

/-- `liftSub` keeps elementarity. -/
private theorem queriesSatisfy_simulate_liftSub {n : ℕ} {SubIn SubOut NQ NR α V : Type}
    {LS : Fin n × SubIn → Type} {LNQ : NQ → Type}
    {program : ProbOracleComp (QPorts V LS (partySpec n SubIn SubOut)) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR) (LNQ := LNQ)) program) := by
  rw [queriesSatisfy_isElementaryReq_iff] at h ⊢
  refine queriesSatisfy_simulate_of (fun q hq => ?_) (fun q => ?_) h
  · rcases q with op | ⟨g, e⟩
    · refine ProbOracleComp.QueriesSatisfy.query ?_
      rcases op with ⟨k, wires, action | _⟩
      · exact hq
      · trivial
    · exact ProbOracleComp.QueriesSatisfy.query trivial
  · rcases q with op | ⟨g, e⟩
    · exact ProbOracleComp.IsQueryBounded.query _
    · exact ProbOracleComp.IsQueryBounded.query _

/-- A network call of a hybrid-wrapped machine runs the call on the wrapped machine, its
subroutine calls sent to the subroutine's party port. -/
private theorem hybridWrap_handle_inr_inl_run {n : ℕ}
    {O In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {LS : Fin n × SubIn → Type} {LP : Fin n × In → Type} {LN : NetQ → Type} {LNQ : NQ → Type}
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) (q : NetQ) (s : M.State) :
    ((M.hybridWrap (LNQ := LNQ) (NQ := NQ) (NR := NR)).handle (.inr (.inl q))).run s =
      (fun r : NetR × M.State => ((Sum.inl r.1 : NetR ⊕ NR), r.2)) <$>
        ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR) (LNQ := LNQ))
          ((M.handle (.inr q)).run s) := by
  change ProbOracleComp.simulate _ ((Sum.inl <$> M.handle (.inr q) :
    StateT M.State (ProbOracleComp (QPorts (O ⊕ LN q) LS (partySpec n SubIn SubOut)))
      (NetR ⊕ NR)).run s) = _
  erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
  rfl

private theorem qCertifiedStep_hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → NQ → ℕ} (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))
    (hcardNQ : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardNQ x.1.secParam (nq.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (cert : QPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      (WordInterface.net subParty) (WordInterface.protocol party net) lendS
      (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q)) :
    QCertifiedStep cert (WordInterface.protocol subParty nq)
      (chOut := (WordInterface.protocol party (WordPort.sum net nq)).Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p ch w state =>
        qWordHandle (LI := fun κ => Sum.elim (LS κ) (LNQ κ))
          (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
          (fun κ C => (ρ κ C).hybridWrap (LNQ := LNQ κ) (NQ := NQ) (NR := NR))
          (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq))
          (cardI := fun κ => Sum.elim (cardS κ) (cardNQ κ))
          (fun κ i => Sum.rec (motive := fun i => Sum.elim (LS κ) (LNQ κ) i ≃
            Fin (Sum.elim (cardS κ) (cardNQ κ) i)) (lendS κ) (lendNQ κ) i)
          (cardE := fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ)))
          (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) q ≃
            Fin (Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ)) q)) (lendP κ)
            (fun r => Sum.rec (motive := fun r => Sum.elim (LN κ) (LNQ κ) r ≃
              Fin (Sum.elim (cardN κ) (cardNQ κ) r)) (lendN κ) (lendNQ κ) r) q)
          cert.own cert.codec p (ch, w) state) := by
  let lendK := fun κ i => Sum.rec (motive := fun i => Sum.elim (LS κ) (LNQ κ) i ≃
    Fin (Sum.elim (cardS κ) (cardNQ κ) i)) (lendS κ) (lendNQ κ) i
  let mInl := WordInterface.PortMap.inl (WordInterface.net subParty) (WordInterface.net nq)
  have hfit : ∀ (p : PPTParam n) (c : (WordInterface.net subParty).Channel) (w : List Bool),
      (mInl.replyMap c (List.take p.replyBound w)).length ≤ (id p).replyBound :=
    fun p _ w => List.length_take_le p.replyBound w
  refine QCertifiedStep.byChannel fun ch => ?_
  rcases ch with c | c
  · refine (QCertifiedStep.adapt lendK mInl cert id ComputableInPolyTime.id' (fun _ => rfl)
        (fun _ => rfl) hfit (.inl ()) id ComputableInPolyTime.id'
        (fun _ _ => Nat.le_add_right _ _)).congr fun p _ w state => ?_
    refine (qWordHandle_eq_of_decodeQuery (.inl (party.queryDecoder.decode w))
      (by exact rfl)).trans ?_
    erw [qAdapt_portMap_inl subParty nq]
    rfl
  · have hprep : ComputableInPolyTime (fun x : PPTParam n × List Bool => (x.1, x.2.tail))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
      realize_ppt
    refine (QCertifiedStep.condHead
        ((QCertifiedStep.forward cert (WordInterface.protocol subParty nq) lendK (.inr ())
          List.tail ComputableInPolyTime.bitsTail (hcardNQ.comp hprep)).tagReply true)
        ((QCertifiedStep.adapt lendK mInl cert id ComputableInPolyTime.id' (fun _ => rfl)
          (fun _ => rfl) hfit (.inr ()) List.tail ComputableInPolyTime.bitsTail
          (fun _ _ => Nat.le_add_left _ _)).tagReply false)).congr fun p _ w state => ?_
    cases hb : w.headD false
    · rw [ite_eq_right Bool.false_ne_true]
      refine (qWordHandle_eq_of_decodeQuery (.inr (.inl (net.queryDecoder.decode w.tail)))
        (by
          change Sum.inr (if w.headD false = true then _ else _) = _
          rw [hb]
          rfl)).trans ?_
      erw [qAdapt_portMap_inl subParty nq, hybridWrap_handle_inr_inl_run]
      simp only [qLowerWith]
      erw [ProbOracleComp.simulate_map]
      simp only [Functor.map_map]
      erw [Functor.map_map]
      rfl
    · rw [ite_eq_left rfl]
      refine (qWordHandle_eq_of_decodeQuery (.inr (.inr (nq.queryDecoder.decode w.tail)))
        (by
          change Sum.inr (if w.headD false = true then _ else _) = _
          rw [hb]
          rfl)).trans ?_
      erw [StateT.run_lift, bind_pure_comp]
      simp only [qLowerWith]
      erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map]
      simp only [Functor.map_map]
      rfl

/-- Library construction (no cited definition): lift a hybrid protocol's `QPTCertificate` through
`QMachine.hybridWrap`, as `PPTCertificate.hybridWrap`, preserving the state codec and the register
positions; subroutine-network requests are forwarded, re-lending their wires in the order `lendNQ`,
and leave the state word normalized. -/
noncomputable def QPTCertificate.hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → NQ → ℕ} (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))
    (hcardNQ : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardNQ x.1.secParam (nq.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (cert : QPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      (WordInterface.net subParty) (WordInterface.protocol party net) lendS
      (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q)) :
    QPTCertificate (LI := fun κ => Sum.elim (LS κ) (LNQ κ))
      (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
      (fun κ C => (ρ κ C).hybridWrap (LNQ := LNQ κ) (NQ := NQ) (NR := NR))
      (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq))
      (cardI := fun κ => Sum.elim (cardS κ) (cardNQ κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LS κ) (LNQ κ) i ≃
        Fin (Sum.elim (cardS κ) (cardNQ κ) i)) (lendS κ) (lendNQ κ) i)
      (cardE := fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ)))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) q ≃
        Fin (Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ)) q)) (lendP κ)
        (fun r => Sum.rec (motive := fun r => Sum.elim (LN κ) (LNQ κ) r ≃
          Fin (Sum.elim (cardN κ) (cardNQ κ) r)) (lendN κ) (lendNQ κ) r) q) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact (qCertifiedStep_hybridWrap lendNQ hcardNQ cert).ppt
  normalize := cert.normalize
  lendCard := by
    have hL := cert.lendCard
    refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) => x.2.1)
      (branch := fun ch x => Sum.elim (cardP x.1.secParam)
        (Sum.elim (cardN x.1.secParam) (cardNQ x.1.secParam))
        ((WordInterface.protocol party (WordPort.sum net nq)).decodeQuery ch x.2.2))
      (by realize_ppt) ?_
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · have hprep : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) =>
            (x.1, ((Sum.inl () : Unit ⊕ Unit), x.2.2)))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
        realize_ppt
      exact hL.comp hprep
    · have hT : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) => (x.1, x.2.2.tail))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits))
          (encProd (encPPTParam n) encBits) := by
        realize_ppt
      have hF : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) =>
            (x.1, ((Sum.inr () : Unit ⊕ Unit), x.2.2.tail)))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits))
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
        realize_ppt
      have hhead : ComputableInPolyTime
          (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) => x.2.2.headD false)
          (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) encBool := by
        realize_ppt
      refine cast (congrArg (fun f => ComputableInPolyTime f _ encUnary) (funext fun x => ?_))
        (ComputableInPolyTime.ite hhead (hcardNQ.comp hT) (hL.comp hF))
      change _ = Sum.elim (cardN x.1.secParam) (cardNQ x.1.secParam)
        (if x.2.2.headD false = true then Sum.inr (nq.queryDecoder.decode x.2.2.tail)
          else Sum.inl (net.queryDecoder.decode x.2.2.tail))
      by_cases hb : x.2.2.headD false = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        rfl
      · rw [ite_eq_right hb, ite_eq_right hb]
        rfl
  growth p w := cert.growth p w + cert.growth p w.tail
  growth_poly := by exact polyBounded_add_tail cert.growth_poly
  preserve p req := by exact (qCertifiedStep_hybridWrap lendNQ hcardNQ cert).preserve p req.1 req.2
  elementary κ C q s := by
    rcases q with x | q | q
    · exact queriesSatisfy_simulate_liftSub (cert.elementary κ C (.inl x) s)
    · refine queriesSatisfy_simulate_liftSub ?_
      erw [StateT.run_map (m := ProbOracleComp _), OracleComp.queriesSatisfy_map_iff]
      exact cert.elementary κ C (.inr q) s
    · erw [StateT.run_lift]
      refine OracleComp.QueriesSatisfy.bind ?_ fun _ => OracleComp.QueriesSatisfy.pure _
      erw [OracleComp.queriesSatisfy_map_iff]
      exact (queriesSatisfy_isElementaryReq_iff _).mpr (ProbOracleComp.QueriesSatisfy.query trivial)

/-- Library infrastructure (no cited result), toward #6043: `QMachine.hybridWrap` preserves strict
QPT, as `HybridProtocol.IsPPT.hybridWrap`, given the lending order and the lendCard of the
subroutine network port. -/
theorem QHybridProtocol.IsQPT.hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → NQ → ℕ} (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))
    (hcardNQ : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardNQ x.1.secParam (nq.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (h : ρ.IsQPT party net subParty lendP lendN lendS) :
    QMachine.IsQPTFamily (LI := fun κ => Sum.elim (LS κ) (LNQ κ))
      (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
      (fun κ C => (ρ κ C).hybridWrap (LNQ := LNQ κ) (NQ := NQ) (NR := NR))
      (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq))
      (cardI := fun κ => Sum.elim (cardS κ) (cardNQ κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LS κ) (LNQ κ) i ≃
        Fin (Sum.elim (cardS κ) (cardNQ κ) i)) (lendS κ) (lendNQ κ) i)
      (cardE := fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ)))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) q ≃
        Fin (Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ)) q)) (lendP κ)
        (fun r => Sum.rec (motive := fun r => Sum.elim (LN κ) (LNQ κ) r ≃
          Fin (Sum.elim (cardN κ) (cardNQ κ) r)) (lendN κ) (lendNQ κ) r) q) :=
  let ⟨cert⟩ := h
  ⟨cert.hybridWrap lendNQ hcardNQ⟩

/-! ### Placement on equivalent registers -/

/-- Lowering a program on renamed wires is lowering it at the composite positions. -/
private theorem qLowerWith_simulate_wireMap {ιI V V' α : Type} {LI I : ιI → Type}
    {iI : WordInterface I} {lendCard : ιI → ℕ} {lend : ∀ i, LI i ≃ Fin (lendCard i)}
    {pos : WirePos V'} {f : V ↪ V'} {limit : ℕ} {program : ProbOracleComp (QPorts V LI I) α} :
    qLowerWith iI lend pos limit (ProbOracleComp.simulate (wireMap f) program) =
      qLowerWith iI lend (f.trans pos) limit program := by
  rw [qLowerWith, ProbOracleComp.simulate_simulate, qLowerWith]
  congr 1
  funext q
  rcases q with ⟨k, w, U | _⟩ | ⟨i, e⟩
  · rw [wireMap_inl, ProbOracleComp.simulate_query]
    rfl
  · rw [wireMap_inl, ProbOracleComp.simulate_query]
    rfl
  · rw [wireMap_inr, ProbOracleComp.simulate_query]
    rfl

/-- Renaming wires keeps elementarity. -/
private theorem queriesSatisfy_simulate_wireMap {ιI V V' α : Type} {LI I : ιI → Type}
    {f : V ↪ V'} {program : ProbOracleComp (QPorts V LI I) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (wireMap (L := LI) (Q := I) f) program) := by
  rw [queriesSatisfy_isElementaryReq_iff] at h ⊢
  refine queriesSatisfy_simulate_of (fun q hq => ?_) (fun q => ?_) h
  · rcases q with ⟨k, w, U | _⟩ | ⟨g, e⟩
    · exact ProbOracleComp.QueriesSatisfy.query hq
    · exact ProbOracleComp.QueriesSatisfy.query trivial
    · exact ProbOracleComp.QueriesSatisfy.query trivial
  · rcases q with op | ⟨g, e⟩
    · exact ProbOracleComp.IsQueryBounded.query _
    · exact ProbOracleComp.IsQueryBounded.query _

/-- Placing a closed machine family's register on
an equivalent one keeps strict QPT, with own positions moved along the equivalence:
`own' κ := WirePos.comap (own κ) (e κ).symm`. The lowered activations are then equal (every wire
keeps its position), so this is closure by unfolding. -/
theorem QMachine.IsQPTFamily.place {n : ℕ} {O O' : ℕ → Type} {ιE : Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (LE κ) E}
    {iE : WordInterface E} {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (e : ∀ κ, O κ ≃ O' κ)
    (h : QMachine.IsQPTFamily M WordInterface.empty iE (cardI := fun _ _ => 0)
      (fun _ x => x.elim) lendE) :
    QMachine.IsQPTFamily (fun κ C => QMachine.place (M κ C) (e κ)) WordInterface.empty iE
      (cardI := fun _ _ => 0) (fun _ x => x.elim) lendE := by
  obtain ⟨cert⟩ := h
  let own' : ∀ κ, WirePos (O' κ) := fun κ => WirePos.comap (cert.own κ) (e κ).symm.toEmbedding
  have hframe : ∀ κ (L : ℕ) {Λ : Type} (lend : Λ ≃ Fin L),
      (Equiv.sumCongr (e κ) (Equiv.refl Λ)).toEmbedding.trans (WirePos.frame (own' κ) L lend) =
        WirePos.frame (cert.own κ) L lend := by
    intro κ L Λ lend
    ext x
    rcases x with o | l
    · simp [own', WirePos.frame, WirePos.comap]
    · rfl
  have hwh : ∀ p request state,
      qWordHandle (fun κ C => QMachine.place (M κ C) (e κ)) WordInterface.empty iE
          (cardI := fun _ _ => 0) (fun _ x => x.elim) lendE own' cert.codec p request state =
        qWordHandle M WordInterface.empty iE (cardI := fun _ _ => 0) (fun _ x => x.elim) lendE
          cert.own cert.codec p request state := by
    intro p request state
    simp only [qWordHandle, StateT.run, QMachine.place]
    rw [qLowerWith_simulate_wireMap, hframe]
    rfl
  exact ⟨{
    codec := cert.codec
    own := own'
    init := cert.init
    handle := cert.handle.congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (hwh x.1 x.2.1 x.2.2).symm
    normalize := cert.normalize
    lendCard := cert.lendCard
    growth := cert.growth
    growth_poly := cert.growth_poly
    preserve := fun p request s result hresult =>
      cert.preserve p request s result ((congrArg
        (fun prog => result ∈ OracleComp.support prog)
        (hwh p request ((cert.codec p.secParam p.corrupted).enc s))).mp hresult)
    elementary := fun κ C q s => queriesSatisfy_simulate_wireMap (cert.elementary κ C q s) }⟩

end Cslib.Crypto.Protocols.UC.Quantum
