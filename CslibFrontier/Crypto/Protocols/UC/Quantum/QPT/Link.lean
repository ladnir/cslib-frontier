/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
public import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
public import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.RealizePPT

/-!
# Linking quantum machines under strict QPT

The quantum counterpart of `CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean`.

## Main definitions

* `remapWord`, `remapQueryTake`: rewrite the wire positions of a device word request.

## Main results

* `IsOraclePPTOn.simulate_remapQuery`, `simulate_remapQuery_qLowerWith`,
  `IsOraclePPTOn.qLowerWith_changePos`: changing the positions of a lowered program by a map
  computed in polynomial time keeps strict oracle PPT.
* `QEnvironmentOn.IsQPT.link_of_reachable`, `QEnvironmentOn.IsQPT.link`: a caller-relative cap,
  or a machine-wide bound on exported replies, preserves strict QPT under linking.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Gate codes under a change of positions -/

section GateCode

/-- `remapCode` written out on the components of a code. -/
theorem remapCode_eq (φ : ℕ → ℕ) (c : PhaseGateCode) :
    remapCode φ c = ⟨c.isPhase, c.gate.isHadamard, φ c.gate.target, c.gate.controls.map φ⟩ := by
  obtain ⟨b, h, t, cs⟩ := c
  rfl

theorem remapCode_remapCode (φ ψ : ℕ → ℕ) (c : PhaseGateCode) :
    remapCode φ (remapCode ψ c) = remapCode (fun n => φ (ψ n)) c := by
  obtain ⟨b, h, t, cs⟩ := c
  simp only [remapCode, List.map_map]
  rfl

/-- `remapCode` depends only on the map at the positions of the code. -/
theorem remapCode_congr {φ ψ : ℕ → ℕ} {c : PhaseGateCode} (ht : φ c.gate.target = ψ c.gate.target)
    (hcs : ∀ x ∈ c.gate.controls, φ x = ψ x) : remapCode φ c = remapCode ψ c := by
  obtain ⟨b, h, t, cs⟩ := c
  simp only [remapCode]
  rw [ht, List.map_congr_left hcs]

/-- The positions of a code that decodes on `m` wires are below `m`. -/
theorem positions_lt_of_toPlacedGate? {m : ℕ} {c : PhaseGateCode} {g : PlacedGate m}
    (hg : PhaseGateCode.toPlacedGate? m c = some g) :
    c.gate.target < m ∧ ∀ x ∈ c.gate.controls, x < m := by
  have hw : c.WellFormed m := PhaseGateCode.isSome_toPlacedGate?_iff.mp (by rw [hg]; rfl)
  obtain ⟨b, h, t, cs⟩ := c
  cases b with
  | false =>
    cases h with
    | false =>
      simp only [PhaseGateCode.WellFormed, GateCode.WellFormed] at hw
      exact ⟨hw.2.2 t (by simp), fun x hx => hw.2.2 x (by simp [hx])⟩
    | true =>
      simp only [PhaseGateCode.WellFormed, GateCode.WellFormed] at hw
      obtain ⟨ht, rfl⟩ := hw
      exact ⟨ht, by simp⟩
  | true =>
    simp only [PhaseGateCode.WellFormed] at hw
    exact ⟨hw.2.2 t (by simp), fun x hx => hw.2.2 x (by simp [hx])⟩

/-- The positions of the reference code of an elementary `k`-wire gate are below `k`. -/
theorem refGateCode_positions_lt {k : ℕ} {U : Gate k} (hU : Elementary U) :
    (refGateCode U).gate.target < k ∧ ∀ x ∈ (refGateCode U).gate.controls, x < k := by
  obtain ⟨g, hg, -⟩ := (codeDenotes_refGateCode hU).exists_toPlacedGate? (m := k) fun i => i.isLt
  exact positions_lt_of_toPlacedGate? hg

/-- Moving the code of an elementary gate at `p` along `φ` is its code at `φ ∘ p`. -/
theorem remapCode_gateCodeAt {k : ℕ} {U : Gate k} (hU : Elementary U) (φ : ℕ → ℕ)
    (p : Fin k → ℕ) : remapCode φ (gateCodeAt U p) = gateCodeAt U (fun i => φ (p i)) := by
  obtain ⟨ht, hcs⟩ := refGateCode_positions_lt hU
  unfold gateCodeAt
  rw [remapCode_remapCode]
  exact remapCode_congr (by simp only [ht, dite_true]) fun x hx => by
    simp only [hcs x hx, dite_true]

end GateCode

/-! ### Change of positions -/

section ChangePos

/-- Decoder of a port call word: the request word and the lent positions in unary. -/
noncomputable abbrev callDecoder : Decoder (encProd encBits (encList encUnary)) :=
  Decoder.pair Decoder.bits Decoder.unary.list

/-- Decoder of a gate code word (`encPhaseGateCode`). -/
noncomputable abbrev gateCodeDecoder : Decoder encPhaseGateCode :=
  let gate : Decoder encGateCode :=
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.unary Decoder.unary.list)).map
      (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun g => (g.isHadamard, g.target, g.controls))
      (fun _ => rfl) (fun _ => rfl)
  (Decoder.pair Decoder.bool gate).map (fun p => ⟨p.1, p.2⟩)
    (fun g => (g.isPhase, g.gate)) (fun _ => rfl) (fun _ => rfl)

/-- Rewrite every wire position of one word request along `φ`: the wires of a gate code
(`remapCode`), the wire of a measure request, and the lent positions of a port call. The device's
oracle query carries no position. -/
noncomputable def remapWord {Ch : Type} (φ : ℕ → ℕ) :
    (DeviceOperation ⊕ Ch) × List Bool → List Bool
  | (.inl .gate, w) => encPhaseGateCode (remapCode φ (gateCodeDecoder.decode w))
  | (.inl .query, w) => w
  | (.inl .measure, w) => encUnary (φ (Decoder.unary.decode w))
  | (.inr _, w) =>
      encProd encBits (encList encUnary) ((callDecoder.decode w).1, (callDecoder.decode w).2.map φ)

/-- Forward a word request with every wire position renamed. -/
noncomputable def remapQuery {Ch : Type} (φ : ℕ → ℕ) (r : (DeviceOperation ⊕ Ch) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  ProbOracleComp.query (r.1, remapWord φ r)

/-- The stateless word handler that sends each request on, its positions rewritten along `φ`, and
reads at most `cap` bits of the reply. -/
noncomputable def remapQueryTake {Ch : Type} (φ : ℕ → ℕ) (cap : ℕ)
    (r : (DeviceOperation ⊕ Ch) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  List.take cap <$> ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool =>
    List Bool) (r.1, remapWord φ r)

/-- Rewriting the positions of a word request is computed in polynomial time, for a map computed
in polynomial time from the input. -/
theorem computable_remapWord {α Ch : Type} [Finite Ch]
    {input : α ↪ List Bool} {φ : α → ℕ → ℕ}
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary) :
    ComputableInPolyTime
      (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => remapWord (φ pair.1) pair.2)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) encBits := by
  have ha : ComputableInPolyTime (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.1)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) input :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.2)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hop : ComputableInPolyTime (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.1)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits))
      (encFinite (DeviceOperation ⊕ Ch)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.finite_cases
    (tag := fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.1)
    (branch := fun (choice : DeviceOperation ⊕ Ch)
      (pair : α × ((DeviceOperation ⊕ Ch) × List Bool)) =>
        remapWord (φ pair.1) (choice, pair.2.2)) hop ?_
  rintro ((_ | _ | _) | c)
  · -- gate
    have hc : ComputableInPolyTime
        (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => gateCodeDecoder.decode pair.2.2)
        (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits))
        encPhaseGateCode := gateCodeDecoder.computableInPolyTime.comp hw
    have gate := encPhaseGateCode_gate_polyTime hc
    simp only [remapWord, remapCode_eq]
    have remapped := encPhaseGateCode_mk_polyTime (encPhaseGateCode_isPhase_polyTime hc)
      (encGateCode_mk_polyTime (encGateCode_isHadamard_polyTime gate)
        (hφ.comp (ha.prod (encGateCode_target_polyTime gate)))
        (ComputableInPolyTime.mapWith hφ ha (encGateCode_controls_polyTime gate)))
    exact ComputableInPolyTime.of_enc_eq remapped fun _ => rfl
  · -- query
    exact hw
  · -- measure
    exact ComputableInPolyTime.of_enc_eq
      (hφ.comp (ha.prod (Decoder.unary.computableInPolyTime.comp hw))) fun _ => rfl
  · -- port call
    have hd := callDecoder.computableInPolyTime.comp hw
    exact ComputableInPolyTime.of_enc_eq
      (hd.fst'.prod (ComputableInPolyTime.mapWith hφ ha hd.snd')) fun _ => rfl

/-- Reading `n ≤ cap` bits of a reply read up to `cap` bits is reading `n` bits. -/
theorem take_map_take_map_query {Q : Type} {n cap : ℕ} (h : n ≤ cap)
    (r : Q) (f : List Bool → List Bool) (hf : ∀ l, f l = l) :
    List.take n <$> (List.take cap <$> ProbOracleComp.query (spec := fun _ : Q => List Bool) r) =
      List.take n <$> (f <$> ProbOracleComp.query (spec := fun _ : Q => List Bool) r) := by
  rw [Functor.map_map, Functor.map_map]
  congr 1
  funext l
  simp only [List.take_take, Nat.min_eq_left h, hf]

section Device

variable {Ch Ch' : Type}
  (g : (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))
  (φ : ℕ → ℕ) (read : List Bool → List Bool)
  (hg : ∀ d w, g (.inl d, w) = read <$> remapQuery (Ch := Ch') φ (.inl d, w))
include hg

/-- A gate request, its positions rewritten, is the gate request of the moved code. -/
theorem simulate_gate_of_remap (c : PhaseGateCode) :
    ProbOracleComp.simulate g (DeviceProgram.gate (Operation := Ch) c) =
      DeviceProgram.gate (Operation := Ch') (remapCode φ c) := by
  simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, hg, remapQuery, remapWord, gateCodeDecoder.decode_enc]
  rw [Functor.map_map, Functor.map_map]
  rfl

/-- Measure requests, their positions rewritten, are the measure requests at the moved
positions. -/
theorem simulate_measureBits_of_remap (hread : ∀ w, (read w).take 1 = w.take 1) :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      ProbOracleComp.simulate g (measureBits (Ch := Ch) k p) =
        measureBits (Ch := Ch') k (fun i => φ (p i))
  | 0, _ => rfl
  | k + 1, p => by
    have ih := simulate_measureBits_of_remap hread k (fun i => p i.succ)
    simp only [measureBits, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ih,
      DeviceProgram.requestBit, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      hg, remapQuery, remapWord, Decoder.unary.decode_enc]
    have heq : (fun a => List.take 1 (read a)) = List.take 1 := funext hread
    rw [Functor.map_map read (List.take 1), heq]

/-- **Change of positions, one device operation.** -/
theorem simulate_lowerOp_of_remap (hread : ∀ w, (read w).take 1 = w.take 1) {V : Type}
    (pos pos' : WirePos V)
    (hpos : ∀ v, pos' v = φ (pos v)) (op : QOp V) :
    ProbOracleComp.simulate g (lowerOp (Ch := Ch) pos op) = lowerOp (Ch := Ch') pos' op := by
  obtain ⟨k, w, U | _⟩ := op
  · by_cases hU : Elementary U
    · rw [lowerOp_unitary pos w hU, lowerOp_unitary pos' w hU, simulate_gate_of_remap g φ read hg,
        remapCode_gateCodeAt hU]
      simp only [hpos]
    · have h1 : ¬ ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U :=
        fun ⟨_, hc⟩ => hU hc.elementary
      have h2 : ¬ ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos' (w i)) U :=
        fun ⟨_, hc⟩ => hU hc.elementary
      simp only [lowerOp, h1, h2, ite_false]
      rfl
  · simp only [lowerOp]
    rw [simulate_measureBits_of_remap g φ read hg hread]
    simp only [hpos]

end Device

/-- **Change of positions, one lowered call.** -/
theorem simulate_remapQueryTake_qLowerQuery {ιI V : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit cap : ℕ)
    (hcap : 1 ≤ cap) (hlimit : limit ≤ cap) (q : QOp V ⊕ (Σ i : ιI, LI i ↪ V)) :
    ProbOracleComp.simulate (remapQueryTake φ cap) (qLowerQuery iI lend pos limit q) =
      qLowerQuery iI lend pos' limit q := by
  rcases q with op | ⟨i, e⟩
  · exact simulate_lowerOp_of_remap (remapQueryTake φ cap) φ (List.take cap) (fun _ _ => rfl)
      (fun w => by rw [List.take_take, Nat.min_eq_left hcap]) pos pos' hpos op
  · simp only [qLowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      remapQueryTake, remapWord, callDecoder.decode_enc]
    rw [take_map_take_map_query hlimit _ id fun _ => rfl, id_map]
    simp only [lentPositions, List.map_ofFn, hpos]
    rfl

/-- **Change of positions, lowered programs**: rewriting the positions of every request of a
lowered program along `φ` is lowering it at the rewritten positions. -/
theorem simulate_remapQueryTake_qLowerWith {ιI V α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit cap : ℕ)
    (hcap : 1 ≤ cap) (hlimit : limit ≤ cap) (program : ProbOracleComp (QPorts V LI I) α) :
    ProbOracleComp.simulate (remapQueryTake φ cap) (qLowerWith iI lend pos limit program) =
      qLowerWith iI lend pos' limit program := by
  rw [qLowerWith, ProbOracleComp.simulate_simulate, qLowerWith]
  congr 1
  funext q
  exact simulate_remapQueryTake_qLowerQuery iI lend pos pos' φ hpos limit cap hcap hlimit q

/-- Rewriting requests of a strict oracle-PPT word program preserves its strict clock.
The caller's clock bounds the reply prefix that it can inspect. -/
theorem IsOraclePPTOn.simulate_remapQuery {α β Ch : Type} [DecidableEq Ch]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp (DeviceOperation ⊕ Ch) β} {φ : α → ℕ → ℕ}
    (hprogram : IsOraclePPTOn input output program)
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary) :
    IsOraclePPTOn input output
      (fun a => ProbOracleComp.simulate (remapQuery (φ a)) (program a)) := by
  let _ := hprogram.finite_operations
  let _ : Finite Ch := Finite.of_injective (Sum.inr : Ch → DeviceOperation ⊕ Ch) Sum.inr_injective
  exact hprogram.simulate_guardedQueries (valid := fun _ => true)
    (encode := fun x => (x.2.1, remapWord (φ x.1) x.2))
    (operationEncoding := encFinite _) (ComputableInPolyTime.const true)
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (computable_remapWord hφ))

/-- Lowering after a change of wire positions is the same program as forwarding the
renamed word requests. -/
theorem simulate_remapQuery_qLowerWith {ιI V α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit : ℕ)
    (program : ProbOracleComp (QPorts V LI I) α) :
    ProbOracleComp.simulate (remapQuery φ) (qLowerWith iI lend pos limit program) =
      qLowerWith iI lend pos' limit program := by
  have heq (g : ℕ → ℕ) (p : WirePos V) (hp : ∀ v, p v = g (pos v)) :=
    simulate_remapQueryTake_qLowerWith iI lend pos p g hp limit (limit + 1)
      (Nat.le_add_left 1 _) (Nat.le_succ _) program
  conv_lhs => rw [← heq id pos (fun _ => rfl), ProbOracleComp.simulate_simulate]
  rw [← heq φ pos' hpos]
  congr 1
  funext ⟨d, w⟩
  simp only [remapQueryTake, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, remapQuery]
  rcases d with (_ | _ | _) | c <;>
    simp only [remapWord, gateCodeDecoder.decode_enc, callDecoder.decode_enc,
      Decoder.unary.decode_enc, remapCode_remapCode, List.map_id, id_eq]

/-- **Change of positions keeps strict oracle QPT**: a family of lowered programs that is strict
oracle PPT at the positions `pos` is strict oracle PPT at any positions `pos'` obtained from `pos`
by a map computed in polynomial time (in unary, from the input and the position). For the link
(frame to interleaved positions) and for `pair` (`own` to `2 * own`). -/
theorem IsOraclePPTOn.qLowerWith_changePos {ιI α β : Type} {V : α → Type} {LI : α → ιI → Type}
    {I : ιI → Type} {iI : WordInterface I} {card : α → ιI → ℕ}
    {lend : ∀ a i, LI a i ≃ Fin (card a i)} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {pos pos' : ∀ a, WirePos (V a)} {limit : α → ℕ}
    {program : ∀ a, ProbOracleComp (QPorts (V a) (LI a) I) β} (φ : α → ℕ → ℕ)
    (h : IsOraclePPTOn input output
      (fun a => qLowerWith iI (lend a) (pos a) (limit a) (program a)))
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary)
    (hpos : ∀ a v, pos' a v = φ a (pos a v)) :
    IsOraclePPTOn input output
      (fun a => qLowerWith iI (lend a) (pos' a) (limit a) (program a)) := by
  refine _root_.Cslib.Probability.IsOraclePPTOn.of_eq
    (IsOraclePPTOn.simulate_remapQuery h hφ) fun a => ?_
  exact simulate_remapQuery_qLowerWith iI (lend a) (pos a) (pos' a) (φ a) (hpos a) (limit a)
    (program a)

end ChangePos

/-! ### Reply bounds -/

section ReplyBounds

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- As `Machine.IsReplyBounded`: every encoded reply that `M` exports, in any activation from any
state, lowered at any word positions of its wires, with imported replies read up to
`p.replyBound` bits, has length at most a polynomial in `(encPPTParam n p).length` alone. -/
def QMachine.IsReplyBounded
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) : Prop :=
  ∃ bound : PPTParam n → ℕ,
    PolyBounded (fun p => (encPPTParam n p).length) bound ∧
    ∀ (p : PPTParam n) (q : ιE) (pos : WirePos (O p.secParam ⊕ LE p.secParam q))
      (s : (M p.secParam p.corrupted).State),
      ∀ x ∈ OracleComp.support
          (qLowerWith iI (lendI p.secParam) pos p.replyBound
            (((M p.secParam p.corrupted).handle q).run s)),
        (iE.reply q x.1).length ≤ bound p

end ReplyBounds

/-! ### Replies along an execution -/

section Fit

variable {O WZ : Type} {ιI ιE α : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- As `RepliesFitOn`: every exported word that the machine `m` actually returns fits the cap `L`
along the typed caller program, run in the linked layout `pos` (the caller's wires `WZ` and the
machine's register `O`). The caller's device calls run, lowered at `pos`, against the word oracle
of the device and imported channels; a call of `q` lending `e` runs `m`'s activation lowered at
`(resolve e).trans pos`, the positions of its wires in the linked register. The oracle and its state
are shared by the caller, the handler and the continuation. -/
inductive QRepliesFitOn (m : QMachine O LI I LE E) (iI : WordInterface I) (iE : WordInterface E)
    {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i)) (pos : WirePos (WZ ⊕ O)) (b L : ℕ)
    {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool)) :
    ProbOracleComp (QPorts WZ LE E) α → m.State → State → Prop where
  | pure (a : α) (s0 : m.State) (s : State) :
      QRepliesFitOn m iI iE lendI pos b L oracle (PFunctor.FreeM.pure a) s0 s
  | coin {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp (QPorts WZ LE E) α} {s0 : m.State}
      {s : State} (next : ∀ a, QRepliesFitOn m iI iE lendI pos b L oracle (cont a) s0 s) :
      QRepliesFitOn m iI iE lendI pos b L oracle
        (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) cont) s0 s
  | device {op : QOp WZ} {cont : QDevice WZ op → ProbOracleComp (QPorts WZ LE E) α}
      {s0 : m.State} {s : State}
      (next : ∀ x ∈ (ProbOracleComp.runWith oracle
          (lowerOp (Ch := iI.Channel) pos (op.map Function.Embedding.inl)) s).support,
        QRepliesFitOn m iI iE lendI pos b L oracle (cont x.1) s0 x.2) :
      QRepliesFitOn m iI iE lendI pos b L oracle
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ)))
          cont) s0 s
  | query {q : ιE} {e : LE q ↪ WZ} {cont : E q → ProbOracleComp (QPorts WZ LE E) α}
      {s0 : m.State} {s : State}
      (fits : ∀ x ∈ (ProbOracleComp.runWith oracle
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) s).support,
        (iE.reply q x.1.1).length ≤ L)
      (next : ∀ x ∈ (ProbOracleComp.runWith oracle
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) s).support,
        QRepliesFitOn m iI iE lendI pos b L oracle (cont x.1.1) x.1.2 x.2) :
      QRepliesFitOn m iI iE lendI pos b L oracle
        (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) cont) s0 s

/-- As `RepliesFitOn.mono_cap`. -/
theorem QRepliesFitOn.mono_cap {m : QMachine O LI I LE E} {iI : WordInterface I}
    {iE : WordInterface E} {cardI : ιI → ℕ} {lendI : ∀ i, LI i ≃ Fin (cardI i)}
    {pos : WirePos (WZ ⊕ O)} {b L L' : ℕ} {State : Type}
    {oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp (QPorts WZ LE E) α} {s0 : m.State} {s : State}
    (h : QRepliesFitOn m iI iE lendI pos b L oracle prog s0 s) (larger : L ≤ L') :
    QRepliesFitOn m iI iE lendI pos b L' oracle prog s0 s := by
  induction h with
  | pure a st t => exact .pure a st t
  | coin _ ih => exact .coin ih
  | device _ ih => exact .device ih
  | query fits _ ih => exact .query (fun x hx => (fits x hx).trans larger) ih

/-- As `RepliesFitOn.of_inv`: a single-step reply-length and invariant-preservation bound, for
every call lending `e`, at the activation's linked positions. -/
theorem QRepliesFitOn.of_inv (m : QMachine O LI I LE E) (iI : WordInterface I)
    (iE : WordInterface E) {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i))
    (pos : WirePos (WZ ⊕ O)) (b L : ℕ) (inv : m.State → Prop)
    (step : ∀ q (e : LE q ↪ WZ) s0 (x : E q × m.State), inv s0 →
        x ∈ OracleComp.support
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) →
        (iE.reply q x.1).length ≤ L ∧ inv x.2)
    {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (QPorts WZ LE E) α) (s0 : m.State) (h0 : inv s0) (s : State) :
    QRepliesFitOn m iI iE lendI pos b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind q cont ih =>
    rcases q with k | op | ⟨q, e⟩
    · exact .coin fun a => ih a s0 h0 s
    · exact .device fun x _ => ih x.1 s0 h0 x.2
    · exact .query
        (fun x hx => (step q e s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 x.1.2
          (step q e s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

/-- As `RepliesFitOn.of_global`. -/
theorem QRepliesFitOn.of_global (m : QMachine O LI I LE E) (iI : WordInterface I)
    (iE : WordInterface E) {cardI : ιI → ℕ} (lendI : ∀ i, LI i ≃ Fin (cardI i))
    (pos : WirePos (WZ ⊕ O)) (b L : ℕ) {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (bound : ∀ q (e : LE q ↪ WZ) s0 (x : E q × m.State),
        x ∈ OracleComp.support
          (qLowerWith iI lendI ((resolve e).trans pos) b ((m.handle q).run s0)) →
        (iE.reply q x.1).length ≤ L)
    (prog : ProbOracleComp (QPorts WZ LE E) α) (s0 : m.State) (s : State) :
    QRepliesFitOn m iI iE lendI pos b L oracle prog s0 s :=
  QRepliesFitOn.of_inv m iI iE lendI pos b L (fun _ => True)
    (fun q e st x _ hx => ⟨bound q e st x hx, trivial⟩) oracle prog s0 trivial s

end Fit

/-! ### Lowering laws used by the link -/

section LowerLaws

/-- Lowering an operation on renamed wires is lowering it at the composite positions. -/
theorem lowerOp_map {V V' Ch : Type} (pos : WirePos V') (f : V ↪ V') (op : QOp V) :
    lowerOp (Ch := Ch) pos (op.map f) = lowerOp (f.trans pos) op := by
  obtain ⟨k, w, U | _⟩ := op <;> rfl

theorem qLowerWith_query_inl {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (op : QOp V) :
    qLowerWith iI lend pos limit (ProbOracleComp.query (spec := QPorts V LI I) (.inl op)) =
      lowerOp pos op :=
  ProbOracleComp.simulate_query _ _

theorem qLowerWith_query_inr {ιI V : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (pos : WirePos V) (limit : ℕ)
    (i : ιI) (e : LI i ↪ V) :
    qLowerWith iI lend pos limit (ProbOracleComp.query (spec := QPorts V LI I) (.inr ⟨i, e⟩)) =
      iI.decodeReply i <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ iI.Channel) × List Bool =>
          List Bool)
          (.inr (iI.channel i),
            encProd encBits (encList encUnary) (iI.request i, lentPositions pos (lend i) e))) :=
  ProbOracleComp.simulate_query _ _

/-- **Lowering a renamed program** is lowering it at the composite positions. -/
theorem qLowerWith_simulate_wireMap {ιI V V' α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos : WirePos V') (f : V ↪ V') (limit : ℕ) (program : ProbOracleComp (QPorts V LI I) α) :
    qLowerWith iI lend pos limit (ProbOracleComp.simulate (wireMap f) program) =
      qLowerWith iI lend (f.trans pos) limit program := by
  rw [qLowerWith, ProbOracleComp.simulate_simulate, qLowerWith]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩
  · rw [wireMap_inl, ProbOracleComp.simulate_query]
    exact lowerOp_map pos f op
  · rw [wireMap_inr, ProbOracleComp.simulate_query]
    rfl

/-- Measure requests are device requests. -/
theorem queriesSatisfy_measureBits {Ch : Type} :
    ∀ (k : ℕ) (p : Fin k → ℕ), OracleComp.QueriesSatisfy (fun r => ∀ c w, r ≠ .inr (.inr c, w))
      (measureBits (Ch := Ch) k p)
  | 0, _ => OracleComp.QueriesSatisfy.pure _
  | k + 1, p => by
    simp only [measureBits]
    refine OracleComp.QueriesSatisfy.bind ?_ fun b => ?_
    · simp only [DeviceProgram.requestBit, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query fun c w' h => by cases h
    · exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_measureBits k _) fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-- A lowered device operation makes device requests only. -/
theorem queriesSatisfy_lowerOp {V Ch : Type} (pos : WirePos V) (op : QOp V) :
    OracleComp.QueriesSatisfy (fun r => ∀ c w, r ≠ .inr (.inr c, w))
      (lowerOp (Ch := Ch) pos op) := by
  obtain ⟨k, w, U | _⟩ := op
  · simp only [lowerOp]
    split_ifs
    · simp only [DeviceProgram.gate, DeviceProgram.command, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query fun c w' h => by cases h
    · exact OracleComp.QueriesSatisfy.pure _
  · exact queriesSatisfy_measureBits _ _

/-- **A stateful word handler on a program of device requests**: when the handler answers each
device request through `g`, leaving its state untouched, it runs the program through `g`. -/
theorem run_interpret_of_deviceOnly {Ch Ch' St β : Type}
    (h : (DeviceOperation ⊕ Ch) × List Bool →
      StateT St (FunctionOracleComp (DeviceOperation ⊕ Ch')) (List Bool))
    (g : (DeviceOperation ⊕ Ch) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))
    (hg : ∀ d w st, (h (.inl d, w)).run st = (fun r => (r, st)) <$> g (.inl d, w))
    (P : FunctionOracleComp (DeviceOperation ⊕ Ch) β)
    (hP : OracleComp.QueriesSatisfy (fun r => ∀ c w, r ≠ .inr (.inr c, w)) P) (st : St) :
    (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h) P).run st =
      (fun b => (b, st)) <$> ProbOracleComp.simulate g P := by
  induction P with
  | pure b => rfl
  | liftBind q cont ih =>
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at hP
    have ih' := fun a => ih a (hP.2 a)
    rcases q with k | ⟨d | c, w⟩
    · have hk : PFunctor.FreeM.liftBind
          (Sum.inl k : ℕ ⊕ ((DeviceOperation ⊕ Ch) × List Bool)) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, OracleComp.run_interpret_bind, ProbOracleComp.run_interpret_lift_sample,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      simp only [bind_map_left, map_bind, ih']
    · have hq : PFunctor.FreeM.liftBind
          (Sum.inr (.inl d, w) : ℕ ⊕ ((DeviceOperation ⊕ Ch) × List Bool)) cont =
          (ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool => List Bool)
            (.inl d, w) >>= cont) := rfl
      rw [hq, OracleComp.run_interpret_bind, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query]
      rw [ProbOracleComp.interpret_query]
      rw [hg]
      simp only [bind_map_left, map_bind, ih']
    · exact absurd rfl (hP.1 c w)

end LowerLaws

/-! ### The translation layer and the link bridge -/

section Translation

/-- Position translation of a linked activation. The activation is certified in its own frame:
its `lent.length` lent wires at `0, …, lent.length - 1`, its own wire at `lent.length + p`. In the
linked register the caller's wires are at even positions (`WirePos.interleave`, left) and the
machine's at odd ones: lent position `j` goes to `2 * lent[j]`, where `lent` is the list of the
caller's positions sent with the call, and own position `lent.length + p` goes to `2 * p + 1`. -/
def linkShift (lent : List ℕ) (p : ℕ) : ℕ :=
  if p < lent.length then 2 * lent.getD p 0 else 2 * (p - lent.length) + 1

/-- **The translation is the position map of the link**: a wire of an activation lending `e`,
placed by its frame and translated by `linkShift` of the lent positions, is at its position in the
linked register. -/
theorem linkShift_frame {O W L : Type} {k : ℕ} (ownZ : WirePos W) (own : WirePos O)
    (lend : L ≃ Fin k) (e : L ↪ W) (v : O ⊕ L) :
    linkShift (lentPositions ownZ lend e) (WirePos.frame own k lend v) =
      WirePos.interleave ownZ own (resolve e v) := by
  have hlen : (lentPositions ownZ lend e).length = k := List.length_ofFn
  rcases v with o | l
  · rw [WirePos.frame_inl, resolve_inl, WirePos.interleave_inr, linkShift, hlen]
    split_ifs <;> omega
  · have hl := (lend l).isLt
    rw [WirePos.frame_inr, resolve_inr, WirePos.interleave_inl, linkShift, hlen]
    split_ifs
    · congr 1
      simp [lentPositions, List.getD_eq_getElem?_getD, hl]

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- The word handler of a caller linked to `M`, as `wordHandle` serves the classical link. A device
request of the caller is sent on with its positions doubled (the caller's wires are at the even
positions of the linked register). A port call `(c, w)` is decoded into its request word and its
lent positions `lent`; `M`'s word activation (`qWordHandle`) runs, and each of its requests is sent
on with its positions translated by `linkShift lent` (the translation layer). The lent list is the
parameter of the stateless translating handler. The function `read` selects the portion of a
device reply to return. The joint-law lemma applies when `read` preserves its first bit. -/
noncomputable def qLinkHandleWith (read : List Bool → List Bool)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) :
    (DeviceOperation ⊕ iE.Channel) × List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool)
  | (.inl d, w), state =>
      (·, state) <$> (read <$> remapQuery (Ch := iI.Channel) (2 * ·) (.inl d, w))
  | (.inr c, w), state =>
      ProbOracleComp.simulate (remapQuery (linkShift (callDecoder.decode w).2))
        (qWordHandle M iI iE lendI lendE own codec p (c, (callDecoder.decode w).1) state)

/-- The mathematical linked handler forwards each device reply to its caller. -/
noncomputable def qLinkHandle
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) :
    (DeviceOperation ⊕ iE.Channel) × List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  qLinkHandleWith id M iI iE lendI lendE own codec p

/-- One port call of a linked caller, lending `e`: `M`'s activation lowered at the positions of its
wires in the linked register. -/
theorem qLinkHandleWith_call (read : List Bool → List Bool)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) {WZ : Type} (ownZ : WirePos WZ) (q : ιE)
    (e : LE p.secParam q ↪ WZ) (s0 : (M p.secParam p.corrupted).State) :
    StateT.run (σ := List Bool) (m := FunctionOracleComp (DeviceOperation ⊕ iI.Channel))
        (qLinkHandleWith read M iI iE lendI lendE own codec p
          (.inr (iE.channel q),
            encProd encBits (encList encUnary) (iE.request q, lentPositions ownZ (lendE _ q) e)))
        ((codec p.secParam p.corrupted).enc s0) =
      (fun result => (iE.reply q result.1, (codec p.secParam p.corrupted).enc result.2)) <$>
        qLowerWith iI (lendI p.secParam) ((resolve e).trans (WirePos.interleave ownZ (own _)))
          p.replyBound (((M p.secParam p.corrupted).handle q).run s0) := by
  change ProbOracleComp.simulate _ (qWordHandle M iI iE lendI lendE own codec p
    (iE.channel q, (callDecoder.decode (encProd encBits (encList encUnary)
      (iE.request q, lentPositions ownZ (lendE _ q) e))).1) _) = _
  simp only [callDecoder.decode_enc]
  unfold qWordHandle
  generalize hq : iE.decodeQuery (iE.channel q) (iE.request q) = q'
  obtain rfl := hq.symm.trans (iE.decodeQuery_request q)
  simp only [(codec p.secParam p.corrupted).decode_enc, ProbOracleComp.simulate_map]
  rw [simulate_remapQuery_qLowerWith iI (lendI p.secParam) _
    ((resolve e).trans (WirePos.interleave ownZ (own p.secParam))) _
    (fun v => (linkShift_frame ownZ (own p.secParam) (lendE p.secParam _) e v).symm)]

/-- **The link bridge**, as
`runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit`:
the caller's program lowered at `ownZ` with replies truncated to `L`, interpreted by `qLinkHandle`,
has the joint law (result, encoded machine state, oracle state) of the linked program lowered at the
interleaved positions `WirePos.interleave ownZ (own κ)`, for every word oracle of the device and
imported channels, along an execution on which every reply fits `L`. -/
private theorem runWith_qLinkHandleWith_of_repliesFit (read : List Bool → List Bool)
    (hread : ∀ w, (read w).take 1 = w.take 1)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) (L : ℕ) {WZ α : Type} (ownZ : WirePos WZ)
    (prog : ProbOracleComp (QPorts WZ (LE p.secParam) E) α) {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (s0 : (M p.secParam p.corrupted).State) (s : State)
    (hfit : QRepliesFitOn (M p.secParam p.corrupted) iI iE (lendI p.secParam)
      (WirePos.interleave ownZ (own p.secParam)) p.replyBound L oracle prog s0 s) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (qLinkHandleWith read M iI iE lendI lendE own codec p))
          (qLowerWith iE (lendE p.secParam) ownZ L prog)).run
          ((codec p.secParam p.corrupted).enc s0)) s =
      (ProbOracleComp.runWith oracle
        (qLowerWith iI (lendI p.secParam) (WirePos.interleave ownZ (own p.secParam)) p.replyBound
          (((M p.secParam p.corrupted).host WZ).runFrom prog s0)) s).map
        (fun x => ((x.1.1, (codec p.secParam p.corrupted).enc x.1.2), x.2)) := by
  induction hfit with
  | pure a s0 s =>
    simp [Machine.runFrom, OracleComp.interpret_pure]
  | @coin k cont s0 s _ ih =>
    have hk : PFunctor.FreeM.liftBind
        (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE p.secParam q ↪ WZ))) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    rw [hk, qLowerWith_bind, qLowerWith_sample, OracleComp.run_interpret_bind,
      ProbOracleComp.run_interpret_lift_sample, Machine.runFrom_bind, Machine.runFrom_sample]
    simp only [bind_map_left, qLowerWith_bind, qLowerWith_sample, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact congrArg _ (funext fun a => ih a)
  | @device op cont s0 s _ ih =>
    have hq : PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE p.secParam q ↪ WZ))) cont =
        (ProbOracleComp.query (spec := QPorts WZ (LE p.secParam) E) (.inl op) >>= cont) := rfl
    have hdev : (OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (qLinkHandleWith read M iI iE lendI lendE own codec p)) (lowerOp ownZ op)).run
          ((codec p.secParam p.corrupted).enc s0) =
        (fun b => (b, (codec p.secParam p.corrupted).enc s0)) <$>
          lowerOp (Ch := iI.Channel) (WirePos.interleave ownZ (own p.secParam))
            (op.map Function.Embedding.inl) := by
      let g : (DeviceOperation ⊕ iE.Channel) × List Bool →
          FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool) := fun r =>
        Sum.elim (fun d => read <$> remapQuery (Ch := iI.Channel) (2 * ·) (.inl d, r.2))
          (fun _ => pure []) r.1
      rw [run_interpret_of_deviceOnly _ g (fun _ _ _ => rfl) _ (queriesSatisfy_lowerOp ownZ op),
        simulate_lowerOp_of_remap g (2 * ·) read (fun _ _ => rfl) hread ownZ
          ((Function.Embedding.inl).trans (WirePos.interleave ownZ (own p.secParam)))
          (fun _ => rfl), lowerOp_map]
    rw [hq, qLowerWith_bind, qLowerWith_query_inl, OracleComp.run_interpret_bind, hdev,
      Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
    simp only [bind_map_left, qLowerWith_bind, ProbOracleComp.runWith_bind,
      PMF.map_bind]
    rw [qLowerWith_query_inl]
    exact PMF.bind_congr_on_support _ _ _ fun x hx => ih x hx
  | @query q e cont s0 s fits _ ih =>
    have hq : PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE p.secParam q ↪ WZ))) cont =
        (ProbOracleComp.query (spec := QPorts WZ (LE p.secParam) E) (.inr ⟨q, e⟩) >>= cont) := rfl
    rw [hq, qLowerWith_bind, qLowerWith_query_inr, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_map, OracleComp.run_interpret_map, ProbOracleComp.interpret_query]
    rw [qLinkHandleWith_call]
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      QMachine.host_handle_inr, qLowerWith_bind, qLowerWith_simulate_wireMap]
    simp only [bind_map_left, ProbOracleComp.runWith_bind,
      PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    simp only [Prod.map_fst, Prod.map_snd, id]
    rw [List.take_of_length_le (fits x hx), iE.decodeReply_reply]
    exact ih x hx

/-- The full joint law of the linked handler agrees with the lowered typed run on every
supported execution whose exported replies fit the caller cap. -/
theorem runWith_qLinkHandle_qLowerWith_eq_runWith_qLowerWith_runFrom_of_repliesFit
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) (L : ℕ) {WZ α : Type} (ownZ : WirePos WZ)
    (prog : ProbOracleComp (QPorts WZ (LE p.secParam) E) α) {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (s0 : (M p.secParam p.corrupted).State) (s : State)
    (hfit : QRepliesFitOn (M p.secParam p.corrupted) iI iE (lendI p.secParam)
      (WirePos.interleave ownZ (own p.secParam)) p.replyBound L oracle prog s0 s) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (qLinkHandle M iI iE lendI lendE own codec p))
          (qLowerWith iE (lendE p.secParam) ownZ L prog)).run
          ((codec p.secParam p.corrupted).enc s0)) s =
      (ProbOracleComp.runWith oracle
        (qLowerWith iI (lendI p.secParam) (WirePos.interleave ownZ (own p.secParam)) p.replyBound
          (((M p.secParam p.corrupted).host WZ).runFrom prog s0)) s).map
        (fun x => ((x.1.1, (codec p.secParam p.corrupted).enc x.1.2), x.2)) := by
  exact runWith_qLinkHandleWith_of_repliesFit id (fun _ => rfl) M iI iE lendI lendE own codec p
    L ownZ prog oracle s0 s hfit

end Translation

/-! ### Elementary unitaries of a linked program -/

section Elementary

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- A private sample applies no unitary. -/
theorem queriesSatisfy_isElementaryReq_sample_of {V ι α : Type} {LL Q : ι → Type}
    (program : ProbComp α) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.sample (spec := QPorts V LL Q) program) := by
  refine OracleComp.QueriesSatisfy.mono
    (ProbOracleComp.QueriesSatisfy.sample (p := fun r => IsElementaryReq (.inr r)) program)
    fun r hr => ?_
  rcases r with k | r
  · trivial
  · exact hr

/-- Renaming the wires of a program keeps its unitaries elementary. -/
theorem queriesSatisfy_simulate_wireMap {V V' ι α : Type} {LL Q : ι → Type} (f : V ↪ V')
    (program : ProbOracleComp (QPorts V LL Q) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate (wireMap f) program) := by
  induction program with
  | pure a => exact OracleComp.QueriesSatisfy.pure a
  | liftBind q cont ih =>
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at h
    rcases q with k | q
    · have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp V ⊕ (Σ g : ι, LL g ↪ V))) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_isElementaryReq_sample_of _)
        fun a => ih a (h.2 a)
    · have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ (QOp V ⊕ (Σ g : ι, LL g ↪ V))) cont =
          (ProbOracleComp.query (spec := QPorts V LL Q) q >>= cont) := rfl
      rw [hq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      refine OracleComp.QueriesSatisfy.bind ?_ fun a => ih a (h.2 a)
      rcases q with ⟨k, w, U | _⟩ | ⟨g, e⟩
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) h.1
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial

/-- **A linked program applies elementary unitaries only** when the caller and every activation
do. -/
theorem queriesSatisfy_host_link (M : QMachine O LI I LE E) (W : Type) {α : Type}
    (prog : ProbOracleComp (QPorts W LE E) α)
    (hprog : OracleComp.QueriesSatisfy IsElementaryReq prog)
    (hM : ∀ q s, OracleComp.QueriesSatisfy IsElementaryReq ((M.handle q).run s)) :
    OracleComp.QueriesSatisfy IsElementaryReq ((M.host W).link prog) := by
  refine OracleComp.QueriesSatisfy.bind (queriesSatisfy_isElementaryReq_sample_of _) fun s => ?_
  rw [OracleComp.queriesSatisfy_map_iff]
  induction prog generalizing s with
  | pure a => exact OracleComp.QueriesSatisfy.pure _
  | liftBind q cont ih =>
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at hprog
    rcases q with k | op | ⟨q, e⟩
    · have hk : PFunctor.FreeM.liftBind
          (Sum.inl k : ℕ ⊕ (QOp W ⊕ (Σ g : ιE, LE g ↪ W))) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, Machine.runFrom_bind, Machine.runFrom_sample]
      exact OracleComp.QueriesSatisfy.bind
        (by
          rw [OracleComp.queriesSatisfy_map_iff]
          exact queriesSatisfy_isElementaryReq_sample_of _)
        fun x => ih x.1 (hprog.2 x.1) x.2
    · have hq : PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp W ⊕ (Σ g : ιE, LE g ↪ W))) cont =
          (ProbOracleComp.query (spec := QPorts W LE E) (.inl op) >>= cont) := rfl
      rw [hq, Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
      refine OracleComp.QueriesSatisfy.bind ?_ fun x => ih x.1 (hprog.2 x.1) x.2
      rw [OracleComp.queriesSatisfy_map_iff]
      obtain ⟨k, w, U | _⟩ := op
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hprog.1
      · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
    · have hq : PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp W ⊕ (Σ g : ιE, LE g ↪ W))) cont =
          (ProbOracleComp.query (spec := QPorts W LE E) (.inr ⟨q, e⟩) >>= cont) := rfl
      rw [hq, Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inr]
      exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_simulate_wireMap _ _ (hM q s))
        fun x => ih x.1 (hprog.2 x.1) x.2

end Elementary

/-! ### Linking an environment -/

section Link

variable {n : ℕ} {O : ℕ → Type} {ι ιI : Type} {L : ℕ → ι → Type} {S : ι → Type}
  {LI : ℕ → ιI → Type} {I : ιI → Type}

/-- An environment linked with a machine family for the corrupted parties `C`, as
`fun κ z => (M κ C).link (Z κ z)` and as `QEnvironmentOn.linkWith`: its register is `Z`'s beside
`M`'s, its initial state is `Z`'s with `M`'s register appended in `|0⟩`, and its program is `Z`'s,
linked against `M` hosted below `Z`'s wires. -/
noncomputable def QEnvironmentOn.link [∀ κ, Wires (O κ)] (Z : QEnvironmentOn L S)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S) (C : Finset (Fin n)) :
    QEnvironmentOn LI I where
  Reg κ := Z.Reg κ ⊕ O κ
  wires _ := inferInstance
  init κ z := zeroExtend (Z.init κ z) (Wires.card (O κ))
  prog κ z := ((M κ C).host (Z.Reg κ)).link (Z κ z)

/-- As `Computational.ReplyCap`: one polynomial-time cap covers the replies of `M` reachable from
`Z`, for every linked layout, every word oracle of the device and imported channels, and every
supported initial machine state. -/
def Computational.QReplyCap
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S)
    (iI : WordInterface I) (iS : WordInterface S) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) (C : Finset (Fin n)) (Z : QEnvironmentOn L S) :
    Prop :=
  ∃ cap : EnvParam → ℕ, ComputableInPolyTime cap encEnvParam encUnary ∧
    ∀ (e : EnvParam) (pos : WirePos (Z.Reg e.secParam ⊕ O e.secParam)) (State : Type)
      (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      QRepliesFitOn (M e.secParam C) iI iS (lendI e.secParam) pos e.replyBound (cap e) oracle
        (Z e.secParam e.aux) s0 sO

/-- As `Computational.ReplyCap.of_global`. -/
theorem Computational.QReplyCap.of_global
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S}
    {iI : WordInterface I} {iS : WordInterface S} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} (Z : QEnvironmentOn L S) (C : Finset (Fin n))
    (hMR : QMachine.IsReplyBounded M iI iS lendI) :
    Computational.QReplyCap M iI iS lendI C Z := by
  obtain ⟨bound, hpoly, hle⟩ := hMR
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let cap : EnvParam → ℕ := fun e => c * ((encPPTParam n (param e)).length + 1) ^ d
  refine ⟨cap, by realize_ppt [cap, param], fun e pos _ oracle sO s0 _ => ?_⟩
  apply QRepliesFitOn.mono_cap _ (hcd (param e))
  exact QRepliesFitOn.of_global _ _ _ _ _ _ _ oracle
    (fun q e' s x hx => hle (param e) q _ s x hx) _ _ _

/-- `linkShift` is computed in polynomial time, in unary. -/
theorem computable_linkShift :
    ComputableInPolyTime (fun x : List ℕ × ℕ => linkShift x.1 x.2)
      (encProd (encList encUnary) encUnary) encUnary := by
  unfold linkShift
  realize_ppt

variable [∀ κ, Wires (O κ)] {Z : QEnvironmentOn L S} {iS : WordInterface S}
  {iI : WordInterface I} {cardS : ℕ → ι → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
  {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S}

theorem qLowerWith_map {ιJ V α β : Type} {LJ J : ιJ → Type} (iJ : WordInterface J)
    {lendCard : ιJ → ℕ} (lend : ∀ j, LJ j ≃ Fin (lendCard j)) (pos : WirePos V) (limit : ℕ)
    (f : α → β) (program : ProbOracleComp (QPorts V LJ J) α) :
    qLowerWith iJ lend pos limit (f <$> program) = f <$> qLowerWith iJ lend pos limit program :=
  ProbOracleComp.simulate_map _ _ _

/-- A program substituted by `remapQuery` has no more results than the program. -/
theorem support_simulate_remapQuery_subset {Ch α : Type} (φ : ℕ → ℕ)
    (prog : FunctionOracleComp (DeviceOperation ⊕ Ch) α) :
    OracleComp.support (ProbOracleComp.simulate (remapQuery φ) prog) ⊆
      OracleComp.support prog := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

omit [∀ κ, Wires (O κ)] in
/-- The linked word handler is strict oracle PPT, from the machine's certificate. -/
theorem isOraclePPTOn_qLinkHandle_take_one {ιE : Type} {LE : ℕ → ιE → Type} {E : ιE → Type}
    {iE : WordInterface E} {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E}
    (cert : QPTCertificate M iI iE lendI lendE) {Caller : Type} {input : Caller ↪ List Bool}
    {param : Caller → PPTParam n} (hparam : ComputableInPolyTime param input (encPPTParam n)) :
    IsOraclePPTOn (encHandlerCall input (encFinite (DeviceOperation ⊕ iE.Channel)) encBits)
      (encProd encBits encBits)
      (fun x : Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool =>
        qLinkHandleWith (List.take 1) M iI iE lendI lendE cert.own cert.codec
          (param x.1) x.2.1 x.2.2) := by
  let enc := encHandlerCall input (encFinite (DeviceOperation ⊕ iE.Channel)) encBits
  have hw : ComputableInPolyTime
      (fun x : Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool => x.2.1.2)
      enc encBits := by realize_ppt [enc, encHandlerCall]
  refine IsOraclePPTOn.finite_cases
    (tag := fun x : Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool => x.2.1.1)
    (branch := fun (choice : DeviceOperation ⊕ iE.Channel)
      (x : Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool) =>
      qLinkHandleWith (List.take 1) M iI iE lendI lendE cert.own cert.codec (param x.1)
        (choice, x.2.1.2) x.2.2)
    (tagEncoding := encFinite _) (by realize_ppt [encHandlerCall]) fun choice => ?_
  rcases choice with d | c
  · -- a device request: one query, its positions doubled
    have hφ : ComputableInPolyTime
        (fun y : (Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool) × ℕ =>
          2 * y.2) (encProd enc encUnary) encUnary := by
      have h2 : (fun y : (Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool) × ℕ =>
          2 * y.2) = fun y => y.2 + y.2 := funext fun _ => two_mul _
      rw [h2]
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.snd _ _)
    have hreq : ComputableInPolyTime
        (fun x : Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool =>
          remapWord (Ch := iI.Channel) (2 * ·) (.inl d, x.2.1.2)) enc encBits :=
      (computable_remapWord (Ch := iI.Channel) (φ := fun _ n => 2 * n) hφ).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ iI.Channel)).prod hw))
    exact (IsOraclePPTOn.query_take_with (opEncoding := encFinite (DeviceOperation ⊕ iI.Channel))
      (ComputableInPolyTime.const (Sum.inl d)) hreq (ComputableInPolyTime.const 1)).map_with
      (f := fun x r => (r, x.2.2)) (by realize_ppt [enc, encHandlerCall])
  · -- a port call: the activation, its positions translated
    have hprog := cert.handle.preprocess (input := enc)
      (prepare := fun x : Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool =>
        (param x.1, (c, (callDecoder.decode x.2.1.2).1), x.2.2))
      (by
        have hd := callDecoder.computableInPolyTime.comp hw
        realize_ppt [enc, encHandlerCall])
    have hφ : ComputableInPolyTime
        (fun y : (Caller × ((DeviceOperation ⊕ iE.Channel) × List Bool) × List Bool) × ℕ =>
          linkShift (callDecoder.decode y.1.2.1.2).2 y.2) (encProd enc encUnary) encUnary :=
      computable_linkShift.comp
        (((callDecoder.computableInPolyTime.comp
          (hw.comp (ComputableInPolyTime.fst _ _))).snd').prod (ComputableInPolyTime.snd _ _))
    exact IsOraclePPTOn.simulate_remapQuery hprog hφ

/-- As `Environment.IsPPT.isOraclePPTOn_lowerWith_link_of_reachable`: a caller-specific cap
suffices for strict oracle-QPT linking. The positions of the linked register are the interleaving
of the environment's and the machine's (`WirePos.interleave`); they are existential because both
are. -/
theorem QEnvironmentOn.IsQPT.isOraclePPTOn_qLowerWith_link_of_reachable
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (pos : WirePos (Z.Reg e.secParam ⊕ O e.secParam)) (State : Type)
      (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      QRepliesFitOn (M e.secParam C) iI iS (lendI e.secParam) pos e.replyBound (cap e) oracle
        (Z e.secParam e.aux) s0 sO) :
    ∃ own : ∀ κ, WirePos (Z.Reg κ ⊕ O κ),
      IsOraclePPTOn (Operation := DeviceOperation ⊕ iI.Channel) encEnvParam encBool
        (fun e : EnvParam => qLowerWith iI (lendI e.secParam) (own e.secParam) e.replyBound
          ((Z.link M C) e.secParam e.aux)) := by
  obtain ⟨ownZ, hprog, _⟩ := hZ
  obtain ⟨cert⟩ := hM
  refine ⟨fun κ => WirePos.interleave (ownZ κ) (cert.own κ), ?_⟩
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, e.aux⟩
  have hparam : ComputableInPolyTime param encEnvParam (encPPTParam n) := by realize_ppt [param]
  have henv : ComputableInPolyTime envParam encEnvParam encEnvParam := by realize_ppt [envParam]
  let ValidState : Type :=
    { x : EnvParam × List Bool //
      x.2 ∈ Set.range (cert.codec (param x.1).secParam (param x.1).corrupted).enc }
  let encValid : ValidState ↪ List Bool :=
    (Function.Embedding.subtype _).trans (encProd encEnvParam encBits)
  have hval : ComputableInPolyTime (fun x : ValidState => x.val)
      encValid (encProd encEnvParam encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hinitBase : IsPPTOn encEnvParam (encProd encEnvParam encBits) fun e =>
      (fun w => (e, w)) <$>
        ((cert.codec (param e).secParam (param e).corrupted).enc <$>
          (M (param e).secParam (param e).corrupted).init) :=
    (cert.init.preprocess hparam).keep_input
  have hinitValid : IsPPTOn encEnvParam encValid fun e =>
      (fun s => (⟨(e, (cert.codec (param e).secParam (param e).corrupted).enc s),
        ⟨s, rfl⟩⟩ : ValidState)) <$>
        (M (param e).secParam (param e).corrupted).init := by
    rw [isPPTOn_iff_encoded] at hinitBase ⊢
    refine hinitBase.congr fun e => ?_
    simp only [encValid, Function.Embedding.trans_apply, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
    rfl
  let handler (x : ValidState) :=
    qLinkHandleWith (List.take 1) M iI iS lendI lendS cert.own cert.codec (param x.val.1)
  have hhandler := isOraclePPTOn_qLinkHandle_take_one cert (input := encValid)
    (param := fun x : ValidState => param x.val.1) (by realize_ppt)
  let growth (x : ValidState) (w : List Bool) :=
    cert.growth (param x.val.1) (callDecoder.decode w).1
  have hgrowthProj : ComputableInPolyTime
      (fun pair : ValidState × List Bool => (param pair.1.val.1, (callDecoder.decode pair.2).1))
      (encProd encValid encBits) (encProd (encPPTParam n) encBits) := by
    have hd := callDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd encValid encBits)
    realize_ppt
  have hstep := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinite (DeviceOperation ⊕ iS.Channel)) hprog
    (prepare := fun x : ValidState => envParam x.val.1) (by realize_ppt)
    (handler := handler) hhandler (initial := fun x : ValidState => x.val.2) (by realize_ppt)
    (fun x state => state ∈ Set.range
      (cert.codec (param x.val.1).secParam (param x.val.1).corrupted).enc)
    (fun x => x.property) (growth := growth) (cert.growth_poly.comp hgrowthProj.polyBounded_length)
    (by
      rintro x ⟨d | c, w⟩ state hstate result hmem
      · change result ∈ OracleComp.support ((·, state) <$> _) at hmem
        rw [OracleComp.mem_supportWith_map_iff] at hmem
        obtain ⟨r, _, rfl⟩ := hmem
        exact ⟨hstate, Nat.le_add_right _ _⟩
      · exact cert.preserve_qWordHandle _ _ _ hstate _
          (support_simulate_remapQuery_subset _ _ hmem))
  refine ((hinitValid.isOraclePPTOn.bind hstep).map (f := Prod.fst) (by realize_ppt)).congr
    fun e State oracle s => ?_
  change _ = ProbOracleComp.runWith oracle (qLowerWith iI _ _ _
    (((M e.secParam C).host (Z.Reg e.secParam)).link (Z e.secParam e.aux))) s
  simp only [Machine.link, qLowerWith_bind, qLowerWith_sample, qLowerWith_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  have hstepLaw := congrArg (PMF.map (Prod.map Prod.fst id))
    (runWith_qLinkHandleWith_of_repliesFit (List.take 1) (fun w => by simp) M iI iS
      lendI lendS cert.own cert.codec (param e) (cap e) (ownZ e.secParam)
      (Z e.secParam e.aux) oracle s0 s (hreach e _ State oracle s s0 hs0))
  rw [PMF.map_comp] at hstepLaw
  refine hstepLaw.trans (congrArg (fun f => PMF.map f _) ?_)
  funext ⟨⟨a, next⟩, t⟩
  rfl

/-- As `Environment.IsPPT.isOraclePPTOn_lowerWith_link`. -/
theorem QEnvironmentOn.IsQPT.isOraclePPTOn_qLowerWith_link
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsQPTFamily M iI iS lendI lendS)
    (hMR : QMachine.IsReplyBounded M iI iS lendI) (C : Finset (Fin n)) :
    ∃ own : ∀ κ, WirePos (Z.Reg κ ⊕ O κ),
      IsOraclePPTOn (Operation := DeviceOperation ⊕ iI.Channel) encEnvParam encBool
        (fun e : EnvParam => qLowerWith iI (lendI e.secParam) (own e.secParam) e.replyBound
          ((Z.link M C) e.secParam e.aux)) := by
  obtain ⟨cap, hcap, hreach⟩ := Computational.QReplyCap.of_global Z C hMR
  exact hZ.isOraclePPTOn_qLowerWith_link_of_reachable hM C cap hcap hreach

/-- As `Environment.IsPPT.link_of_reachable`. -/
theorem QEnvironmentOn.IsQPT.link_of_reachable
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (pos : WirePos (Z.Reg e.secParam ⊕ O e.secParam)) (State : Type)
      (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      QRepliesFitOn (M e.secParam C) iI iS (lendI e.secParam) pos e.replyBound (cap e) oracle
        (Z e.secParam e.aux) s0 sO) :
    (Z.link M C).IsQPT iI lendI := by
  obtain ⟨own, h⟩ := hZ.isOraclePPTOn_qLowerWith_link_of_reachable hM C cap hcap hreach
  obtain ⟨_, _, helem, hzero⟩ := hZ
  obtain ⟨cert⟩ := hM
  refine ⟨own, h, fun κ z => queriesSatisfy_host_link _ _ _ (helem κ z) (cert.elementary κ C), ?_⟩
  intro κ z
  change zeroExtend (Z.init κ z) (Wires.card (O κ)) = _
  rw [hzero, zeroExtend_basis, zeroIndex_zeros]
  rfl

/-- As `Environment.IsPPT.link`: linking a strict-QPT environment against a reply-bounded
strict-QPT machine family gives a strict-QPT environment for the machine's imported ports. -/
theorem QEnvironmentOn.IsQPT.link
    (hZ : Z.IsQPT iS lendS) (hM : QMachine.IsQPTFamily M iI iS lendI lendS)
    (hMR : QMachine.IsReplyBounded M iI iS lendI) (C : Finset (Fin n)) :
    (Z.link M C).IsQPT iI lendI := by
  obtain ⟨cap, hcap, hreach⟩ := Computational.QReplyCap.of_global Z C hMR
  exact hZ.link_of_reachable hM C cap hcap hreach

end Link

end Cslib.Crypto.Protocols.UC.Quantum
