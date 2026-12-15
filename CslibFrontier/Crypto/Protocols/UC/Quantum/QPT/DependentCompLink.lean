/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompWord
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering a composed activation with dependent ports

`AsymComp.link_word` relates the dependent word interpreter to native
substitution. `AsymComp.handle_ppt` certifies the composed handler in the
final wire layout using a polynomial-time reply limit for the middle port.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.AsymComp

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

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

/-- The word linker is an exact source-program transformation when all typed
internal replies fit. This equality includes the encoded successor state. -/
theorem link_word (b : DepQPTCertificate B iI iJ li lj) (p : PPTParam n) (cap : ℕ)
    (fits : ∀ j (r : J p.secParam j), (iJ.reply p.secParam j r).length ≤ cap)
    {W α : Type} (pos : WirePos W)
    (prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α)
    (sB : (B p.secParam p.corrupted).State) :
    (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec p))
      (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog)).run
        ((b.codec p.secParam p.corrupted).enc sB) =
      (fun x => (x.1, (b.codec p.secParam p.corrupted).enc x.2)) <$>
        qLowerWith (iI.atParam p.secParam) (li p.secParam)
          (WirePos.interleave pos (b.own p.secParam)) p.replyBound
          (((B p.secParam p.corrupted).host W).runFrom prog sB) := by
  induction prog generalizing sB with
  | pure r => rfl
  | liftBind query cont ih =>
    rcases query with k | op | ⟨j, e⟩
    · have hk : PFunctor.FreeM.liftBind
          (Sum.inl k : ℕ ⊕ (QOp W ⊕ (Σ j : ιJ p.secParam, LJ p.secParam j ↪ W))) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, qLowerWith_bind, qLowerWith_sample, OracleComp.run_interpret_bind,
        ProbOracleComp.run_interpret_lift_sample, Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [bind_map_left, qLowerWith_bind, qLowerWith_sample, map_bind, ih]
    · have hq : PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp W ⊕ (Σ j : ιJ p.secParam, LJ p.secParam j ↪ W))) cont =
          (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam))
            (.inl op) >>= cont) := rfl
      have hdev : (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec p)) (lowerOp pos op)).run
            ((b.codec p.secParam p.corrupted).enc sB) =
          (fun r => (r, (b.codec p.secParam p.corrupted).enc sB)) <$>
            lowerOp (Ch := iI.Channel) (WirePos.interleave pos (b.own p.secParam))
              (op.map Function.Embedding.inl) := by
        let g : (DeviceOperation ⊕ iJ.Channel) × List Bool →
            FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool) := fun r =>
          Sum.elim (fun d => List.take 1 <$> remapQuery (Ch := iI.Channel) (2 * ·) (.inl d, r.2))
            (fun _ => pure []) r.1
        rw [run_interpret_of_deviceOnly _ g (fun _ _ _ => rfl) _ (queriesSatisfy_lowerOp pos op),
          simulate_lowerOp_of_remap g (2 * ·) (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos
            ((Function.Embedding.inl).trans (WirePos.interleave pos (b.own p.secParam)))
            (fun _ => rfl), lowerOp_map]
      rw [hq, qLowerWith_bind, qLowerWith_query_inl, OracleComp.run_interpret_bind, hdev,
        Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl]
      simp only [bind_map_left, qLowerWith_bind, map_bind, ih]
      rw [qLowerWith_query_inl]
    · have hq : PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨j, e⟩) : ℕ ⊕ (QOp W ⊕ (Σ j : ιJ p.secParam, LJ p.secParam j ↪ W)))
            cont =
          (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam))
            (.inr ⟨j, e⟩) >>= cont) := rfl
      rw [hq, qLowerWith_bind, qLowerWith_query_inr, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_map, OracleComp.run_interpret_map, ProbOracleComp.interpret_query]
      nth_rw 1 [qLinkHandleDepWith_atParam]
      rw [qLinkHandleWith_call, Machine.runFrom_bind, Machine.runFrom_query,
        QMachine.host_handle_inr, qLowerWith_bind, qLowerWith_simulate_wireMap]
      simp only [bind_map_left, map_bind]
      congr 1
      funext x
      simp only [Prod.map_fst, Prod.map_snd, id]
      rw [List.take_of_length_le (fits j x.1), iJ.decodeReply_reply]
      exact ih x.1 x.2


section Position

/-- Move an interleaving of the whole caller frame and the callee register
to the export frame of the composition, whose lent wires are first. -/
def shift (L p : ℕ) : ℕ :=
  if p % 2 = 0 then outerShift L (p / 2) else L + p

private theorem shift_ppt :
    ComputableInPolyTime (fun x : ℕ × ℕ => shift x.1 x.2) (encProd encUnary encUnary) encUnary := by
  unfold shift outerShift
  realize_ppt

private def moveWires (a b l : Type) : (a ⊕ l) ⊕ b ↪ (a ⊕ b) ⊕ l :=
  (Function.Embedding.sumMap (resolve (Function.Embedding.refl l))
    (Function.Embedding.refl b)).trans
    (((Equiv.sumAssoc l a b).trans (Equiv.sumComm _ _)).toEmbedding)

private theorem shift_frame {a b l : Type} (aPos : WirePos a) (bPos : WirePos b)
    {L : ℕ} (lend : l ≃ Fin L) (v : (a ⊕ l) ⊕ b) :
    WirePos.frame (WirePos.interleave aPos bPos) L lend (moveWires a b l v) =
      shift L (WirePos.interleave (WirePos.frame aPos L lend) bPos v) := by
  rcases v with (a | l) | b
  · have ha : ¬ L + aPos a < L := by omega
    change L + 2 * aPos a = shift L (2 * (L + aPos a))
    simp only [shift, show 2 * (L + aPos a) % 2 = 0 by omega, ite_true,
      show 2 * (L + aPos a) / 2 = L + aPos a by omega, outerShift, ha, ite_false,
      Nat.add_sub_cancel_left]
  · have hl := (lend l).isLt
    change (lend l).val = shift L (2 * (lend l).val)
    simp only [shift, show 2 * (lend l).val % 2 = 0 by omega, ite_true,
      show 2 * (lend l).val / 2 = (lend l).val by omega, outerShift, hl, ite_true]
  · change L + (2 * bPos b + 1) = shift L (2 * bPos b + 1)
    simp only [shift, show ¬ (2 * bPos b + 1) % 2 = 0 by omega, ite_false]

/-- The actual composed handler is strict oracle PPT after placing the private and lent wires. -/
theorem handle_ppt (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (hcap : ComputableInPolyTime cap encUnary encUnary)
    (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap κ) :
    IsOraclePPTOn (inputEnc n iE.Channel) (encProd encBits encBits)
      (fun x => qWordHandleDep (joined A B) iI iE li le
        (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (codec a.codec b.codec)
        x.1 x.2.1 x.2.2) := by
  let φ (x : Input n iE.Channel) :=
    shift (ce x.1.secParam (iE.decodeQuery x.1.secParam x.2.1.1 x.2.1.2))
  have hφ : ComputableInPolyTime (fun x : Input n iE.Channel × ℕ => φ x.1 x.2)
      (encProd (inputEnc n iE.Channel) encUnary) encUnary := by
    have hp : ComputableInPolyTime (fun x : Input n iE.Channel × ℕ => (x.1.1, x.1.2.1))
        (encProd (inputEnc n iE.Channel) encUnary)
        (encProd (encPPTParam n) (encProd (encFinite iE.Channel) encBits)) := by
      unfold inputEnc encHandlerCall
      fun_prop
    exact shift_ppt.comp ((a.lendCard.comp hp).prod (ComputableInPolyTime.snd _ _))
  refine (IsOraclePPTOn.simulate_remapQuery ((stage_ppt a b cap hcap).map finish_ppt) hφ).of_eq
    fun x => ?_
  let p := x.1
  let q := iE.decodeQuery x.1.secParam x.2.1.1 x.2.1.2
  let sA := (a.codec p.secParam p.corrupted).decode (undelimit x.2.2)
  let sB := (b.codec p.secParam p.corrupted).decode (dropDelimited x.2.2)
  let posA := WirePos.frame (a.own p.secParam) (ce p.secParam q) (le p.secParam q)
  let posB := b.own p.secParam
  let pos := WirePos.interleave posA posB
  let pos' := WirePos.frame (WirePos.interleave (a.own p.secParam) posB)
    (ce p.secParam q) (le p.secParam q)
  let prog := ((A p.secParam p.corrupted).handle q).run sA
  let linked := ((B p.secParam p.corrupted).host (OA p.secParam ⊕ LE p.secParam q)).runFrom prog sB
  let move := moveWires (OA p.secParam) (OB p.secParam) (LE p.secParam q)
  have hstage : stage a b cap x =
      ((fun y => ((iE.reply p.secParam q y.1.1, (a.codec p.secParam p.corrupted).enc y.1.2),
        (b.codec p.secParam p.corrupted).enc y.2))) <$>
        qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound linked := by
    unfold stage qWordHandleDep qWordHandle
    rw [OracleComp.run_interpret_map]
    change Prod.map (fun y : E p.secParam q × (A p.secParam p.corrupted).State =>
      (iE.reply p.secParam q y.1, (a.codec p.secParam p.corrupted).enc y.2)) id <$>
      ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec p))
        (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) posA (cap p.secParam) prog)).run
        ((b.codec p.secParam p.corrupted).enc sB)) = _
    rw [link_word b p (cap p.secParam) (fits p.secParam) posA prog sB, Functor.map_map]
    rfl
  have hpos : ∀ v, pos' (move v) = φ x (pos v) := shift_frame _ _ _
  rw [hstage, Functor.map_map, ProbOracleComp.simulate_map]
  rw [simulate_remapQuery_qLowerWith (iI.atParam p.secParam) (li p.secParam) pos
      (move.trans pos') (φ x) hpos]
  unfold qWordHandleDep qWordHandle
  change _ = (fun y => (iE.reply p.secParam q y.1,
      (codec a.codec b.codec p.secParam p.corrupted).enc y.2)) <$>
    qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).handle q |>.run (sA, sB))
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap, ProbOracleComp.simulate_map,
    simulate_wireMap_wireMap, qLowerWith_map, qLowerWith_simulate_wireMap, Functor.map_map]
  rfl

end Position

end
end Cslib.Crypto.Protocols.UC.Quantum.AsymComp
