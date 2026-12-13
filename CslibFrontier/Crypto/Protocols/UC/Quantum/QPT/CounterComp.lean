/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.StateScale
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedClock
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Widths
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# QPT composition with a counter-based callee

The caller's activation may make polynomially many imports in the length of its
private state. Use its own clock to set the degree of the scale. The certificates
for the existing handlers still account for the entire simulation, including
unpacking and repacking the state. No bound on the number of prior activations
is required.
-/

public section
namespace Cslib.Crypto.Protocols.UC.Quantum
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


open AsymComp CounterCodec
namespace CounterCodec

variable (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
  {d : ℕ} (r : Packing n d) (valid : ∀ k C s, r.Valid k C ((b.codec k C).enc s))

private def packed : DepQStateCodec (joined A B) :=
  fun k C =>
    let c := codec a.codec b.codec k C
    let f := fun s => r.pack k C (c.enc s)
    let g := fun w => c.decode (r.unpack C w)
    have h : Function.LeftInverse g f := by
      intro s
      have e : r.unpack C (r.pack k C (c.enc s)) = c.enc s :=
        r.unpack_pack _ _ (valid k C s.2)
      exact (congrArg c.decode e).trans (c.decode_enc s)
    ⟨⟨f,h.injective⟩, g, h⟩

private theorem handle (cap : Polynomial ℕ)
    (fits : ∀ k j y, (iJ.reply k j y).length ≤ cap.eval k) :
    IsOraclePPTOn (FullComp.inputEnc n iE.Channel) (encProd encBits encBits)
      (fun x => qWordHandleDep (joined A B) iI iE li le
        (fun k => WirePos.interleave (a.own k) (b.own k)) (packed a b r valid)
          x.1 x.2.1 x.2.2) := by
  let input := FullComp.inputEnc n iE.Channel
  have h := AsymComp.handle_ppt a b cap.eval (ComputableInPolyTime.unary_eval cap) fits
  let prep := fun x : PPTParam n × (iE.Channel × Word) × Word =>
    (x.1,x.2.1,r.unpack x.1.corrupted x.2.2)
  have hp : ComputableInPolyTime prep input input := by
    have l := ComputableInPolyTime.fst (encPPTParam n)
      (encProd (encProd (encFinite iE.Channel) encBits) encBits)
    have g := ComputableInPolyTime.snd (encPPTParam n)
      (encProd (encProd (encFinite iE.Channel) encBits) encBits)
    exact l.prod (g.fst'.prod (r.unpack_ppt.comp (l.prod g.snd')))
  let post := fun (x : PPTParam n × (iE.Channel × Word) × Word) (y : Word × Word) =>
    (y.1,r.pack x.1.secParam x.1.corrupted y.2)
  have hf : ComputableInPolyTime (fun x => post x.1 x.2)
      (encProd input (encProd encBits encBits)) (encProd encBits encBits) := by
    have l := ComputableInPolyTime.fst input (encProd encBits encBits)
    have g := ComputableInPolyTime.snd input (encProd encBits encBits)
    exact g.fst'.prod (r.pack_ppt.comp (l.fst'.prod g.snd'))
  refine ((h.preprocess hp).map_with (f := post) hf).of_eq ?_
  intro x
  simp only [qWordHandleDep, qWordHandle, Functor.map_map]
  rfl

private theorem preserve
    (cap : ℕ → ℕ) (fits : ∀ k j y, (iJ.reply k j y).length ≤ cap k)
    (g : PPTParam n → ℕ) (hg : ∀ p j, b.growth p (iJ.request p.secParam j) ≤ g p)
    (f : PPTParam n → List Bool → ℕ)
    (calls : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
        (s : (A p.secParam p.corrupted).State),
        OracleComp.IsCostBounded (portCost (fun _ => 1))
          (((A p.secParam p.corrupted).handle (iE.decodeQuery p.secParam req.1 req.2)).run s)
          ((((a.codec p.secParam p.corrupted).enc s).length + 1) ^ d * f p req.2))
    (p : PPTParam n) (req : iE.Channel × List Bool) (s : (joined A B p.secParam p.corrupted).State)
    (out : List Bool × List Bool)
    (ho : out ∈ OracleComp.support (qWordHandleDep (joined A B) iI iE li le
      (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (packed a b r valid) p req
        ((packed a b r valid p.secParam p.corrupted).enc s))) :
    out.2.length ≤ ((packed a b r valid p.secParam p.corrupted).enc s).length +
      (8 + 2 * r.width.eval p.secParam) *
        (1 + a.growth (FullComp.rebase p (cap p.secParam)) req.2 + f p req.2 * g p) := by
  rw [qWordHandleDep, qWordHandle, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  let q := iE.decodeQuery p.secParam req.1 req.2
  let pa := WirePos.frame (a.own p.secParam) (ce p.secParam q) (le p.secParam q)
  let pos := WirePos.frame (WirePos.interleave (a.own p.secParam) (b.own p.secParam))
    (ce p.secParam q) (le p.secParam q)
  let prog := ((A p.secParam p.corrupted).handle q).run s.1
  let move := (Function.Embedding.sumMap (resolve (Function.Embedding.refl (LE p.secParam q)))
      (Function.Embedding.refl (OB p.secParam))).trans
        (((Equiv.sumAssoc (LE p.secParam q) (OA p.secParam) (OB p.secParam)).trans
          (Equiv.sumComm _ _)).toEmbedding)
  dsimp only [joined] at hv
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap, ProbOracleComp.simulate_map,
    simulate_wireMap_wireMap, qLowerWith_map, qLowerWith_simulate_wireMap,
    OracleComp.mem_supportWith_map_iff] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  have hc := runFrom_growth b p (cap p.secParam) (g p) (fits p.secParam) (hg p)
    pa (move.trans pos) (calls p req s.1) s.2 y hy
  have ha := a.preserve (FullComp.rebase p (cap p.secParam)) req s.1
    (iE.reply p.secParam q y.1.1, (a.codec p.secParam p.corrupted).enc y.1.2)
    (by
      rw [qWordHandleDep, qWordHandle, WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨y.1, hc.1, rfl⟩)
  let ca := a.codec p.secParam p.corrupted
  let cb := b.codec p.secParam p.corrupted
  change (r.pack p.secParam p.corrupted (pair (ca.enc y.1.2) (cb.enc y.2))).length ≤
    (r.pack p.secParam p.corrupted (pair (ca.enc s.1) (cb.enc s.2))).length + _
  rw [r.length_pack _ _ (valid _ _ y.2), r.length_pack _ _ (valid _ _ s.2), ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hb : (cb.enc y.2).length ≤ (cb.enc s.2).length +
      (scale d (ca.enc s.1).length (cb.enc s.2).length + 1)^d * (f p req.2 * g p) := by
    apply hc.2.trans
    rw [Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (left_le_scale ..) 1) d)) _
  rw [Nat.add_right_comm _ 1]
  exact Nat.add_le_add_right (scale_le ha hb) 1

end CounterCodec

set_option maxHeartbeats 1000000 in
-- Unifying the dependent initial distribution with its repacked image is expensive.
/-- Composition with a machine whose state is a polynomial-width payload together
with counters. Neither a state-independent call bound on the caller nor an absolute
bound on the counters is needed. The composed machine is unchanged. -/
theorem DepQPTCertificate.compOfCounters
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (width : DepWordInterface.Widths iJ)
    (hc : ∀ C, Fits (fun k => b.codec k C)) :
    QMachine.IsDepQPTFamily (joined A B) iI iE li le := by
  obtain ⟨d, f, hf, calls⟩ := a.importClock width.reply width.reply_le
  obtain ⟨g, hg, hstep⟩ := bounded_request_growth b width.request width.request_le
  obtain ⟨r, valid⟩ := Packing.of_fits (c := b.codec) hc d
  let cap := width.reply
  have hcap := ComputableInPolyTime.unary_eval cap
  have hprepare : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (FullComp.rebase x.1 (cap.eval x.1.secParam), x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
    unfold FullComp.rebase
    realize_ppt
  have hgrowA := a.growth_poly.comp hprepare.polyBounded_length
  have hsec : ComputableInPolyTime (fun p : PPTParam n × List Bool => p.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by fun_prop
  have hpg : ComputableInPolyTime (fun p : PPTParam n × List Bool => p.1)
      (encProd (encPPTParam n) encBits) (encPPTParam n) := ComputableInPolyTime.fst _ _
  have hg' := hg.comp hpg.polyBounded_length
  have hsize := ((ComputableInPolyTime.unary_eval r.width).comp hsec).polyBounded
  refine ⟨{
    codec := CounterCodec.packed a b r valid
    own := fun k => WirePos.interleave (a.own k) (b.own k)
    init := ?_
    handle := CounterCodec.handle a b r valid cap width.reply_le
    normalize := ?_
    lendCard := a.lendCard
    growth := fun p w => (8 + 2 * r.width.eval p.secParam) *
        (1 + a.growth (FullComp.rebase p (cap.eval p.secParam)) w + f p w * g p)
    growth_poly := by growth_poly [hsize, hgrowA, hf, hg']
    preserve := CounterCodec.preserve a b r valid cap.eval width.reply_le g hstep f calls
    elementary := comp_elementary a b }⟩
  · have hh := (init_ppt a b).map_with (right := encBits) (f := fun p w =>
      r.pack p.secParam p.corrupted w) r.pack_ppt
    refine hh.congr ?_
    intro p
    rw [Functor.map_map]
    rfl
  · have hmid := (AsymComp.normalize_ppt a b).comp (hpg.prod r.unpack_ppt)
    have hnorm := r.pack_ppt.comp (hpg.prod hmid)
    exact hnorm

end
end Cslib.Crypto.Protocols.UC.Quantum
