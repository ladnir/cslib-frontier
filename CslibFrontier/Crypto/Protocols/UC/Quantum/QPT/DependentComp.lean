/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompLink
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompGrowth
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Strict QPT composition for families with dependent ports

`DepQPTCertificate.compOfImportedBound` certifies actual composition when
the middle request and reply encodings have polynomial width and each
outer activation makes at most a polynomial number of imported calls.
`DepQPTCertificate.compOfBoundedState` instead uses a polynomial bound
on the encoding of every callee state.
-/

public section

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

private def packInit (w : List Bool × List Bool) : List Bool := encProd encBits encBits w

private theorem init_pair_ppt {P₀ : Type} {encP : P₀ ↪ List Bool}
    {stepA stepB : P₀ → ProbComp (List Bool)}
    (ha : IsPPTOn encP encBits stepA) (hb : IsPPTOn encP encBits stepB) :
    IsPPTOn encP encBits (fun p => stepB p >>= fun wb =>
      (fun wa => packInit (wa, wb)) <$> stepA p) := by
  have hpack : ComputableInPolyTime packInit (encProd encBits encBits) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hswap : ComputableInPolyTime
      (fun x : ((P₀ × List Bool) × List Bool) => packInit (x.2, x.1.2))
      (encProd (encProd encP encBits) encBits) encBits := by
    apply hpack.comp
    exact (ComputableInPolyTime.snd (encProd encP encBits) encBits).prod
      ((ComputableInPolyTime.snd encP encBits).comp
        (ComputableInPolyTime.fst (encProd encP encBits) encBits))
  have hA : IsPPTOn (encProd encP encBits) encBits (fun x => stepA x.1) :=
    IsPPTOn.preprocess (prepare := fun x : P₀ × List Bool => x.1) ha
      (ComputableInPolyTime.fst encP encBits)
  have hmid : IsPPTOn (encProd encP encBits) encBits
      (fun x => (fun wa => packInit (wa, x.2)) <$> stepA x.1) :=
    IsPPTOn.map_with
      (input := encProd encP encBits) (left := encBits) (right := encBits)
      (program := fun x : P₀ × List Bool => stepA x.1)
      (f := fun x wa => packInit (wa, x.2)) hA hswap
  have hleft := IsPPTOn.keep_input hb
  have hraw := IsPPTOn.bind hleft hmid
  simpa only [bind_map_left] using hraw

private theorem init_ppt (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj) :
    IsPPTOn (encPPTParam n) encBits (fun p =>
      (codec a.codec b.codec p.secParam p.corrupted).enc <$>
        (joined A B p.secParam p.corrupted).init) := by
  refine (init_pair_ppt a.init b.init).congr fun p => ?_
  change _ = ProbComp.eval
    ((codec a.codec b.codec p.secParam p.corrupted).enc <$> do
      let sb ← (B p.secParam p.corrupted).init
      let sa ← (A p.secParam p.corrupted).init
      pure (sa, sb))
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, PMF.map_comp, Function.comp_def, codec, WordCodec.qprod, packInit]
  simp only [← PMF.bind_pure_comp]
  rfl

private theorem comp_elementary (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (κ : ℕ) (C : Finset (Fin n)) (q : ιE κ) (s : (joined A B κ C).State) :
    OracleComp.QueriesSatisfy IsElementaryReq (((joined A B κ C).handle q).run s) := by
  dsimp only [joined]
  rw [QMachine.comp_handle_run]
  apply queriesSatisfy_simulate_wireMap
  rw [OracleComp.queriesSatisfy_map_iff]
  let Bb := { B κ C with init := pure s.2 }
  let W := LE κ q ⊕ OA κ
  let Y := ProbOracleComp.simulate (wireMap (resolve (Function.Embedding.refl (LE κ q))))
    (((A κ C).handle q).run s.1)
  have h := queriesSatisfy_host_link Bb W Y
    (queriesSatisfy_simulate_wireMap (resolve (Function.Embedding.refl (LE κ q))) _
      (a.elementary κ C q s.1))
    (b.elementary κ C)
  have heq := Machine.runFrom_simulate_self (Bb.host W) ((B κ C).host W) id
    (fun q => ProbOracleComp.query q) (by
      intro q t
      rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      rfl) Y s.2
  simp only [ProbOracleComp.simulate_query_self, Prod.map_id, id_map, id_eq] at heq
  have h' : OracleComp.QueriesSatisfy IsElementaryReq ((Bb.host W).runFrom Y s.2) := by
    simpa only [Machine.link, show Bb.init = pure s.2 from rfl, ProbOracleComp.sample_pure,
      pure_bind, OracleComp.queriesSatisfy_map_iff] using h
  exact heq ▸ h' 

private abbrev CalleeGrowth (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (g : PPTParam n → ℕ) : Prop :=
  ∀ (p : PPTParam n) (q : ιE p.secParam) (sA : (A p.secParam p.corrupted).State)
    (sB : (B p.secParam p.corrupted).State)
    (pos : WirePos (OA p.secParam ⊕ LE p.secParam q))
    (pos' : WirePos ((OA p.secParam ⊕ LE p.secParam q) ⊕ OB p.secParam))
    (out : (E p.secParam q × (A p.secParam p.corrupted).State) ×
      (B p.secParam p.corrupted).State),
    out ∈ OracleComp.support (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host (OA p.secParam ⊕ LE p.secParam q)).runFrom
        (((A p.secParam p.corrupted).handle q).run sA) sB)) →
      out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos
        (cap p.secParam) (((A p.secParam p.corrupted).handle q).run sA)) ∧
      ((b.codec p.secParam p.corrupted).enc out.2).length ≤
        ((b.codec p.secParam p.corrupted).enc sB).length + g p

private theorem comp_preserve (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (g : PPTParam n → ℕ) (linked : CalleeGrowth (A := A) b cap g)
    (p : PPTParam n) (req : iE.Channel × List Bool) (s : (joined A B p.secParam p.corrupted).State)
    (out : List Bool × List Bool)
    (ho : out ∈ OracleComp.support (qWordHandleDep (joined A B) iI iE li le
      (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (codec a.codec b.codec) p req
        ((codec a.codec b.codec p.secParam p.corrupted).enc s))) :
    out.2.length ≤ ((codec a.codec b.codec p.secParam p.corrupted).enc s).length +
      (2 * a.growth (FullComp.rebase p (cap p.secParam)) req.2 + g p) := by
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
  have hc := linked p q s.1 s.2 pa (move.trans pos) y hy
  have ha := a.preserve (FullComp.rebase p (cap p.secParam)) req s.1
    (iE.reply p.secParam q y.1.1, (a.codec p.secParam p.corrupted).enc y.1.2)
    (by
      rw [qWordHandleDep, qWordHandle, WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨y.1, hc.1, rfl⟩)
  change (encProd (a.codec p.secParam p.corrupted).enc (b.codec p.secParam p.corrupted).enc
    (y.1.2, y.2)).length ≤
    (encProd (a.codec p.secParam p.corrupted).enc (b.codec p.secParam p.corrupted).enc s).length + _
  change ((a.codec p.secParam p.corrupted).enc y.1.2).length ≤
    ((a.codec p.secParam p.corrupted).enc s.1).length +
      a.growth (FullComp.rebase p (cap p.secParam)) req.2 at ha
  have hb := hc.2
  enc_len

private theorem bounded_request_growth (b : DepQPTCertificate B iI iJ li lj)
    (width : Polynomial ℕ) (fits : ∀ κ j, (iJ.request κ j).length ≤ width.eval κ) :
    ∃ g : PPTParam n → ℕ,
      PolyBounded (fun p => (encPPTParam n p).length) g ∧
      ∀ p j, b.growth p (iJ.request p.secParam j) ≤ g p := by
  obtain ⟨K, d, h⟩ := b.growth_poly.exists_le
  let g (p : PPTParam n) := K * (2 * (encPPTParam n p).length + width.eval p.secParam + 2) ^ d
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  have hwidth := ((ComputableInPolyTime.unary_eval width).comp hsec).polyBounded
  refine ⟨g, by unfold g; growth_poly [hwidth],
    fun p j => (h (p, iJ.request p.secParam j)).trans ?_⟩
  have hw := fits p.secParam j
  exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by
    simp only [length_encProd, encBits, Function.Embedding.refl_apply]
    omega) d)

end AsymComp

open AsymComp

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ} {ce : ∀ κ, ιE κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}



private def compWithGrowth (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (cap : Polynomial ℕ) (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap.eval κ)
    (g : PPTParam n → ℕ) (hg : PolyBounded (fun p => (encPPTParam n p).length) g)
    (linked : CalleeGrowth (A := A) b cap.eval g) :
    DepQPTCertificate (joined A B) iI iE li le := by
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
  refine {
    codec := AsymComp.codec a.codec b.codec
    own := fun κ => WirePos.interleave (a.own κ) (b.own κ)
    init := init_ppt a b
    handle := handle_ppt a b cap.eval hcap fits
    normalize := normalize_ppt a b
    lendCard := a.lendCard
    growth := fun p w => 2 * a.growth (FullComp.rebase p (cap.eval p.secParam)) w +
      g p
    growth_poly := by growth_poly [hgrowA, hg']
    preserve := comp_preserve a b cap.eval g linked
    elementary := comp_elementary a b }


/-- One strict-QPT certificate for actual composition at every security parameter.
The middle reply bound is used to run the caller with a public prefix limit.
The middle request width and imported-call bound control additive callee state growth. -/
def DepQPTCertificate.compOfImportedBound
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : Polynomial ℕ) (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap.eval κ)
    (width : Polynomial ℕ) (fitsRequest : ∀ κ j, (iJ.request κ j).length ≤ width.eval κ)
    (budget : Polynomial ℕ) (hA : ∀ κ C, ImportedBound (A κ C) (budget.eval κ)) :
    DepQPTCertificate (joined A B) iI iE li le := by
  let g := (bounded_request_growth b width fitsRequest).choose
  have hg := (bounded_request_growth b width fitsRequest).choose_spec.1
  have hstep := (bounded_request_growth b width fitsRequest).choose_spec.2
  let growth (p : PPTParam n) := budget.eval p.secParam * g p
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam)
      (encPPTParam n) encUnary := by fun_prop
  have hbudget := ((ComputableInPolyTime.unary_eval budget).comp hsec).polyBounded
  exact compWithGrowth a b cap fits growth (by unfold growth; growth_poly [hg, hbudget])
    (fun p q sa sb pos pos' out h =>
      runFrom_growth b p (cap.eval p.secParam) (g p) (fits p.secParam) (hstep p)
        pos pos' (hA _ _ q sa) sb out h)

/-- A polynomial bound on every encoded callee state yields a strict-QPT composition whenever
the middle replies have polynomial width. The caller is allowed all strict-QPT activations. -/
def DepQPTCertificate.compOfBoundedState (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (cap : Polynomial ℕ) (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap.eval κ)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (bounded : ∀ (p : PPTParam n) (s : (B p.secParam p.corrupted).State),
      ((b.codec p.secParam p.corrupted).enc s).length ≤ size p) :
    DepQPTCertificate (joined A B) iI iE li le :=
  compWithGrowth a b cap fits size hsize (fun p q sa sb pos pos' out h =>
    ⟨runFrom_support b p (cap.eval p.secParam) (fits p.secParam) pos pos'
       (((A p.secParam p.corrupted).handle q).run sa) sb out h,
     (bounded p out.2).trans (Nat.le_add_left _ _)⟩)

end
end Cslib.Crypto.Protocols.UC.Quantum
