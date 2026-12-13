/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Finite dispatch and exact dyadic sampling

## Main definitions

* `fixedFiniteStateCodec` uses unary ranks to encode a fixed finite state type.
* `AreDyadicDraws` requires every private draw to have a power-of-two sample space.

## Main results

* `computable_fixedDecode` realizes a fixed finite decoder by finite dispatch.
* `isPPTOn_fixedDyadic` samples a fixed dyadic program exactly using fair bits.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- A private query with index `n` draws from `Fin (n + 1)`. Its size must be a power of two. -/
@[expose] def IsDyadicDraw (n : ℕ) : Prop := ∃ b : ℕ, n + 1 = 2 ^ b

/-- Every private draw is dyadic. External calls are unrestricted by this predicate. -/
@[expose] def AreDyadicDraws {ι : Type} {S : ι → Type} {α : Type}
    (program : ProbOracleComp S α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim IsDyadicDraw (fun _ => True)) program

section Decode

variable {A T K : Type} {input : A ↪ List Bool} {keys : K ↪ List Bool} {output : T ↪ List Bool}

private def fixedDecode [DecidableEq K] (canonical : T → K) (fallback : T) :
    List T → K → T
  | [], _ => fallback
  | t :: ts, key => if key = canonical t then t else fixedDecode canonical fallback ts key

private theorem fixedDecode_roundTrip [DecidableEq K] {canonical : T → K}
    (hc : Function.Injective canonical) (fallback : T) (l : List T) (t : T) (ht : t ∈ l) :
    fixedDecode canonical fallback l (canonical t) = t := by
  induction l with
  | nil => simp at ht
  | cons x xs ih =>
    rcases List.mem_cons.mp ht with e | hm
    · subst x
      simp [fixedDecode]
    · by_cases e : t = x
      · subst x
        simp [fixedDecode]
      · rw [fixedDecode, ite_eq_right (fun h => e (hc h))]
        exact ih hm

private theorem fixedDecode_computable [DecidableEq K] (canonical : T → K) (fallback : T)
    (l : List T) :
    ComputableInPolyTime (fixedDecode canonical fallback l) keys output := by
  induction l with
  | nil => exact ComputableInPolyTime.const fallback
  | cons x xs ih =>
    have hc := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.id' (encIn := keys)) (ComputableInPolyTime.const (canonical x))
    simpa only [fixedDecode, decide_eq_true_eq] using hc.ite (ComputableInPolyTime.const x) ih

/-- Decode using a certified normalizer and a fixed finite table of canonical keys. -/
theorem computable_fixedDecode [Finite T] {canonical : T → K}
    {decode : A → T} {normalize : A → K} (hc : Function.Injective canonical)
    (hn : ComputableInPolyTime normalize input keys)
    (hround : ∀ x, canonical (decode x) = normalize x) :
    ComputableInPolyTime decode input output := by
  classical
  cases isEmpty_or_nonempty T with
  | inl hempty =>
    let : IsEmpty A := ⟨fun x => hempty.false (decode x)⟩
    exact ComputableInPolyTime.of_finite _
  | inr hnonempty =>
    let _ := Fintype.ofFinite T
    let fallback := Classical.choice hnonempty
    let table := (Finset.univ : Finset T).toList
    refine ((fixedDecode_computable (output := output) canonical fallback table).comp hn).of_enc_eq
      fun x => ?_
    change output (decode x) = output (fixedDecode canonical fallback table (normalize x))
    rw [← hround x, fixedDecode_roundTrip hc]
    simp [table]

/-- For fixed finite request types, an interface's request normalization certifies its total
decoder. -/
theorem computable_fixedDecodeQuery {ι : Type} {S : ι → Type} [Finite ι]
    (W : WordInterface S) :
    ComputableInPolyTime (fun x : W.Channel × List Bool => W.decodeQuery x.1 x.2)
      (encProd (encFinite W.Channel) encBits) (encFinite ι) := by
  refine computable_fixedDecode (canonical := fun q => (W.channel q, W.request q)) ?_
    ((ComputableInPolyTime.fst _ _).prod W.computable_requestNormalize) ?_
  · intro q q' h
    have hh := congrArg (fun p : W.Channel × List Bool => W.decodeQuery p.1 p.2) h
    simpa only [W.decodeQuery_request] using hh
  · intro x
    exact Prod.ext (W.request_decodeQuery x.1 x.2).1 (W.request_decodeQuery x.1 x.2).2

/-- For a fixed finite reply type, an interface's reply normalization certifies its total
decoder. -/
theorem computable_fixedDecodeReply {ι : Type} {S : ι → Type}
    (W : WordInterface S) (q : ι) [Finite (S q)] :
    ComputableInPolyTime (W.decodeReply q) encBits (encFinite (S q)) :=
  computable_fixedDecode (canonical := W.reply q) (W.reply q).injective
    (W.computable_replyNormalize.comp
      ((ComputableInPolyTime.const (W.channel q)).prod ComputableInPolyTime.id'))
    (W.reply_decodeReply q)

/-- A finite state codec represents states by their fixed unary ranks. -/
def fixedFiniteStateCodec (T : Type) [Finite T] [Nonempty T] : WordCodec T where
  enc := encFinite T
  decode := by
    letI := Fintype.ofFinite T
    exact fixedDecode (encFinite T) (Classical.choice inferInstance) (Finset.univ : Finset T).toList
  decode_enc t := by
    apply fixedDecode_roundTrip (encFinite T).injective
    simp

/-- The finite codec uses the same unary ranks as the standard finite encoding. -/
@[simp] theorem fixedFiniteStateCodec_enc (T : Type) [Finite T] [Nonempty T] :
    (fixedFiniteStateCodec T).enc = encFinite T := by
  unfold fixedFiniteStateCodec
  rfl

theorem computable_fixedFiniteStateDecode (T : Type) [Finite T] [Nonempty T] :
    ComputableInPolyTime (fixedFiniteStateCodec T).decode encBits (encFinite T) :=
  fixedDecode_computable _ _ _

end Decode

/-- Dispatch a fair-bit program on a fixed finite tag while retaining the original argument. -/
theorem isPPTOn_fixedDispatch {A B T : Type} [Finite T] {input : A ↪ List Bool}
    {output : B ↪ List Bool} {etag : T ↪ List Bool} {tag : A → T}
    {branch : T → A → ProbComp B} (ht : ComputableInPolyTime tag input etag)
    (hb : ∀ t, IsPPTOn input output (branch t)) :
    IsPPTOn input output (fun a => branch (tag a) a) :=
  (IsOraclePPTOn.finite_cases (Operation := Empty) ht (fun t => (hb t).isOraclePPTOn)).isPPTOn

section Sampling

open ComputableInPolyTime

/-- A fixed uniform draw of dyadic size has a bounded fair-bit implementation. -/
theorem isPPTOn_fixedDyadicDraw {A : Type} (input : A ↪ List Bool)
    (n : ℕ) (hn : IsDyadicDraw n) :
    IsPPTOn input (encFinite (Fin (n + 1))) (fun _ => ProbComp.unifFin n) := by
  obtain ⟨b, hb⟩ := hn
  let clip (x : ℕ) : Fin (n + 1) := ⟨min x n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hc : ComputableInPolyTime clip encNat (encFinEnum (Fin (n + 1))) :=
    (binary_min_unary' (const n) (id' (encIn := encNat))).of_enc_eq fun x => by
      simp [clip, min_comm]
  have hcast : ComputableInPolyTime (id : Fin (n + 1) → Fin (n + 1)) (encFinEnum _) (encFinite _) :=
    of_finite _
  have hbin : IsPPTOn encUnary encNat ProbComp.sampleBinaryNat :=
    isPPTOn_sampleBinaryNat
  apply ((hbin.preprocess (const (encIn := input) b)).map (hcast.comp hc)).congr
  intro x
  rw [ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, ProbComp.eval_unifFin, PMF.map_comp]
  let F : Fin (2 ^ b) ≃ Fin (n + 1) := finCongr hb.symm
  rw [← PMF.uniformOfFintype_map_equiv F]
  congr 1
  funext i
  apply Fin.ext
  apply Nat.min_eq_left
  apply Nat.le_of_lt_succ
  change i.val < n + 1
  rw [hb]
  exact i.isLt

/-- A fixed program assembled from dyadic draws admits a bounded fair-bit implementation. -/
theorem isPPTOn_fixedDyadic {A B : Type} (input : A ↪ List Bool) (output : B ↪ List Bool)
    (prog : ProbComp B) (h : OracleComp.QueriesSatisfy IsDyadicDraw prog) :
    IsPPTOn input output (fun _ => prog) := by
  induction prog using OracleComp.induction with
  | pure x => exact (const x).isPPTOn
  | query_bind n ks ih =>
    obtain ⟨hn, hs⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    have branch := (IsOraclePPTOn.finite_cases (Operation := Empty)
      (snd input (encFinite (Fin (n + 1)))) (fun b =>
        ((ih b (hs b)).preprocess (fst input (encFinite (Fin (n + 1))))).isOraclePPTOn))
    have hbind := ((isPPTOn_fixedDyadicDraw input n hn).isOraclePPTOn (Operation := Empty))
      |>.bind_with (second := fun _ b => ProbOracleComp.sample (ks b)) branch
    apply IsOraclePPTOn.isPPTOn
    simpa only [← ProbOracleComp.sample_bind, ProbComp.unifFin, PFunctor.FreeM.bind_eq_bind]
      using hbind

end Sampling

end Cslib.Crypto.Protocols.UC.Quantum
