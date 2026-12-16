/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSampleAdvice
public import CslibFrontier.Crypto.Computational.LWE.QuantumWord
import CslibFrontier.Tactic.RealizePPT

/-! # Decision LWE with one quantum advice state

The challenge is one augmented matrix in the ordinary row-major binary encoding.
The real sample contains a uniform public matrix, a fresh uniform secret and independent
errors. No oracle or state-preparation circuit is supplied. The comparison distribution
is uniform on the same matrices. This original interface leaves the dimensions and
noise law explicit and asserts no hardness for any particular parameter choices.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- Decision LWE at modulus `2 ^ w k` for uniform strict-QPT word programs with polynomial
classical and quantum advice. Both are fixed independently of the single challenge.
This assumption is novel to this library.
It extends `NonuniformQPTDecisionLWE` by permitting one arbitrary initial quantum state. -/
def QuantumAdviceDecisionLWE (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : Prop :=
  QuantumAdviceIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

variable {n m w : ℕ → ℕ} {noise : ∀ k, PMF (ZMod (2 ^ w k))}

/-- The zero-state word assumption follows by taking an empty advice register. -/
theorem QuantumAdviceDecisionLWE.nonuniform (h : QuantumAdviceDecisionLWE n m w noise) :
    NonuniformQPTDecisionLWE n m w noise :=
  QuantumAdviceIndistinguishable.nonuniform h

/-- Repeated reads of an efficiently computed view of one matrix preserve the decision
bound. The tester receives the same advice in both games. -/
theorem QuantumAdviceDecisionLWE.readOnly (h : QuantumAdviceDecisionLWE n m w noise)
    {ι : Type} {Y : ℕ → Type} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {a : QuantumAdvice} {z : ℕ → List Bool}
    {view : ∀ k, Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) → Y k}
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView (fun _ => Matrix.toBinary) port view) :
    Negligible fun k =>
      Game.advantage
        ((LWE.publicMatrixLaw (n k) (m k) (noise k)).bind fun x =>
          readOnlyTest (D k) k (z k) (view k x))
        ((PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))).bind
          fun x => readOnlyTest (D k) k (z k) (view k x)) :=
  QuantumAdviceIndistinguishable.readOnly (enc := fun _ => Matrix.toBinary)
    (p := fun k => LWE.publicMatrixLaw (n k) (m k) (noise k))
    (q := fun k => PMF.uniformOfFintype
      (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))) h hD hz hv

namespace LWE

/-- A unit request returns the entire public key word verbatim. -/
abbrev keyWordPort : DepWordInterface (fun _ (_ : Unit) => List Bool) :=
  DepWordInterface.const (WordInterface.net ⟨encUnit, .unit, encBits, .bits⟩)

-- A concrete admitted reader returns the first bit of the challenged key, defaulting
-- to false for a zero-length key. It carries an arbitrary advice state.
private example (a : QuantumAdvice) (lend : ∀ _ : ℕ, Unit → Empty ≃ Fin 0) :
    let reader : DepQEnvironmentOn (fun _ (_ : Unit) => Empty) (fun _ _ => List Bool) :=
      { Reg := fun k => Fin (a.width k)
        init := fun k _ => a.state k
        prog := fun k _ => (fun w : List Bool => w.headD false) <$>
          ProbOracleComp.query
            (spec := QPorts (Fin (a.width k)) (fun _ : Unit => Empty) (fun _ => List Bool))
            (.inr ⟨(), Function.Embedding.ofIsEmpty⟩) }
    reader.IsQPTWithAdvice (cardS := fun _ _ => 0) keyWordPort lend a := by
  intro reader
  refine ⟨fun _ => Fin.valEmbedding, ?_, ?_, fun _ _ _ _ _ => rfl⟩
  · have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have hq := IsOraclePPTOn.query_take
      (Sum.inr () : DeviceOperation ⊕ Unit)
      (ComputableInPolyTime.const (encProd encBits (encList encUnary) (encUnit (), []))) hb
    refine (hq.map (f := fun w => w.headD false) (by realize_ppt)).of_eq ?_
    intro e
    simp only [reader, qLowerWith_map, Functor.map_map]
    rfl
  · intro k z
    simp only [reader, OracleComp.queriesSatisfy_map_iff]
    exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial

/-- The identity view needs no preprocessing advice. -/
theorem hasPolyTimeView_keyWord (n m w : ℕ → ℕ) :
    HasPolyTimeView (fun k =>
      (Matrix.toBinary : Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) → List Bool))
      keyWordPort (fun _ => Matrix.toBinary) := by
  refine ⟨List Bool, encBits, fun _ => [], fun x => x.2.2, PolynomiallyBounded.const 0, ?_,
    fun _ _ _ => rfl⟩
  exact (ComputableInPolyTime.snd encBits encBits).comp
    (ComputableInPolyTime.snd encUnary (encProd encBits encBits))

variable {D : ℕ → QEnvironmentOn (fun _ (_ : Unit) => Empty) (fun _ => List Bool)}
    {lend : ∀ _ : ℕ, Unit → Empty ≃ Fin 0} {a : QuantumAdvice} {z : ℕ → List Bool}

/-- A read-only public-key test runs as a single closed program on ordinary input.
All matrices of the declared dimensions share one wire and query schedule, including
the advice width and framing cost. No assumption on LWE is needed for this equality. -/
theorem exists_closed_key_test
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice
      (cardS := fun _ _ => 0) keyWordPort lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hlen : PolynomiallyBounded (fun k => m k * (n k + 1) * w k)) :
    ∃ (prog : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) Bool)
      (aux : ℕ → List Bool) (wires calls : ℕ → ℕ), IsOraclePPT encBool prog ∧
      PolynomiallyBounded (fun k => (aux k).length) ∧
      PolynomiallyBounded wires ∧ PolynomiallyBounded calls ∧
      ∀ k (key : Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k))),
        let input := encProd encBits encBits (aux k, Matrix.toBinary key)
        (prog k input).IsQueryBounded (calls k) ∧
        ((prog k input).QueriesSatisfy fun req => req.2.length ≤ calls k) ∧
        ∃ hw : a.width k ≤ wires k,
          (ProbOracleComp.runWith (deviceOracle (wires k) Unit) (prog k input)
            (a.extend k (wires k) hw)).map Prod.fst =
            readOnlyTest (D k) k (z k) (Matrix.toBinary key) := by
  obtain ⟨T, aux, hT, haux, heq⟩ :=
    (hasPolyTimeView_keyWord n m w).exists_advised_closed_test hD hz
  obtain ⟨prog, wires, calls, hp, hw, hc, hr⟩ := hT.paired_resources haux hlen
  refine ⟨prog, aux, wires, calls, hp, haux, hw, hc, fun k key => ?_⟩
  obtain ⟨hq, hlen, hs, hout⟩ := hr k (Matrix.toBinary key) (Matrix.length_toBinary key)
  exact ⟨hq, hlen, hs, hout.trans (heq k key).symm⟩

/-- Switching the one public key from an LWE sample to a uniform matrix is negligible
for the advised reader, with no additional reduction error. -/
theorem _root_.Cslib.Crypto.QuantumAdviceDecisionLWE.key_test_negligible
    (h : QuantumAdviceDecisionLWE n m w noise)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice
      (cardS := fun _ _ => 0) keyWordPort lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    Negligible fun k =>
      Game.advantage
        ((publicMatrixLaw (n k) (m k) (noise k)).bind fun key =>
          readOnlyTest (D k) k (z k) (Matrix.toBinary key))
        ((PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))).bind
          fun key => readOnlyTest (D k) k (z k) (Matrix.toBinary key)) :=
  h.readOnly hD hz (hasPolyTimeView_keyWord n m w)

end LWE

end Cslib.Crypto
