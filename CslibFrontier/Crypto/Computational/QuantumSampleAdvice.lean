/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSampleBridge
-- Reuse the reader simulation and word-program construction with a different initial state.
import all CslibFrontier.Crypto.Computational.QuantumSampleBridge
import all CslibFrontier.Crypto.Computational.QuantumWord
import CslibFrontier.Crypto.Computational.QuantumSampleElimination
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceOutput

/-! # Eliminating a read-only classical challenge with quantum advice

A single strict device program receives the framed classical auxiliary word and the
encoded challenge. It answers all reads of the same challenge by classical computation.
The advice register is already present on the device, and evolves throughout the run.
The construction needs neither a preparation procedure nor a second copy of the advice.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- Ordinary closed word tests with polynomial quantum and classical advice fixed
independently of the challenge. The strict program is uniform over all input words.
For polynomial work in the security parameter, the challenge length must also be
polynomial in that parameter. -/
def QuantumAdviceIndistinguishable (p q : ℕ → PMF (List Bool)) : Prop :=
  ∀ (a : QuantumAdvice) (T : ℕ → List Bool → Game), IsQPTWithAdvice a encBool T →
    Game.WithClassicalAdvice p q T

/-- Empty advice recovers the existing closed word tests. -/
theorem QuantumAdviceIndistinguishable.nonuniform {p q : ℕ → PMF (List Bool)}
    (h : QuantumAdviceIndistinguishable p q) : NonuniformQPTIndistinguishable p q :=
  fun T hT => h .empty T (isQPTWithAdvice_empty_iff.mpr hT)

/-- On words of a fixed polynomial length, one polynomial wire budget and one polynomial
device-call budget cover all challenges. The input combines a framed auxiliary word
and the challenge. The call budget bounds every request length as well. -/
theorem Protocols.UC.Quantum.IsQPTWithAdvice.paired_resources
    {T : ℕ → List Bool → Game} {a : QuantumAdvice}
    (h : IsQPTWithAdvice a encBool T) {aux : ℕ → List Bool} {len : ℕ → ℕ}
    (haux : PolynomiallyBounded (fun k => (aux k).length)) (hlen : PolynomiallyBounded len) :
    ∃ (prog : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) Bool)
      (wires calls : ℕ → ℕ), IsOraclePPT encBool prog ∧
      PolynomiallyBounded wires ∧ PolynomiallyBounded calls ∧
      ∀ k u, List.length u = len k →
        let input := encProd encBits encBits (aux k, u)
        (prog k input).IsQueryBounded (calls k) ∧
        ((prog k input).QueriesSatisfy fun req => req.2.length ≤ calls k) ∧
        ∃ hw : a.width k ≤ wires k,
          (ProbOracleComp.runWith (deviceOracle (wires k) Unit) (prog k input)
            (a.extend k (wires k) hw)).map Prod.fst = T k input := by
  obtain ⟨prog, p, hp, heq⟩ := h
  obtain ⟨c, d, hc⟩ := hp.query_bounds
  let total (k : ℕ) := k + (2 * (aux k).length + 1 + len k)
  have ht : PolynomiallyBounded total :=
    PolynomiallyBounded.id.add
      ((((PolynomiallyBounded.const 2).mul haux).add (PolynomiallyBounded.const 1)).add hlen)
  let wires (k : ℕ) := a.width k + p.eval (total k)
  let calls (k : ℕ) := c * (total k + 2) ^ d
  refine ⟨prog, wires, calls, hp, a.poly.add ((PolynomiallyBounded.polynomial_eval p).comp ht),
    (PolynomiallyBounded.const c).mul ((ht.add (PolynomiallyBounded.const 2)).pow d), ?_⟩
  intro k u hu
  let input := encProd encBits encBits (aux k, u)
  have hi : k + input.length = total k := by
    simp only [input, length_encProd, encBits_apply, hu, total]
  have hcall := hc k input
  rw [hi] at hcall
  have hsize : a.width k + p.eval (k + input.length) ≤ wires k := by
    rw [hi]
  exact ⟨hcall.1, hcall.2, _, heq k input (wires k) hsize⟩

variable {ι : Type} {X Y : ℕ → Type}
    {enc : ∀ k, X k → List Bool} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {view : ∀ k, X k → Y k} {z : ℕ → List Bool} {a : QuantumAdvice}

/-- Compile a read-only test into one uniform device program, pointwise on the
classical challenge. The closed test starts on the reader's same quantum advice.
Its classical advice combines the view's advice code and the reader's input.
The statement does not require either challenge distribution to be samplable. -/
theorem HasPolyTimeView.exists_advised_closed_test (hv : HasPolyTimeView enc port view)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (T : ℕ → List Bool → Game) (aux : ℕ → List Bool),
      IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (aux k).length) ∧
      ∀ k x, readOnlyTest (D k) k (z k) (view k x) =
        T k (encProd encBits encBits (aux k, enc k x)) := by
  obtain ⟨A, code, advice, f, ha, hf, hview⟩ := hv
  obtain ⟨pos, hp, helem, hinit⟩ := hD
  let input := encProd encUnary (encProd (encProd code encBits) encBits)
  have u := ComputableInPolyTime.id' (encIn := input)
  have hword := hf.comp (u.fst'.prod (u.snd'.fst'.fst'.prod u.snd'.snd'))
  have hs := isOraclePPTOn_answerWord hp u.fst' u.snd'.fst'.snd' hword
  obtain ⟨prog, hprog, heq⟩ := exists_word_program hs
  obtain ⟨p, hp⟩ := exists_advised_output hprog
  obtain ⟨T, ht⟩ := hp a
  refine ⟨T, fun k => encProd code encBits (advice k, z k), ⟨prog, p, hprog, ht⟩, ?_, ?_⟩
  · simp only [length_encProd, encBits_apply]
    exact (((PolynomiallyBounded.const 2).mul ha).add (PolynomiallyBounded.const 1)).add hz
  intro k x
  let aux := encProd code encBits (advice k, z k)
  let word := encProd encBits encBits (aux, enc k x)
  let y := view k x
  let w := f (k, advice k, enc k x)
  obtain ⟨m, hm, h⟩ := (hinit k (z k)).exists_closed_run (eraseRead y (D k k (z k)))
    (queriesSatisfy_eraseRead y _ (helem k (z k))) (p.eval (k + word.length))
  rw [qLowerWith_eraseRead (port.atParam k) (lend k) (pos k) y w
    (fun i => hview k i x)] at h
  rw [readOnlyTest_eq_runWith_eraseRead, ← ht k word m hm]
  have he := heq k ((advice k, z k), enc k x) _ (deviceOracle m Unit)
    (a.extend k m ((Nat.le_add_right _ _).trans hm))
  exact h.symm.trans (congrArg (PMF.map Prod.fst) he.symm)

/-- Substituting an efficiently prepared view of the same sample incurs no additional
distinguishing loss. Both experiments use the very same test and advice state. -/
theorem QuantumAdviceIndistinguishable.readOnly {p q : ∀ k, PMF (X k)}
    (h : QuantumAdviceIndistinguishable
      (fun k => (p k).map (enc k)) (fun k => (q k).map (enc k)))
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView enc port view) :
    Negligible fun k =>
      Game.advantage ((p k).bind fun x => readOnlyTest (D k) k (z k) (view k x))
        ((q k).bind fun x => readOnlyTest (D k) k (z k) (view k x)) := by
  obtain ⟨T, aux, hT, haux, heq⟩ := hv.exists_advised_closed_test hD hz
  simpa only [PMF.bind_map, Function.comp_def, heq] using h a T hT aux haux

end Cslib.Crypto
