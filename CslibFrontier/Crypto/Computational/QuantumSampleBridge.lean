/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSampleProgram
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output

/-! # From ordinary word-input quantum hardness to a read-only challenge

The simulation is pointwise in the challenge. The same closed test and the
same classical advice work in both experiments. All private quantum wires
start in the zero state. Reads can be adaptive and their number is unrestricted
apart from the reader's original efficiency certificate.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- On every sufficiently large zero-initialized device, a closed program and its
word lowering have the same output distribution. The threshold depends only on
the placement of the typed register. -/
private theorem runClosed_large {V α : Type} [Wires V] (pos : WirePos V)
    (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (helem : OracleComp.QueriesSatisfy IsElementaryReq prog) :
    ∃ b : ℕ, ∀ m, b ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit)
        (qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun i => i.elim) pos 0 prog)
        (basis fun _ => false)).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler V) prog
        (basis (fun _ => false) : DeviceState (Wires.card V) Unit Unit)).map Prod.fst := by
  let bound := Finset.univ.sup (fun i : Fin (Wires.card V) => pos (Wires.equiv.symm i) + 1)
  refine ⟨bound, fun m hm => ?_⟩
  have hpos (v : V) : pos v < m := by
    have h := Finset.le_sup (f := fun i : Fin (Wires.card V) =>
      pos (Wires.equiv.symm i) + 1) (Finset.mem_univ (Wires.equiv v))
    exact Nat.lt_of_succ_le (by simpa only [Equiv.symm_apply_apply] using h.trans hm)
  have h := runWith_qLowerWith_closed pos m hpos 0 prog helem
    (basis (fun _ => false) : DeviceState (Wires.card V) Unit Unit)
  rw [padState_zero] at h
  exact h

variable {ι : Type} {X Y : ℕ → Type}
    {enc : ∀ k, X k → List Bool} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {view : ∀ k, X k → Y k} {z : ℕ → List Bool}

/-- A read-only quantum test has exactly the law of an ordinary closed
quantum test on the encoded sample with polynomial classical advice.
No assumption on the sample distribution or its efficient samplability
is needed. The advice combines the view's advice and the reader's input. -/
theorem HasPolyTimeView.exists_closed_test (hv : HasPolyTimeView enc port view)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (T : ℕ → List Bool → PMF Bool) (advice : ℕ → List Bool),
      IsQPT encBool T ∧ PolynomiallyBounded (fun k => (advice k).length) ∧
      ∀ k x, readOnlyTest (D k) k (z k) (view k x) =
        T k (encProd encBits encBits (advice k, enc k x)) := by
  obtain ⟨A, code, a, f, ha, hf, hview⟩ := hv
  obtain ⟨pos, hp, helem, hzero⟩ := hD
  obtain ⟨T, hT, ht⟩ := exists_reader_program hf hp
  refine ⟨T, fun k => encProd code encBits (a k, z k), hT, ?_, ?_⟩
  · simp only [length_encProd, encBits, Function.Embedding.refl_apply]
    exact (((PolynomiallyBounded.const 2).mul ha).add (PolynomiallyBounded.const 1)).add hz
  intro k x
  let y := view k x
  let w := f (k, a k, enc k x)
  obtain ⟨b, hb⟩ := ht k (a k) (z k) (enc k x)
  obtain ⟨c, hc⟩ := runClosed_large (pos k) (eraseRead y (D k k (z k)))
    (queriesSatisfy_eraseRead y _ (helem k (z k)))
  have hi : (D k).init k (z k) = basis fun _ => false := hzero k (z k)
  rw [readOnlyTest_eq_runWith_eraseRead, hi, ← hc (max b c) (le_max_right _ _)]
  rw [qLowerWith_eraseRead (port.atParam k) (lend k) (pos k) y w (fun i => hview k i x)]
  exact hb _ (le_max_left _ _)

/-- Ordinary indistinguishability of encoded words suffices for every efficient
read-only test. Inlining the reader has no distinguishing-advantage loss. -/
theorem NonuniformQPTIndistinguishable.readOnly {p q : ∀ k, PMF (X k)}
    (h : NonuniformQPTIndistinguishable
      (fun k => (p k).map (enc k)) (fun k => (q k).map (enc k))) :
    NonuniformQuantumIndistinguishable enc p q := by
  intro ι Y port lend D hD z hz view hv
  obtain ⟨T, a, hT, ha, heq⟩ := hv.exists_closed_test hD hz
  have htest := h T hT a ha
  simpa only [PMF.bind_map, Function.comp_def, heq] using htest

end Cslib.Crypto
