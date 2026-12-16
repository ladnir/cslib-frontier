/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.CleanXor
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Uniform clean XOR oracles

A public parameter determines the input and answer widths. The code generator receives
only that parameter. The input and the initial answer may both be quantum registers.

## Main results

* `Cslib.Quantum.CleanXor.exists_family` compiles a classical word algorithm with
  the prescribed input and output types.
* `Cslib.Quantum.CleanXor.exists_family_getD` also accepts variable-length output
  by truncating or zero-padding to the requested answer width.
* `Cslib.Quantum.CleanXor.Family.coherent` gives exact action on a joint quantum state.
* `Cslib.Quantum.CleanXor.Family.bounds` bounds the generated register and gate counts.

The construction uses `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`
to produce a Boolean circuit. The reversible stage then computes, copies and reverses
that circuit. Its cost is measured relative to the Boolean circuit produced here.
-/

@[expose] public section

namespace Cslib.Quantum.CleanXor

open Circuits Circuits.Boolean Reversible Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}
  {c : α → List (Op × List ℕ) × List ℕ}

/-- The workspace width is computable in unary from the Boolean code. -/
theorem computableInPolyTime_scratch (hc : ComputableInPolyTime c enc encCode) :
    ComputableInPolyTime (fun a => scratch (c a)) enc encUnary := by
  fun_prop [scratch]

/-- Compilation is uniform in the input arity and the entire multi-output circuit code. -/
theorem computableInPolyTime_xorCodes (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime c enc encCode) :
    ComputableInPolyTime (fun a => xorCodes (n a) (c a)) enc (encList encGateCode) := by
  have hz : ComputableInPolyTime (fun a => n a + (c a).1.length) enc encUnary := by fun_prop
  have hforward := computableInPolyTime_codes hn hz (gates := fun a => (c a).1) hc.fst'
  have hcopy := computableInPolyTime_outputCopyCodes hz
    (computableInPolyTime_samplerOutputStart hn hc) (outputs := fun a => (c a).2) hc.snd'
  have hrev := (ComputableInPolyTime.listReverse encGateCode).comp hforward
  have append := ComputableInPolyTime.listAppend encGateCode
  exact append.comp ((append.comp (hforward.prod hcopy)).prod hrev)

/-- One polynomial-time generator for a clean oracle family. All widths are unary.
The `correct` field implies exact coherence by `Implements.coherent`. -/
structure Family {α : Type} (enc : α ↪ List Bool) (n m : α → ℕ)
    (f : (a : α) → (Fin (n a) → Bool) → Fin (m a) → Bool) where
  work : α → ℕ
  gates : α → List GateCode
  input_poly : ComputableInPolyTime n enc encUnary
  output_poly : ComputableInPolyTime m enc encUnary
  work_poly : ComputableInPolyTime work enc encUnary
  gates_poly : ComputableInPolyTime gates enc (encList encGateCode)
  correct : ∀ a, Implements (work a) (gates a) (f a)

variable {f : (a : α) → (Fin (n a) → Bool) → Fin (m a) → Bool}

/-- Polynomial bounds on the entire register and on the number of gates, in terms
of the length of the public parameter. -/
theorem Family.bounds (D : Family enc n m f) :
    ∃ p q : Polynomial ℕ, ∀ a,
      n a + D.work a + m a ≤ p.eval (enc a).length ∧
      (D.gates a).length ≤ q.eval (enc a).length := by
  have hw : ComputableInPolyTime (fun a => n a + D.work a + m a) enc encUnary := by
    have := D.input_poly
    have := D.work_poly
    have := D.output_poly
    fun_prop
  have hg := (ComputableInPolyTime.length_list encGateCode).comp D.gates_poly
  obtain ⟨p, hp⟩ := hw.polyBounded.exists_polynomial
  obtain ⟨q, hq⟩ := hg.polyBounded.exists_polynomial
  exact ⟨p, q, fun a => ⟨hp a, hq a⟩⟩

/-- The generated oracle acts coherently even when both registers are entangled
with a reference. The scratch block is clean again in every output component. -/
theorem Family.coherent (D : Family enc n m f) (a : α) {r : ℕ}
    (v : (Fin (n a) → Bool) → (Fin (m a) → Bool) → (Fin r → Bool) → ℂ) :
    ((Quantum.Circuit.ofCodes (n a + D.work a + m a) (D.gates a)).mapWires
      (Fin.castAddEmb r)).eval
      (∑ x, ∑ y, ∑ z, v x y z • ket (Fin.append (frame (D.work a) x y) z)) =
    ∑ x, ∑ y, ∑ z, v x y z •
      ket (Fin.append (frame (D.work a) x (fun j => y j ^^ f a x j)) z) :=
  (D.correct a).coherent v

variable {F : α × List Bool → List Bool}

/-- Compile a word algorithm with arbitrary output length. Read its first `m a` bits,
taking missing bits to be zero, just as in the Boolean circuit compiler. -/
theorem exists_family_getD (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    Nonempty (Family enc n m (fun a x j => (F (a, List.ofFn x)).getD j.val false)) := by
  obtain ⟨C, hcode, heval⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily hn hm hF
  refine ⟨fun a => scratch (C a).code, fun a => xorCodes (n a) (C a).code, hn, hm,
    computableInPolyTime_scratch hcode, computableInPolyTime_xorCodes hn hcode, ?_⟩
  intro a
  simpa only [show (C a).eval interpretation =
    fun x j => (F (a, List.ofFn x)).getD j.val false from funext fun x => funext (heval a x)]
    using xorCodes_correct (C a)

/-- Compile an efficient classical word algorithm to a clean coherent XOR oracle.
The classical specification is required only at the declared input widths. All answer
bits are generated together. There is no relation required between the two widths. -/
theorem exists_family (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits)
    (hspec : ∀ a x, F (a, List.ofFn x) = List.ofFn (f a x)) :
    Nonempty (Family enc n m f) := by
  have heq : (fun a (x : Fin (n a) → Bool) (j : Fin (m a)) =>
      (F (a, List.ofFn x)).getD j.val false) = f := by
    funext a x j
    rw [hspec, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact heq ▸ exists_family_getD hn hm hF

end Cslib.Quantum.CleanXor
