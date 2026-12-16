/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Input
import Mathlib.Data.List.GetD

/-!
# Clean XOR evaluation of Boolean circuits

Place the input first, reserve a workspace for the Boolean gates and a zero wire,
and put the answer register last. The forward computation and its inverse share
the same workspace. Each declared output contributes one CNOT between them.

## Main results

* `Cslib.Quantum.CleanXor.xorCodes_correct` proves clean XOR for every Boolean circuit.
* `Cslib.Quantum.CleanXor.Implements.coherent` lifts this identity to arbitrary joint
  amplitudes of the input, answer and reference registers.

See `CleanXor.Uniform` for the polynomial-time compiler and `CleanXor.Resources`
for the gate and encoding bounds.
-/

public section

namespace Cslib.Quantum.CleanXor

open Circuits.Boolean GateCode Reversible

/-- An input and an arbitrary answer, separated by `s` clean work qubits. -/
@[expose] def frame {n m : ℕ} (s : ℕ) (x : Fin n → Bool) (y : Fin m → Bool) :
    Fin (n + s + m) → Bool :=
  Fin.append (Fin.append x (fun _ : Fin s => false)) y

/-- A clean implementation preserves the input, XORs into the answer and restores the workspace.
The classical gate condition rules out input-dependent phases on superpositions. -/
@[expose] def Implements {n m : ℕ} (s : ℕ) (gs : List GateCode)
    (f : (Fin n → Bool) → Fin m → Bool) : Prop :=
  IsClassical (n + s + m) gs ∧ ∀ (x : Fin n → Bool) (y : Fin m → Bool),
    classicalRun gs (frame s x y) = frame s x (fun j => y j ^^ f x j)

/-- The answer register starts immediately after the compiler's zero wire. -/
abbrev copyCodes (z : ℕ) (os : List ℕ) := outputCopyCodes z (z + 1) os

/-- One qubit per Boolean gate and the zero wire. -/
@[expose] def scratch (c : List (Op × List ℕ) × List ℕ) : ℕ := c.1.length + 1

/-- Compute all wires once, copy the requested outputs, and uncompute in reverse order. -/
@[expose] def xorCodes (n : ℕ) (c : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let z := n + c.1.length
  let gs := codes n z c.1
  gs ++ copyCodes z c.2 ++ gs.reverse

/-- The copy stage preserves each wire outside the target block. -/
private theorem readBit_classicalRun_copyCodes_of_outside {W z : ℕ} {os : List ℕ} (X : Fin W → Bool)
    {p : ℕ} (hp : p ≤ z ∨ z + 1 + os.length ≤ p) :
    readBit (classicalRun (copyCodes z os) X) p = readBit X p := by
  refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hg
  have hi := (List.mem_zipIdx hentry).2.1
  change z + 1 + entry.2 ≠ p
  omega

private theorem frame_eq_glue {n m : ℕ} (s : ℕ) (x : Fin n → Bool) (y : Fin m → Bool) :
    frame s x y =
      glue (Fin.natAddEmb (n + s)) y (inputState (n + s + m) (List.ofFn x)) := by
  funext q
  refine Fin.addCases (m := n + s) (n := m) (fun j => ?_) (fun j => ?_) q
  · have hoff (i : Fin m) : Fin.natAddEmb (n + s) i ≠ Fin.castAdd m j := by
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at he
      have := j.isLt
      omega
    rw [frame, Fin.append_left, glue_of_not _ _ _ hoff]
    refine Fin.addCases (m := n) (n := s) (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      change x i = (List.ofFn x).getD i.val false
      simp [List.getD_eq_getElem?_getD]
    · rw [Fin.append_right]
      change false = (List.ofFn x).getD (n + i.val) false
      rw [List.getD_eq_default _ _ (by simp)]
  · rw [frame, Fin.append_right, ← Fin.natAddEmb_apply, glue_apply_emb]

/-- Compilation computes the circuit, XORs its value into the output register, and restores
the input and the zero-initialized scratch register. -/
theorem xorCodes_correct {n m : ℕ} (C : Circuits.Circuit signature n m) :
    Implements (scratch C.code) (xorCodes n C.code) (C.eval interpretation) := by
  let z := n + C.code.1.length
  let a := n + scratch C.code
  let gs := codes n z C.code.1
  let cs := copyCodes z C.code.2
  have ha : a = z + 1 := (Nat.add_assoc ..).symm
  have houtLen : C.code.2.length = m := by simp [Circuits.Circuit.code]
  have hcopyWidth : z + 1 + C.code.2.length ≤ a + m := by omega
  have hgs : IsClassical (a + m) gs := isClassical_codes le_rfl (by omega)
  have hcs : IsClassical (a + m) cs := isClassical_outputCopyCodes (Nat.lt_succ_self _) hcopyWidth
  unfold Implements
  constructor
  · change IsClassical (a + m) (gs ++ cs ++ gs.reverse)
    simp [IsClassical.append, hgs, hcs, hgs.reverse]
  intro x y
  let e : Fin m ↪ Fin (a + m) := Fin.natAddEmb a
  let X₀ := inputState (a + m) (List.ofFn x)
  let X := classicalRun gs X₀
  -- The evaluator fits before the copied-output block and does not read that block.
  have hgs₀ : IsClassical a gs := isClassical_codes le_rfl (by omega)
  have hwires (g : GateCode) (hg : g ∈ gs) (p : ℕ) (hp : p ∈ target g :: controls g) :
      p < a := by
    obtain ⟨b, t, controls⟩ := g
    obtain ⟨hb, h⟩ := hgs₀ _ hg
    change b = false at hb
    subst b
    exact h.2.2 p hp
  have he (j : Fin m) : (e j : ℕ) = z + 1 + j.val := by
    simp only [e, Fin.natAddEmb_apply, Fin.val_natAdd, ha]
  have hcompute (o : Fin m → Bool) :
      classicalRun gs (frame (scratch C.code) x o) = glue e o X := by
    rw [frame_eq_glue]
    refine classicalRun_glue e (fun g hg j => ?_) (fun g hg j hj => ?_) o X₀
    · have ht := hwires g hg (target g) (List.mem_cons_self ..)
      rw [he]
      omega
    · have ht := hwires g hg (e j) (List.mem_cons_of_mem _ hj)
      rw [he] at ht
      omega
  have hx : (List.ofFn x).length = n := List.length_ofFn
  have hn : n ≤ a + m := by dsimp only [a, scratch]; omega
  have hX (p : ℕ) :
      readBit X p = (Circuits.evalCode interpretation false (List.ofFn x) C.code.1).getD p false :=
    readBit_classicalRun_codes (gates := C.code.1) (z := z) le_rfl (by omega) hx
      (readBit_inputState (by rw [hx]; exact hn)) p
  have hsource (j : Fin m) :
      readBit (glue e y X) (outQubit z (C.code.2.getD j.val 0)) =
        C.eval interpretation x j := by
    have hget : C.code.2.getD j.val 0 = (C.outputs j).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD]
    have hlt : (C.outputs j).toNat < z := by
      dsimp only [z]
      rw [Circuits.Circuit.length_code_fst]
      exact (C.outputs j).toNat_lt
    rw [hget, outQubit, min_eq_right hlt.le, readBit_glue_of_forall_ne e y X (fun i => by
      rw [he]
      omega), hX, Circuits.Circuit.eval_eq_evalOutput]
    rfl
  let o : Fin m → Bool := fun j => y j ^^ C.eval interpretation x j
  have hcopy : classicalRun cs (glue e y X) = glue e o X := by
    funext q
    refine Fin.addCases (m := a) (n := m) (fun j => ?_) (fun j => ?_) q
    · let p := Fin.castAdd m j
      have hp : p.val ≤ z := by
        change j.val ≤ z
        have := j.isLt
        omega
      have hoff (i : Fin m) : (e i : ℕ) ≠ p.val := by rw [he]; omega
      change classicalRun cs (glue e y X) p = glue e o X p
      rw [← readBit_fin (classicalRun cs (glue e y X)) p,
        ← readBit_fin (glue e o X) p, readBit_classicalRun_copyCodes_of_outside
          (glue e y X) (Or.inl hp), readBit_glue_of_forall_ne e y X hoff,
        readBit_glue_of_forall_ne e o X hoff]
    · have hj : j.val < C.code.2.length := by rw [houtLen]; exact j.isLt
      change classicalRun cs (glue e y X) (e j) = glue e o X (e j)
      rw [glue_apply_emb, ← readBit_fin (classicalRun cs (glue e y X)) (e j), he j,
        readBit_classicalRun_outputCopyCodes_xor (Nat.lt_succ_self _) hcopyWidth
          (glue e y X) hj, ← he j,
        readBit_fin, glue_apply_emb, hsource]
  change classicalRun (gs ++ cs ++ gs.reverse) (frame (scratch C.code) x y) =
    frame (scratch C.code) x o
  rw [classicalRun_append, classicalRun_append, hcompute, hcopy,
    ← hcompute o, ← classicalUnrun_eq_classicalRun_reverse, classicalUnrun_classicalRun hgs]

private theorem glue_castAddEmb_append {w r : ℕ} (a b : Fin w → Bool) (z : Fin r → Bool) :
    glue (Fin.castAddEmb r) a (Fin.append b z) = Fin.append a z := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (glue_apply_emb (Fin.castAddEmb r) a (Fin.append b z) i).trans
      (Fin.append_left a z i).symm
  · rw [glue_of_not _ _ _ (fun k hk => by
      have he := congrArg Fin.val hk
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at he
      omega), Fin.append_right, Fin.append_right]

/-- The circuit XORs `f x` into the answer of every clean basis component, including when the
input and answer are entangled with an arbitrary reference register. -/
theorem Implements.coherent {n m s r : ℕ} {gs : List GateCode}
    {f : (Fin n → Bool) → Fin m → Bool} (h : Implements s gs f)
    (a : (Fin n → Bool) → (Fin m → Bool) → (Fin r → Bool) → ℂ) :
    ((Circuit.ofCodes (n + s + m) gs).mapWires (Fin.castAddEmb r)).eval
      (∑ x, ∑ y, ∑ z, a x y z • ket (Fin.append (frame s x y) z)) =
    ∑ x, ∑ y, ∑ z, a x y z • ket (Fin.append (frame s x (fun j => y j ^^ f x j)) z) := by
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => congrArg (a x y z • ·) ?_
  let e : Fin (n + s + m) ↪ Fin (n + s + m + r) := Fin.castAddEmb r
  let bz := Fin.append (frame s x y) z
  calc
    _ = ((Circuit.ofCodes (n + s + m) gs).mapWires e).eval
          (embedState e bz (ket (frame s x y))) := by
      rw [embedState_ket, glue_castAddEmb_append]
    _ = embedState e bz (ket (frame s x (fun j => y j ^^ f x j))) := by
      rw [Circuit.eval_mapWires_embedState, Circuit.eval_ofCodes_ket h.1, h.2 x y]
    _ = _ := by rw [embedState_ket, glue_castAddEmb_append]

end Cslib.Quantum.CleanXor
