/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
public import CslibFrontier.Crypto.Negligible.Dyadic
-- The placement proof uses padState, posEquiv, relabelState_density and embedMatrix_mul.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import all CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
-- The empty-advice case uses the zero padding lemma padState_zero.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output

/-! # Quantum advice on a closed device

A single state on polynomially many wires is fixed before reading the classical word.
Every additional wire starts in the zero state. The same uniform word program acts on
the resulting register on all inputs, including malformed words.

The placement lemmas let a reader use sparse wire numbers. Its initial state, with the
unused positions filled by zeros, serves as advice without any preparation algorithm.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

section Padding

variable {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]

private def placedBits (pos : WirePos V) (m : ℕ) (x : Fin (Wires.card V) → Bool)
    (i : Fin m) : Bool :=
  Function.extend pos (x ∘ Wires.equiv) (fun _ => false) i.val

private theorem padState_density (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (padState pos m hm s).density =
      densityConj (embedMatrix (Prod.map (placedBits pos m) (id : Ref → Ref))) s.density := by
  let _ := padWires pos m
  let e := posEquiv (padEquiv pos m hm)
  have hbits (x : Fin (Wires.card V) → Bool) :
      placedBits pos m x ∘ e = zeroIndex (Wires.card (PadWire pos m)) x := by
    funext i
    obtain ⟨v, rfl⟩ := (Wires.equiv (W := V ⊕ PadWire pos m)).surjective i
    unfold e
    rw [Function.comp_apply, posEquiv_apply]
    rcases v with v | ⟨j, hj⟩
    · change Function.extend pos (x ∘ Wires.equiv) (fun _ => false) (pos v) =
        Fin.append x (fun _ => false) (Fin.castAdd _ (Wires.equiv v))
      rw [pos.injective.extend_apply, Fin.append_left]
      rfl
    · change Function.extend pos (x ∘ Wires.equiv) (fun _ => false) j.val =
        Fin.append x (fun _ => false) (Fin.natAdd _ (Wires.equiv (⟨j, hj⟩ : PadWire pos m)))
      rw [Function.extend_apply' _ _ _ hj, Fin.append_right]
  have hmatrix : embedMatrix (Prod.map (placedBits pos m) (id : Ref → Ref)) =
      (embedMatrix (Prod.map (zeroIndex (Wires.card (PadWire pos m))) (id : Ref → Ref))).submatrix
        (bitsEquiv e Ref) id := by
    ext ⟨y, r⟩ ⟨x, r'⟩
    have hb : (zeroIndex (Wires.card (PadWire pos m)) x, r') =
        bitsEquiv e Ref (placedBits pos m x, r') := by
      rw [bitsEquiv_apply, hbits]
    simp only [embedMatrix, Matrix.submatrix_apply, Prod.map_apply, id, hb, Equiv.apply_eq_iff_eq]
  rw [hmatrix, densityConj_submatrix_left]
  rfl

/-- Padding a register into a larger device preserves the previously placed state
and appends only fresh wires, even when the register is entangled with a reference. -/
theorem zeroExtend_padState (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (s : DeviceState (Wires.card V) Ref Unit) (b : ℕ) :
    zeroExtend (padState pos m hm s) b =
      padState pos (m + b) (fun v => (hm v).trans_le (Nat.le_add_right _ _)) s := by
  have hbits (x : Fin (Wires.card V) → Bool) :
      zeroIndex b (placedBits pos m x) = placedBits pos (m + b) x := by
    funext i
    induction i using Fin.addCases with
    | left j => exact Fin.append_left (placedBits pos m x) (fun _ => false) j
    | right j =>
      have h : ¬∃ v, pos v = m + j.val := fun ⟨v, hv⟩ =>
        (hm v).not_ge (hv.symm ▸ Nat.le_add_right _ _)
      rw [zeroIndex, Fin.append_right, placedBits, Fin.val_natAdd, Function.extend_apply' _ _ _ h]
  apply DeviceState.ext
  · change densityConj (embedMatrix (Prod.map (zeroIndex b) (id : Ref → Ref)))
      (padState pos m hm s).density = _
    rw [padState_density, padState_density, ← densityConj_mul, embedMatrix_mul]
    have heq : Prod.map (zeroIndex b) (id : Ref → Ref) ∘ Prod.map (placedBits pos m) id =
        Prod.map (placedBits pos (m + b)) id := by
      funext ⟨x, r⟩
      exact Prod.ext (hbits x) rfl
    rw [heq]
  · rfl

/-- Placing the wires in their original order on a larger device is zero extension. -/
theorem padState_val (a b : ℕ) (s : DeviceState a Ref Unit) :
    padState (V := Fin a) Fin.valEmbedding (a + b)
      (fun j => j.isLt.trans_le (Nat.le_add_right _ _)) s = zeroExtend s b := by
  have hbits : placedBits (V := Fin a) Fin.valEmbedding (a + b) = zeroIndex (a := a) b := by
    funext x i
    induction i using Fin.addCases with
    | left j =>
      rw [zeroIndex, Fin.append_left]
      exact Fin.valEmbedding.injective.extend_apply _ _ j
    | right j =>
      have h : ¬∃ v : Fin a, Fin.valEmbedding v = a + j.val := fun ⟨v, hv⟩ =>
        v.isLt.not_ge (show a ≤ Fin.valEmbedding v from hv.symm ▸ Nat.le_add_right _ _)
      rw [zeroIndex, Fin.append_right, placedBits, Fin.val_natAdd, Function.extend_apply' _ _ _ h]
  apply DeviceState.ext
  · erw [padState_density (V := Fin a), hbits]
    rfl
  · rfl

end Padding

/-- An arbitrary, possibly mixed state fixed by the security parameter.
No preparation procedure or extra copy is supplied to the word program. -/
structure QuantumAdvice where
  /-- Number of advice wires. -/
  width : ℕ → ℕ
  /-- A single polynomial bounds the entire width schedule. -/
  poly : PolynomiallyBounded width
  /-- The initial state, independent of the challenge. -/
  state : ∀ k, DeviceState (width k) Unit Unit

namespace QuantumAdvice

/-- No advice wires. -/
def empty : QuantumAdvice where
  width := fun _ => 0
  poly := PolynomiallyBounded.const 0
  state := fun _ => basis fun _ => false

/-- Place the one advice register first, with zero work wires in the remaining positions. -/
def extend (a : QuantumAdvice) (k m : ℕ) (h : a.width k ≤ m) : DeviceState m Unit Unit :=
  padState (V := Fin (a.width k)) Fin.valEmbedding m (fun j => j.isLt.trans_le h) (a.state k)

/-- A larger device adds only zero work wires. -/
theorem extend_add (a : QuantumAdvice) (k m : ℕ) (h : a.width k ≤ m) (b : ℕ) :
    a.extend k (m + b) (h.trans (Nat.le_add_right _ _)) = zeroExtend (a.extend k m h) b :=
  (zeroExtend_padState _ _ _ _ _).symm

@[simp] theorem empty_extend (k m : ℕ) (h : empty.width k ≤ m) :
    empty.extend k m h = basis fun _ => false :=
  padState_zero _ _ _

/-- A typed initial state represents this very advice in the lowering's wire layout.
The equality involves only states, independently of all programs and observations. -/
def Placed (a : QuantumAdvice) (k : ℕ) {V : Type} [Wires V] (pos : WirePos V)
    (s : DeviceState (Wires.card V) Unit Unit) : Prop :=
  ∀ m (hm : ∀ v, pos v < m) (hw : a.width k ≤ m), padState pos m hm s = a.extend k m hw

/-- Compare a closed native run with its lowering on any sufficiently large device.
The threshold need only exist for the proof. The uniform program's polynomial address
bound controls its actual register size. -/
theorem Placed.exists_closed_run {V β : Type} [Wires V] {k : ℕ} {a : QuantumAdvice}
    {pos : WirePos V} {s : DeviceState (Wires.card V) Unit Unit} (h : a.Placed k pos s)
    (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (helem : OracleComp.QueriesSatisfy IsElementaryReq prog) (b : ℕ) :
    ∃ (m : ℕ) (hm : a.width k + b ≤ m),
      (ProbOracleComp.runWith (deviceOracle m Unit)
        (qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim) pos 0 prog)
        (a.extend k m ((Nat.le_add_right _ _).trans hm))).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler V) prog s).map Prod.fst := by
  let loc (i : Fin (Wires.card V)) := pos (Wires.equiv.symm i) + 1
  let m := max (a.width k + b) (Finset.univ.sup loc)
  have hm : a.width k + b ≤ m := le_max_left _ _
  have hpos (v : V) : pos v < m := by
    have hv := Finset.le_sup (f := loc) (Finset.mem_univ (Wires.equiv v))
    apply Nat.lt_of_succ_le
    simpa only [loc, Equiv.symm_apply_apply] using hv.trans (le_max_right (a.width k + b) _)
  refine ⟨m, hm, ?_⟩
  rw [← h m hpos]
  exact runWith_qLowerWith_closed pos m hpos 0 prog helem s

end QuantumAdvice

namespace DepQEnvironmentOn

variable {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}

/-- A uniform lowered reader with elementary gates and a specified initial advice state. -/
def IsQPTWithAdvice (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    {cardS : ∀ k, ι k → ℕ} (lendS : ∀ k s, L k s ≃ Fin (cardS k s))
    (advice : QuantumAdvice) : Prop :=
  ∃ own : ∀ k, WirePos (Z.Reg k),
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool (fun e =>
      qLowerWith (iS.atParam e.secParam) (lendS e.secParam) (own e.secParam)
        e.replyBound (Z e.secParam e.aux)) ∧
    (∀ k z, OracleComp.QueriesSatisfy IsElementaryReq (Z k z)) ∧
    ∀ k z, advice.Placed k (own k) (Z.init k z)

/-- A zero-initialized reader is an advised reader with an empty register. -/
theorem IsQPT.withEmptyAdvice {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
    {cardS : ∀ k, ι k → ℕ} {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}
    (h : Z.IsQPT iS lendS) : Z.IsQPTWithAdvice iS lendS QuantumAdvice.empty := by
  obtain ⟨own, hp, helem, hz⟩ := h
  refine ⟨own, hp, helem, fun k z m hm hw => ?_⟩
  rw [hz, padState_zero, QuantumAdvice.empty_extend]

/-- Bound the advice on a particular placement. The placement is fixed before
the auxiliary words and can be reused when another machine is linked. -/
theorem exists_placed (Z : DepQEnvironmentOn L S) (own : ∀ k, WirePos (Z.Reg k))
    (size : ℕ → ℕ) (hpoly : PolynomiallyBounded size)
    (hsize : ∀ k v, own k v < size k) (z : ℕ → List Bool) :
    ∃ a : QuantumAdvice, a.width = size ∧ ∀ k, a.Placed k (own k) (Z.init k (z k)) := by
  let a : QuantumAdvice := ⟨size, hpoly, fun k =>
    padState (own k) (size k) (hsize k) (Z.init k (z k))⟩
  refine ⟨a, rfl, fun k m hm hw => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show size k ≤ m from hw)
  exact (zeroExtend_padState (own k) (size k) (hsize k) (Z.init k (z k)) b).symm.trans
    (padState_val (size k) b (a.state k)).symm

/-- For auxiliary words fixed independently of the sample, arbitrary initialization on
polynomially bounded positions supplies one admissible advice family. The family need
not be computable. The reader's code and the lowering's placement stay unchanged. -/
theorem exists_advice (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    {cardS : ∀ k, ι k → ℕ} (lendS : ∀ k s, L k s ≃ Fin (cardS k s))
    (own : ∀ k, WirePos (Z.Reg k))
    (hp : IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool (fun e =>
      qLowerWith (iS.atParam e.secParam) (lendS e.secParam) (own e.secParam)
        e.replyBound (Z e.secParam e.aux)))
    (helem : ∀ k z, OracleComp.QueriesSatisfy IsElementaryReq (Z k z))
    (size : ℕ → ℕ) (hpoly : PolynomiallyBounded size)
    (hsize : ∀ k v, own k v < size k) (z : ℕ → List Bool) :
    ∃ advice : QuantumAdvice,
      ({ Z with init := fun k _ => Z.init k (z k) } : DepQEnvironmentOn L S).IsQPTWithAdvice
        iS lendS advice := by
  obtain ⟨a, _, h⟩ := Z.exists_placed own size hpoly hsize z
  exact ⟨a, own, hp, helem, fun k _ => h k⟩

end DepQEnvironmentOn

section Word

variable {β : Type} {output : β ↪ List Bool} {law : ℕ → List Bool → PMF β}

/-- A uniform strict-QPT word program started with one advice register. The device size
charges the advice width and a polynomial in the unary parameter and input length.
The program has the same output on every larger device. -/
def IsQPTWithAdvice (a : QuantumAdvice) (output : β ↪ List Bool)
    (law : ℕ → List Bool → PMF β) : Prop :=
  ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (p : Polynomial ℕ), IsOraclePPT output program ∧
    ∀ k z m (hm : a.width k + p.eval (k + z.length) ≤ m),
      (ProbOracleComp.runWith (deviceOracle m Unit) (program k z)
        (a.extend k m ((Nat.le_add_right _ _).trans hm))).map Prod.fst = law k z

/-- With no advice the usual strict-QPT output semantics are recovered exactly. -/
theorem isQPTWithAdvice_empty_iff :
    IsQPTWithAdvice QuantumAdvice.empty output law ↔ IsQPT output law := by
  constructor
  · rintro ⟨prog, p, hp, heq⟩
    refine ⟨prog, fun k z => QuantumAdvice.empty.width k + p.eval (k + z.length), hp, ?_⟩
    intro k z m hm
    simpa only [QuantumAdvice.empty_extend] using heq k z m hm
  · intro h
    obtain ⟨prog, p, hp, heq⟩ := h.exists_polyBounded_size
    refine ⟨prog, p, hp, fun k z m hm => ?_⟩
    rw [QuantumAdvice.empty_extend]
    exact heq k z m ((Nat.le_add_left _ _).trans hm)

/-- Every strict device program has a stable law on one advice state. This also covers
malformed inputs. The same polynomial works for every state and advice width. -/
theorem exists_advised_output
    {prog : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β}
    (hp : IsOraclePPT output prog) :
    ∃ p : Polynomial ℕ, ∀ a : QuantumAdvice, ∃ law : ℕ → List Bool → PMF β,
      ∀ k z m (hm : a.width k + p.eval (k + z.length) ≤ m),
        (ProbOracleComp.runWith (deviceOracle m Unit) (prog k z)
          (a.extend k m ((Nat.le_add_right _ _).trans hm))).map Prod.fst = law k z := by
  obtain ⟨p, hbound⟩ := IsOraclePPT.exists_addressesBelow hp
  refine ⟨p, fun a => ?_⟩
  let size (k : ℕ) (z : List Bool) := a.width k + p.eval (k + z.length)
  have hw (k z) : a.width k ≤ size k z := Nat.le_add_right _ _
  refine ⟨fun k z => (ProbOracleComp.runWith (deviceOracle (size k z) Unit)
    (prog k z) (a.extend k (size k z) (hw k z))).map Prod.fst, fun k z m hm => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show size k z ≤ m from hm)
  have h : (prog k z).QueriesSatisfy (AddressesBelow (size k z)) :=
    ProbOracleComp.QueriesSatisfy.mono (hbound k z) fun _ hq n r hr i hi =>
      (hq n r hr i hi).trans_le (Nat.le_add_left _ _)
  rw [a.extend_add k _ (hw k z), runWith_deviceOracle_zeroExtend b _ h, PMF.map_comp]
  rfl

-- A word chosen by the input can address a measurement on the supplied device.
private example (a : QuantumAdvice) :
    ∃ law : ℕ → List Bool → PMF Bool, IsQPTWithAdvice a encBool law ∧
      ∃ p : Polynomial ℕ, ∀ k z m (hm : a.width k + p.eval (k + z.length) ≤ m),
        (ProbOracleComp.runWith (deviceOracle m Unit)
          (DeviceProgram.requestBit (.inl .measure) z)
          (a.extend k m ((Nat.le_add_right _ _).trans hm))).map Prod.fst = law k z := by
  let prog (_ : ℕ) (z : List Bool) : FunctionOracleComp (DeviceOperation ⊕ Empty) Bool :=
    DeviceProgram.requestBit (.inl .measure) z
  have hp : IsOraclePPT encBool prog :=
    DeviceProgram.isOraclePPTOn_requestBit _ _ (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨p, h⟩ := exists_advised_output hp
  obtain ⟨law, heq⟩ := h a
  exact ⟨law, ⟨prog, p, hp, heq⟩, p, heq⟩

end Word

end Cslib.Crypto.Protocols.UC.Quantum
