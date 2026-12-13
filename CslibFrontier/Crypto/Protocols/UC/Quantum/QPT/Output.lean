/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Prefix
-- The zero-state padding lemma uses the definitions of padding and basis-index relabeling.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import all CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
import CslibFrontier.Tactic.RealizePPT

/-!
# Output laws of closed quantum programs

A linked environment runs on a device with a register large enough for its wire positions.
The elementary-gate and zero-initialization clauses of the certificate identify the resulting
word program's output law with the typed execution. The wire-prefix theorem gives a polynomial
bound on the size of the device.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- As `Cslib.Probability.IsPPT`, for laws produced on a quantum device: one uniform strict
oracle-PPT word program over the device channels alone (unary security parameter, auxiliary word),
and a device size, such that on every device of at least that many wires, started in `|0⟩`, the
program's output has the law `law κ z`. The threshold can depend on the input.
`IsQPT.exists_polyBounded_size` shows that a polynomial threshold always suffices. -/
def IsQPT {β : Type} (output : β ↪ List Bool) (law : ℕ → List Bool → PMF β) : Prop :=
  ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (size : ℕ → List Bool → ℕ),
    IsOraclePPT output program ∧
    ∀ κ z m, size κ z ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z) (basis fun _ => false)).map
        Prod.fst = law κ z

/-- A uniform strict-QPT law has a polynomial wire bound in the unary security parameter and
auxiliary input length. -/
theorem IsQPT.exists_polyBounded_size {β : Type} {output : β ↪ List Bool}
    {law : ℕ → List Bool → PMF β} (h : IsQPT output law) :
    ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
      (p : Polynomial ℕ), IsOraclePPT output program ∧
      ∀ κ z m, p.eval (κ + z.length) ≤ m →
        (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z)
          (basis fun _ => false)).map Prod.fst = law κ z :=
  (exists_polyBounded_size_iff output law).mp h

private theorem padState_zero {V : Type} [Wires V] (pos : WirePos V) (m : ℕ)
    (hm : ∀ v, pos v < m) :
    padState pos m hm (basis fun _ => false) = basis fun _ => false := by
  let _ := padWires pos m
  unfold padState
  rw [zeroExtend_basis, zeroIndex_zeros]
  apply DeviceState.ext
  · ext ⟨a, u⟩ ⟨b, v⟩
    simp only [relabelState_density, Matrix.submatrix_apply, bitsEquiv_apply, basis,
      pureState_apply, ket_apply, Prod.mk.injEq, and_true]
    have h (x : Fin m → Bool) :
        x ∘ posEquiv (padEquiv pos m hm) = (fun _ => false) ↔ x = (fun _ => false) :=
      ⟨fun h => funext fun i => by
        obtain ⟨j, rfl⟩ := (posEquiv (padEquiv pos m hm)).surjective i
        exact congrFun h j, fun h => by rw [h]; rfl⟩
    congr 1
    · exact if_congr (h a) rfl rfl
    · exact congrArg star (if_congr (h b) rfl rfl)
  · rfl

/-! ## Closed runs -/

/-- A closed, zero-initialized environment has a strict-QPT output law. This step applies
after the last link, independently of the types of the original ports. -/
theorem isQPT_closed (linked : QEnvironmentOn (fun _ _ => Empty) OracleSpec.empty)
    (h : linked.IsQPT WordInterface.empty (cardS := fun _ _ => 0) (fun _ e => e.elim)) :
    IsQPT encBool (fun κ z => (ProbOracleComp.runWith (closedHandler (linked.Reg κ))
      (linked κ z) (linked.init κ z)).map Prod.fst) := by
  classical
  obtain ⟨pos, hword, helem, hzero⟩ := h
  let program κ z := qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim)
    (pos κ) 0 (linked κ z)
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt
  let bound (κ : ℕ) := Finset.univ.sup (fun i : Fin (Wires.card (linked.Reg κ)) =>
    pos κ ((Wires.equiv (W := linked.Reg κ)).symm i) + 1)
  refine ⟨program, fun κ _ => bound κ, IsOraclePPTOn.isOraclePPT (hword.preprocess hprep), ?_⟩
  intro κ z m hm
  have hpos (v : linked.Reg κ) : pos κ v < m := by
    have h := Finset.le_sup (f := fun i : Fin (Wires.card (linked.Reg κ)) =>
      pos κ (Wires.equiv.symm i) + 1) (Finset.mem_univ (Wires.equiv v))
    exact Nat.lt_of_succ_le (by simpa only [Equiv.symm_apply_apply] using h.trans hm)
  have h := runWith_qLowerWith_closed (pos κ) m hpos 0 (linked κ z) (helem κ z)
    (linked.init κ z)
  rw [show linked.init κ z = basis fun _ => false from hzero κ z, padState_zero] at h
  change _ = (ProbOracleComp.runWith (closedHandler (linked.Reg κ)) (linked κ z)
    (linked.init κ z)).map Prod.fst
  rw [show linked.init κ z = basis fun _ => false from hzero κ z]
  exact h

end Cslib.Crypto.Protocols.UC.Quantum
