/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSample
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # Eliminating a read-only classical input port

At the typed level the reader receives a fixed value. At the machine level
every read returns a fixed word. Both substitutions preserve device requests.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- Inline a fixed classical reply and retain only the device. -/
def answerRead {ι V Y : Type} (y : Y) :
    (q : QOp V ⊕ (Σ _ : ι, Empty ↪ V)) →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
        (QPorts V (fun _ : ι => Empty) (fun _ => Y) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty) (.inl op)
  | .inr _ => pure y

/-- Remove the read-only input from the typed program. -/
def eraseRead {ι V Y α : Type} (y : Y)
    (prog : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α) :
    ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α :=
  ProbOracleComp.simulate (answerRead y) prog

/-- Pass device operations through and serve the same word on all other channels. -/
def answerWord {Ch : Type} (w : List Bool) :
    (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool)
  | (.inl op, a) => ProbOracleComp.query
      (spec := fun _ : (DeviceOperation ⊕ Empty) × List Bool => List Bool)
      (.inl op, a)
  | (.inr _, _) => pure w

/-! ## Native execution -/

section Native

variable {ι V Y α : Type}

private theorem zeroExtend_zero {a : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (s : DeviceState a Ref Unit) : zeroExtend s 0 = s := by
  have hzero (x : Fin a → Bool) : zeroIndex 0 x = x := by
    funext j
    exact Fin.append_left x (fun _ => false) j
  have hidentity : embedMatrix (Prod.map (zeroIndex 0) (id : Ref → Ref)) =
      (1 : Matrix ((Fin a → Bool) × Ref) ((Fin a → Bool) × Ref) ℂ) := by
    ext x y
    have hy : Prod.map (zeroIndex 0) (id : Ref → Ref) y = y := Prod.ext (hzero y.1) rfl
    erw [embedMatrix, hy, Matrix.one_apply]
  apply DeviceState.ext
  · change densityConj _ s.density = s.density
    rw [hidentity, densityConj_one]
  · exact Subsingleton.elim _ _

private theorem closedHandler_empty [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (op : QOp V) (s : DeviceState (Wires.card V) Ref Unit) :
    closedHandler (V ⊕ Empty) (.inl (op.map Function.Embedding.inl)) s =
      closedHandler V (.inl op) s := by
  rcases op with ⟨k, w, a⟩
  cases a <;> rfl

private theorem run_readOnlyInput [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (y : Y) (p : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (readOnlyInput y).run p s =
      (ProbOracleComp.runWith (closedHandler V) (eraseRead y p) s).map Prod.fst := by
  have hinit : (readOnlyInput (ι := ι) y).init.eval =
      PMF.pure (α := (readOnlyInput (ι := ι) y).State) y := ProbComp.eval_pure y
  rw [QMachine.run_eq_closedCall, hinit, eraseRead, ProbOracleComp.runWith_simulate]
  have hs : zeroExtend s (Wires.card Empty) = s := zeroExtend_zero s
  erw [PMF.pure_bind, hs]
  have hstep (q : QOp V ⊕ (Σ _ : ι, Empty ↪ V))
      (t : DeviceState (Wires.card V) Ref Unit) :
      (ProbOracleComp.runWith (closedHandler V) (answerRead y q) t).map (fun x => (x.1, y, x.2)) =
        QMachine.closedCall (readOnlyInput y) V Ref q (y, t) := by
    rcases q with op | ⟨i, e⟩
    · rw [QMachine.closedCall_inl, answerRead, ProbOracleComp.runWith_query, closedHandler_empty]
      rfl
    · rw [QMachine.closedCall_inr, answerRead, ProbOracleComp.runWith_pure]
      change (PMF.pure (y, t)).map (fun x => (x.1, y, x.2)) =
        (ProbOracleComp.runWith (closedHandler (V ⊕ Empty))
          (ProbOracleComp.simulate (wireMap (resolve e)) (pure (y, y))) t).map
            (fun x => (x.1.1, x.1.2, x.2))
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  have h := ProbOracleComp.runWith_map_state
    (fun q => ProbOracleComp.runWith (closedHandler V) (answerRead y q))
    (QMachine.closedCall (readOnlyInput (ι := ι) y) V Ref)
    (fun t => (y, t)) hstep p s
  rw [← h, PMF.map_comp]
  rfl

/-- Reading a fixed sample is the native closed execution of the substituted test. -/
theorem readOnlyTest_eq_runWith_eraseRead (D : QEnvironmentOn (fun _ (_ : ι) => Empty)
    (fun _ => Y)) (k : ℕ) (z : List Bool) (y : Y) :
    readOnlyTest D k z y =
      (ProbOracleComp.runWith (closedHandler (D.Reg k)) (eraseRead y (D k z))
        (D.init k z)).map Prod.fst :=
  run_readOnlyInput y (D k z) (D.init k z)

/-- Replacing classical reads by a pure reply preserves elementary device requests. -/
theorem queriesSatisfy_eraseRead (y : Y)
    (p : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq p) :
    OracleComp.QueriesSatisfy IsElementaryReq (eraseRead y p) := by
  unfold eraseRead
  induction p with
  | pure a => exact OracleComp.QueriesSatisfy.pure a
  | liftBind q cont ih =>
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at h
    rcases q with k | q
    · have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp V ⊕ (Σ _ : ι, Empty ↪ V))) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_isElementaryReq_sample_of _)
        fun a => ih a (h.2 a)
    · have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ (QOp V ⊕ (Σ _ : ι, Empty ↪ V))) cont =
          (ProbOracleComp.query (spec := QPorts V (fun _ : ι => Empty) (fun _ => Y)) q >>= cont) :=
        rfl
      rw [hq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      refine OracleComp.QueriesSatisfy.bind ?_ fun a => ih a (h.2 a)
      rcases q with ⟨k, w, a⟩ | ⟨i, e⟩
      · cases a <;> exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) h.1
      · exact OracleComp.QueriesSatisfy.pure y

end Native

/-! ## Lowering a program with a fixed reply -/

section DevicePass

variable {Ch Ch' : Type}
  (handler : (DeviceOperation ⊕ Ch) × List Bool →
    FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))
  (hpass : ∀ d u, handler (.inl d, u) =
    ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch') × List Bool => List Bool)
      (.inl d, u))

include hpass

private theorem simulate_measureBits_of_pass :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      ProbOracleComp.simulate handler (measureBits (Ch := Ch) k p) =
        measureBits (Ch := Ch') k p
  | 0, _ => rfl
  | k + 1, p => by
    have ih := simulate_measureBits_of_pass k (fun i => p i.succ)
    simp only [measureBits, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ih,
      DeviceProgram.requestBit, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hpass]

private theorem simulate_lowerOp_of_pass {V : Type} (pos : WirePos V) (op : QOp V) :
    ProbOracleComp.simulate handler (lowerOp (Ch := Ch) pos op) =
      lowerOp (Ch := Ch') pos op := by
  obtain ⟨k, wires, U | _⟩ := op
  · simp only [lowerOp]
    split_ifs
    · simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, hpass]
    · rfl
  · exact simulate_measureBits_of_pass handler hpass k _

end DevicePass

/-- Erasing the typed read port agrees with serving the fixed, encoded reply after lowering.
Every device request and private sample is preserved. -/
theorem qLowerWith_eraseRead {ι V Y α : Type} (port : WordInterface (fun _ : ι => Y))
    (lend : ∀ _ : ι, Empty ≃ Fin 0) (pos : WirePos V) (y : Y) (w : List Bool)
    (hword : ∀ i, port.reply i y = w)
    (prog : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α) :
    qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun i => i.elim)
        pos 0 (eraseRead y prog) =
      ProbOracleComp.simulate (answerWord w) (qLowerWith port lend pos w.length prog) := by
  rw [qLowerWith, qLowerWith, eraseRead, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩
  · simp only [answerRead, ProbOracleComp.simulate_query, qLowerQuery]
    exact (simulate_lowerOp_of_pass (answerWord w) (fun _ _ => rfl) pos op).symm
  · simp only [answerRead, ProbOracleComp.simulate_pure, qLowerQuery,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, answerWord, map_pure,
      List.take_length]
    rw [← hword i, port.decodeReply_reply]
    rfl

end Cslib.Crypto
