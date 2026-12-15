/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Erasing zero-wire measurements

A zero-wire measurement returns the only function out of `Fin 0`. It leaves the full native
device state unchanged, including the reference. Erasing these measurements therefore
preserves the joint stateful run and the exact word lowering.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {ι V α σ : Type} {L E : ι → Type}

/-- Erase a measurement of zero wires at the query boundary. -/
def eraseZeroMeasureQuery :
    (q : QOp V ⊕ (Σ i, L i ↪ V)) → ProbOracleComp (QPorts V L E) (QPorts V L E q)
  | .inl ⟨0, _, .measure⟩ => pure Fin.elim0
  | .inl ⟨k + 1, w, .measure⟩ =>
      ProbOracleComp.query (spec := QPorts V L E) (.inl ⟨k + 1, w, .measure⟩)
  | .inl ⟨k, w, .unitary U⟩ => ProbOracleComp.query (spec := QPorts V L E) (.inl ⟨k, w, .unitary U⟩)
  | .inr q => ProbOracleComp.query (spec := QPorts V L E) (.inr q)

/-- Erase zero-wire measurements, leaving every other request and private draw in place. -/
def eraseZeroMeasurements (p : ProbOracleComp (QPorts V L E) α) :
    ProbOracleComp (QPorts V L E) α :=
  ProbOracleComp.simulate eraseZeroMeasureQuery p

/-- If the device leaves its state untouched on zero-wire measurements, their erasure preserves
the joint distribution of output and final oracle state. The imported ports may be stateful. -/
theorem runWith_eraseZeroMeasurements
    (oracle : (q : QOp V ⊕ (Σ i, L i ↪ V)) → StateT σ PMF (QPorts V L E q))
    (hzero : ∀ (w : Fin 0 ↪ V) (s : σ),
      oracle (.inl ⟨0, w, .measure⟩) s = PMF.pure (Fin.elim0, s))
    (p : ProbOracleComp (QPorts V L E) α) (s : σ) :
    ProbOracleComp.runWith oracle (eraseZeroMeasurements p) s =
      ProbOracleComp.runWith oracle p s := by
  rw [eraseZeroMeasurements, ProbOracleComp.runWith_simulate]
  congr 1
  funext q t
  rcases q with ⟨k, w, U | _⟩ | ⟨i, e⟩
  · rw [eraseZeroMeasureQuery, ProbOracleComp.runWith_query]
  · cases k with
    | zero => rw [eraseZeroMeasureQuery, ProbOracleComp.runWith_pure, hzero]
    | succ k => rw [eraseZeroMeasureQuery, ProbOracleComp.runWith_query]
  · rw [eraseZeroMeasureQuery, ProbOracleComp.runWith_query]

/-- The actual closed device preserves its complete native state, with any finite entangled
reference, when a typed program erases its zero-wire measurements. -/
theorem runWith_closedHandler_eraseZeroMeasurements [Wires V] {Ref : Type}
    [Fintype Ref] [DecidableEq Ref]
    (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (s : DeviceState (Wires.card V) Ref Unit) :
    ProbOracleComp.runWith (closedHandler V) (eraseZeroMeasurements p) s =
      ProbOracleComp.runWith (closedHandler V) p s := by
  refine runWith_eraseZeroMeasurements (closedHandler V) (fun w t => ?_) p s
  change t.measure (fun x => x ∘ w.trans (Wires.equiv (W := V)).toEmbedding) =
    PMF.pure (Fin.elim0, t)
  exact measure_eq_pure_of_subsingleton _ (Fin.elim0 : Fin 0 → Bool) t

/-- The zero-wire measurement is already absent from the word program. -/
theorem qLowerWith_eraseZeroMeasurements (iE : WordInterface E) {card : ι → ℕ}
    (lend : ∀ i, L i ≃ Fin (card i)) (pos : WirePos V) (limit : ℕ)
    (p : ProbOracleComp (QPorts V L E) α) :
    qLowerWith iE lend pos limit (eraseZeroMeasurements p) = qLowerWith iE lend pos limit p := by
  rw [qLowerWith, eraseZeroMeasurements, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with ⟨k, w, U | _⟩ | ⟨i, e⟩
  · rw [eraseZeroMeasureQuery, ProbOracleComp.simulate_query]
  · cases k with
    | zero => rw [eraseZeroMeasureQuery]; rfl
    | succ k => rw [eraseZeroMeasureQuery, ProbOracleComp.simulate_query]
  · rw [eraseZeroMeasureQuery, ProbOracleComp.simulate_query]

end Cslib.Crypto.Protocols.UC.Quantum

