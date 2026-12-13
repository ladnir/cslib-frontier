/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSampleBridge
public import CslibFrontier.Crypto.Computational.LWE.Quantum

/-! # Decision LWE on classical input words against closed quantum tests -/

@[expose] public noncomputable section

namespace Cslib.Crypto

/-- Indistinguishability of the two CSLib decision-LWE ensembles by closed
QPT tests with polynomial-length classical advice. This assumption is novel to this library.
It uses the sample law of `DecisionLWE` with a different class of tests. The input is a single
encoded augmented matrix. Sample count, modulus and noise law are parameters
of the assumption. In particular, binary errors with superlinear sample
counts require a separate hardness hypothesis. -/
def NonuniformQPTDecisionLWE (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : Prop :=
  NonuniformQPTIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

/-- Repeated reads of any efficiently prepared view of the same matrix
are covered by ordinary word-input hardness, with no advantage loss. -/
theorem NonuniformQPTDecisionLWE.readOnly {n m w : ℕ → ℕ}
    {noise : ∀ k, PMF (ZMod (2 ^ w k))}
    (h : NonuniformQPTDecisionLWE n m w noise) :
    NonuniformQuantumDecisionLWE n m w noise :=
  NonuniformQPTIndistinguishable.readOnly (enc := fun _ => Matrix.toBinary)
    (p := fun k => LWE.publicMatrixLaw (n k) (m k) (noise k))
    (q := fun k => Probability.PMF.uniformOfFintype
      (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))) h

end Cslib.Crypto
