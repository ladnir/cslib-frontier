/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceLink

/-!
# Uniform quantum testers under a machine link

Only the original tester brings advice. Interleaving gives the linked machine
fresh zero wires. A single placement and polynomial advice width serve all inputs.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

section Link

variable {n : ℕ} {O : ℕ → Type} {ιI ιS : ℕ → Type}
  {LI I : (k : ℕ) → ιI k → Type} {L S : (k : ℕ) → ιS k → Type}
  {M : (k : ℕ) → Finset (Fin n) → QMachine (O k) (LI k) (I k) (L k) (S k)}
  {iI : DepWordInterface I} {iS : DepWordInterface S}
  {cardI : (k : ℕ) → ιI k → ℕ} {lendI : ∀ k i, LI k i ≃ Fin (cardI k i)}
  {cardS : (k : ℕ) → ιS k → ℕ} {lendS : ∀ k q, L k q ≃ Fin (cardS k q)}
  [∀ k, Wires (O k)] {Z : DepQEnvironmentOn L S}

/-- Link any certified machine when a computable cap covers reachable replies. -/
theorem UniformTester.link_of_reachable
    (hZ : UniformTester Z iS lendS) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hcap : DepReplyCap M iI iS lendI C Z) :
    UniformTester (Z.link M C) iI lendI := by
  obtain ⟨pos, hp, helem, width, hpoly, hi⟩ := hZ
  obtain ⟨cert⟩ := hM
  refine ⟨fun k => WirePos.interleave (pos k) (cert.own k),
    Z.isOraclePPTOn_qLowerWith_link_of_reachable pos hp cert C hcap,
    fun k z => queriesSatisfy_host_link _ _ _ (helem k z) (cert.elementary k C),
    fun k => 2 * width k, (PolynomiallyBounded.const 2).mul hpoly, ?_⟩
  intro z
  obtain ⟨a, rfl, ha⟩ := hi z
  exact ⟨a.interleave, rfl, fun k => (ha k).interleave (cert.own k)⟩

end Link

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
