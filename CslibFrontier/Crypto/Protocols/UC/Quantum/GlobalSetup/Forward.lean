/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.DummyQPT
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics

/-!
# Forwarding an authenticated test

The dummy adds no work wires. The lowered program and its advice can be reused
even when there is no separate machine certificate for decoding arbitrary requests.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

/-- Linking the forwarding machine only renames the caller's wires. -/
theorem QMachine.link_forward {ι W α : Type} {L S : ι → Type}
    (x : ProbOracleComp (QPorts W L S) α) :
    ((forward L S).host W).link x =
      ProbOracleComp.simulate (wireMap (Function.Embedding.inl : W ↪ W ⊕ Empty)) x := by
  refine (Machine.link_simulate _ (Machine.id (QPorts W L S)) (fun _ => ())
    (wireMap Function.Embedding.inl) rfl ?_ x).trans ?_
  case refine_2 => rw [Machine.link_id]
  rintro (op | ⟨q, e⟩) s <;> rfl

namespace Computational.Global

/-- Forwarding a tester's queries through the dummy preserves the original uniform
program and polynomial advice width, for every auxiliary input family. -/
theorem UniformTester.link_forward {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
    {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
    {cardS : ∀ k, ι k → ℕ} {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}
    (h : UniformTester Z iS lendS) {n : ℕ} (C : Finset (Fin n)) :
    UniformTester (Z.link (O := fun _ => Empty)
      (fun k _ => QMachine.forward (L k) (S k)) C) iS lendS := by
  obtain ⟨pos, hp, helem, width, hpoly, hi⟩ := h
  let pos' (k : ℕ) : WirePos (Z.Reg k ⊕ Empty) :=
    (Equiv.sumEmpty (Z.Reg k) Empty).toEmbedding.trans (pos k)
  refine ⟨pos', ?_, fun k z => ?_, width, hpoly, fun z => ?_⟩
  · simp only [DepQEnvironmentOn.link, QMachine.link_forward, qLowerWith_simulate_wireMap]
    exact hp
  · simp only [DepQEnvironmentOn.link, QMachine.link_forward]
    exact queriesSatisfy_simulate_wireMap _ _ (helem k z)
  · obtain ⟨a, hw, ha⟩ := hi z
    refine ⟨a, hw, fun k m hm hwidth => ?_⟩
    exact (padState_zeroExtend (V := Z.Reg k) (O := Empty) (pos' k) m hm _).trans
      (ha k m (fun v => hm (.inl v)) hwidth)

/-- The joint program in the real dummy experiment is itself an admissible tester. -/
theorem Profile.Tests.link_dummy {n : ℕ} {d : Deployment n} {B : Boundary n} {N : Network}
    {w : RoutedPort B N} {C : Corruptions n} {Z : Tester d (dummyBoundary w) C}
    (hz : (Profile.all (B := dummyBoundary w) w).Tests (dummyAdversary w) C Z) :
    UniformTester ((Tester.stamped Z).link (Adversary.lifted (dummyAdversary w)) C)
      ((B.party.words.sum w.words).sum d.port.words)
      (lendSum (lendSum B.party.lend w.lend) d.port.lend) := by
  have he := funext fun k => funext fun c =>
    Quantum.GlobalPort.outer_dummy (D := d.held k) (owner := d.owner k)
      (LG := d.lend k) (B := d.reply k) (LP := B.partyLend k) (LN := N.lend k)
      (Out := B.output k) (NR := N.reply k) k c
  unfold Adversary.lifted dummyAdversary
  erw [he]
  exact hz.1.link_forward C

/-- In a dummy test, the composed and the bare core simulator give the same output bit. -/
theorem run_compSim_dummy {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}
    (w : RoutedPort B N) (G : Setup d) (F : Family d B N')
    (D : Adversary d (dummyBoundary w) N') (C : Corruptions n)
    (Z : Tester d (dummyBoundary w) C) :
    run G (F.onDummy w) (compSim (w := w) D (dummyAdversary w)) C Z =
      run G (F.onDummy w) D C Z := by
  funext k z
  exact Quantum.GlobalPort.exec_compSim_dummy (LN := N.lend k) (NQ := N.query k)
    (NR := N.reply k) (D k) (G k) (F.protocol k) C (Z k) k z

end Computational.Global
end Cslib.Crypto.Protocols.UC.Quantum
