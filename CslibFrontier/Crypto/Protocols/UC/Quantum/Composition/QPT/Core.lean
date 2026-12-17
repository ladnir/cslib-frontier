/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Native
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalTester

/-!
# The strict profile used at the inner boundary
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

open Computational

variable {n : ℕ} {B : Boundary n} {N N' : Network} {w : RoutedPort B N} {v : RoutedPort B N'}

/-- The inner tester has no extra query ceiling. A simulator must support attachment
to an arbitrary admitted outer adversary. The bound on its state growth is uniform
over typed requests. -/
@[expose] def core (w : RoutedPort B N) : Profile B N where
  network := w
  tester _ _ _ := True
  adversary A := (Profile.importBounded w).adversary A ∧
    ∃ m : DepQPTCertificate (fun k C => A k k C) w.words B.control.words w.lend B.control.lend,
      m.BoundedGrowth

/-- The source dummy meets every resource condition of the inner profile. -/
theorem eligible_dummy (hn : w.words.UniformNormalization) (hc : HasLendCard n w.words w.card) :
    (core (B := dummyBoundary w) w).Eligible (Computational.dummyAdversary w) := by
  obtain ⟨cert, hg, _⟩ := exists_forwardCertificate (lend := w.lend) hn hc
  have he := Profile.Eligible.importBounded (Profile.eligible_bounded_dummy w hn hc)
  exact ⟨he.1, he.2, cert, hg⟩

/-- Discharge tester absorption and simulator attachment using the native dummy theorem. -/
theorem promote {X : Family B N} {F : Family B N'}
    {D : Computational.Adversary (dummyBoundary w) N'}
    (h : Witness (core (B := dummyBoundary w) w) (core (B := dummyBoundary w) v)
      (X.onDummy w) (F.onDummy w) (Computational.dummyAdversary w) D)
    (hn : B.party.words.UniformNormalization)
    (hc : HasLendCard n B.party.words B.party.card) :
    EmulatesOn (Profile.importBounded w) (Profile.importBounded v) X F := by
  obtain ⟨ht, ⟨hr, p, hb⟩, hg⟩ := h.eligible
  exact EmulatesOn.of_dummy (D := D) ⟨⟨ht, trivial⟩, fun _ _ hz => hz, h.close⟩ hr hg hn hc p hb

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
