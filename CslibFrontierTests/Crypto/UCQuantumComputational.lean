/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalClassical
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecutionFixed
import CslibFrontier.Crypto.Protocols.UC.Quantum.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.Quantum.ConcreteSecurity

/-!
# Computational quantum UC regression tests

A source that counts every operation can reuse a simulation that only counts
imported calls. The intermediate simulator is the source adversary itself.
The source and target networks may differ.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

variable {n : ℕ} {B : Boundary n} {N N' : Network} {w : RoutedPort B N}

example {X : Family B N} {Y : Family B N'} {t : Profile B N'}
    (h : AdviceEmulatesOn (Profile.importBounded w) t X Y) :
    EmulatesOn (Profile.bounded w) t X Y := by
  have weaker : EmulatesOn (Profile.bounded w) (Profile.importBounded w) X X := by
    intro A ha
    exact ⟨A, ha.importBounded, fun _ _ hz => hz,
      fun _ _ _ => Game.Indistinguishable.refl _ _⟩
  exact weaker.trans h.toEmulatesOn

-- The target cut carries enough information to run the actual ideal execution.
example {X : Family B N} {F : Family B N'} {p : Profile B N}
    {v : RoutedPort B N'} {A : Adversary B N} {S : Adversary B N'}
    {C : Corruptions n} {Z : Tester B}
    (h : Witness p (Profile.execCut v F) X F A S)
    (hn : B.party.words.UniformNormalization)
    (hc : DepLift.HasLendCard n B.party.words B.party.card)
    (hf : F.IsRoutedQPT v) (hz : p.Tests A C Z) :
    Quantum.IsQPT Turing.MultiTapeTM.encBool (run F S C Z) :=
  h.isQPT_ideal_exec (fun ht => ht.2) hn hc hf hz

-- The same adversary is absorbed in both games, even on the growing control interface.
example {X : Family B N} {Y : Family B N'} {D : Adversary (dummyBoundary w) N'}
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B)
    (h : ∀ Z', run (X.onDummy w) (dummyAdversary w) C Z' =
      run (Y.onDummy w) D C Z') :
    run X A C Z = run Y (compSim D A) C Z := by
  rw [run_eq_run_dummy (w := w), run_compSim]
  exact h _

-- A comparison at the routed control port can be instantiated at the actual dummy.
example {X : Family B N} {Y : Family B N'} {v : RoutedPort B N'}
    (h : EmulatesOn (Profile.all (B := dummyBoundary w) w)
      (Profile.all (B := dummyBoundary w) v) (X.onDummy w) (Y.onDummy w))
    (hn : w.words.UniformNormalization) (hc : DepLift.HasLendCard n w.words w.card) :
    ∃ D, Witness (Profile.all (B := dummyBoundary w) w) (Profile.all (B := dummyBoundary w) v)
      (X.onDummy w) (Y.onDummy w) (dummyAdversary w) D :=
  h _ (Profile.eligible_all_dummy w hn hc)

-- Specialize the growing-control theorem back to a fixed classical control port.
example {Q R : Type} (control : WordPort Q R) :
    let ctl : Presentation (fun _ (_ : Q) => Empty) (fun _ => netSpec Q R) :=
      ⟨DepWordInterface.const (WordInterface.net control), fun _ _ => 0, noLend⟩
    EmulatesOn (qCoinTossSource (L := fun _ _ _ => Empty) ctl)
      (qCoinTossTarget (L := fun _ _ _ => Empty) ctl)
      (Family.const qCoinTossProtocol coinTossPartyPort control noLend noLend)
      (Family.const qCoinTossIdeal coinTossPartyPort control noLend noLend) := by
  intro ctl
  exact qCoinToss_emulatesOn (L := fun _ _ _ => Empty) ctl

end Cslib.Crypto.Protocols.UC.Quantum.Computational
