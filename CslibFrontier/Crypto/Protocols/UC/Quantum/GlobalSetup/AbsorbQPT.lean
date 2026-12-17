/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.ComputationalDummy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.TesterLink
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftCertificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Reply
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Absorbing a scoped quantum adversary into a uniform global tester

The machine certified here is the native lift of the stamped adversary. The
caller uses its existing positions even when it communicates with the setup
directly. Only the adversary's control replies need a separate length bound.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N : Network}
  {w : RoutedPort B N} {A : Adversary d B N} {C : Corruptions n} {Z : Tester d B C}

/-- The actual machines certified by the global profile. -/
abbrev Adversary.routed (A : Adversary d B N) :=
  fun k C => Quantum.GlobalPort.routeAccess (A k) k C

/-- Give the stamped adversary direct access to the party and setup ports. -/
abbrev Adversary.lifted (A : Adversary d B N) :=
  fun k C => Quantum.GlobalPort.outer (A k) C k

/-- Linking the stamped programs gives exactly the stamped joint tester, including
its original advice extended with zeros. -/
theorem Tester.stamped_absorbAdversary (w : RoutedPort B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) :
    Tester.stamped (absorbAdversary w C A Z) =
      (Tester.stamped Z).link (Adversary.lifted A) C := by
  refine congrArg (DepQEnvironmentOn.mk (fun k => (Z k).Reg k ⊕ (A k).Reg k)
    (fun k z => zeroExtend ((Z k).init k z) (Wires.card ((A k).Reg k)))) ?_
  exact funext fun k => funext fun z =>
    Quantum.GlobalPort.bindEnv_scopedJoint (A k) C (Z k) k z

/-- A polynomial-time cap only has to cover replies reached in this interaction. -/
abbrev Tester.ReplyCap (w : RoutedPort B N) (A : Adversary d B N) (Z : Tester d B C) :=
  DepReplyCap (Adversary.lifted A) ((B.party.words.sum w.words).sum d.port.words)
    ((B.party.words.sum B.control.words).sum d.port.words)
    (lendSum (lendSum B.party.lend w.lend) d.port.lend) C (Tester.stamped Z)

/-- A reply bound on the adversary's control port, over all supported outputs. -/
abbrev Adversary.ReplyBounded (w : RoutedPort B N) (A : Adversary d B N) :=
  QMachine.IsDepReplyBounded (Adversary.routed A) (w.words.sum d.port.words) B.control.words
    (lendSum w.lend d.port.lend)

/-- A polynomial bound on the encoded control replies works for every adversary. -/
theorem Adversary.replyBounded_of_length (w : RoutedPort B N) (A : Adversary d B N)
    (b : Polynomial ℕ)
    (hb : ∀ k q r, (B.control.words.reply k q r).length ≤ b.eval k) :
    Adversary.ReplyBounded w A := by
  have hs : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact ⟨fun p => b.eval p.secParam, ((ComputableInPolyTime.unary_eval b).comp hs).polyBounded,
    fun p q _ _ x _ => hb p.secParam q x.1⟩

/-- Party and setup calls need uniform normalization and computable loan widths. -/
structure Forwarding (d : Deployment n) (B : Boundary n) : Prop where
  party : B.party.words.UniformNormalization
  setup : d.port.words.UniformNormalization
  partyCard : HasLendCard n B.party.words B.party.card
  setupCard : HasLendCard n d.port.words d.port.card

/-- A bound on supported control replies supplies the reachable reply cap. -/
theorem Tester.ReplyCap.of_control (hf : Forwarding d B)
    (hr : Adversary.ReplyBounded w A) (Z : Tester d B C) : Tester.ReplyCap w A Z :=
  DepReplyCap.of_global _ _ (QMachine.IsDepReplyBounded.gLiftAdversary hr hf.party hf.setup)

/-- The original tester runs the adversary with the same initial advice. -/
theorem Profile.Tests.absorb_of_reachable (hz : (Profile.all w).Tests A C Z)
    (ha : (Profile.all w).Eligible A) (hf : Forwarding d B) (hr : Tester.ReplyCap w A Z) :
    (Profile.all (B := dummyBoundary w) w).Tests (dummyAdversary w) C
      (absorbAdversary w C A Z) := by
  refine ⟨?_, trivial⟩
  change UniformTester (Tester.stamped (absorbAdversary w C A Z))
    ((B.party.words.sum w.words).sum d.port.words)
    (lendSum (lendSum B.party.lend w.lend) d.port.lend)
  rw [Tester.stamped_absorbAdversary]
  exact hz.1.link_of_reachable
    (GlobalLift.isDepQPTFamily ha.1 hf.party hf.setup hf.partyCard hf.setupCard) C hr

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
