/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalTester
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CounterComp
import all CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp

/-!
# Dummy lifting with a counter-based simulator

A state condition on the constructed simulator suffices for unrestricted adversaries.
The reachable reply cap used by absorption disappears for polynomial-width controls.
-/

@[expose] public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Quantum DepWordInterface

variable {n : ℕ} {B : Boundary n} {N N' : Network}

/-- A uniform machine certificate with one counter representation per corruption set. -/
def Adversary.CounterState (w : RoutedPort B N) (A : Adversary B N) : Prop :=
  ∃ a : DepQPTCertificate (fun k C => A k k C) w.words B.control.words w.lend B.control.lend,
    ∀ C, CounterCodec.Fits (fun k => a.codec k C)

variable {w : RoutedPort B N} {w' : RoutedPort B N'}
  {X : Family B N} {F : Family B N'} {A : Adversary B N}
  {D : Adversary (dummyBoundary w) N'} {rel : Run → Run → Prop}

variable (child : WitnessWith rel (Profile.all (B := dummyBoundary w) w)
      (Profile.all (B := dummyBoundary w) w') (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (state : Adversary.CounterState (B := dummyBoundary w) w' D)
    (ha : (Profile.all w).Eligible A)
    (width : Widths w.words)
    (norm : B.party.words.UniformNormalization)
    (card : DepLift.HasLendCard n B.party.words B.party.card)

/-- The stateless forwarder adds only an empty component to a controller's state. -/
theorem Adversary.CounterState.forward
    (hs : Adversary.CounterState (B := dummyBoundary w) w' D)
    (width : Widths w.words) (norm : w.words.UniformNormalization)
    (card : DepLift.HasLendCard n w.words w.card) :
    Adversary.CounterState (B := dummyBoundary w) w'
      (compSim (B := dummyBoundary w) (w := w) D (dummyAdversary w)) := by
  obtain ⟨b, hb⟩ := hs
  let a := forwardCertificate (lend := w.lend) norm card
  obtain ⟨p, hp⟩ := (Profile.Eligible.importBounded
    (Profile.eligible_bounded_dummy w width norm card)).2.2
  refine ⟨a.compOfImportedBound b width.reply width.reply_le width.request width.request_le
    p hp, ?_⟩
  intro C
  have ha : CounterCodec.Fits (fun k => a.codec k C) :=
    CounterCodec.Fits.bounded 0 (by intro k s; rw [Polynomial.eval_zero]; exact le_rfl)
  exact ha.prod (hb C)

include state ha width in
private theorem eligibleAttached : (Profile.all w').Eligible (compSim D A) := by
  obtain ⟨a⟩ := ha.1
  obtain ⟨b, hb⟩ := state
  exact ⟨a.compOfCounters b width hb, trivial⟩

include child state ha width norm card in
/-- Restrict only the replies reached by the source tester and adversary together. -/
theorem WitnessWith.of_dummy_counters :
    WitnessWith rel (Profile.all w).withAdversaryCap (Profile.all w') X F A (compSim D A) := by
  refine child.of_dummy (eligibleAttached state ha width) ?_ (fun _ _ hz _ => ⟨hz.1, trivial⟩)
  intro C Z hz
  exact ⟨DepQEnvironmentOn.IsQPT.absorbAdversary_of_reachable
    (M := fun k C => A k k C) (Z := DepQEnvironmentOn.diagonal Z)
    (iL := B.party.words) (lendL := B.party.lend)
    (iE := B.control.words) (lendE := B.control.lend)
    (iR := w.words) (lendR := w.lend) hz.1 norm card ha.1 C hz.2.2, trivial⟩

include child state ha width norm card in
/-- Polynomial control widths suffice for unrestricted testers on both sides. -/
theorem WitnessWith.of_dummy_counters_all (control : Widths B.control.words) :
    WitnessWith rel (Profile.all w) (Profile.all w') X F A (compSim D A) := by
  refine child.of_dummy (eligibleAttached state ha width) ?_ (fun _ _ hz _ => hz)
  intro C Z hz
  have reply : Presentation.ReplyBounded w A :=
    control.bounded (fun k C => A k k C) w.words w.lend
  exact ⟨DepQEnvironmentOn.IsQPT.absorbAdversary
    (M := fun k C => A k k C) (Z := DepQEnvironmentOn.diagonal Z)
    (iL := B.party.words) (lendL := B.party.lend)
    (iE := B.control.words) (lendE := B.control.lend)
    (iR := w.words) (lendR := w.lend) hz.1 norm card ha.1 reply C, trivial⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational
