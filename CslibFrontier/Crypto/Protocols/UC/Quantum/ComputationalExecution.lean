/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentExecution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentExecutionRouter

/-!
# Execution efficiency for computational quantum UC

A reachable reply cap on each of the two feedback links suffices to certify the native execution.
The word program runs the original environment, the lifted adversary and the statically routed
protocol. The QPT certificates charge private computation independently of imported calls.

## Main results

* `isQPT_run_of_reachable` certifies closed execution from the component certificates and caps.
* `Witness.isQPT_ideal_exec` applies the execution theorem to the simulator carried by a witness.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {B : Boundary n} {N N' : Network}

/-- A protocol's native machine after statically routing its corrupt-party input port. -/
abbrev Family.routed (F : Family B N) (k : ℕ) (C : Corruptions n) :=
  (F.protocol k k C).routeCorrupt C

/-- One uniform certificate for the native statically routed protocol family. -/
abbrev Family.IsRoutedQPT (F : Family B N) (w : RoutedPort B N) : Prop :=
  QMachine.IsDepQPTFamily F.routed (DepWordInterface.const WordInterface.empty)
    (B.party.words.sum w.words) (cardI := fun _ _ => 0) (fun _ e => e.elim)
    (lendSum B.party.lend w.lend)

/-- Presentation of the raw network before corrupt-party input is attached. -/
abbrev RawPort (N : Network) :=
  Presentation (fun k => N.lend k k) (fun k => netSpec (N.query k) (N.reply k))

/-- Present the routed network with the original lending order in each summand. Its request and
reply encoding may differ from the raw network's encoding. -/
abbrev RoutedPort.withLending (B : Boundary n) (net : RawPort N)
    (words : DepWordInterface (fun k =>
      netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))) :
    RoutedPort B N :=
  ⟨words, fun k => Sum.elim (B.party.card k) (net.card k), lendSum B.party.lend net.lend⟩

/-- A strict uniform certificate for the native protocol before corruption routing. -/
abbrev Family.IsQPT (F : Family B N) (net : RawPort N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => F.protocol k k C)
    (DepWordInterface.const WordInterface.empty) (B.party.words.sum net.words)
    (cardI := fun _ _ => 0) (fun _ e => e.elim) (lendSum B.party.lend net.lend)

/-- Efficient word routing lifts the original protocol certificate to the actual routed machine.
The resulting network uses the original party and network wire order at their respective ports. -/
theorem Family.IsQPT.routeCorrupt {F : Family B N} {net : RawPort N}
    {words : DepWordInterface (fun k =>
      netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))}
    (hF : F.IsQPT net)
    (hword : DepRoute.Encoding (B.party.words.sum words) (B.party.words.sum net.words)) :
    F.IsRoutedQPT (RoutedPort.withLending B net words) := by
  obtain ⟨cert⟩ := hF
  exact ⟨cert.routeCorrupt _ hword⟩

/-- The adversary lifted past the honest party port, as used by `qExecMachine`. -/
abbrev liftedAdversary (A : Adversary B N) (k : ℕ) (C : Corruptions n) :=
  (A k k C).liftRight (B.partyLend k k) (partySpec n (B.input k) (B.output k))

/-- Link the diagonal environment to the lifted adversary. This is the tester sent to the
corruption-routed protocol in the native execution. -/
abbrev linkedTester (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :=
  (DepQEnvironmentOn.diagonal Z).link (liftedAdversary A) C

/-- Reachable reply lengths at the tester's link with the lifted adversary. -/
abbrev AdversaryCap (w : RoutedPort B N) (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    Prop :=
  DepReplyCap (liftedAdversary A) (B.party.words.sum w.words)
    (B.party.words.sum B.control.words) (lendSum B.party.lend w.lend) C
    (DepQEnvironmentOn.diagonal Z)

/-- Reachable reply lengths of the corruption-routed protocol after adversary absorption. -/
abbrev ProtocolCap (w : RoutedPort B N) (F : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) : Prop :=
  DepReplyCap F.routed (DepWordInterface.const WordInterface.empty) (B.party.words.sum w.words)
    (cardI := fun _ _ => 0) (fun _ e => e.elim) C (linkedTester A C Z)

/-- Reachable reply bounds on both links of the actual protocol–adversary–tester execution. -/
abbrev ExecCap (w : RoutedPort B N) (F : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) : Prop :=
  AdversaryCap w A C Z ∧ ProtocolCap w F A C Z

/-- Uniform all-state reply bounds suffice for both reachable execution caps. -/
theorem ExecCap.of_global {w : RoutedPort B N} {F : Family B N} {A : Adversary B N}
    (C : Corruptions n) (Z : Tester B)
    (hparty : B.party.words.UniformNormalization)
    (hA : w.ReplyBounded A)
    (hF : QMachine.IsDepReplyBounded F.routed (DepWordInterface.const WordInterface.empty)
      (B.party.words.sum w.words) (cardI := fun _ _ => 0) (fun _ e => e.elim)) :
    ExecCap w F A C Z := by
  refine ⟨DepReplyCap.of_global _ C ?_, DepReplyCap.of_global _ C hF⟩
  exact QMachine.IsDepReplyBounded.liftRight hA hparty

/-- Add the adversary reply cap to the tests admitted by a profile. -/
def Profile.withAdversaryCap (p : Profile B N) : Profile B N :=
  p.andTester (AdversaryCap p.network)

/-- Admit strict QPT adversaries and strict QPT testers for which both native feedback links
have polynomial-time reachable reply caps. -/
def Profile.execCut (w : RoutedPort B N) (F : Family B N) : Profile B N where
  network := w
  adversary _ := True
  tester := ExecCap w F

/-- The added test condition is exactly the cap on reachable adversary replies. -/
@[simp] theorem Profile.tests_withAdversaryCap_iff (p : Profile B N)
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    p.withAdversaryCap.Tests A C Z ↔ p.Tests A C Z ∧ AdversaryCap p.network A C Z :=
  p.tests_andTester_iff _ A C Z

/-- Execution caps impose no additional standalone condition on the adversary. -/
@[simp] theorem Profile.eligible_execCut_iff (w : RoutedPort B N) (F : Family B N)
    (A : Adversary B N) :
    (Profile.execCut w F).Eligible A ↔
      QMachine.IsDepQPTFamily (fun k C => A k k C) w.words B.control.words
        w.lend B.control.lend :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Execution-capped test admission is strict QPT together with the two link caps. -/
@[simp] theorem Profile.tests_execCut_iff (w : RoutedPort B N) (F : Family B N)
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    (Profile.execCut w F).Tests A C Z ↔
      (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
        (lendSum B.party.lend B.control.lend) ∧ ExecCap w F A C Z :=
  Iff.rfl

/-- The native experiment runs the routed protocol against the linked tester. -/
theorem run_eq_run_linkedTester (F : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) (k : ℕ) (z : List Bool) :
    run F A C Z k z = (F.routed k C).run (linkedTester A C Z k z)
      ((linkedTester A C Z).init k z) :=
  QMachine.run_comp _ _ _ _

/-- The native closed execution is a uniform strict-QPT law, given the actual component
certificates, efficient party port operations and the two reachable reply caps. -/
theorem isQPT_run_of_reachable
    {w : RoutedPort B N} {F : Family B N} {A : Adversary B N}
    {C : Corruptions n} {Z : Tester B}
    (hparty : B.party.words.UniformNormalization)
    (hcard : DepLift.HasLendCard n B.party.words B.party.card)
    (hF : F.IsRoutedQPT w)
    (hA : QMachine.IsDepQPTFamily (fun k C => A k k C) w.words B.control.words
      w.lend B.control.lend)
    (hZ : (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
      (lendSum B.party.lend B.control.lend))
    (hcap : ExecCap w F A C Z) :
    Quantum.IsQPT encBool (run F A C Z) := by
  have linked := hZ.absorbAdversary_of_reachable hparty hcard hA C hcap.1
  have law := linked.isQPT_run_of_reachable hF C hcap.2
  exact (funext fun k => funext fun z => (run_eq_run_linkedTester F A C Z k z).symm) ▸ law

/-- A carried tester and eligible simulator produce a uniform strict-QPT ideal law when the
target tests enforce the two execution caps and the routed functionality has a certificate. -/
theorem Witness.isQPT_ideal_exec
    {p : Profile B N} {t : Profile B N'}
    {X : Family B N} {F : Family B N'} {A : Adversary B N} {S : Adversary B N'}
    (w : Witness p t X F A S) {C : Corruptions n} {Z : Tester B}
    (hcap : t.Tests S C Z → ExecCap t.network F S C Z)
    (hparty : B.party.words.UniformNormalization)
    (hcard : DepLift.HasLendCard n B.party.words B.party.card)
    (hF : F.IsRoutedQPT t.network)
    (hz : p.Tests A C Z) :
    Quantum.IsQPT encBool (run F S C Z) := by
  have ht := w.carry C Z hz
  exact isQPT_run_of_reachable hparty hcard hF w.eligible.1 ht.1 (hcap ht)

end Cslib.Crypto.Protocols.UC.Quantum.Computational
end
