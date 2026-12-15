/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Widths
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Reply

/-!
# Attaching a controller to a quantum UC adversary

A controller supplies the old routed port using the new routed port. An eligible
adversary remains eligible after this attachment when the controller has a uniform
strict QPT certificate, polynomial imported-call bounds, and polynomial intermediate
port widths.

## Main results

* `Profile.Eligible.attach` certifies the native composed adversary. Its imported-call
  budget is the product of the two per-activation budgets.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum DepWordInterface

variable {n : ℕ}

/-- A native family importing the new routed network and exporting the old routed network. -/
abbrev Controller (B : Boundary n) (N N' : Network) (O : ℕ → ℕ → Type) :=
  ∀ k j, Finset (Fin n) →
    QMachine (O k j) (Sum.elim (B.partyLend k j) (N'.lend k j))
      (netSpec (RoutedNetQ n (B.input k) (N'.query k)) (RoutedNetR (B.output k) (N'.reply k)))
      (Sum.elim (B.partyLend k j) (N.lend k j))
      (netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))

variable {B : Boundary n} {N N' : Network} {O : ℕ → ℕ → Type} [∀ k j, Wires (O k j)]

/-- Put the controller behind the adversary's imports while preserving its control port. -/
@[expose] def Adversary.attach (A : Adversary B N) (M : Controller B N N' O) : Adversary B N' :=
  fun k =>
    { Reg := fun j => (A k).Reg j ⊕ O k j
      wires := fun j => inferInstanceAs (Wires ((A k).Reg j ⊕ O k j))
      machine := fun j C => (A k j C).comp (M k j C) }

/-- Attachment preserves strict QPT, polynomial reply length, and the imported-call clock. -/
theorem Profile.Eligible.attach {w : RoutedPort B N} {w' : RoutedPort B N'}
    {A : Adversary B N} (ha : (Profile.importBounded w).Eligible A)
    (width : DepWordInterface.Widths w.words) (M : Controller B N N' O)
    (hm : QMachine.IsDepQPTFamily (fun k C => M k k C) w'.words w.words w'.lend w.lend)
    (b : Polynomial ℕ) (hc : ∀ k C, ImportedBound (M k k C) (b.eval k)) :
    (Profile.importBounded w').Eligible (Adversary.attach (B := B) (N := N) (N' := N') A M) := by
  obtain ⟨p, hp⟩ := ha.2.2
  obtain ⟨a⟩ := ha.1
  obtain ⟨m⟩ := hm
  refine ⟨⟨a.compOfImportedBound m width.reply width.reply_le width.request width.request_le p hp⟩,
    QMachine.IsDepReplyBounded.comp ha.2.1 width.reply width.reply_le, p * b, ?_⟩
  intro k C
  simpa only [Adversary.attach, Polynomial.eval_mul] using (hp k C).comp (hc k C)

/-- A certified environment can run an admitted adversary internally. The
result holds for every fixed corruption set used by a reduction, even if the
original experiment uses a different fixed set. -/
theorem Profile.Tests.absorb {w : RoutedPort B N} {A : Adversary B N}
    {C : Corruptions n} {Z : Tester B} (hz : (Profile.bounded w).Tests A C Z)
    (ha : (Profile.bounded w).Eligible A) (hn : B.party.words.UniformNormalization)
    (hc : DepLift.HasLendCard n B.party.words B.party.card) (D : Finset (Fin n)) :
    (DepQEnvironmentOn.diagonal (fun k => qAbsorbAdversary D (A k) (Z k))).IsQPT
      (B.party.words.sum w.words) (lendSum B.party.lend w.lend) :=
  DepQEnvironmentOn.IsQPT.absorbAdversary
    (M := fun k D => A k k D) (Z := DepQEnvironmentOn.diagonal Z)
    (iL := B.party.words) (lendL := B.party.lend)
    (iE := B.control.words) (lendE := B.control.lend)
    (iR := w.words) (lendR := w.lend) hz.1 hn hc ha.1 ha.2.1 D

end Cslib.Crypto.Protocols.UC.Quantum.Computational
