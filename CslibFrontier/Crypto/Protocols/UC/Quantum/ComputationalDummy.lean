/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalComposition
public import CslibFrontier.Crypto.Protocols.UC.Quantum.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp

/-!
# Dummy-adversary lifting for computational quantum UC

Simulating the forwarding adversary suffices to construct a black-box witness against a general
adversary when the attached simulator is eligible and the two tester transports are admitted.
`Witness.of_dummy` matches the classical profile rule. It uses the same absorbed environment on
both sides, with the output laws given by the native execution theorems.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum DepWordInterface

variable {n : ℕ} {B : Boundary n} {N N' : Network}

/-- Keep the party interface and use the source's corruption-routed network as the control port. -/
def dummyBoundary (w : RoutedPort B N) : Boundary n where
  input := B.input
  output := B.output
  query k := RoutedNetQ n (B.input k) (N.query k)
  reply k := RoutedNetR (B.output k) (N.reply k)
  partyLend := B.partyLend
  controlLend k j := Sum.elim (B.partyLend k j) (N.lend k j)
  party := B.party
  control := w

/-- The same protocol under the dummy adversary's control interface. -/
def Family.onDummy (X : Family B N') (w : RoutedPort B N) : Family (dummyBoundary w) N' where
  reg := X.reg
  wires := X.wires
  protocol := X.protocol

/-- The forwarding adversary on the source's routed network. -/
def dummyAdversary (w : RoutedPort B N) : Adversary (dummyBoundary w) N :=
  fun _ => qDummyAdversary n _ _ _

/-- Move the adversary and its register into the tester at the dummy interface. -/
def absorbAdversary (w : RoutedPort B N) (C : Corruptions n) (A : Adversary B N)
    (Z : Tester B) : Tester (dummyBoundary w) :=
  fun k => qAbsorbAdversary C (A k) (Z k)

/-- The simulator obtained by placing the original adversary in front of the core simulator. -/
def compSim {w : RoutedPort B N} (D : Adversary (dummyBoundary w) N') (A : Adversary B N) :
    Adversary B N' :=
  fun k => qCompSim (D k) (A k)

/-- At the source, absorption followed by the actual forwarding adversary preserves the run. -/
theorem run_eq_run_dummy {w : RoutedPort B N} (X : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) :
    run X A C Z = run (X.onDummy w) (dummyAdversary w) C (absorbAdversary w C A Z) := by
  funext k z
  exact qExec_eq_exec_dummy (X.protocol k) (A k) C (Z k) k z

/-- At the target, the attached simulator has the run of the core simulator against the same
absorbed tester. -/
theorem run_compSim {w : RoutedPort B N} (F : Family B N') (D : Adversary (dummyBoundary w) N')
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    run F (compSim D A) C Z = run (F.onDummy w) D C (absorbAdversary w C A Z) := by
  funext k z
  exact qExec_compSim (F.protocol k) (D k) (A k) C (Z k) k z

variable {w : RoutedPort B N} {p : Profile B N} {t : Profile B N'}
  {pDum : Profile (dummyBoundary w) N} {tDum : Profile (dummyBoundary w) N'}
  {X : Family B N} {F : Family B N'} {A : Adversary B N}
  {D : Adversary (dummyBoundary w) N'}

/-- Lift a dummy-adversary witness through the native absorber and attached simulator. The three
premises certify simulator eligibility, admission of the absorbed tester at the source, and
admission of the original tester at the target after the dummy witness carries it. -/
theorem WitnessWith.of_dummy {rel : Run → Run → Prop}
    (child : WitnessWith rel pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : t.Eligible (compSim D A))
    (habsorb : ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z))
    (hcarry : ∀ C Z, p.Tests A C Z →
      tDum.Tests D C (absorbAdversary w C A Z) → t.Tests (compSim D A) C Z) :
    WitnessWith rel p t X F A (compSim D A) := by
  apply child.transport hsim (fun C Z hz => hcarry C Z hz (child.carry C _ (habsorb C Z hz)))
  exact fun C Z hz =>
    ⟨C, absorbAdversary w C A Z, habsorb C Z hz, run_eq_run_dummy X A C Z, run_compSim F D A C Z⟩

/-- Computational dummy-adversary lifting for uniform strict-PPT auxiliary samplers. -/
theorem Witness.of_dummy
    (child : Witness pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : t.Eligible (compSim D A))
    (habsorb : ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z))
    (hcarry : ∀ C Z, p.Tests A C Z →
      tDum.Tests D C (absorbAdversary w C A Z) → t.Tests (compSim D A) C Z) :
    Witness p t X F A (compSim D A) :=
  WitnessWith.of_dummy child hsim habsorb hcarry

/-- With unrestricted profiles, polynomial intermediate word widths and a per-activation
imported-call bound on the outer adversary suffice for attachment. Polynomial control reply
widths and uniform party-port operations suffice for absorption. The tester keeps its original
certificate at the target. -/
theorem Witness.of_dummy_all {w' : RoutedPort B N'}
    (child : Witness (Profile.all (B := dummyBoundary w) w)
      (Profile.all (B := dummyBoundary w) w') (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (ha : (Profile.all w).Eligible A)
    (networkWidth : Widths w.words) (controlWidth : Widths B.control.words)
    (partyNorm : B.party.words.UniformNormalization)
    (partyCard : DepLift.HasLendCard n B.party.words B.party.card)
    (budget : Polynomial ℕ) (hBudget : Adversary.ImportedCalls (B := B) (N := N) A budget) :
    Witness (Profile.all w) (Profile.all w') X F A (compSim D A) := by
  refine Witness.of_dummy child ?_ ?_ (fun _ _ hz _ => hz)
  · obtain ⟨a⟩ := ha.1
    obtain ⟨d⟩ := child.eligible.1
    exact ⟨⟨a.compOfImportedBound d networkWidth.reply networkWidth.reply_le
      networkWidth.request networkWidth.request_le budget hBudget⟩, trivial⟩
  · intro C Z hz
    have hReply : Presentation.ReplyBounded w A :=
      controlWidth.bounded (fun k C => A k k C) w.words w.lend
    exact ⟨DepQEnvironmentOn.IsQPT.absorbAdversary
      (M := fun k C => A k k C) (Z := DepQEnvironmentOn.diagonal Z)
      (iL := B.party.words) (lendL := B.party.lend)
      (iE := B.control.words) (lendE := B.control.lend)
      (iR := w.words) (lendR := w.lend) hz.1 partyNorm partyCard ha.1 hReply C, trivial⟩

/-- A single dummy witness suffices for every adversary in the imported-call profile.
The core simulator's imported-call bound multiplies the outer adversary's budget.
The original tester retains its own clock. The absorbed tester only needs strict QPT. -/
theorem EmulatesOn.of_dummy {w' : RoutedPort B N'}
    (child : Witness (Profile.all (B := dummyBoundary w) w)
      (Profile.all (B := dummyBoundary w) w') (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (width : Widths w.words)
    (partyNorm : B.party.words.UniformNormalization)
    (partyCard : DepLift.HasLendCard n B.party.words B.party.card)
    (budget : Polynomial ℕ)
    (hBudget : Adversary.ImportedCalls (B := dummyBoundary w) (N := N') D budget) :
    EmulatesOn (Profile.importBounded w) (Profile.importBounded w') X F := by
  intro A ha
  refine ⟨compSim D A, Witness.of_dummy child ?_ ?_ (fun _ _ hz _ => hz)⟩
  · exact Profile.Eligible.attach (O := fun k => (D k).Reg) ha width
      (fun k j C => D k j C) child.eligible.1 budget hBudget
  · intro C Z hz
    exact ⟨DepQEnvironmentOn.IsQPT.absorbAdversary
      (M := fun k C => A k k C) (Z := DepQEnvironmentOn.diagonal Z)
      (iL := B.party.words) (lendL := B.party.lend)
      (iE := B.control.words) (lendE := B.control.lend)
      (iR := w.words) (lendR := w.lend) hz.1 partyNorm partyCard ha.1 ha.2.1 C, trivial⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational
