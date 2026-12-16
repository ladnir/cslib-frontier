/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Dummy

/-!
# Computational dummy lifting with authenticated global access

The semantic equalities hold for arbitrary scoped callers. Transporting a computational
witness additionally requires the profiles to admit the attached simulator and the
absorbed tester, and to carry the original tester across the replacement.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}

/-- Reuse the protocol with its original positions under the routed control interface. -/
@[expose] def Family.onDummy (X : Family d B N') (w : RoutedPort B N) :
    Family d (dummyBoundary w) N' where
  reg := X.reg
  wires := X.wires
  protocol := X.protocol

/-- The forwarding adversary does not need a direct setup call. -/
@[expose] def dummyAdversary (w : RoutedPort B N) : Adversary d (dummyBoundary w) N :=
  fun k => Quantum.GlobalPort.dummy (d.held k) (d.owner k) (d.lend k) (d.reply k)
    (B.partyLend k) (N.lend k)

/-- Run the adversary inside the tester, preserving the authenticated origin of each call. -/
@[expose] def absorbAdversary (w : RoutedPort B N) (C : Corruptions n) (A : Adversary d B N)
    (Z : Tester d B C) : Tester d (dummyBoundary w) C :=
  fun k => Quantum.GlobalPort.scopedJoint (A k) C (Z k)

/-- Give the original adversary the core simulator's control port and direct setup access. -/
@[expose] def compSim {w : RoutedPort B N} (D : Adversary d (dummyBoundary w) N')
    (A : Adversary d B N) : Adversary d B N' :=
  fun k => Quantum.GlobalPort.compSim (A k) (D k)

variable {w : RoutedPort B N} {p : Profile d B N} {t : Profile d B N'}
  {pDum : Profile d (dummyBoundary w) N} {tDum : Profile d (dummyBoundary w) N'}
  {G : Setup d} {X : Family d B N} {F : Family d B N'} {A : Adversary d B N}
  {D : Adversary d (dummyBoundary w) N'}

/-- The dummy and the absorbed tester reproduce the real output for every auxiliary word. -/
theorem run_eq_run_dummy (G : Setup d) (X : Family d B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) :
    run G X A C Z = run G (X.onDummy w) (dummyAdversary w) C (absorbAdversary w C A Z) := by
  funext k z
  exact Quantum.GlobalPort.exec_eq_dummy (G k) (X.protocol k) (A k) C (Z k) k z

/-- Attachment gives the core simulator the very same absorbed tester. -/
theorem run_compSim (G : Setup d) (F : Family d B N') (D : Adversary d (dummyBoundary w) N')
    (A : Adversary d B N) (C : Corruptions n) (Z : Tester d B C) :
    run G F (compSim D A) C Z = run G (F.onDummy w) D C (absorbAdversary w C A Z) := by
  funext k z
  exact Quantum.GlobalPort.exec_compSim (A k) (D k) (G k) (F.protocol k) C (Z k) k z

/-- Transport one dummy witness under explicit profile closure hypotheses. -/
theorem Witness.of_dummy
    (child : Witness G pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : t.Eligible (compSim D A))
    (habsorb : ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z))
    (hcarry : ∀ C Z, p.Tests A C Z →
      tDum.Tests D C (absorbAdversary w C A Z) → t.Tests (compSim D A) C Z) :
    Witness G p t X F A (compSim D A) := by
  refine ⟨hsim, fun C Z hz => hcarry C Z hz (child.carry C _ (habsorb C Z hz)), ?_⟩
  intro C Z hz
  rw [run_eq_run_dummy (w := w), run_compSim]
  exact child.close C _ (habsorb C Z hz)

/-- One core simulator suffices for every eligible adversary when the profiles are closed
under attachment, absorption and transport of the original test. -/
theorem EmulatesOn.of_dummy
    (child : Witness G pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : ∀ A, p.Eligible A → t.Eligible (compSim D A))
    (habsorb : ∀ A, p.Eligible A → ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z))
    (hcarry : ∀ A, p.Eligible A → ∀ C Z, p.Tests A C Z →
      tDum.Tests D C (absorbAdversary w C A Z) → t.Tests (compSim D A) C Z) :
    EmulatesOn G p t X F := by
  intro A ha
  exact ⟨compSim D A, child.of_dummy (hsim A ha) (habsorb A ha) (hcarry A ha)⟩

/-- For the unrestricted target profile, carrying the original test is automatic.
The two remaining obligations are uniform QPT for the attachment and admission of
the absorbed tester by the dummy profile. -/
theorem EmulatesOn.of_dummy_all {v : RoutedPort B N'}
    (child : Witness G pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : ∀ A, p.Eligible A → (Profile.all v).Eligible (compSim D A))
    (habsorb : ∀ A, p.Eligible A → ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z)) :
    EmulatesOn G p (Profile.all v) X F :=
  .of_dummy child hsim habsorb fun _ _ _ _ hz _ => ⟨hz.1, trivial⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
