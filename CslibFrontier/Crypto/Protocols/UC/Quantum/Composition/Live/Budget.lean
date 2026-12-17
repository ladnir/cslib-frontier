/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Quantum forwarding at the classical call budget

A setup request forwards the original loan in one call. If the setup has no
queries, every activation uses the private branch.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Crypto.Protocols.UC.Ambient

variable {N G E F O U : Type} {I LI : N → Type} {B L : G → Type} {J LJ : E → Type}
  {K LK : F → Type} {b a : ℕ} {D : QMachine O (Sum.elim LI L) (I ⊕ₒ B) LJ J}

/-- Passing the setup through costs one call on the setup branch only. -/
theorem passRight_bound (hD : D.IsBounded b) :
    D.passRight.IsBounded (forwardBound G b) := by
  have h : b ≤ forwardBound G b := by
    unfold forwardBound
    split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨hD.1.mono h, ?_⟩
  rintro (e | g) s
  · exact (hD.2 e s).mono h
  · have : Nonempty G := ⟨g⟩
    rw [forwardBound_live]
    exact (ProbOracleComp.isQueryBounded_run_lift_query
      (E := QPorts (O ⊕ L g) (Sum.elim LI L) (I ⊕ₒ B))
      (.inr ⟨.inr g, Function.Embedding.inr⟩) s).mono (le_max_right _ _)

/-- Attaching the adversary uses the same bound as in classical UC. -/
theorem comp_passRight_bound {A : QMachine U (Sum.elim LJ L) (J ⊕ₒ B) LK K}
    (hD : D.IsBounded b) (hA : A.IsBounded a) :
    (A.comp D.passRight).IsBounded (simBound G b a) :=
  hA.comp (passRight_bound hD)

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
