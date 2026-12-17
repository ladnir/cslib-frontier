/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Composing two adversaries with a shared setup

This file checks the machine identity used to lift the dummy-adversary theorem.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

variable {n : ℕ} {In Out AdvQ AdvR NetQ₁ NetR₁ NetQ₂ NetR₂ ιG OA OD : Type}
  {LP : Fin n × In → Type} {LN₁ : NetQ₁ → Type} {LN₂ : NetQ₂ → Type}
  {LAdv : AdvQ → Type} {LG GSpec : ιG → Type}

private theorem wireMap_liftNetImportsWithG {V V' β : Type} (g : V ↪ V')
    (p : ProbOracleComp (QPorts V (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec)) β) :
    ProbOracleComp.simulate (wireMap g)
        (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out)) p) =
      ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out))
        (ProbOracleComp.simulate (wireMap g) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨nq | i, e⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem gLiftAdversary_below_runFrom {Lw V β : Type}
    (D : QMachine OD (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec) LN₁
      (netSpec NetQ₁ NetR₁)) (ρ : (OA ⊕ OD) ⊕ Lw ↪ V)
    (X : ProbOracleComp (QPorts (OA ⊕ Lw) (Sum.elim LN₁ LG) (netSpec NetQ₁ NetR₁ ⊕ₒ GSpec)) β)
    (s : D.State) :
    ((D.gLiftAdversary (LP := LP) (Out := Out)).below OA ρ).runFrom
        (ProbOracleComp.simulate liftNetImportsWithG X) s =
      ProbOracleComp.simulate liftNetImportsWithG ((D.passRight.below OA ρ).runFrom X s) := by
  refine (Machine.runFrom_simulate_left ((D.gLiftAdversary (LP := LP) (Out := Out)).below OA ρ)
    (D.passRight.below OA ρ) _root_.id liftNetImportsWithG liftNetImportsWithG
    (fun q s => ?_) X s).trans (id_map _)
  rcases q with op | ⟨j | i, f⟩ <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · refine (below_handle_inl _ _ _ _ _).trans ?_
    rw [below_handle_inl, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    exact (id_map _).symm
  · exact (wireMap_liftNetImportsWithG _ _).trans (id_map _).symm
  · rfl

/-- Lift the composed adversary, or lift each adversary before composing them.
Both constructions forward the same wires to the same setup. -/
theorem gLiftAdversary_comp
    (A : QMachine OA (Sum.elim LN₁ LG) (netSpec NetQ₁ NetR₁ ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))
    (D : QMachine OD (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec) LN₁
      (netSpec NetQ₁ NetR₁)) :
    (A.comp D.passRight).gLiftAdversary (LP := LP) (Out := Out) =
      A.gLiftAdversary.comp D.gLiftAdversary := by
  have key : ∀ q (s : A.State × D.State),
      (((A.comp D.passRight).gLiftAdversary (LP := LP) (Out := Out)).handle q).run s =
        (((A.gLiftAdversary (LP := LP) (Out := Out)).comp D.gLiftAdversary).handle q).run s := by
    rintro ((p | a) | i) s
    · erw [gLiftAdversary_handle_party]
    · erw [gLiftAdversary_handle_adv, comp_handle_run_below, comp_handle_run_below,
        gLiftAdversary_handle_adv, ProbOracleComp.simulate_map, gLiftAdversary_below_runFrom]
      rfl
    · erw [gLiftAdversary_handle_setup]
  exact congrArg (QMachine.mk (A.comp D.passRight).State (A.comp D.passRight).init)
    (funext fun q => funext (key q))

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
