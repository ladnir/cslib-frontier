/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Exchange
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Local quantum composition endpoints
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}
  [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]

/-- In the real execution the child dummy receives the absorbed outer test. -/
theorem qExec_compose_dummy
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁) (C : Finset (Fin n))
    (Z : QEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose ρ π) (qDummyAdversary n _ _ _) C Z k z =
      qExec π (qDummyAdversary n _ _ _) C (qAbsorbHybrid C ρ Z) k z := by
  rw [qExec_dummyAdversary, qExec_dummyAdversary]
  unfold QProtocol.compose
  rw [QMachine.routeCorrupt_comp]
  exact QMachine.run_comp _ _ _ _

/-- The ideal execution uses exactly the same absorbed test, independently of the simulator. -/
theorem qExec_compose_hybridSim
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂)
    (S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k))) (C : Finset (Fin n))
    (Z : QEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose ρ φ) (qHybridSim LP LN Out NetR S) C Z k z =
      qExec φ S C (qAbsorbHybrid C ρ Z) k z := by
  unfold qExec
  rw [qExecMachine_compose_run]
  refine (QMachine.hybrid_swap_run C (ρ k C) (S k C) ((φ k C).routeCorrupt C)
    (Z k z) (Z.init k z)).trans ?_
  rw [QMachine.run_comp_assoc]
  exact QMachine.run_comp _ _ _ _

/-- Absorption and replacement preserve the exact advantage against every outer adversary. -/
theorem qAdvantage_compose {AdvQ AdvR : Type} {LA : ℕ → AdvQ → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁)
    (φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂)
    (S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LA)
    (k : ℕ) (z : List Bool) :
    qAdvantage (QProtocol.compose ρ π) (QProtocol.compose ρ φ) A
        (qCompSim (qHybridSim LP LN Out NetR S) A) C Z k z =
      qAdvantage π φ (qDummyAdversary n _ _ _) S C
        (qAbsorbHybrid C ρ (qAbsorbAdversary C A Z)) k z := by
  unfold qAdvantage
  rw [qExec_eq_exec_dummy _ A, qExec_compSim, qExec_compose_dummy, qExec_compose_hybridSim]

end Cslib.Crypto.Protocols.UC.Quantum
