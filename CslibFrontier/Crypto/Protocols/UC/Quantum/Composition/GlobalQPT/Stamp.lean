/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Pair

/-!
# Stamp before certifying the outer program and controller
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum
open scoped Cslib.OracleSpec

open Live

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}
  {G U T : Type} {LG B : G → Type}
  {f : U → G} {g : T → G}

theorem stampWrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G)
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    wrap L₂ NR₂ LG B f M = wrap L₂ NR₂ LG B id (right LG B f M) := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  · simp only [right, StateT.run]
    erw [ProbOracleComp.simulate_simulate]
    refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle (.inl x)).run s))
      (funext fun i => ?_)
    rcases i with op | ⟨p | u, e⟩ <;> exact (ProbOracleComp.simulate_query _ _).symm
  · simp only [right, StateT.run]
    erw [ProbOracleComp.simulate_simulate]
    congr 2
    funext i
    rcases i with op | ⟨p | u, e⟩ <;> exact (ProbOracleComp.simulate_query _ _).symm
  · rfl

theorem stampController (LP : Fin n × In → Type) (LN : NetQ → Type) (Out NetR : Type)
    (LG B : G → Type) (g : T → G)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    controller LP LN Out NetR LG B g S =
      controller LP LN Out NetR LG B id (right LG B g S) := by
  refine congrArg (QMachine.mk S.State S.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  · rfl
  · rfl
  · simp only [right, StateT.run]
    erw [ProbOracleComp.simulate_simulate]
    congr 2
    funext i
    rcases i with op | ⟨p | u, e⟩ <;> exact (ProbOracleComp.simulate_query _ _).symm

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
