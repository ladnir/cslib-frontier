/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Vacant

/-!
# The authenticated execution at an empty port
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

open LocalAmbient

variable {AQ AR : Type} {LA : ℕ → AQ → Type} [∀ k, Wires (O k)]

/-- A local protocol viewed at an uninhabited setup interface. -/
abbrev expand (D : Set I) (π : QProtocol n In Out NetQ NetR O LP LN) :
    QGlobalProtocol n In Out NetQ NetR (fun _ => vac (D × Empty)) (vac (D × Empty)) O LP LN :=
  fun k C => silent (D × Empty) (π k C)

@[expose] def addA (D : Set I) (owner : I → Option (Fin n))
    (A : QExecAdversary n In Out NetQ NetR AQ AR LP LN LA) :
    ScopedAdv n D owner In Out NetQ NetR AQ AR (fun _ => vac Empty) (vac Empty) LP LN LA where
  Reg := A.Reg
  machine k C := extend (vac (↥(access D owner C) × Empty))
    (vac (↥(access D owner C) × Empty)) (A k C)

@[expose] def addZ (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AQ AR LP LA) :
    QGlobalEnvironment n In Out AQ AR
      (fun _ => vac (↥(outside D owner C) × Empty)) (vac (↥(outside D owner C) × Empty)) LP LA where
  Reg := Z.Reg
  init := Z.init
  prog k z := ProbOracleComp.simulate (extra _ _) (Z k z)

theorem silent_port {H J : Type} (r : H → J) {K : Type} {LK F : K → Type} {P : Type}
    (M : QMachine P (vac Empty) OracleSpec.empty LK F) :
    port (vac J) (vac J) r (silent H M) = silent J M := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  simp only [silent, transform, StateT.run, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle q).run s)) (funext fun i => ?_)
  rcases i with op | ⟨u, _⟩
  · exact ProbOracleComp.simulate_query _ _
  · exact u.elim

theorem stamp_extra {W α J : Type} {L F : J → Type} (P : Set (Caller I))
    (x : ProbOracleComp (QPorts W L F) α) :
    ProbOracleComp.simulate (GlobalPort.stamp (K := L) (R := F)
        (L := vac Empty) (B := vac Empty) P)
      (ProbOracleComp.simulate (extra (vac (P × Empty)) (vac (P × Empty))) x) =
    ProbOracleComp.simulate (extra (vac (Caller I × Empty)) (vac (Caller I × Empty))) x := by
  rw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h x) (funext fun i => ?_)
  rcases i with op | ⟨u, e⟩ <;> exact ProbOracleComp.simulate_query _ _

theorem exec_empty (D : Set I) (owner : I → Option (Fin n))
    (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AQ AR LP LN LA) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AQ AR LP LA) (k : ℕ) (z : List Bool) :
    GlobalPort.exec (LG := fun _ => vac Empty) (B := vac Empty) (D := D)
        (idle (Caller I × Empty)) (expand D π) (addA D owner A) C (addZ D owner C Z) k z =
      qExec π A C Z k z := by
  have ha : GlobalPort.routeAccess (addA D owner A) k C =
      extend (vac (Caller I × Empty)) (vac (Caller I × Empty)) (A k C) := by
    refine congrArg (QMachine.mk (A k C).State (A k C).init)
      (funext fun q => funext fun s => ?_)
    exact stamp_extra (access D owner C) (((A k C).handle q).run s)
  have hz : GlobalPort.bindEnv (LG := fun _ => vac Empty) (B := vac Empty)
      (outside D owner C) (addZ D owner C Z) k z =
      ProbOracleComp.simulate (extra (vac (Caller I × Empty)) (vac (Caller I × Empty))) (Z k z) :=
    stamp_extra (outside D owner C) _
  unfold GlobalPort.exec qgExec qgExecMachine qExec qExecMachine
  rw [ha, hz, port_target]
  unfold expand
  erw [silent_port, ← transform_route (fun {_} => nullMap (Caller I × Empty))]
  erw [QMachine.run_comp_assoc, QMachine.run_comp, QMachine.run_comp, QMachine.run_comp]
  erw [link_lift, link_share, silent_link, idle_run, empty_run]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
