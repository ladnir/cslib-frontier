/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages
public import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Classical participants in two-controller executions

A classical adversary forwards its network requests through its classical port. A classical
environment keeps its separate ports for party and adversary calls. Their old machine states,
typed replies and private samples are retained. The two-controller execution then has the same
result as native UC for every initial joint density.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

open Cslib.Quantum
open OracleComp (sumHandler)

variable {ιP ιN ιE : Type} {P : ιP → Type} {N : ιN → Type} {E : ιE → Type} {α : Type}

/-- A classical adversary uses only the network port of its local controller. -/
@[expose] def classicalAdversary (A : Machine N E) : Machine (LocalPort N) E where
  State := A.State
  init := A.init
  handle q s :=
    ProbOracleComp.simulate (fun n => ProbOracleComp.query (.inr n)) ((A.handle q).run s)

/-- A classical environment calls the endpoint or the adversary through their typed ports. -/
@[expose] def classicalEnvironment (Z : ProbOracleComp (P ⊕ₒ E) α) :
    ProbOracleComp (LocalPort P ⊕ₒ E) α :=
  ProbOracleComp.simulate (sumHandler
    (fun p => ProbOracleComp.query (.inl (.inr p))) (fun q => ProbOracleComp.query (.inr q))) Z

variable {z a x y : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private theorem classicalActivation (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (p : ProbOracleComp N α)
    (s : JointRegisters z a Ref M.State) :
    ProbOracleComp.runWith (adversaryPort M H)
      (ProbOracleComp.simulate (fun n => ProbOracleComp.query (.inr n)) p) s =
      (Machine.closeEval (M.runFrom (Machine.liftRightProgram P p) s.serviceState)).map
        (fun v => (v.1, { s with serviceState := v.2 })) := by
  rw [ProbOracleComp.runWith_simulate, ← Machine.runWith_closeHandle]
  have split : (fun q t => Machine.closeEval ((M.handle q).run t)) =
      sumHandler (spec₁ := P) (spec₂ := N) (m := StateT M.State PMF)
        (fun q t => Machine.closeEval ((M.handle (.inl q)).run t))
        (fun q t => Machine.closeEval ((M.handle (.inr q)).run t)) := by
    funext q t
    cases q <;> rfl
  rw [split, runWith_liftRightProgram]
  symm
  apply ProbOracleComp.runWith_map_state _ _ (fun t => ({ s with serviceState := t } :
    JointRegisters z a Ref M.State))
  intro q t
  rw [ProbOracleComp.runWith_query, adversaryPort_endpoint]

/-- Both embedded programs retain their native final states and preserve the initial density. -/
theorem runWith_classical (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine N E) (Z : ProbOracleComp (P ⊕ₒ E) α)
    (t : A.State) (s : JointRegisters z a Ref M.State) :
    ProbOracleComp.runWith (separateHandler M H (classicalAdversary A)) (classicalEnvironment Z)
      (t, s) =
      (Machine.closeEval (((Machine.liftRight P A).comp M).runFrom Z (t, s.serviceState))).map
        (fun (reply, actor, endpoint) => (reply, actor, { s with serviceState := endpoint })) := by
  rw [classicalEnvironment, ProbOracleComp.runWith_simulate]
  erw [← Machine.runWith_closeHandle ((Machine.liftRight P A).comp M) Z
    (t, s.serviceState)]
  symm
  refine ProbOracleComp.runWith_map_state (spec := P ⊕ₒ E)
    (fun q t => Machine.closeEval ((((Machine.liftRight P A).comp M).handle q).run t)) _
    (fun t : A.State × M.State => (t.1, { s with serviceState := t.2 })) ?_ Z (t, s.serviceState)
  rintro (q | q) ⟨t, m⟩
  · dsimp only [sumHandler]
    erw [ProbOracleComp.runWith_query, separateHandler_direct, environmentPort_endpoint]
    simp only [Machine.comp, Machine.liftRight, StateT.run, StateT.lift, bind_pure_comp,
      Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    rfl
  · dsimp only [sumHandler]
    erw [ProbOracleComp.runWith_query, separateHandler_activate]
    change _ = (ProbOracleComp.runWith (adversaryPort M H)
      (ProbOracleComp.simulate (fun n => ProbOracleComp.query (.inr n)) ((A.handle q).run t))
      { s with serviceState := m }).map (fun ((reply, actor), joint) => (reply, actor, joint))
    erw [classicalActivation M H ((A.handle q).run t) { s with serviceState := m }]
    simp only [Machine.comp, Machine.liftRight, StateT.run, Machine.closeEval_map, PMF.map_comp]
    rfl

/-- The initialized two-controller execution recovers classical execution, including the order of
the endpoint's and adversary's initial samples. -/
theorem run_classical (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine N E) (Z : ProbOracleComp (P ⊕ₒ E) α)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) :
    run M H (classicalAdversary A) (classicalEnvironment Z) ρ hρ =
      (((Machine.liftRight P A).comp M).run Z).eval := by
  change _ = Machine.closeEval (((Machine.liftRight P A).comp M).link Z)
  unfold run
  rw [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample]
  change _ = ((do let m ← M.init; let t ← A.init; return (t, m)) : ProbComp _).eval.bind _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  erw [PMF.bind_bind]
  apply congrArg (PMF.bind M.init.eval)
  funext m
  erw [PMF.bind_bind]
  apply congrArg (PMF.bind A.init.eval)
  funext t
  erw [PMF.pure_bind]
  erw [runWith_classical M H A Z t (⟨ρ, hρ, m⟩ : JointRegisters z a Ref M.State)]
  erw [PMF.map_comp, Machine.closeEval_map]
  rfl

/-- A native UC protocol with its ordinary corruption router has exactly its classical
environment-output law when both controllers forward only classical requests. -/
theorem run_eq_exec {n : ℕ} {I O NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n I O NetQ NetR) (A : ExecAdversary n I O NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n I O AdvQ AdvR) (k : ℕ) (aux : List Bool)
    (H : (Fin x → Bool) → Fin y → Bool)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) :
    run (corruptRouter C (π k C)) H (classicalAdversary (A k C))
      (classicalEnvironment (Z k aux)) ρ hρ = (exec π A C Z k aux).eval :=
  run_classical (corruptRouter C (π k C)) H (A k C) (Z k aux) ρ hρ

end Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages
