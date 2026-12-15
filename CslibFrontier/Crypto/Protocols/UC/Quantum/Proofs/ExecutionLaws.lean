/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Proofs.FunctionalityLaws

/-!
# Classical actors in the quantum UC execution

Proofs of the obligations stated in `CslibFrontier.Crypto.Protocols.UC.Quantum.Execution`.

With a classical adversary and environment (`ExecAdversary.toQ`, `Environment.toQ`), the world
never issues a device call: the linked program is the private sampling of the classical execution
of the protocol closed by the hybrid's classical port. Its `runWith` law, from any joint initial
state, is therefore that execution's law.

## Main results

* `qexec_classical_hybrid`: classical actors recover the classical execution of the protocol
  closed by the hybrid's classical port, for every joint initial state.
* `qexec_classical`: with no hybrid, classical actors recover `UC.exec` exactly.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

namespace ExecutionLaws

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
  {LG QG : ιG → Type} {α β : Type}

/-- A hybrid serving callers with wires `V` runs a lifted classical program as its classical
port does, as private sampling. -/
theorem serve_runFrom_liftRightProgram (G : QFunctionality Ih LG QG) (V : Type)
    (Y : ProbOracleComp Ih β) (s : G.State) :
    (G.serve V).runFrom (Machine.liftRightProgram (QPorts V LG QG) Y) s =
      ProbOracleComp.sample (Machine.closeProgram (G.classical.runFrom Y s)) := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
    erw [Machine.runFrom_bind (G.serve V), Machine.runFrom_sample (G.serve V), bind_map_left,
      Machine.runFrom_bind G.classical, Machine.runFrom_sample G.classical, bind_map_left,
      Machine.closeProgram_bind, Machine.closeProgram_sample, ProbOracleComp.sample_bind]
    exact bind_congr fun a => ih a s
  | query_bind c cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
    erw [Machine.runFrom_bind (G.serve V), Machine.runFrom_query (G.serve V),
      Machine.runFrom_bind G.classical, Machine.runFrom_query G.classical,
      Machine.closeProgram_bind, ProbOracleComp.sample_bind]
    change ProbOracleComp.sample ((G.onClassical c).run s) >>= _ =
      ProbOracleComp.sample
        (Machine.closeProgram (ProbOracleComp.sample ((G.onClassical c).run s))) >>= _
    rw [Machine.closeProgram_sample]
    exact bind_congr fun x => ih x.1 x.2

/-- An adversary activation lifted past its quantum ports, with its imports translated by
`hostCall`, is the activation lifted past the party port and then past the quantum ports. -/
theorem simulate_hostCall_liftRightProgram {ιP ιN : Type} {P : ιP → Type} {N : ιN → Type}
    {WA V : Type} (r : WA ↪ V) (prog : ProbOracleComp N β) :
    ProbOracleComp.simulate (hostCall (LG := LG) (QG := QG) (P := P) (N := N) r)
        (Machine.liftRightProgram (QPorts WA LG QG) prog) =
      Machine.liftRightProgram (QPorts V LG QG) (Machine.liftRightProgram P prog) := by
  induction prog using ProbOracleComp.induction with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]
    rfl

/-- SPIKE (global setup). A classical environment's call, made through `envCall` and lifted to the
ports of an environment that may also call the setup. -/
abbrev genvCall {W : Type} (q : (Fin n × In) ⊕ AdvQ) :
    ProbOracleComp (qexecSpec n In Out AdvQ AdvR W (Fin 0) LG QG)
      (execSpec n In Out AdvQ AdvR q) :=
  ProbOracleComp.simulate envLift (envCall q)

variable (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
  {wA wZ : ℕ → ℕ}

/-- One call of a classical environment, made through `envCall` (SPIKE: and lifted by `envLift`),
is answered by the machine in front of a classical adversary as by the classical adversary lifted
past the quantum ports. -/
theorem front_runFrom_envCall (q : (Fin n × In) ⊕ AdvQ) (sA : (A κ C).State) :
    (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
        ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)).runFrom
        (genvCall (LG := LG) (QG := QG) q) sA =
      Machine.liftRightProgram (QPorts (Fin (wZ κ) ⊕ Fin (wA κ)) LG QG)
        (((liftAdversary (In := In) (Out := Out) (A κ C)).handle q).run sA) := by
  rcases q with p | a
  · simp only [genvCall, envCall, ProbOracleComp.simulate_query, envLift]
    refine (Machine.runFrom_query (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
      ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)) _ sA).trans
      ?_
    rfl
  · simp only [genvCall, envCall, ProbOracleComp.simulate_query, envLift]
    refine (Machine.runFrom_query (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
      ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)) _ sA).trans
      ?_
    exact simulate_hostCall_liftRightProgram _ (((A κ C).handle a).run sA)

/-- A classical environment run against the machine in front of a classical adversary is the
classical adversary's run, lifted past the quantum ports. -/
theorem front_runFrom_simulate (Zp : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA : (A κ C).State) :
    (front (P := partySpec n In Out) (WZ := Fin (wZ κ))
        ((ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) (LG := LG) (QG := QG) A) κ C)).runFrom
        (ProbOracleComp.simulate (genvCall (LG := LG) (QG := QG)) Zp) sA =
      Machine.liftRightProgram (QPorts (Fin (wZ κ) ⊕ Fin (wA κ)) LG QG)
        ((liftAdversary (In := In) (Out := Out) (A κ C)).runFrom Zp sA) := by
  induction Zp using ProbOracleComp.induction generalizing sA with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_sample]
    exact bind_congr fun a => ih a sA
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.liftRightProgram_bind, front_runFrom_envCall]
    exact bind_congr fun x => ih x.1 x.2

/-- With classical actors, a classical environment run against the world, from any state, is the
private sampling of its run against the classical execution machine of the protocol closed by the
hybrid's classical port. -/
theorem world_runFrom_simulate (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (Zp : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (s : (world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).State) :
    (world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).runFrom
        (ProbOracleComp.simulate (genvCall (LG := LG) (QG := QG)) Zp) s =
      ProbOracleComp.sample (Machine.closeProgram
        (((liftAdversary (A κ C)).comp ((corruptRouter C (π κ C)).comp (G κ).classical)).runFrom
          Zp s)) := by
  rcases s with ⟨sA, sπ, sG⟩
  conv_lhs =>
    unfold world backend
    erw [Machine.runFrom_comp, front_runFrom_simulate, Machine.runFrom_comp,
      Machine.runFrom_liftRight_liftRightProgram, serve_runFrom_liftRightProgram]
  conv_rhs =>
    erw [Machine.runFrom_comp, Machine.runFrom_comp, Machine.closeProgram_map,
      Machine.closeProgram_map, ProbOracleComp.sample_map, ProbOracleComp.sample_map]
  rfl

/-- With classical actors, the linked world is the private sampling of the classical execution of
the protocol closed by the hybrid's classical port. -/
theorem world_link_simulate (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) (Zp : ProbOracleComp (execSpec n In Out AdvQ AdvR) α) :
    (world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).link
        (ProbOracleComp.simulate (genvCall (LG := LG) (QG := QG)) Zp) =
      ProbOracleComp.sample (Machine.closeProgram
        (((liftAdversary (A κ C)).comp ((corruptRouter C (π κ C)).comp (G κ).classical)).link
          Zp)) := by
  simp only [Machine.link, world_runFrom_simulate, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_map]
  rfl

/-- The classical port of no hybrid leaves every program unchanged and keeps its state. -/
theorem none_classical_runFrom (X : ProbOracleComp OracleSpec.empty β)
    (s : QFunctionality.none.classical.State) :
    QFunctionality.none.classical.runFrom X s = (fun b => (b, s)) <$> X := by
  induction X using ProbOracleComp.induction generalizing s with
  | pure b => rfl
  | sample_bind k cont ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, ih, map_bind]
  | query_bind q cont ih => exact q.elim

/-- Linking a program against the classical port of no hybrid leaves it unchanged. -/
theorem none_classical_link (X : ProbOracleComp OracleSpec.empty β) :
    QFunctionality.none.classical.link X = X := by
  simp only [Machine.link, none_classical_runFrom, Functor.map_map, id_map']
  rfl

end ExecutionLaws

open ExecutionLaws

/-- **Classical agreement, hybrid form**: classical actors recover the classical execution of the
protocol closed by the hybrid's classical port, for every joint initial state. -/
theorem qexec_classical_hybrid : QexecClassicalHybrid := by
  intro n In Out NetQ NetR AdvQ AdvR ιh ιG Ih LG QG wZ wA Ref _ _ π G A C Z κ z ρ
  change (ProbOracleComp.runWith jointHandler
    ((world π G (ExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C (wZ κ) κ).link
      (ProbOracleComp.simulate envLift (ProbOracleComp.simulate envCall (Z κ z)))) ρ).map
        Prod.fst =
    ProbComp.eval (Machine.closeProgram (((liftAdversary (A κ C)).comp
      (corruptRouter C ((π κ C).comp (G κ).classical))).link (Z κ z)))
  rw [ProbOracleComp.simulate_simulate]
  erw [world_link_simulate]
  rw [ProbOracleComp.runWith_sample, PMF.map_comp,
    show corruptRouter C ((π κ C).comp (G κ).classical) =
      (corruptRouter C (π κ C)).comp (G κ).classical from corruptRouter_comp C _ _]
  exact PMF.map_id _

/-- **Classical agreement**: with no hybrid, classical actors recover `UC.exec` exactly, for every
joint initial state. -/
theorem qexec_classical : QexecClassical := by
  intro n In Out NetQ NetR AdvQ AdvR wZ wA Ref _ _ π A C Z κ z ρ
  rw [qexec_classical_hybrid π (fun _ => QFunctionality.none) A C Z κ z ρ]
  change ProbComp.eval (((liftAdversary (A κ C)).comp
      (corruptRouter C ((π κ C).comp QFunctionality.none.classical))).run (Z κ z)) =
    ProbComp.eval (((liftAdversary (A κ C)).comp (corruptRouter C (π κ C))).run (Z κ z))
  rw [show corruptRouter C ((π κ C).comp QFunctionality.none.classical) =
      (corruptRouter C (π κ C)).comp QFunctionality.none.classical from corruptRouter_comp C _ _]
  simp only [Machine.run_comp]
  rw [Machine.run, none_classical_link, ← Machine.run]

end Cslib.Crypto.Protocols.UC.Quantum
