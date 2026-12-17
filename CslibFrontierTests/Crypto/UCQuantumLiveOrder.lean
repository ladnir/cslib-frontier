/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (quantum composition regression)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Game

/-!
# A shared setup can observe an invalid exchange of requests
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open Cslib.Crypto.Protocols.UC.GlobalPort

abbrev Loans := Stamped Bool (fun _ : Unit => Empty)
abbrev History := Stamped Bool (fun _ : Unit => List (Caller Bool))

/-- Return the previous callers, newest first, then record this one. -/
def recorder : QGlobalSetup (fun _ => Loans) History := fun _ =>
  { State := List (Caller Bool)
    init := pure []
    handle := fun q s => pure (s, q.1 :: s) }

abbrev D₀ : Set Bool := {false}
abbrev E₀ : Set Bool := {true}

theorem apart : Disjoint D₀ E₀ := by
  simp [D₀, E₀]

def child : Caller Bool × Unit := inside D₀ (⟨false, rfl⟩, ())

def siblingCall : Caller Bool × Unit :=
  install _ (sibling apart (fun _ : Bool => (none : Option (Fin 1))) ∅ (⟨true, rfl⟩, ()))

abbrev Probe := QPorts Empty Loans History

def ask (x : Caller Bool × Unit) : ProbOracleComp Probe (List (Caller Bool)) :=
  ProbOracleComp.query (spec := Probe) (.inr ⟨x, Function.Embedding.refl Empty⟩)

def probe (x y : Caller Bool × Unit) : ProbOracleComp Probe Bool := do
  let _ ← ask x
  let _ ← ask y
  let r ← ask (.environment, ())
  return decide (r = [.component true, .component false])

theorem observation (x y : Caller Bool × Unit)
    (ρ : DeviceState (Wires.card Empty) Unit Unit) :
    (recorder 0).run (probe x y) ρ =
      PMF.pure (decide ([y.1, x.1] = [.component true, .component false])) := by
  rw [run_of_init_pure _ _ _ [] rfl]
  simp only [probe, ask, Machine.runFrom_bind, Machine.runFrom_query,
    recorder, StateT.run, ProbOracleComp.simulate_pure, pure_bind, Machine.runFrom_pure,
    map_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

theorem order_matters (ρ : DeviceState (Wires.card Empty) Unit Unit) :
    (recorder 0).run (probe child siblingCall) ρ ≠
      (recorder 0).run (probe siblingCall child) ρ := by
  rw [observation, observation]
  intro h
  have e := congrArg (fun p : PMF Bool => p true) h
  simp [child, siblingCall, install, sibling, inside] at e

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
