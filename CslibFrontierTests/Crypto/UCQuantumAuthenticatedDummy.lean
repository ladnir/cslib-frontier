/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Dummy

/-!
# Authenticated calls after absorbing a quantum adversary

The shared counter returns its old value. Only the environment can increment it.
The environment writes once, asks the adversary to write, and reads again. The
three replies must be 0, 1 and 1 even when the adversary runs inside the tester.
Each call lends two of the tester's three wires in the caller's chosen order.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.DummyTest

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

abbrev D : Set Unit := ∅
abbrev owner (_ : Unit) : Option (Fin 1) := none
abbrev LG (_ : ℕ) (_ : Bool) := Fin 2
abbrev LA (_ : ℕ) (_ : Unit) := Fin 2
abbrev B (_ : Bool) := ℕ
abbrev LP (_ : ℕ) (_ : Fin 1 × Unit) := Empty
abbrev LN (_ : ℕ) (_ : Unit) := Empty

abbrev setup : QGlobalSetup (fun k => Stamped Unit (LG k)) (Stamped Unit B) :=
  fun _ => {
    State := ℕ
    init := pure 0
    handle q s := pure (s, match q with
      | (.environment, true) => s + 1
      | _ => s) }

abbrev target : QGlobalProtocol 1 Unit Unit Unit Unit (fun k => Inside D (LG k)) (Inside D B)
    (fun _ => Empty) LP LN := fun _ _ => {
  State := ℕ
  init := pure 0
  handle q s := by
    cases q
    · exact pure (some (), s)
    · exact pure ((), s) }

abbrev caller :
    Quantum.GlobalPort.ScopedAdv 1 D owner Unit Unit Unit Unit Unit ℕ LG B LP LN LA where
  Reg _ := Empty
  machine k C := {
    State := ℕ
    init := pure 0
    handle q s := do
      let old ← ProbOracleComp.query (spec := QPorts (Empty ⊕ LA k q)
        (Sum.elim (Sum.elim (LP k) (LN k)) (Inside (access D owner C) (LG k)))
        (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit) ⊕ₒ Inside (access D owner C) B))
        (.inr ⟨.inr (⟨.adversary, trivial⟩, true), Function.Embedding.inr⟩)
      pure (old, s + 1) }

abbrev scope := outside D owner ∅

/-- With no delegated positions, a foreign controller stays outside the adversary's view. -/
theorem foreign_controller {I : Type} (P Q : Set I) (h : Disjoint P Q)
    (i : I) (hi : i ∈ Q) (C : Finset (Fin 1)) :
    Caller.component i ∈ outside P (fun _ => none) C ∧
      Caller.component i ∉ access P (fun _ => none) C := by
  have hn : i ∉ P := fun hp => Set.disjoint_left.mp h hp hi
  exact ⟨fun hp => (hn hp).elim, fun ha => hn ha.1⟩

/-- Widening an adversary request preserves its actual origin and the ordered loan. -/
theorem borrowed {W : Type} (e : Fin 2 ↪ W) :
    Ambient.onRight (V := W) (B := Inside scope B) (L := Inside scope (fun _ => Fin 2))
      (LN 0) (netSpec Unit Unit) (Ambient.widen D owner ∅)
      (.inr ⟨.inr (⟨.adversary, trivial⟩, false), e⟩) =
    ProbOracleComp.query (spec := QPorts W
      (Sum.elim (LN 0) (Inside scope (fun _ => Fin 2)))
      (netSpec Unit Unit ⊕ₒ Inside scope B))
      (.inr ⟨.inr (⟨.adversary, trivial⟩, false), e⟩) := rfl

variable (e : Fin 2 ↪ Fin 3)

abbrev Port := QPorts (Fin 3) (Sum.elim (Sum.elim (LP 0) (LA 0)) (Inside scope (LG 0)))
  (execSpec 1 Unit Unit Unit ℕ ⊕ₒ Inside scope B)

def direct (b : Bool) : ProbOracleComp Port ℕ :=
  ProbOracleComp.query (spec := Port)
    (.inr ⟨.inr (⟨.environment, trivial⟩, b), e⟩)

def attempt : ProbOracleComp Port ℕ :=
  ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inr ()), e⟩)

abbrev Advice := DeviceState (Wires.card (Fin 3)) Unit Unit

def tester (ρ : Advice) : QGlobalEnvironment 1 Unit Unit Unit ℕ
    (fun k => Inside scope (LG k)) (Inside scope B) LP LA where
  Reg _ := Fin 3
  init _ _ := ρ
  prog _ _ := do
    let x ← direct e true
    let y ← attempt e
    let z ← direct e false
    return decide (x = 0 ∧ y = 1 ∧ z = 1)

abbrev M := qgExecMachine setup (Quantum.GlobalPort.bindTarget (D := D) (LG := LG) (B := B) target)
  (Quantum.GlobalPort.routeAccess caller) 0 ∅

abbrev H := M.host (Fin 3)

abbrev line (a p v : ℕ) : H.State := ((a, p), v)

def bound {α : Type} (x : ProbOracleComp Port α) (s : H.State) :=
  H.runFrom (ProbOracleComp.simulate (Quantum.GlobalPort.stamp
    (K := Sum.elim (LP 0) (LA 0)) (L := LG 0) (R := execSpec 1 Unit Unit Unit ℕ)
    (B := B) scope) x) s

theorem bound_bind {α β : Type} (x : ProbOracleComp Port α)
    (f : α → ProbOracleComp Port β) (s : H.State) :
    bound (x >>= f) s = (bound x s >>= fun y => bound (f y.1) y.2) := by
  unfold bound
  rw [ProbOracleComp.simulate_bind, Machine.runFrom_bind]

theorem bound_pure {α : Type} (x : α) (s : H.State) :
    bound (pure x) s = pure (x, s) := rfl

theorem write_run (a p v : ℕ) :
    bound (direct e true) (line a p v) = pure (v, line a p (v + 1)) := rfl

theorem read_run (a p v : ℕ) :
    bound (direct e false) (line a p v) = pure (v, line a p v) := rfl

theorem denied (a p v : ℕ) :
    bound (attempt e) (line a p v) = pure (v, line (a + 1) p v) := rfl

/-- Only the adversary and setup counters advance. -/
theorem state_law (ρ : Advice) (a p : ℕ) :
    (M.host (Fin 3)).runFrom (Quantum.GlobalPort.bindEnv (LG := LG) (B := B) scope
      (tester e ρ) 0 []) ((a, p), 0) = pure (true, ((a + 1, p), 1)) := by
  change bound ((tester e ρ) 0 []) (line a p 0) = _
  simp only [tester, bound_bind, bound_pure, write_run, denied, read_run, pure_bind]
  rfl

/-- Execute the same schedule against the real dummy with the original advice. -/
theorem live (ρ : Advice) :
    Quantum.GlobalPort.exec (LG := LG) (B := B) setup target
      (Quantum.GlobalPort.dummy D owner LG B LP LN) ∅
      (Quantum.GlobalPort.scopedJoint caller ∅ (tester e ρ)) 0 [] = PMF.pure true := by
  rw [← Quantum.GlobalPort.exec_eq_dummy]
  unfold Quantum.GlobalPort.exec
  erw [qgExec_of_init_pure _ _ _ _ _ _ _ (line 0 0 0) (by rfl)]
  erw [state_law]
  erw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure]
  simp

/-- The live trace also survives attaching the relay on the simulator side. -/
theorem paired (ρ : Advice) :
    let relay := Quantum.GlobalPort.dummy D owner LG B LP LN (Out := Unit) (NR := Unit)
    (Quantum.GlobalPort.exec setup target caller ∅ (tester e ρ) 0 [],
      Quantum.GlobalPort.exec setup target (Quantum.GlobalPort.compSim caller relay)
        ∅ (tester e ρ) 0 []) = (PMF.pure true, PMF.pure true) := by
  intro relay
  rw [Quantum.GlobalPort.exec_pair_eq_dummy setup target target caller relay]
  exact congrArg (fun v => (v, v)) (live e ρ)

/-- Read the first wire of the ordered measurement, counting a set bit. -/
def reader : QGlobalSetup (fun k => Stamped Unit (LG k)) (Stamped Unit B) := fun _ => {
  State := ℕ
  init := pure 0
  handle _ v := do
    let bits ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ Fin 2) (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl ⟨2, Function.Embedding.inr, .measure⟩)
    pure (v, if bits 0 then v + 1 else v) }

/-- The measurement uses the ordered loan. The wire outside the image of `e` stays
out of the operation. The equality holds before device evaluation. -/
theorem ordered (a p v : ℕ) :
    let N := qgExecMachine reader
      (Quantum.GlobalPort.bindTarget (D := D) (LG := LG) (B := B) target)
      (Quantum.GlobalPort.routeAccess caller) 0 ∅
    (((N.host (Fin 3)).handle (.inr ⟨.inr (.environment, false), e⟩)).run ((a, p), v)) =
      (do
        let bits ← ProbOracleComp.query
          (spec := QPorts (Fin 3 ⊕ ((Empty ⊕ Empty) ⊕ Empty))
            (fun _ : Empty => Empty) OracleSpec.empty)
          (.inl ⟨2, e.trans Function.Embedding.inl, .measure⟩)
        pure (v, (a, p), if bits 0 then v + 1 else v)) := by
  intro N
  unfold N
  erw [qgExecMachine_host_setup]
  simp only [reader, StateT.run, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, map_bind, map_pure]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.DummyTest
