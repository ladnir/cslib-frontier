/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Caller
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.LocalSecurity
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Replacement

/-!
# Classical shared-setup compatibility checks

A tester may write the shared flag, while the adversary may only read it. Running
the adversary under the tester must never turn the rejected write into a successful one.
-/

public section

namespace CslibFrontierTests.Crypto.UCAmbient

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort

example (a b : ℕ) : Ambient.simBound Empty b a = a * (b + 1) + b := by
  simp [Ambient.simBound]

example : Ambient.forwardBound Unit 0 = 1 := by simp
example : Ambient.forwardBound Empty 0 = 0 := by simp
example : Ambient.forwardBound Unit 2 = 2 := by simp

-- The execution law preserves the whole program, including the auxiliary input.
example (A : ExecAdversary 1 Unit Bool Unit Unit Bool Bool) (C : Finset (Fin 1))
    (Z : Environment 1 Unit Bool Bool Bool) (k : ℕ) (z : List Bool) :
    GlobalExec Ambient.emptySetup localCoinProto (Ambient.adversary A) C
      (Ambient.environment Z) k z = exec localCoinProto A C Z k z :=
  Ambient.globalExec_empty _ _ _ _ _ _

/-- The existing private-coin protocol retains zero error at the empty setup. -/
theorem localCoin_empty :
    GEmulatesWithin Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol Polynomial.X
      (fun _ _ _ => 0) :=
  (Ambient.gEmulatesWithin_empty_iff _ _ _ _).mpr localCoinProto_realizesWithin_indepCoinFunc

example {ρ : GlobalHybridProtocol 1 Unit Bool Unit Unit Unit Bool OracleSpec.empty}
    {p : Polynomial ℕ} (h : ρ.PolyBounded p) :
    GEmulatesWithin Ambient.emptySetup (gCompose ρ localCoinProto)
      (gCompose ρ indepCoinFunc.toProtocol)
      (compSimPoly (Polynomial.comp Polynomial.X (Polynomial.X + 1) + 1)) (fun _ _ _ => 0) :=
  localCoin_empty.compose_tight h

private abbrev Calls := netSpec Bool Bool
private abbrev held := (Set.univ : Set Unit)
private abbrev owner : Unit → Option (Fin 1) := fun _ => some 0
private abbrev publicCalls := Inside (outside held owner ∅) Calls

private def flag : GlobalSetup (Stamped Unit Calls) := fun _ => {
  State := Bool
  init := pure false
  handle := fun q s =>
    pure (s, s || (match q.1 with | .environment => q.2 | _ => false)) }

private def party : GlobalProtocol 1 Unit Bool Unit Unit (Stamped Unit Calls) := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl _ => pure (some true)
    | .inr _ => pure () }

private def writer : ScopedAdv held owner Bool Bool (RoutedNetQ 1 Unit Unit)
    (RoutedNetR Bool Unit) Calls := fun _ C => {
  State := Unit
  init := pure ()
  handle := fun b => StateT.lift (ProbOracleComp.query
    (spec := netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) ⊕ₒ
      Inside (access held owner C) Calls) (.inr (⟨.adversary, trivial⟩, b))) }

private def probe : GlobalEnvironment 1 Unit Bool Bool Bool publicCalls := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 1 Unit Bool Bool Bool ⊕ₒ publicCalls)
    (.inl (.inr true))
  let old ← ProbOracleComp.query (spec := execSpec 1 Unit Bool Bool Bool ⊕ₒ publicCalls)
    (.inr (⟨.environment, trivial⟩, true))
  let now ← ProbOracleComp.query (spec := execSpec 1 Unit Bool Bool Bool ⊕ₒ publicCalls)
    (.inl (.inr false))
  return !old && now

-- The setup returns its old value. A successful first write or a reset before the
-- last read makes the test fail. The same schedule works with the absorbed adversary.
example (k : ℕ) (z : List Bool) :
    let Z := bindEnv (B := Stamped Unit Calls) (install (outside held owner ∅)) probe
    GlobalExec flag party (routeAccess.atSet writer ∅) ∅ Z k z = pure true ∧
    GlobalExec flag party (gDummyAdversary 1 _ _ _) ∅
      (bindEnv (B := Stamped Unit Calls) (install (outside held owner ∅))
        (gAbsorbAdversary ∅ (bindAdv (n := 1) (B := publicCalls)
          (Prod.map (Set.inclusion (access_subset_outside held owner ∅)) id)
          (fun j _ => writer j ∅)) probe)) k z = pure true := by
  intro Z
  have h : GlobalExec flag party (routeAccess.atSet writer ∅) ∅ Z k z = pure true := by rfl
  refine ⟨h, ?_⟩
  unfold Z at h
  rw [gExec_eq_gExec_dummy, absorb_install] at h
  exact h

-- The direct call preserves both middle states even with a flag already set.
example (k : ℕ) (s : (gExecMachine flag party (routeAccess writer) k ∅).State) :
    ((gExecMachine flag party (routeAccess writer) k ∅).handle
        (.inr (.environment, true))).run s = pure (s.2, s.1, true) := by
  rw [gExecMachine_handle_setup]
  cases s.2 <;> rfl

example (k : ℕ) (s : (gExecMachine flag party (routeAccess writer) k {0}).State) :
    ((gExecMachine flag party (routeAccess writer) k {0}).handle
        (.inl (.inl (0, ())))).run s = pure (none, s) := by
  rw [gExecMachine_handle_party, ite_eq_left (Finset.mem_singleton_self _)]

end CslibFrontierTests.Crypto.UCAmbient
