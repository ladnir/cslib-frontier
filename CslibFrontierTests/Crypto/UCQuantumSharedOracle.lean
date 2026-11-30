/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.SharedOracle

/-! Both public message paths ask the honest endpoint to read the same address. After an
adversary activation the reply is still the value of the table sampled at initialization. -/

public section

namespace CslibFrontierTests.Crypto.UCQuantumSharedOracle

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open ClassicalMessages (LocalPort)
open SharedOracle (Lookup)

abbrev Word := Fin 1 → Bool
abbrev Query := Lookup 1 1

abbrev lookupBoth : Machine Query (Query ⊕ₒ Query) where
  State := Unit
  init := pure ()
  handle
    | .inl addr, _ | .inr addr, _ =>
      (fun reply => (reply, ())) <$> ProbOracleComp.query (spec := Query) addr

abbrev activate : Machine (LocalPort Query) Query where
  State := Unit
  init := pure ()
  handle addr _ :=
    (fun reply => (reply, ())) <$> ProbOracleComp.query (spec := LocalPort Query) (.inr addr)

@[expose] def askBoth (addr : Word) : ProbOracleComp (LocalPort Query ⊕ₒ Query) (Word × Word) := do
  let first ← ProbOracleComp.query (spec := LocalPort Query ⊕ₒ Query) (.inl (.inr addr))
  let second ← ProbOracleComp.query (spec := LocalPort Query ⊕ₒ Query) (.inr addr)
  return (first, second)

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref] (H : Word → Word) (addr : Word)

theorem direct (s : JointRegisters 2 2 Ref Unit) :
    ClassicalMessages.environmentPort (SharedOracle.withTable lookupBoth H) H (.inr addr) s =
      PMF.pure (H addr, s) := by
  erw [ClassicalMessages.environmentPort_endpoint, SharedOracle.withTable_handle]
  simp only [lookupBoth, StateT.run, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    ProbComp.eval_pure]
  erw [PMF.pure_map]
  rfl

theorem network (s : JointRegisters 2 2 Ref Unit) :
    ClassicalMessages.adversaryPort (SharedOracle.withTable lookupBoth H) H (.inr addr) s =
      PMF.pure (H addr, s) := by
  erw [ClassicalMessages.adversaryPort_endpoint, SharedOracle.withTable_handle]
  simp only [lookupBoth, StateT.run, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    ProbComp.eval_pure]
  erw [PMF.pure_map]
  rfl

theorem throughActor (s : JointRegisters 2 2 Ref Unit) :
    ProbOracleComp.runWith (ClassicalMessages.adversaryPort (SharedOracle.withTable lookupBoth H) H)
      ((activate.handle addr).run ()) s = PMF.pure ((H addr, ()), s) := by
  erw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, network H addr s]
  erw [PMF.pure_map]
  rfl

theorem fixed (s : JointRegisters 2 2 Ref Unit) :
    SharedOracle.runFixed (z := 0) (a := 0) H lookupBoth activate (askBoth addr) s =
      PMF.pure (H addr, H addr) := by
  unfold SharedOracle.runFixed ClassicalMessages.run
  change (PMF.pure ()).bind _ = _
  erw [PMF.pure_bind]
  change (PMF.pure ()).bind _ = _
  erw [PMF.pure_bind]
  unfold askBoth
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  erw [ClassicalMessages.separateHandler_direct, direct H addr s]
  erw [PMF.pure_map, PMF.pure_bind]
  erw [ClassicalMessages.separateHandler_activate, throughActor H addr s]
  erw [PMF.pure_map, PMF.pure_bind, PMF.pure_map]

/-- Both replies have the law of the same uniform table entry. -/
theorem sampled_agreement (s : JointRegisters 2 2 Ref Unit) :
    SharedOracle.runRandom (z := 0) (a := 0) lookupBoth activate (askBoth addr) s =
      (Probability.PMF.uniformOfFintype (Word → Word)).map
        (fun table => (table addr, table addr)) := by
  unfold SharedOracle.runRandom
  simp_rw [fixed]
  rfl

end CslibFrontierTests.Crypto.UCQuantumSharedOracle
