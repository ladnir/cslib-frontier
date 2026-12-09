/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Theorem

/-!
# Tests for online extraction: E1 and E2 for the machines

The headlines of `Extraction/Theorem.lean`, and both instantiated at a small oracle: two addresses
(`X = Fin 2`), one output bit (`n = 1`), one address wire (`a = 1`), and a program with two wires
that makes one query on them and returns `true`. It makes one call in all (`q = 1`) and no read
(`r = 0`). The start state is any state of its wires, next to any finite reference.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumExtraction

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction

/-! ### The headlines -/

#check @runState_mapReply
#check @runState_forget
#check @run_forget_recording_eq_table
#check @advantage_forget_extractable_table_le
#check @abs_sum_run_forget_extractable_table_le
#check @succProbability_bad_le
#check @Book.bad_read
#check @Book.bad_extract

/-! ### A small instance -/

/-- The address map: the one address wire names the address. -/
def addr : (Fin 1 → Bool) → Option (Fin 2) :=
  fun s => some (if s 0 then 1 else 0)

/-- **One query, then `true`**: a blind program on two wires that lends both to a query. -/
noncomputable def oneQuery : ProbOracleComp (BlindPorts (Fin 2) 1 1 (Fin 2)) Bool :=
  ProbOracleComp.query (spec := BlindPorts (Fin 2) 1 1 (Fin 2))
    (.inr ⟨.query, Function.Embedding.refl _⟩) >>= fun _ => pure true

/-- The program makes one call. -/
theorem oneQuery_cost :
    OracleComp.IsCostBounded (portCost OraclePort.cost) oneQuery 1 :=
  OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

/-- The program makes no read. -/
theorem oneQuery_readCost :
    OracleComp.IsCostBounded (portCost OraclePort.readCost) oneQuery 0 :=
  OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **E1 at the instance**: from every start state, the extractable oracle and the table oracle are
told apart with advantage at most `8 √(2 / 2)`. -/
theorem oneQuery_e1 (ρ : DeviceState (Wires.card (Fin 2)) Ref Unit) :
    Game.advantage ((forget (ExtractableOracle 1 addr)).run oneQuery ρ)
      ((forget (TableOracle 1 addr)).run oneQuery ρ) ≤ extractErr₁ 1 1 :=
  advantage_forget_extractable_table_le addr oneQuery oneQuery_cost ρ

/-- **E2 at the instance**: from every start state, `bad` has probability at most
`8 √(2 / 2) + 32/18`. -/
theorem oneQuery_e2 (ρ : DeviceState (Wires.card (Fin 2)) Ref Unit) :
    Game.succProbability (((forget (ExtractableOracle 1 addr)).runState oneQuery ρ).map
      fun x => x.2.bad) ≤ extractErr₂ 1 1 0 :=
  succProbability_bad_le addr oneQuery oneQuery_cost oneQuery_readCost ρ

/-- **The recording oracle is the table oracle at the instance.** -/
theorem oneQuery_recording_eq_table (ρ : DeviceState (Wires.card (Fin 2)) Ref Unit) :
    (forget (RecordingOracle 1 addr)).run oneQuery ρ =
      (forget (TableOracle 1 addr)).run oneQuery ρ :=
  run_forget_recording_eq_table addr oneQuery ρ

/-- The program that makes no call: E1 with `q = 0` says the two oracles agree on it. -/
theorem pure_e1 (ρ : DeviceState (Wires.card (Fin 2)) Unit Unit) :
    Game.advantage ((forget (ExtractableOracle 1 addr)).run
        (pure true : ProbOracleComp (BlindPorts (Fin 2) 1 1 (Fin 2)) Bool) ρ)
      ((forget (TableOracle 1 addr)).run
        (pure true : ProbOracleComp (BlindPorts (Fin 2) 1 1 (Fin 2)) Bool) ρ) = 0 := by
  have h := advantage_forget_extractable_table_le addr
    (pure true : ProbOracleComp (BlindPorts (Fin 2) 1 1 (Fin 2)) Bool) (.pure true 0) ρ
  have h0 : extractErr₁ 1 0 = 0 := by simp [extractErr₁]
  rw [h0] at h
  exact le_antisymm h zero_le

end CslibFrontierTests.Crypto.UCQuantumExtraction
