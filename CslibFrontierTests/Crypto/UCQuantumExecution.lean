/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.ProgramSemantics
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Crypto.Protocols.UC.QuantumExecution

/-! A controller makes a coherent XOR query, measures its target qubit, writes a word of
length zero or three to a classical mailbox, then reads it back. The word stays correlated with
the post-measurement quantum state, including any inaccessible reference. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCQuantumExecution

open Cslib Cslib.Crypto.Protocols.UC Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

private abbrev Word := List Bool

private def interface : WordInterface (netSpec Word Word) :=
  WordInterface.net ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private abbrev mailbox : Machine OracleSpec.empty (netSpec Word Word) where
  State := Word
  init := pure []
  handle word := fun saved => pure (saved, word)

private def payload (bit : Bool) : Word := if bit then [true, false, true] else []

private def measureAndExchange : WordOracleComp (DeviceOperation ⊕ Unit) Word := do
  DeviceProgram.command (.inl .query) []
  let measured ← DeviceProgram.requestBit (.inl .measure) (encUnary 1)
  DeviceProgram.command (.inr ()) (payload measured)
  List.take 3 <$> ProbOracleComp.query (.inr (), [])

/-- Even against an arbitrary stateful word oracle, the controller reads at most one
measurement bit, ignores the write acknowledgement, and reads at most three payload bits. -/
private theorem measureAndExchange_isOraclePPT :
    IsOraclePPT encBits (fun _ _ => measureAndExchange) := by
  have write : IsOraclePPTOn (Operation := DeviceOperation ⊕ Unit) encBool encUnit
      (fun bit => DeviceProgram.command (.inr ()) (payload bit)) :=
    IsOraclePPTOn.finite_cases
      (branch := fun bit _ => DeviceProgram.command (.inr ()) (payload bit))
      .id' (fun bit => DeviceProgram.isOraclePPTOn_command encBool (.inr ()) (payload bit))
  have read : IsOraclePPTOn (Operation := DeviceOperation ⊕ Unit) encUnit encBits
      (fun _ => List.take 3 <$> ProbOracleComp.query (.inr (), [])) :=
    IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ Unit) (input := encUnit)
      (request := fun _ : Unit => []) (limit := fun _ : Unit => 3)
      (.inr ()) (.const []) (.const 3)
  exact IsOraclePPTOn.isOraclePPT
    ((DeviceProgram.isOraclePPTOn_command (encPair encUnary encBits) (.inl .query) []).bind
      ((DeviceProgram.isOraclePPTOn_requestBit encUnit (.inl .measure) (.const (encUnary 1))).bind
        (write.bind read)))

section JointLaw

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref] (H : (Fin 1 → Bool) → Fin 1 → Bool)

private theorem exchange (word : Word) (s : DeviceState 2 Ref mailbox.State) :
    QuantumExecution.wordHandler mailbox interface H (.inr (), word) s =
      PMF.pure (s.serviceState, { s with serviceState := word }) := by
  erw [QuantumExecution.wordHandler_service mailbox interface H () word s,
    WordInterface.encodeOracle_apply]
  simp [interface, WordInterface.net, mailbox, Decoder.bits, StateT.run]

private theorem readWire (s : DeviceState 2 Ref mailbox.State) :
    ProbOracleComp.runWith (QuantumExecution.wordHandler mailbox interface H)
      (DeviceProgram.requestBit (.inl .measure) (encUnary 1)) s = s.measure (fun x => x 1) := by
  simp only [DeviceProgram.requestBit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  erw [QuantumExecution.wordHandler_measure mailbox interface H (1 : Fin 2) s]
  rw [PMF.map_comp, PMF.map_comp]
  exact PMF.map_id _

/-- The word read from the mailbox is exactly the word selected by the measured bit.
The conditional joint density at the end is the one produced by that very measurement. -/
example (s : DeviceState 2 Ref mailbox.State) :
    ProbOracleComp.runWith (QuantumExecution.wordHandler mailbox interface H) measureAndExchange s =
      ((s.instruction H .query).measure (fun x => x 1)).map fun result =>
        (payload result.1, { result.2 with serviceState := [] }) := by
  unfold measureAndExchange
  erw [ProbOracleComp.runWith_bind]
  erw [DeviceProgram.command, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query]
  erw [QuantumExecution.wordHandler_query mailbox interface H s]
  simp only [PMF.pure_map, PMF.pure_bind]
  erw [ProbOracleComp.runWith_bind, readWire H]
  rw [← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext result
  erw [ProbOracleComp.runWith_bind, DeviceProgram.command, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, exchange H]
  simp only [PMF.pure_map, PMF.pure_bind]
  erw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, exchange H]
  rw [PMF.pure_map]
  cases result with
  | mk bit t => cases bit <;> rfl

end JointLaw

/-- The existing classical environment can still use the adversary and corruption router. -/
example {n a b m : ℕ} {In Out NQ NR AQ AR Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : Protocol n In Out NQ NR) (A : ExecAdversary n In Out NQ NR AQ AR)
    (C : Finset (Fin n)) (Z : Environment n In Out AQ AR) (k : ℕ) (aux : Word)
    (I : WordInterface (execSpec n In Out AQ AR)) (H : (Fin a → Bool) → Fin b → Bool)
    (limit : ℕ) (hfit : ∀ q s, ∀ x ∈ (Machine.closeEval
      (((execMachine π A k C).handle q).run s)).support, (I.reply q x.1).length ≤ limit)
    (ρ : Matrix ((Fin m → Bool) × Ref) ((Fin m → Bool) × Ref) ℂ) (hρ : IsDensityMatrix ρ) :
    QuantumExecution.run (execMachine π A k C) I H
      (QuantumExecution.classicalOnly ((Z k aux).lowerWith I limit)) ρ hρ =
        (exec π A C Z k aux).eval :=
  QuantumExecution.run_classicalOnly_lowerWith _ I H _ limit hfit ρ hρ

end CslibFrontierTests.Crypto.UCQuantumExecution
