/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Reference
public import CslibFrontier.Crypto.Protocols.UC.Quantum.WordEnvironment

/-! Public client examples for stateful relay composition, reference measurements and word calls. -/

public section

namespace CslibFrontierTests.Crypto.UCQuantumClientLaws

open Cslib Cslib.Probability Cslib.Quantum Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

variable {ιP ιN ιD ιE α : Type} {P : ιP → Type} {N : ιN → Type} {D : ιD → Type} {E : ιE → Type}
variable {z a x y : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
variable (M : Machine OracleSpec.empty (P ⊕ₒ N)) (H : (Fin x → Bool) → Fin y → Bool)

/-- Two stateful actors can both be absorbed into the caller, preserving their order. -/
example (A : Machine D E) (T : Machine (LocalPort N) D) (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (s : JointRegisters z a Ref Unit) :
    run M H (A.comp T) Z s.density s.isDensityMatrix =
      run M H (Machine.id (LocalPort N))
        ((Machine.liftRight (LocalPort P) T).link ((Machine.liftRight (LocalPort P) A).link Z))
        s.density s.isDensityMatrix :=
  (run_comp M H A T Z _ _).trans (run_eq_forwarding M H T _ _ _)

/-- Sample both private initial states, finish the adaptive interaction, then measure the
external reference. Its marginal is the initial readout for every POVM. -/
example {B : Type} [Fintype B] (V : POVM B Ref) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α) (s : JointRegisters z a Ref Unit) :
    (M.init.eval.bind fun m => A.init.eval.bind fun t =>
      (ProbOracleComp.runWith (separateHandler M H A) Z
        (t, (⟨s.density, s.isDensityMatrix, m⟩ : JointRegisters z a Ref M.State))).bind
        (fun (_, _, joint) => externalReadout V joint)) = externalReadout V s := by
  simp_rw [runWith_externalReadout M H A Z V]
  change (M.init.eval.bind fun _ => A.init.eval.bind fun _ => externalReadout V s) = _
  simp only [PMF.bind_const]

/-- A coherent query followed by a classical service call returns the encoded reply even for an
off-image request word. The endpoint starts in its own sampled state. -/
example (I : WordInterface (P ⊕ₒ N)) (c : I.Channel) (w : List Bool)
    (s : JointRegisters z a Ref Unit) :
    run M H (Machine.id (LocalPort N)) (wordEnvironment I (do
      let _ ← ProbOracleComp.query (.inl .query, [])
      ProbOracleComp.query (.inr c, w))) s.density s.isDensityMatrix =
      M.init.eval.bind fun m => (Machine.closeEval ((M.handle (I.decodeQuery c w)).run m)).map
        (fun reply => I.reply (I.decodeQuery c w) reply.1) := by
  rw [run_wordEnvironment, QuantumExecution.run]
  apply congrArg (PMF.bind M.init.eval)
  funext m
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    QuantumExecution.wordHandler_query, PMF.pure_bind, QuantumExecution.wordHandler_service,
    WordInterface.encodeOracle_apply, PMF.map_comp]
  have hstate : ((⟨s.density, s.isDensityMatrix, m⟩ : JointRegisters z a Ref M.State).instruction
      H .query).serviceState = m := by
    rw [DeviceState.instruction_apply]
    split <;> simp
  rw [hstate]
  rfl

end CslibFrontierTests.Crypto.UCQuantumClientLaws
