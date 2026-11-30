/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Registers
public import CslibFrontier.Crypto.Protocols.UC.QuantumExecution
/-! Ordinary module clients can calculate rejected words on both devices and run a quantum query
through the initialized single-controller interface. -/

public section

namespace CslibFrontierTests.Crypto.UCQuantumPublicDevice
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

private theorem rejects_query_payload (m : ℕ) :
    (DeviceRequest.codec m Empty).decodeQuery (.inl .query, [true]) = none := by
  cases h : (DeviceRequest.codec m Empty).decodeQuery (.inl .query, [true]) with
  | none => rfl
  | some r =>
    obtain he := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp h
    rw [DeviceRequest.codec_encodeQuery] at he
    cases r <;> simp [DeviceRequest.encode] at he

/-- Both owners reject the same nonempty payload for an oracle query. -/
theorem rejected_queries {z a u v : ℕ} {Ref State : Type} [Fintype Ref] [DecidableEq Ref]
    (H : (Fin u → Bool) → Fin v → Bool) (s : JointRegisters z a Ref State) :
    (JointRegisters.firstWord H (.query, [true]) s).bind
      (fun r => JointRegisters.secondWord H (.query, [true]) r.2) = PMF.pure ([], s) := by
  rw [JointRegisters.firstWord_of_invalid H _ (rejects_query_payload z) s, PMF.pure_bind]
  exact JointRegisters.secondWord_of_invalid H _ (rejects_query_payload a) s

/-- The single-controller runner returns the native query acknowledgement. -/
theorem query_acknowledgement {ι Ref : Type} {E : ι → Type} [Fintype Ref] [DecidableEq Ref]
    {x y m : ℕ}
    (M : Machine OracleSpec.empty E) (I : WordInterface E) (H : (Fin x → Bool) → Fin y → Bool)
    (s : DeviceState m Ref Unit) :
    QuantumExecution.run M I H (ProbOracleComp.query (.inl .query, [])) s.density
      s.isDensityMatrix = PMF.pure [] := by
  simp only [QuantumExecution.run, ProbOracleComp.runWith_query, QuantumExecution.wordHandler_query,
    PMF.pure_map, PMF.bind_const]
end CslibFrontierTests.Crypto.UCQuantumPublicDevice
