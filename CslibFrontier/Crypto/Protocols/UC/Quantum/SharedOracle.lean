/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalMessages
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.PMF

/-!
# Shared classical and coherent access to a finite oracle

The endpoint imports a classical function oracle. The environment and the adversary each reserve
the first `x + y` wires of their register for the address and XOR response. The remaining wires
are their own workspace. A fixed table answers all three interfaces throughout one execution.

`runRandom` samples this table uniformly before initialization. The machines and initial joint
state are inputs to the experiment and are independent of that draw. The table stays fixed even
when an activation makes several calls or returns control to a different machine.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.SharedOracle

open Cslib.Quantum
open ClassicalMessages (LocalPort)

variable {x y z a : ℕ} {ιP ιN ιE : Type} {P : ιP → Type} {N : ιN → Type} {E : ιE → Type}
  {α Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The endpoint can submit an `x`-bit address and read a `y`-bit response. -/
abbrev Lookup (x y : ℕ) : (Fin x → Bool) → Type := fun _ => Fin y → Bool

/-- Interpret each classical lookup against the supplied table while retaining the endpoint's
state and private samples. -/
@[expose] def withTable (M : Machine (Lookup x y) E) (H : (Fin x → Bool) → Fin y → Bool) :
    Machine OracleSpec.empty E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.sample (((M.handle q).run s).run fun addr => pure (H addr))

/-- The law of one activation answers its possibly adaptive lookups with the same table. -/
theorem withTable_handle (M : Machine (Lookup x y) E) (H : (Fin x → Bool) → Fin y → Bool)
    (q : ιE) (s : M.State) :
    Machine.closeEval (((withTable M H).handle q).run s) =
      (((M.handle q).run s).run fun addr => pure (H addr)).eval :=
  Machine.closeEval_sample _

/-- The environment's coherent query XORs the table entry into its own response wires. -/
theorem environmentPort_query (M : Machine (Lookup x y) (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (s : JointRegisters (x + y + z) a Ref M.State) :
    ClassicalMessages.environmentPort (withTable M H) H (.inl (.query, [])) s =
      PMF.pure ([], s.evolve (xorQuery H (Fin.castLEEmb (Nat.le_add_right (x + y) z))).matrix) := by
  erw [ClassicalMessages.environmentPort_device, JointRegisters.firstWord_query,
    DeviceState.instruction_apply]
  simp only [OracleGateCode.toPlacedGate?, le_add_iff_nonneg_right, zero_le, ↓reduceDIte]
  rfl

/-- The adversary applies the same XOR oracle in its register, also with room for the response. -/
theorem adversaryPort_query (M : Machine (Lookup x y) (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (s : JointRegisters z (x + y + a) Ref M.State) :
    ClassicalMessages.adversaryPort (withTable M H) H (.inl (.query, [])) s =
      PMF.pure ([], JointRegisters.swap ((JointRegisters.swap s).evolve
        (xorQuery H (Fin.castLEEmb (Nat.le_add_right (x + y) a))).matrix)) := by
  erw [ClassicalMessages.adversaryPort_device, JointRegisters.secondWord_query,
    DeviceState.instruction_apply]
  simp only [OracleGateCode.toPlacedGate?, le_add_iff_nonneg_right, zero_le, ↓reduceDIte]
  rfl

/-- Run all three machines with one table. Each controller has `x + y` oracle wires followed by
its workspace. The public result is the environment's output. -/
@[expose] noncomputable def runFixed (H : (Fin x → Bool) → Fin y → Bool)
    (M : Machine (Lookup x y) (P ⊕ₒ N)) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (s : JointRegisters (x + y + z) (x + y + a) Ref Unit) : PMF α :=
  ClassicalMessages.run (withTable M H) H A Z s.density s.isDensityMatrix

/-- Draw a uniform function once for the execution. Only oracle replies and the declared
protocol ports can inform the participants about the sampled function. -/
@[expose] noncomputable def runRandom (M : Machine (Lookup x y) (P ⊕ₒ N))
    (A : Machine (LocalPort N) E) (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (s : JointRegisters (x + y + z) (x + y + a) Ref Unit) : PMF α :=
  (Probability.PMF.uniformOfFintype ((Fin x → Bool) → Fin y → Bool)).bind fun H =>
    runFixed H M A Z s

end Cslib.Crypto.Protocols.UC.Quantum.SharedOracle
