/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalCompatibility
public import CslibFrontier.Crypto.Protocols.UC.Quantum.SharedOracle

/-!
# Native UC protocols with shared oracle access

A protocol imports classical lookups and exports the native party and network ports. At security
parameter `k` the native corruption router directs party activations according to the static set
`C`. The routed protocol and the two controllers receive access to one finite table for this
execution. With classical controllers the output follows the native UC execution law, conditional
on a fixed table or averaged over the single uniform draw.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.SharedOracle

open Cslib.Quantum ClassicalMessages

variable {x y z a n : ℕ} {I O NetQ NetR AdvQ AdvR α Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Closing the classical lookups before or after installing the native corruption router gives
the same machine, including its initialized state and every routed activation. -/
theorem withTable_corruptRouter (C : Finset (Fin n))
    (M : Machine (Lookup x y) (protocolSpec n I O NetQ NetR)) (H : (Fin x → Bool) → Fin y → Bool) :
    withTable (corruptRouter C M) H = corruptRouter C (withTable M H) := by
  change Machine.mk M.State M.init _ = Machine.mk M.State M.init _
  congr 1
  funext q s
  change (((withTable (corruptRouter C M) H).handle q).run s) =
    (((corruptRouter C (withTable M H)).handle q).run s)
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | q⟩
  · by_cases hi : i ∈ C
    · simp only [withTable, corruptRouter, hi, ↓reduceIte]
      rfl
    · simp only [withTable, corruptRouter, hi, ↓reduceIte]
  · by_cases hi : i ∈ C
    · simp only [withTable, corruptRouter, routeNet, hi, ↓reduceIte]
      erw [StateT.run_map]
      change ProbOracleComp.sample (((Sum.inl <$> M.handle (.inl (i, inp))).run s).run _) = _
      erw [StateT.run_map, ProbOracleComp.run_map, ProbOracleComp.sample_map]
      rfl
    · simp only [withTable, corruptRouter, routeNet, hi, ↓reduceIte]
      rfl
  · simp only [withTable, corruptRouter, routeNet]
    erw [StateT.run_map]
    change ProbOracleComp.sample (((Sum.inr <$> M.handle (.inr q)).run s).run _) = _
    erw [StateT.run_map, ProbOracleComp.run_map, ProbOracleComp.sample_map]
    rfl

variable (π : OpenProtocol (Lookup x y) n I O NetQ NetR)

/-- Supply the table to the honest protocol, obtaining a native closed UC protocol. -/
@[expose] def closeProtocol (H : (Fin x → Bool) → Fin y → Bool) : Protocol n I O NetQ NetR :=
  fun k C => withTable (π k C) H

section Controllers

variable (k : ℕ) (C : Finset (Fin n))
    (A : Machine (LocalPort (netSpec (RoutedNetQ n I NetQ) (RoutedNetR O NetR)))
      (netSpec AdvQ AdvR))
    (Z : ProbOracleComp (LocalPort (partySpec n I O) ⊕ₒ netSpec AdvQ AdvR) α)
    (s : JointRegisters (x + y + z) (x + y + a) Ref Unit)

/-- Execute the routed protocol at a fixed table. Both controllers can query it coherently. -/
@[expose] noncomputable def runProtocolFixed (H : (Fin x → Bool) → Fin y → Bool) : PMF α :=
  runFixed H (corruptRouter C (π k C)) A Z s

/-- Sample the shared table once for the routed protocol and both controllers. -/
@[expose] noncomputable def runProtocolRandom : PMF α :=
  runRandom (corruptRouter C (π k C)) A Z s

end Controllers

variable (A : ExecAdversary n I O NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n I O AdvQ AdvR) (k : ℕ) (aux : List Bool)
    (s : JointRegisters (x + y + z) (x + y + a) Ref Unit)

/-- A fixed table and classical controllers recover the native UC experiment for every corruption
set, auxiliary input, and initial joint density. -/
theorem runProtocolFixed_eq_exec (H : (Fin x → Bool) → Fin y → Bool) :
    runProtocolFixed π k C (classicalAdversary (A k C)) (classicalEnvironment (Z k aux)) s H =
      (exec (closeProtocol π H) A C Z k aux).eval := by
  rw [runProtocolFixed, runFixed, withTable_corruptRouter]
  exact run_eq_exec (closeProtocol π H) A C Z k aux H s.density s.isDensityMatrix

/-- With classical controllers, the sampled execution is the native experiment averaged over one
uniform table chosen before initialization. -/
theorem runProtocolRandom_eq_exec :
    runProtocolRandom π k C (classicalAdversary (A k C)) (classicalEnvironment (Z k aux)) s =
      (Probability.PMF.uniformOfFintype ((Fin x → Bool) → Fin y → Bool)).bind
        (fun H => (exec (closeProtocol π H) A C Z k aux).eval) := by
  unfold runProtocolRandom runRandom
  apply congrArg (PMF.bind _)
  funext H
  exact runProtocolFixed_eq_exec π A C Z k aux s H

end Cslib.Crypto.Protocols.UC.Quantum.SharedOracle
