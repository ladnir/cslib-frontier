/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Consequences

/-!
# Query counts and lengths on the authenticated word interfaces
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational

variable {n : ℕ} {d : Global.Deployment n} {B : Boundary n} {N : Network}
    {p : Global.Profile d B N} {A : Global.Adversary d B N}

/-- Bound every lowered request, including the origin and loan positions of setup calls. -/
def Costed {ι α β : Type} (enc : α ↪ List Bool) (f : α → FunctionOracleComp ι β) : Prop :=
  ∃ c e : ℕ, ∀ x, (f x).IsQueryBounded (c * ((enc x).length + 1) ^ e) ∧
    (f x).QueriesSatisfy fun r => r.2.length ≤ c * ((enc x).length + 1) ^ e

/-- One polynomial bounds the tester for all auxiliary inputs and reply caps. -/
theorem tester_calls {C : Corruptions n} {Z : Global.Tester d B C} (h : p.Tests A C Z) :
    ∃ own : ∀ k, WirePos ((Global.Tester.stamped Z).Reg k),
      Costed (ι := DeviceOperation ⊕ ((B.party.words.sum B.control.words).sum d.port.words).Channel)
        (β := Bool) encEnvParam (fun e =>
          qLowerWith (((B.party.words.sum B.control.words).sum d.port.words).atParam e.secParam)
            (lendSum (lendSum B.party.lend B.control.lend) d.port.lend e.secParam)
            (own e.secParam) e.replyBound ((Global.Tester.stamped Z) e.secParam e.aux)) := by
  obtain ⟨own, hp, _⟩ := h.1
  exact ⟨own, hp.query_bounds⟩

/-- Uniform per-activation bound for the simulator returned by the witness. -/
theorem controller_calls (h : p.Eligible A) :
    ∃ c : Global.Adversary.Certificate p.network A,
      Costed (encHandlerCall (encPPTParam n) (encFinite B.control.words.Channel) encBits)
        (fun x => Function.uncurry (qWordHandleDep (Global.Adversary.routed A)
          (p.network.words.sum d.port.words)
          B.control.words (lendSum p.network.lend d.port.lend) B.control.lend
          c.own c.codec x.1) x.2) := by
  obtain ⟨c⟩ := h.1
  exact ⟨c, c.handle.query_bounds⟩

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
