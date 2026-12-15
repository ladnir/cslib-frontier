/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering right-hand imports in a dependent machine

## Main definitions

* `DepLift.rightWord` forwards device requests and relabels right-hand requests, retaining
  the caller's reply caps.

## Main results

* `DepLift.lower_liftImports` commutes typed import lifting with word substitution.
* `DepLift.rightWord_ppt` certifies the word substitution.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.DepLift

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

section Word

variable {CL CR : Type}

/-- Forward device requests to the unchanged register and send right-hand
requests to the new channel tag. Reply limits are the original caller's. -/
@[expose] def rightWord (cap : ℕ) :
    (DeviceOperation ⊕ CR) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ (CL ⊕ CR)) (List Bool)
  | (.inl d, w) => List.take 1 <$> remapQuery id (.inl d, w)
  | (.inr r, w) => List.take cap <$> ProbOracleComp.query (.inr (.inr r), w)

/-- Relabeling and capping replies preserve the original unrestricted support bound. -/
theorem support_rightWord {α : Type} (cap : ℕ)
    (prog : FunctionOracleComp (DeviceOperation ⊕ CR) α) :
    OracleComp.support (ProbOracleComp.simulate (rightWord (CL := CL) cap) prog) ⊆
      OracleComp.support prog := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

/-- Forwarding and reply truncation take uniform strict oracle polynomial time. -/
theorem rightWord_ppt [Finite CL] [Finite CR] [DecidableEq CL] [DecidableEq CR]
    {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} (hcap : ComputableInPolyTime cap input encUnary) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (CL ⊕ CR))
      (encProd input (encProd (encFinite (DeviceOperation ⊕ CR)) encBits)) encBits
      (fun x => rightWord (cap x.1) x.2) := by
  let enc := encProd input (encProd (encFinite (DeviceOperation ⊕ CR)) encBits)
  let Input := α × ((DeviceOperation ⊕ CR) × List Bool)
  have hw : ComputableInPolyTime (fun x : Input => x.2.2) enc encBits := by
    unfold enc Input
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc)
    (tagEncoding := encFinite (DeviceOperation ⊕ CR)) (tag := fun x : Input => x.2.1)
    (branch := fun ch (x : Input) => rightWord (cap x.1) (ch, x.2.2))
    (by unfold enc Input; realize_ppt) ?_
  rintro (d | r)
  · have hreq : ComputableInPolyTime (fun x : Input => remapWord (Ch := CL ⊕ CR) id (.inl d, x.2.2))
        enc encBits :=
      (computable_remapWord (α := Input) (Ch := CL ⊕ CR) (φ := fun _ => id)
        (ComputableInPolyTime.snd enc encUnary)).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ (CL ⊕ CR))).prod hw))
    simpa only [rightWord, remapQuery] using
      IsOraclePPTOn.query_take (Sum.inl d : DeviceOperation ⊕ (CL ⊕ CR))
        hreq (ComputableInPolyTime.const 1)
  · exact IsOraclePPTOn.query_take (Sum.inr (.inr r) : DeviceOperation ⊕ (CL ⊕ CR)) hw
      (hcap.comp (ComputableInPolyTime.fst _ _))

end Word

section Typed

open scoped Cslib.OracleSpec

variable {ιL ιR V α : Type} {L LL : ιL → Type} {R LR : ιR → Type}
  {iL : WordInterface L} {iR : WordInterface R}
  {cardL : ιL → ℕ} {cardR : ιR → ℕ}
  (lendL : ∀ q, LL q ≃ Fin (cardL q)) (lendR : ∀ q, LR q ≃ Fin (cardR q))

/-- Lowering the typed right injection agrees with relabeling the lowered word requests. -/
theorem lower_liftImports (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V LR R) α) :
    qLowerWith (iL.sum iR) (lendSum (fun _ => lendL) (fun _ => lendR) 0) pos cap
        (ProbOracleComp.simulate (liftImports LL L) prog) =
      ProbOracleComp.simulate (rightWord (CL := iL.Channel) cap)
        (qLowerWith iR lendR pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  apply congrArg (fun handler => ProbOracleComp.simulate handler prog)
  funext q
  rcases q with op | ⟨r, e⟩
  · simp only [liftImports, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (rightWord (CL := iL.Channel) (CR := iR.Channel) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [liftImports, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, rightWord, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    change iR.decodeReply r (w.take cap) = iR.decodeReply r ((w.take cap).take cap)
    rw [List.take_take, min_self]

end Typed
end Cslib.Crypto.Protocols.UC.Quantum.DepLift
end
