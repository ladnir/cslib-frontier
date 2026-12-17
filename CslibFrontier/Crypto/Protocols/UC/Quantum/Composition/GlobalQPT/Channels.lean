/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Relay
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
import CslibFrontier.Tactic.RealizePPT

/-!
# Transport of child requests with an unchanged authenticated channel
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open ReplacementQPT

variable {CG : Type}

/-- Retag only the network request. The setup receives the original encoded caller and loan. -/
@[expose] def dispatch (cap : ℕ) : (DeviceOperation ⊕ (Unit ⊕ CG)) × List Bool →
    FunctionOracleComp (DeviceOperation ⊕ (Unit ⊕ CG)) (List Bool)
  | (.inl d, w) => List.take 1 <$> remapQuery id (.inl d, w)
  | (.inr (.inl _), w) => project <$> (List.take cap <$>
      ProbOracleComp.query (.inr (.inl ()), embed w))
  | (.inr (.inr c), w) => List.take cap <$> ProbOracleComp.query (.inr (.inr c), w)

/-- Retagging can only remove outcomes from the support of the original call. -/
theorem support_dispatch {α : Type} (cap : ℕ)
    (prog : FunctionOracleComp (DeviceOperation ⊕ (Unit ⊕ CG)) α) :
    OracleComp.support (ProbOracleComp.simulate (dispatch cap) prog) ⊆
      OracleComp.support prog := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

/-- The channel translation is uniform in the input and the reply limit. -/
theorem dispatch_ppt [Finite CG]
    [DecidableEq CG]
    {α : Type} {input : α ↪ List Bool} {cap : α → ℕ}
    (hcap : ComputableInPolyTime cap input encUnary) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (Unit ⊕ CG))
      (encProd input (encProd (encFinite (DeviceOperation ⊕ (Unit ⊕ CG))) encBits)) encBits
      (fun x => dispatch (cap x.1) x.2) := by
  let enc := encProd input (encProd (encFinite (DeviceOperation ⊕ (Unit ⊕ CG))) encBits)
  let X := α × ((DeviceOperation ⊕ (Unit ⊕ CG)) × List Bool)
  have hw : ComputableInPolyTime (fun x : X => x.2.2) enc encBits := by
    unfold enc X
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc)
    (tagEncoding := encFinite (DeviceOperation ⊕ (Unit ⊕ CG))) (tag := fun x : X => x.2.1)
    (branch := fun c (x : X) => dispatch (cap x.1) (c, x.2.2))
    (by unfold enc X; realize_ppt) ?_
  rintro (d | ⟨⟩ | g)
  · have hreq : ComputableInPolyTime
        (fun x : X => remapWord (Ch := Unit ⊕ CG) id (.inl d, x.2.2)) enc encBits :=
      (computable_remapWord (α := X) (Ch := Unit ⊕ CG) (φ := fun _ => id)
        (ComputableInPolyTime.snd enc encUnary)).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ (Unit ⊕ CG))).prod hw))
    simpa only [dispatch, remapQuery] using
      IsOraclePPTOn.query_take (Sum.inl d : DeviceOperation ⊕ (Unit ⊕ CG))
        hreq (ComputableInPolyTime.const 1)
  · exact (IsOraclePPTOn.query_take (Sum.inr (.inl ()) : DeviceOperation ⊕ (Unit ⊕ CG))
      (embed_ppt.comp hw) (hcap.comp (ComputableInPolyTime.fst _ _))).map project_ppt
  · have hc : ComputableInPolyTime (fun x : X => cap x.1) enc encUnary :=
      hcap.comp (ComputableInPolyTime.fst _ _)
    exact IsOraclePPTOn.query_take
      (Sum.inr (.inr g) : DeviceOperation ⊕ (Unit ⊕ CG)) hw hc

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
