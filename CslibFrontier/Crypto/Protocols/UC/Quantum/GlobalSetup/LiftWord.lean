/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-! # Word laws for the global adversary lift -/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalLift

open Cslib.Quantum Cslib.Probability
open Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

section Retag

variable {CP CN CG : Type}

/-- The original network channel passes the added party channel. Its global
channels and device operation tags retain their positions within their side. -/
def retag (cap : ℕ) : (DeviceOperation ⊕ (CN ⊕ CG)) × List Bool →
    FunctionOracleComp (DeviceOperation ⊕ ((CP ⊕ CN) ⊕ CG)) (List Bool)
  | (.inl d, w) => List.take 1 <$> remapQuery id (.inl d, w)
  | (.inr (.inl c), w) => List.take cap <$> ProbOracleComp.query (.inr (.inl (.inr c)), w)
  | (.inr (.inr c), w) => List.take cap <$> ProbOracleComp.query (.inr (.inr c), w)

/-- Retagging can only remove outcomes from the support of the original call. -/
theorem support_retag {α : Type} (cap : ℕ)
    (prog : FunctionOracleComp (DeviceOperation ⊕ (CN ⊕ CG)) α) :
    OracleComp.support (ProbOracleComp.simulate (retag (CP := CP) cap) prog) ⊆
      OracleComp.support prog := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

/-- The channel translation is uniform in the input and the reply limit. -/
theorem retag_ppt [Finite CP] [Finite CN] [Finite CG]
    [DecidableEq CP] [DecidableEq CN] [DecidableEq CG]
    {α : Type} {input : α ↪ List Bool} {cap : α → ℕ}
    (hcap : ComputableInPolyTime cap input encUnary) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ ((CP ⊕ CN) ⊕ CG))
      (encProd input (encProd (encFinite (DeviceOperation ⊕ (CN ⊕ CG))) encBits)) encBits
      (fun x => retag (cap x.1) x.2) := by
  let enc := encProd input (encProd (encFinite (DeviceOperation ⊕ (CN ⊕ CG))) encBits)
  let X := α × ((DeviceOperation ⊕ (CN ⊕ CG)) × List Bool)
  have hw : ComputableInPolyTime (fun x : X => x.2.2) enc encBits := by
    unfold enc X
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc)
    (tagEncoding := encFinite (DeviceOperation ⊕ (CN ⊕ CG))) (tag := fun x : X => x.2.1)
    (branch := fun c (x : X) => retag (cap x.1) (c, x.2.2))
    (by unfold enc X; realize_ppt) ?_
  rintro (d | c | g)
  · have hreq : ComputableInPolyTime
        (fun x : X => remapWord (Ch := (CP ⊕ CN) ⊕ CG) id (.inl d, x.2.2)) enc encBits :=
      (computable_remapWord (α := X) (Ch := (CP ⊕ CN) ⊕ CG) (φ := fun _ => id)
        (ComputableInPolyTime.snd enc encUnary)).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ ((CP ⊕ CN) ⊕ CG))).prod hw))
    simpa only [retag, remapQuery] using
      IsOraclePPTOn.query_take (Sum.inl d : DeviceOperation ⊕ ((CP ⊕ CN) ⊕ CG))
        hreq (ComputableInPolyTime.const 1)
  · have hc : ComputableInPolyTime (fun x : X => cap x.1) enc encUnary :=
      hcap.comp (ComputableInPolyTime.fst _ _)
    exact IsOraclePPTOn.query_take
      (Sum.inr (.inl (.inr c)) : DeviceOperation ⊕ ((CP ⊕ CN) ⊕ CG)) hw hc
  · have hc : ComputableInPolyTime (fun x : X => cap x.1) enc encUnary :=
      hcap.comp (ComputableInPolyTime.fst _ _)
    exact IsOraclePPTOn.query_take
      (Sum.inr (.inr g) : DeviceOperation ⊕ ((CP ⊕ CN) ⊕ CG)) hw hc

end Retag

variable {n : ℕ} {In Out NQ NR AQ AR G O : ℕ → Type}
  {LP : (k : ℕ) → Fin n × In k → Type} {LN : (k : ℕ) → NQ k → Type}
  {LA : (k : ℕ) → AQ k → Type} {LG GS : (k : ℕ) → G k → Type}
  {iP : DepWordInterface (fun k => partySpec n (In k) (Out k))}
  {iN : DepWordInterface (fun k => netSpec (NQ k) (NR k))}
  {iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))}
  {iG : DepWordInterface GS}
  {cP : ∀ k, Fin n × In k → ℕ} {cN : ∀ k, NQ k → ℕ}
  {cA : ∀ k, AQ k → ℕ} {cG : ∀ k, G k → ℕ}
  {lP : ∀ k q, LP k q ≃ Fin (cP k q)}
  {lN : ∀ k q, LN k q ≃ Fin (cN k q)}
  {lA : ∀ k q, LA k q ≃ Fin (cA k q)}
  {lG : ∀ k q, LG k q ≃ Fin (cG k q)}

/-- Adversaries importing both a routed network and the shared setup. -/
abbrev Base := (k : ℕ) → Finset (Fin n) →
  QMachine (O k) (Sum.elim (LN k) (LG k)) (netSpec (NQ k) (NR k) ⊕ₒ GS k)
    (LA k) (netSpec (AQ k) (AR k))

variable {M : Base (O := O) (n := n)
  (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR) (LN := LN) (LA := LA) (LG := LG) (GS := GS)}

/-- The native family obtained by exposing the party and setup ports. -/
abbrev machine (M : Base (O := O) (n := n) (NQ := NQ) (NR := NR)
    (AQ := AQ) (AR := AR) (LN := LN) (LA := LA) (LG := LG) (GS := GS)) :=
  fun k C => (M k C).gLiftAdversary (LP := LP k) (Out := Out k)

/-- Import channels of the lifted adversary. -/
abbrev input (iP : DepWordInterface (fun k => partySpec n (In k) (Out k)))
    (iN : DepWordInterface (fun k => netSpec (NQ k) (NR k))) (iG : DepWordInterface GS) :=
  (iP.sum iN).sum iG

/-- Export channels of the lifted adversary. -/
abbrev output (iP : DepWordInterface (fun k => partySpec n (In k) (Out k)))
    (iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))) (iG : DepWordInterface GS) :=
  (iP.sum iA).sum iG

/-- One lowered activation with the original state codec and private layout. -/
abbrev Step (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)
    (p : PPTParam n) (r : ((iP.Channel ⊕ iA.Channel) ⊕ iG.Channel) × List Bool) (s : List Bool) :=
  qWordHandleDep (machine (LP := LP) (Out := Out) M) (input iP iN iG) (output iP iA iG)
    (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) cert.own cert.codec p r s

private theorem lent_frame {A B : Type} (own : WirePos A) {k : ℕ} (lend : B ≃ Fin k) :
    lentPositions (WirePos.frame own k lend) lend Function.Embedding.inr = List.range k := by
  apply List.ext_getElem <;> simp [lentPositions]

/-- Retagging after lowering agrees with lifting imports before lowering. -/
theorem lower_imports {k : ℕ} {V α : Type} (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (Sum.elim (LN k) (LG k)) (netSpec (NQ k) (NR k) ⊕ₒ GS k)) α) :
    qLowerWith ((input iP iN iG).atParam k) (lendSum (lendSum lP lN) lG k) pos cap
        (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP k) (Out := Out k)) prog) =
      ProbOracleComp.simulate (retag (CP := iP.Channel) cap)
        (qLowerWith ((iN.sum iG).atParam k) (lendSum lN lG k) pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  apply congrArg (fun f => ProbOracleComp.simulate f prog)
  funext q
  rcases q with op | ⟨q | g, e⟩
  · simp only [liftNetImportsWithG, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (retag (CP := iP.Channel) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [liftNetImportsWithG, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, retag, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    change _ = iN.decodeReply k q ((w.take cap).take cap)
    rw [List.take_take, min_self]
    rfl
  · simp only [liftNetImportsWithG, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, retag, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    change _ = iG.decodeReply k g ((w.take cap).take cap)
    rw [List.take_take, min_self]
    rfl

variable (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)

/-- The party command is forwarded with normalized words to the exact loan. -/
theorem step_party (p : PPTParam n) (ch : iP.Channel) (w s : List Bool) :
    Step (lP := lP) cert p (.inl (.inl ch), w) s =
      (fun r => (iP.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ :
              (DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) × List Bool => List Bool)
            (.inr (.inl (.inl ch)), DepLift.passWord iP cP p.secParam ch w)) := by
  let k := p.secParam
  let q := iP.decodeQuery k ch w
  let c := cert.codec k p.corrupted
  let pos := WirePos.frame (cert.own k) (cP k q) (lP k q)
  change (fun out : partySpec n (In k) (Out k) q × (M k p.corrupted).State =>
      (iP.reply k q out.1, c.enc out.2)) <$>
    qLowerWith ((input iP iN iG).atParam k) (lendSum (lendSum lP lN) lG k) pos p.replyBound
      ((((M k p.corrupted).gLiftAdversary (LP := LP k) (Out := Out k)).handle
        (.inl (.inl q))).run (c.decode s)) = _
  have hq := iP.request_decodeQuery k ch w
  erw [QMachine.gLiftAdversary_handle_party, qLowerWith_map, qLowerWith_query_inr]
  change _ <$> (_ <$> (iP.decodeReply k q <$> (List.take p.replyBound <$>
    ProbOracleComp.query
      (spec := fun _ :
        (DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) × List Bool => List Bool)
      (.inr (.inl (.inl (iP.channel k q))),
        encProd encBits (encList encUnary)
          (iP.request k q, lentPositions pos (lP k q) Function.Embedding.inr))))) = _
  have hr : ∀ r, iP.reply k q (iP.decodeReply k q r) = iP.replyNormalize k ch r := by
    intro r
    rw [iP.reply_decodeReply, hq.1]
  rw [show iP.channel k q = ch from hq.1,
    show iP.request k q = iP.requestNormalize k ch w from hq.2,
    lent_frame (cert.own k) (lP k q)]
  erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
  exact congrArg (fun f => f <$> _) (funext fun r => by simp only [hr, k, c])

/-- The direct setup command borrows its own wires and returns the reply through
the setup port without changing the adversary's private state. -/
theorem step_setup (p : PPTParam n) (ch : iG.Channel) (w s : List Bool) :
    Step (lP := lP) cert p (.inr ch, w) s =
      (fun r => (iG.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ :
              (DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) × List Bool => List Bool)
            (.inr (.inr ch), DepLift.passWord iG cG p.secParam ch w)) := by
  let k := p.secParam
  let q := iG.decodeQuery k ch w
  let c := cert.codec k p.corrupted
  let pos := WirePos.frame (cert.own k) (cG k q) (lG k q)
  change (fun out : GS k q × (M k p.corrupted).State =>
      (iG.reply k q out.1, c.enc out.2)) <$>
    qLowerWith ((input iP iN iG).atParam k) (lendSum (lendSum lP lN) lG k) pos p.replyBound
      ((((M k p.corrupted).gLiftAdversary (LP := LP k) (Out := Out k)).handle
        (.inr q)).run (c.decode s)) = _
  have hq := iG.request_decodeQuery k ch w
  erw [QMachine.gLiftAdversary_handle_setup, qLowerWith_map, qLowerWith_query_inr]
  change _ <$> (_ <$> (iG.decodeReply k q <$> (List.take p.replyBound <$>
    ProbOracleComp.query
      (spec := fun _ :
        (DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) × List Bool => List Bool)
      (.inr (.inr (iG.channel k q)),
        encProd encBits (encList encUnary)
          (iG.request k q, lentPositions pos (lG k q) Function.Embedding.inr))))) = _
  have hr : ∀ r, iG.reply k q (iG.decodeReply k q r) = iG.replyNormalize k ch r := by
    intro r
    rw [iG.reply_decodeReply, hq.1]
  rw [show iG.channel k q = ch from hq.1,
    show iG.request k q = iG.requestNormalize k ch w from hq.2,
    lent_frame (cert.own k) (lG k q)]
  erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
  exact congrArg (fun f => f <$> _) (funext fun r => by simp only [hr, k, c])

/-- The original activation retains its algorithm under the global lift. -/
theorem step_adv (p : PPTParam n) (ch : iA.Channel) (w s : List Bool) :
    Step (lP := lP) cert p (.inl (.inr ch), w) s =
      ProbOracleComp.simulate (retag (CP := iP.Channel) p.replyBound)
        (qWordHandleDep M (iN.sum iG) iA (lendSum lN lG) lA cert.own cert.codec p (ch, w) s) := by
  let k := p.secParam
  let q := iA.decodeQuery k ch w
  let c := cert.codec k p.corrupted
  let pos := WirePos.frame (cert.own k) (cA k q) (lA k q)
  change (fun out : AR k × (M k p.corrupted).State =>
      (iA.reply k q out.1, c.enc out.2)) <$>
    qLowerWith ((input iP iN iG).atParam k) (lendSum (lendSum lP lN) lG k) pos p.replyBound
      ((((M k p.corrupted).gLiftAdversary (LP := LP k) (Out := Out k)).handle
        (.inl (.inr q))).run (c.decode s)) = _
  erw [QMachine.gLiftAdversary_handle_adv,
    lower_imports (iP := iP) (iN := iN) (iG := iG) (lP := lP) (lN := lN) (lG := lG)]
  rw [qWordHandleDep, qWordHandle, ProbOracleComp.simulate_map]

end Cslib.Crypto.Protocols.UC.Quantum.GlobalLift
