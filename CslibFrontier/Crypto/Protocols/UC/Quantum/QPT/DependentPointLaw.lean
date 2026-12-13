/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
-- Companion to QPT.Link: the proof uses its private runWith_qLinkHandleWith_of_repliesFit.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link

/-!
# One-bit device replies in the native link

## Main results

* `runWith_qLinkHandle_take_one` identifies the word interpreter with native linking when
  reachable replies fit the caller's cap. It specializes the link law to one-bit device replies.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- The linking law for device replies truncated to one bit. -/
theorem runWith_qLinkHandle_take_one
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) (L : ℕ) {WZ α : Type} (ownZ : WirePos WZ)
    (prog : ProbOracleComp (QPorts WZ (LE p.secParam) E) α) {State : Type}
    (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
    (s0 : (M p.secParam p.corrupted).State) (s : State)
    (hfit : QRepliesFitOn (M p.secParam p.corrupted) iI iE (lendI p.secParam)
      (WirePos.interleave ownZ (own p.secParam)) p.replyBound L oracle prog s0 s) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (qLinkHandleWith (List.take 1) M iI iE lendI lendE own codec p))
          (qLowerWith iE (lendE p.secParam) ownZ L prog)).run
          ((codec p.secParam p.corrupted).enc s0)) s =
      (ProbOracleComp.runWith oracle
        (qLowerWith iI (lendI p.secParam) (WirePos.interleave ownZ (own p.secParam)) p.replyBound
          (((M p.secParam p.corrupted).host WZ).runFrom prog s0)) s).map
        (fun x => ((x.1.1, (codec p.secParam p.corrupted).enc x.1.2), x.2)) :=
  runWith_qLinkHandleWith_of_repliesFit (List.take 1) (fun w => by simp) M iI iE lendI lendE
    own codec p L ownZ prog oracle s0 s hfit

end Cslib.Crypto.Protocols.UC.Quantum
