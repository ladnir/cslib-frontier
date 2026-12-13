/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammingWrapper
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts

/-!
# A word interface for authenticated quantum random oracles

The authenticated caller is encoded on both channels. Evaluation borrows the
address and answer wires. Programming transmits a list of assignments. Only
replies have a fixed width. A request pays for every assignment in its list.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO

open Cslib.Quantum Turing.MultiTapeTM Cslib.Crypto.Protocols.UC.GlobalPort Computational
open UC.ProgrammableRO (Position Writes)

/-- The two request forms share the caller encoding. -/
def splitRequest {I X : Type} {V : X → Type} :
    (I × Request V) ≃ I ⊕ (I × Writes V) where
  toFun
    | (i, .eval) => .inl i
    | (i, .program w) => .inr (i, w)
  invFun
    | .inl i => (i, .eval)
    | .inr (i, w) => (i, .program w)
  left_inv := by rintro ⟨i, _ | w⟩ <;> rfl
  right_inv := by rintro (i | ⟨i, w⟩) <;> rfl

variable {n : ℕ} {Sid X : ℕ → Type} {V : ∀ k, X k → Type}

/-- The origin stamped on a direct call. -/
abbrev Origin (Sid : ℕ → Type) (n k : ℕ) := Caller (Position (Sid k) n)

/-- Decoders for individual origins and typed assignments. -/
structure Code (n : ℕ) (Sid : ℕ → Type) (V : ∀ k, X k → Type) where
  origin : ∀ k, Caller (Position (Sid k) n) ↪ List Bool
  originDecoder : ∀ k, Decoder (origin k)
  entry : ∀ k, Sigma (V k) ↪ List Bool
  entryDecoder : ∀ k, Decoder (entry k)

namespace Code

variable (e : Code n Sid V)

/-- Separate the evaluation and programming channels. -/
abbrev ports :=
  (DepWordInterface.net (Q := Origin Sid n) (R := fun _ => Unit)
    (fun k => ⟨e.origin k, e.originDecoder k, encUnit, .unit⟩)).sum
    (DepWordInterface.net (Q := fun k => Origin Sid n k × Writes (V k)) (R := fun _ => Bool)
      (fun k => ⟨encProd (e.origin k) (encList (e.entry k)),
        .pair (e.originDecoder k) (.list (e.entryDecoder k)), encBool, .bool⟩))

/-- Reindex a reply by the chosen channel. -/
def result (k : ℕ) (q : Origin Sid n k × Request (V k)) :
    Reply (V k) q.2 ≃
      (netSpec (Origin Sid n k) Unit ⊕ₒ netSpec (Origin Sid n k × Writes (V k)) Bool)
        (splitRequest q) := by
  rcases q with ⟨i, _ | w⟩ <;> exact Equiv.refl _

/-- The evaluation channel has an empty reply and the write channel returns one bit. -/
def words : DepWordInterface (fun k => Stamped (Position (Sid k) n) (Reply (V k))) where
  Channel := e.ports.Channel
  channel k q := e.ports.channel k (splitRequest q)
  request k q := e.ports.request k (splitRequest q)
  decodeQuery k c w := splitRequest.symm (e.ports.decodeQuery k c w)
  decodeQuery_request k q := by rw [e.ports.decodeQuery_request, Equiv.symm_apply_apply]
  reply k q := (result k q).toEmbedding.trans (e.ports.reply k (splitRequest q))
  decodeReply k q w := (result k q).symm (e.ports.decodeReply k (splitRequest q) w)
  decodeReply_reply k q y := by
    exact (congrArg (result k q).symm
      (e.ports.decodeReply_reply k (splitRequest q) (result k q y))).trans
      ((result k q).symm_apply_apply y)
  replyNormalize := e.ports.replyNormalize
  reply_decodeReply k q w := by
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply, e.ports.reply_decodeReply]
  computable_replyNormalize := e.ports.computable_replyNormalize
  requestNormalize := e.ports.requestNormalize
  request_decodeQuery k c w := by
    simp only [Equiv.apply_symm_apply]
    exact e.ports.request_decodeQuery k c w
  computable_requestNormalize := e.ports.computable_requestNormalize

/-- A single bit suffices regardless of the input size or the caller's authority. -/
theorem reply_length (k : ℕ) (q) (r) : (e.words.reply k q r).length ≤ 1 := by
  rcases q with ⟨i, _ | w⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- Encoded requests pay for the entire list, even with duplicate addresses. -/
theorem batch_length (k : ℕ) (c : Caller (Position (Sid k) n)) (w : Writes (V k)) :
    w.length ≤ (e.words.request k (c, .program w)).length := by
  change w.length ≤ (encProd (e.origin k) (encList (e.entry k)) (c, w)).length
  simp only [length_encProd]
  have h := Cslib.Encoding.length_le_length_encList (e.entry k) w
  omega

/-- The reachable reply obligation holds even for unreachable states. Its proof
uses no upper bound on the number of assignments or the number of writes. -/
theorem replyBounded {O J : ℕ → Type} {L R : ∀ k, J k → Type}
    {c : ∀ k, J k → ℕ} (a b : ℕ → ℕ)
    (M : ∀ k, Finset (Fin n) → QMachine (O k) (L k) (R k)
      (Stamped (Position (Sid k) n) (Lend (V := V k) (a k) (b k)))
      (Stamped (Position (Sid k) n) (Reply (V k))))
    (i : DepWordInterface R) (li : ∀ k q, L k q ≃ Fin (c k q)) :
    QMachine.IsDepReplyBounded M i e.words li := by
  refine ⟨fun _ => 1, ?_, fun p q _ _ x _ => e.reply_length p.secParam q x.1⟩
  exact PolyBounded.const 1

/-- A computational deployment reserving exactly the target's positions. -/
def deployment (s : ∀ k, Sid k) (a b : ℕ → ℕ) : Global.Deployment n where
  position k := Position (Sid k) n
  held k := held (s k) n
  owner _ := Position.party
  query k := Request (V k)
  reply k := Reply (V k)
  lend k _ := Lend (a k) (b k)
  port := {
    words := e.words
    card k q := match q.2 with
      | .eval => a k + b k
      | .program _ => 0
    lend k q := by
      rcases q with ⟨i, _ | w⟩
      · exact Equiv.refl _
      · exact Equiv.equivOfIsEmpty _ _ }

/-- Both games use this same family of ideal resources. The resource's coins are
sampled separately from the environment's initial state. -/
def setup [∀ k, DecidableEq (Sid k)] [∀ k, DecidableEq (X k)]
    [∀ k, Fintype (Sid k)] [∀ k, Fintype (X k)] [∀ k x, Fintype (V k x)]
    [∀ k x, Nonempty (V k x)] (s : ∀ k, Sid k) (a b : ℕ → ℕ)
    (enc : ∀ k x, V k x ↪ (Fin (b k) → Bool))
    (addr : ∀ k, (Fin (a k) → Bool) → Option (Sid k × X k)) :
    Global.Setup (e.deployment s a b) :=
  fun k _ => resource n (enc k) (addr k)

end Code

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO
