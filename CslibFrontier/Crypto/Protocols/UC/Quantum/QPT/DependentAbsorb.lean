/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLink
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Absorbing an adversary in a dependent quantum environment

## Main results

* `QMachine.IsDepReplyBounded.liftRight` transports reply bounds across the pass-through port.
* `DepQEnvironmentOn.IsQPT.absorbAdversary` links the lifted native adversary into the environment
  with a uniform strict QPT certificate.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.DepWordInterface

open Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM

/-- Uniform normalization bounds re-encoded replies after truncation to the caller's reply cap. -/
theorem UniformNormalization.exists_reply_take_bound
    {ιL : ℕ → Type} {L : (κ : ℕ) → ιL κ → Type} {iL : DepWordInterface L}
    (h : iL.UniformNormalization) (n : ℕ) :
    ∃ bound : PPTParam n → ℕ, PolyBounded (fun p => (encPPTParam n p).length) bound ∧
      ∀ (p : PPTParam n) (q : ιL p.secParam) (w : List Bool),
        (iL.reply p.secParam q (iL.decodeReply p.secParam q (List.take p.replyBound w))).length ≤
          bound p := by
  obtain ⟨scale, d, hnorm⟩ := h.reply.polyBounded_length.exists_le
  refine ⟨fun p => scale * (2 * p.secParam + 2 * Nat.card iL.Channel + 10 + p.replyBound)^d,
    by growth_poly, fun p q w => ?_⟩
  rw [iL.reply_decodeReply]
  have hch := length_encFinite_lt (iL.channel p.secParam q)
  exact (hnorm (p.secParam, iL.channel p.secParam q, List.take p.replyBound w)).trans
    (Nat.mul_le_mul_left scale (Nat.pow_le_pow_left (by
      unfold normInput
      enc_len [List.length_take]) d))

end Cslib.Crypto.Protocols.UC.DepWordInterface

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (κ : ℕ) → ιL κ → Type} {LR R : (κ : ℕ) → ιR κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ κ, ιL κ → ℕ} {lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)}
  {cardR : ∀ κ, ιR κ → ℕ} {lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q)}
  {cardE : ∀ κ, ιE κ → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}

/-- Reply bounds survive the pass-through lift. The added replies are
bounded by uniform normalization of the same truncated input words. -/
theorem QMachine.IsDepReplyBounded.liftRight
    (h : QMachine.IsDepReplyBounded M iR iE lendR) (hnorm : iL.UniformNormalization) :
    QMachine.IsDepReplyBounded (machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) := by
  obtain ⟨bound, hpoly, hle⟩ := h
  obtain ⟨left, hleftPoly, hleft⟩ := hnorm.exists_reply_take_bound n
  refine ⟨fun p => bound p + left p, hpoly.add hleftPoly, fun p q pos s x hx => ?_⟩
  change (M p.secParam p.corrupted).State at s
  rcases q with l | e
  · erw [QMachine.liftRight_handle_inl, qLowerWith_map, qLowerWith_query_inr] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩ := hx
    exact (hleft p l w).trans (Nat.le_add_left _ _)
  · erw [QMachine.liftRight_handle_inr,
      lower_liftImports (iL := iL.atParam p.secParam) (iR := iR.atParam p.secParam)
        (lendL p.secParam) (lendR p.secParam)] at hx
    exact (hle p e pos s x (support_rightWord _ _ hx)).trans (Nat.le_add_right _ _)

/-- After absorption the program is the native hosted adversary, lifted past
the party port. Its certificate uses the original adversary and environment
programs plus the party port's uniform word operations. -/
theorem DepQEnvironmentOn.IsQPT.absorbAdversary
    [∀ κ, Wires (O κ)]
    {Z : DepQEnvironmentOn (fun κ => Sum.elim (LL κ) (LE κ)) (fun κ => L κ ⊕ₒ E κ)}
    (hZ : Z.IsQPT (iL.sum iE) (lendSum lendL lendE))
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)
    (hA : QMachine.IsDepQPTFamily M iR iE lendR lendE)
    (hAR : QMachine.IsDepReplyBounded M iR iE lendR)
    (C : Finset (Fin n)) :
    (Z.link (machine M L LL) C).IsQPT (iL.sum iR) (lendSum lendL lendR) := by
  obtain ⟨cert⟩ := hA
  exact hZ.link ⟨cert.liftRight iL lendL hnorm hcard⟩ (hAR.liftRight hnorm) C

end Cslib.Crypto.Protocols.UC.Quantum
end
