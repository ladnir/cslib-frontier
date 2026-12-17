/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Model
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# The original dummy certificate remains valid with a setup port
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

variable {n : ℕ} {ι : ℕ → Type} {L S : ∀ k, ι k → Type} {i : DepWordInterface S}
  {card : ∀ k, ι k → ℕ} {lend : ∀ k q, L k q ≃ Fin (card k q)}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}

/-- Extend a forwarder's input by a distinct, unused setup port. -/
abbrev weaken (LG GS : (k : ℕ) → G k → Type) (L S : ∀ k, ι k → Type) :=
  fun k (_ : Finset (Fin n)) =>
    Live.port (Sum.elim (L k) (LG k)) (S k ⊕ₒ GS k) Sum.inl (QMachine.forward (L k) (S k))

variable (cert : DepQPTCertificate
  (fun k (_ : Finset (Fin n)) => QMachine.forward (L k) (S k)) i i lend lend)

theorem weaken_word (p : PPTParam n) (ch : i.Channel) (w s : List Bool) :
    qWordHandleDep (weaken LG GS L S) (i.sum iG) i (lendSum lend lG) lend cert.own cert.codec
        p (ch, w) s =
      ProbOracleComp.simulate (importWord (Sum.inl : i.Channel → i.Channel ⊕ iG.Channel)
        p.replyBound)
        (qWordHandleDep (fun k _ => QMachine.forward (L k) (S k)) i i lend lend
          cert.own cert.codec p (ch, w) s) := by
  simp only [qWordHandleDep, qWordHandle, weaken, Live.port, StateT.run]
  erw [ProbOracleComp.simulate_map]
  congr 1
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rcases q with op | ⟨r, e⟩
  · simp only [Live.reindex, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap
      (importWord (Sum.inl : i.Channel → i.Channel ⊕ iG.Channel) p.replyBound)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) _ _ (fun _ => rfl) op).symm
  · simp only [Live.reindex, qLowerQuery, ProbOracleComp.simulate_query, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun v => ?_)
    change _ = i.decodeReply p.secParam r ((v.take p.replyBound).take p.replyBound)
    rw [List.take_take, min_self]
    rfl

@[expose] def weakenCert (c : DepQPTCertificate
    (fun k (_ : Finset (Fin n)) => QMachine.forward (L k) (S k)) i i lend lend) :
    DepQPTCertificate (weaken (n := n) LG GS L S) (i.sum iG) i
    (lendSum lend lG) lend where
  own := c.own
  codec := c.codec
  init := c.init
  normalize := c.normalize
  lendCard := c.lendCard
  growth := c.growth
  growth_poly := c.growth_poly
  handle := by
    have cap : ComputableInPolyTime (fun x : Input n i.Channel => x.1.replyBound)
        (inputEnc n i.Channel) encUnary := by
      unfold inputEnc encHandlerCall
      realize_ppt
    refine (c.handle.isOraclePPTOn_simulate
      (operationEncoding := encFinite (DeviceOperation ⊕ i.Channel))
      (handler := fun x : Input n i.Channel =>
        importWord (Sum.inl : i.Channel → i.Channel ⊕ iG.Channel) x.1.replyBound)
      ComputableInPolyTime.id' (importWord_ppt Sum.inl cap)).of_eq ?_
    exact fun x => (weaken_word (iG := iG) (lG := lG) c x.1 x.2.1.1 x.2.1.2 x.2.2).symm
  preserve := by
    rintro p ⟨ch, w⟩ s out hs
    erw [weaken_word] at hs
    exact c.preserve p (ch, w) s out (ProbOracleComp.support_simulate_subset _ _ hs)
  elementary := by
    intro k C q s
    refine ProbOracleComp.QueriesSatisfy.simulate
      (handler := Live.reindex (Sum.elim (L k) (LG k)) (S k ⊕ₒ GS k) Sum.inl)
      (c.elementary k C q s) ?_
    rintro (op | ⟨r, e⟩) hq
    · erw [Live.reindex]
      rcases op with ⟨_, _, _ | _⟩ <;> exact ProbOracleComp.QueriesSatisfy.query hq
    · erw [Live.reindex]
      exact ProbOracleComp.QueriesSatisfy.query trivial

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
