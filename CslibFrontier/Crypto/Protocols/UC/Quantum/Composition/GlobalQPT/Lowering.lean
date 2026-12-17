/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Channels

/-!
# Lowering the lifted controller's child branch
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open ReplacementQPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (child : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L : ℕ → RoutedNetQ n SubIn NQ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ} {c : ℕ → RoutedNetQ n SubIn NQ → ℕ}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}

theorem lower_child {V α : Type} (lp : ∀ k x, LP k x ≃ Fin (cp k x))
    (ln : ∀ k x, LN k x ≃ Fin (cn k x)) (lc : ∀ k x, L k x ≃ Fin (c k x))
    (hz : child.replyDecoder.decode [] = .inl none) (k : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (Sum.elim (L k) (LG k))
      (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR) ⊕ₒ GS k)) α) :
    qLowerWith (((DepWordInterface.const (WordInterface.net (party.sum (net.sum child)))).sum
        iG).atParam k) (lendSum (lendSum lp (lendSum ln lc)) lG k) pos cap
        (ProbOracleComp.simulate (Live.raiseChild (LP k) (LN k) Out NetR (LG k) (GS k) id) prog) =
      ProbOracleComp.simulate (dispatch (CG := iG.Channel) cap)
        (qLowerWith (((DepWordInterface.const (WordInterface.net child)).sum iG).atParam k)
          (lendSum lc lG k) pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  erw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun handler => ProbOracleComp.simulate handler prog)
  funext q
  rcases q with op | ⟨r | g, e⟩
  · simp only [Live.raiseChild, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (dispatch (CG := iG.Channel) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [Live.raiseChild, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, Functor.map_map]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    simp only [DepWordInterface.atParam, DepWordInterface.const,
      WordInterface.sum, dispatch, ReplacementQPT.embed, Sum.map_inl,
      Decoder.decode_enc, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    exact project_decode party net child hz w cap
  · simp only [Live.raiseChild, qLowerQuery, ProbOracleComp.simulate_query,
      Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    change _ = iG.decodeReply k g ((w.take cap).take cap)
    rw [List.take_take, min_self]
    rfl

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
