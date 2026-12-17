/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Relay

/-!
# Preserving the lowered computation on the child branch
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (child : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L : ℕ → RoutedNetQ n SubIn NQ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ} {c : ℕ → RoutedNetQ n SubIn NQ → ℕ}

theorem lower_child {V α : Type} (lp : ∀ k x, LP k x ≃ Fin (cp k x))
    (ln : ∀ k x, LN k x ≃ Fin (cn k x)) (lc : ∀ k x, L k x ≃ Fin (c k x))
    (hz : child.replyDecoder.decode [] = .inl none) (k : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (L k)
      (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))) α) :
    qLowerWith (WordInterface.net (party.sum (net.sum child)))
        (lendSum lp (lendSum ln lc) k) pos cap
        (ProbOracleComp.simulate (liftChild (LP k) (LN k) Out NetR) prog) =
      ProbOracleComp.simulate (relay cap)
        (qLowerWith (WordInterface.net child) (lc k) pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  erw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun handler => ProbOracleComp.simulate handler prog)
  funext q
  rcases q with op | ⟨r, e⟩
  · simp only [liftChild, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (relay cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [liftChild, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, Functor.map_map]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    simp only [relay, embed, Decoder.decode_enc, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    exact project_decode party net child hz w cap

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
