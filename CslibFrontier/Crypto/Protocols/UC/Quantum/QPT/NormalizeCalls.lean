/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.NormalizeDevice
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.BatchSamples

/-!
# Native call bounds from a word interpreter

At a reply limit covering the interface, every typed reply can be supplied by the
word interpreter. An elementary gate costs one device request, and a measurement
of a nonempty register costs at least one. Erase empty measurements and group
private draws to bound the total number of native calls, including samples.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

variable {ι V α : Type} {L E : ι → Type}

private theorem afterMeasure {Ch : Type} (k : ℕ) (p : Fin k → ℕ)
    (f : (Fin k → Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) α) {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (measureBits k p >>= f) n) :
    k ≤ n ∧ ∀ a, ProbOracleComp.IsQueryBounded (f a) (n - k) := by
  induction k generalizing n with
  | zero =>
    rw [measureBits, pure_bind] at h
    exact ⟨Nat.zero_le _, fun a => by rw [Subsingleton.elim a Fin.elim0]; exact h⟩
  | succ k ih =>
    rw [measureBits, bind_assoc] at h
    have hc := OracleComp.IsCostBounded.liftBind_iff.mp h
    have step (b : Bool) : ProbOracleComp.IsQueryBounded
        (measureBits k (fun i => p i.succ) >>= fun a => f (Fin.cons b a)) (n - 1) := by
      have ht := hc.2 [b]
      simp only [bind_assoc, pure_bind] at ht
      exact ht
    have hn : 1 ≤ n := hc.1
    have hk := (ih _ _ (step false)).1
    refine ⟨by omega, fun a => ?_⟩
    have ha := (ih _ _ (step (a 0))).2 (fun i => a i.succ)
    rw [show Fin.cons (a 0) (fun i => a i.succ) = a from
      funext (Fin.cases rfl (fun _ => rfl)), show n - 1 - k = n - (k + 1) by omega] at ha
    exact ha

/-- A word-level query budget bounds all external requests after erasing empty measurements. -/
theorem bound_eraseZeroMeasurements (i : WordInterface E) {card : ι → ℕ}
    (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V) (limit : ℕ)
    (fits : ∀ q r, (i.reply q r).length ≤ limit) (p : ProbOracleComp (QPorts V L E) α)
    {n : ℕ} (h : ProbOracleComp.IsQueryBounded (qLowerWith i lend pos limit p) n)
    (he : OracleComp.QueriesSatisfy IsElementaryReq p) :
    ProbOracleComp.IsQueryBounded (eraseZeroMeasurements p) n ∧
      OracleComp.QueriesSatisfy IsElementaryReq (eraseZeroMeasurements p) := by
  induction p using ProbOracleComp.induction generalizing n with
  | pure a => exact ⟨.pure .., .pure _⟩
  | sample_bind j f ih =>
    rw [qLowerWith_bind, qLowerWith_sample] at h
    rw [eraseZeroMeasurements, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    have step := fun a => ih a (OracleComp.IsCostBounded.liftBind_iff.mp h |>.2 a)
      (OracleComp.QueriesSatisfy.liftBind_iff.mp he |>.2 a)
    exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun a => (step a).1⟩,
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun a => (step a).2⟩⟩
  | query_bind q f ih =>
    obtain ⟨hq,hf⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp he
    rw [qLowerWith_bind, qLowerWith, ProbOracleComp.simulate_query] at h
    rw [eraseZeroMeasurements, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rcases q with ⟨k,w,U | _⟩ | ⟨j,e⟩
    · rw [qLowerQuery, lowerOp_unitary pos w hq] at h
      rw [eraseZeroMeasureQuery]
      obtain ⟨hn,hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      have step := ih () (hc []) (hf ())
      exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hn, fun () => step.1⟩,
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun () => step.2⟩⟩
    · rw [qLowerQuery, lowerOp] at h
      obtain ⟨hk,hc⟩ := afterMeasure _ _ _ h
      cases k with
      | zero =>
        rw [eraseZeroMeasureQuery, pure_bind]
        exact ih Fin.elim0 (hc _) (hf _)
      | succ k =>
        rw [eraseZeroMeasureQuery]
        have step := fun a => ih a ((hc a).mono (show n - (k + 1) ≤ n - 1 by omega)) (hf a)
        exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨show 1 ≤ n by omega, fun a => (step a).1⟩,
          OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a => (step a).2⟩⟩
    · rw [eraseZeroMeasureQuery]
      let req : (DeviceOperation ⊕ i.Channel) × List Bool := (.inr (i.channel j),
        encProd encBits (encList encUnary) (i.request j, lentPositions pos (lend j) e))
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind (Sum.inr req)
        (fun w => qLowerWith i lend pos limit (f (i.decodeReply j (w.take limit))))) n at h
      obtain ⟨hn,hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      have step (a : E j) := by
        have ha := hc (i.reply j a)
        rw [List.take_of_length_le (fits j a), i.decodeReply_reply] at ha
        exact ih a ha (hf a)
      exact ⟨OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hn, fun a => (step a).1⟩,
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a => (step a).2⟩⟩

/-- A polynomial bound on external requests can be used in a native all-request proof
by replacing the caller. The replacement works simultaneously for all typed machines
and for every reply limit used to certify the caller's word program. -/
theorem exists_bounded_caller [Wires V] (i : WordInterface E) {card : ι → ℕ}
    (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V) (limit : ℕ)
    (fits : ∀ q r, (i.reply q r).length ≤ limit) (p : ProbOracleComp (QPorts V L E) α)
    {n : ℕ} (h : ProbOracleComp.IsQueryBounded (qLowerWith i lend pos limit p) n)
    (he : OracleComp.QueriesSatisfy IsElementaryReq p) :
    ∃ t : ProbOracleComp (QPorts V L E) α, OracleComp.IsQueryBounded t (2 * n + 1) ∧
      OracleComp.QueriesSatisfy IsElementaryReq t ∧
      (∀ (b : ℕ) (σ : Type)
        (H : (DeviceOperation ⊕ i.Channel) × List Bool → StateT σ PMF (List Bool)) (s : σ),
        ProbOracleComp.runWith H (qLowerWith i lend pos b t) s =
          ProbOracleComp.runWith H (qLowerWith i lend pos b p) s) ∧
      ∀ (O : Type) [Wires O] (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E)
        (Ref : Type) [Fintype Ref] [DecidableEq Ref]
        (ρ : DeviceState (Wires.card V) Ref Unit), M.run t ρ = M.run p ρ := by
  obtain ⟨hb,hok⟩ := bound_eraseZeroMeasurements i lend pos limit fits p h he
  obtain ⟨t,ht,hgate,eq⟩ := ProbOracleComp.exists_batched_samples IsElementaryReq
    (fun _ => trivial) _ hb hok
  refine ⟨t, ht, hgate, ?_, ?_⟩
  · intro b σ H s
    conv => rhs; rw [← qLowerWith_eraseZeroMeasurements i lend pos b p]
    rw [qLowerWith, qLowerWith, ProbOracleComp.runWith_simulate,
      ProbOracleComp.runWith_simulate, eq]
  · intro O _ M Ref _ _ ρ
    rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall]
    refine congrArg _ (funext fun st => ?_)
    rw [eq, runWith_eraseZeroMeasurements]
    intro w s
    rw [QMachine.closedCall_inl]
    change PMF.map (fun x => (x.1, s.1, x.2))
      (s.2.measure (fun x => x ∘ (w.trans Function.Embedding.inl).trans
        (Wires.equiv (W := V ⊕ O)).toEmbedding)) = _
    rw [measure_eq_pure_of_subsingleton _ (Fin.elim0 : Fin 0 → Bool) s.2, PMF.pure_map]

end Cslib.Crypto.Protocols.UC.Quantum
