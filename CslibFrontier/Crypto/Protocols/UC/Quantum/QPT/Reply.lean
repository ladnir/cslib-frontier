/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
import CslibFrontier.Tactic.RealizePPT

/-! # Reply bounds for composed quantum machines

A bound on the length of every middle reply lets the caller run under a new
reply cap. This lemma concerns support and does not charge a device call as
one step of classical computation.
-/

public section
noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

namespace QMachine.IsDepReplyBounded

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

private theorem support_device_frame {W V : Type} (pos : WirePos V)
    (f : W ↪ V) (op : QOp W) :
    OracleComp.support (lowerOp (Ch := iI.Channel) pos (op.map f)) ⊆
      OracleComp.support (lowerOp (Ch := iJ.Channel) (f.trans pos) op) := by
  let d : (DeviceOperation ⊕ iJ.Channel) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool) := fun r =>
    Sum.elim (fun k => id <$> remapQuery (Ch := iI.Channel) id (.inl k, r.2))
      (fun _ => pure []) r.1
  rw [lowerOp_map, ← simulate_lowerOp_of_remap d id id (fun _ _ => rfl) (fun _ => rfl)
    (f.trans pos) (f.trans pos) (fun _ => rfl)]
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _

/-- In the word support of a hosted run, the caller can be replayed against
middle replies alone. The middle prefix cap must fit every encoded reply. -/
private theorem runFrom_support (p : PPTParam n)
    (cap : ℕ) (fits : ∀ j (r : J p.secParam j), (iJ.reply p.secParam j r).length ≤ cap)
    {W α : Type} (pos : WirePos (W ⊕ OB p.secParam))
    (prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos
      p.replyBound (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam)
      (Function.Embedding.inl.trans pos) cap prog) := by
  let pa := Function.Embedding.inl.trans pos
  change out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pa cap prog)
  induction prog using ProbOracleComp.induction generalizing s out with
  | pure r =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact ho)
    simp
  | sample_bind k cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, qLowerWith_bind,
      qLowerWith_sample] at ho
    obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
    rw [qLowerWith_bind, qLowerWith_sample]
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨v, hv, ih v s out hout⟩
  | query_bind q cont ih =>
    rcases q with op | ⟨j, e⟩
    · rw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl, bind_map_left,
        qLowerWith_bind, qLowerWith_query_inl] at ho
      obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      rw [qLowerWith_bind, qLowerWith_query_inl]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨v, support_device_frame (iI := iI) (iJ := iJ) pos Function.Embedding.inl op hv,
          ih v s out hout⟩
    · rw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inr,
        qLowerWith_bind, qLowerWith_simulate_wireMap] at ho
      obtain ⟨v, _, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      rw [qLowerWith_bind]
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨v.1, ?_, ih v.1 v.2 out hout⟩
      rw [qLowerWith_query_inr]
      refine OracleComp.mem_supportWith_map_iff.mpr
        ⟨iJ.reply p.secParam j v.1, ?_, iJ.decodeReply_reply p.secParam j v.1⟩
      refine OracleComp.mem_supportWith_map_iff.mpr
        ⟨iJ.reply p.secParam j v.1, ?_, List.take_of_length_le (fits j v.1)⟩
      simp [ProbOracleComp.query]

/-- Composition preserves the caller's uniform reply bound after rebasing its
middle reply cap. No runtime or state-growth bound on the callee is needed. -/
theorem comp (hA : QMachine.IsDepReplyBounded A iJ iE lj)
    (cap : Polynomial ℕ) (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap.eval κ) :
    QMachine.IsDepReplyBounded (fun k C => (A k C).comp (B k C)) iI iE li := by
  obtain ⟨bound, hbound, hreply⟩ := hA
  let rebase (p : PPTParam n) := (⟨p.secParam, cap.eval p.secParam, p.corrupted⟩ : PPTParam n)
  have hcap := ComputableInPolyTime.unary_eval cap
  have hp : ComputableInPolyTime rebase (encPPTParam n) (encPPTParam n) := by
    unfold rebase
    realize_ppt
  refine ⟨bound ∘ rebase, hbound.comp hp.polyBounded_length, ?_⟩
  intro p q pos s x hx
  let move := (Function.Embedding.sumMap (resolve (Function.Embedding.refl (LE p.secParam q)))
      (Function.Embedding.refl (OB p.secParam))).trans
        (((Equiv.sumAssoc (LE p.secParam q) (OA p.secParam) (OB p.secParam)).trans
          (Equiv.sumComm _ _)).toEmbedding)
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap, ProbOracleComp.simulate_map,
    simulate_wireMap_wireMap, qLowerWith_map, qLowerWith_simulate_wireMap,
    OracleComp.mem_supportWith_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hs := runFrom_support (B := B) (li := li) (lj := lj) (iI := iI) (iJ := iJ) p
    (cap.eval p.secParam) (fits p.secParam) (move.trans pos)
    (((A p.secParam p.corrupted).handle q).run s.1) s.2 y hy
  exact hreply (rebase p) q (Function.Embedding.inl.trans (move.trans pos)) s.1 y.1 hs

end QMachine.IsDepReplyBounded

end Cslib.Crypto.Protocols.UC.Quantum
