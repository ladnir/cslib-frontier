/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompWord
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls

/-!
# State growth under composition with dependent ports

`AsymComp.runFrom_growth` bounds the encoded callee state using the actual
imported calls of an activation, allowing the intermediate port types to
depend on the security parameter.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.AsymComp

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ} {ce : ∀ κ, ιE κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

private theorem support_changePos {V α : Type} (pos pos' : WirePos V)
    (p : PPTParam n) (prog : ProbOracleComp (QPorts V (LI p.secParam) (I p.secParam)) α) :
    OracleComp.support (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound prog) ⊆
      OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound prog) := by
  classical
  let φ (i : ℕ) := if h : ∃ v, pos v = i then pos' (Classical.choose h) else 0
  have hpos (v : V) : pos' v = φ (pos v) := by
    have h : ∃ u, pos u = pos v := ⟨v, rfl⟩
    simp only [φ, dite_eq_left h]
    rw [pos.injective (Classical.choose_spec h)]
  rw [← simulate_remapQuery_qLowerWith (iI.atParam p.secParam) (li p.secParam) pos pos' φ hpos]
  exact support_simulate_remapQuery_subset _ _

private theorem mem_lowerQuery {W : Type} (p : PPTParam n) (pos : WirePos W) (cap : ℕ)
    (j : ιJ p.secParam) (e : LJ p.secParam j ↪ W) (r : J p.secParam j)
    (hr : (iJ.reply p.secParam j r).length ≤ cap) :
    r ∈ OracleComp.support
      (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap
        (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam)) (.inr ⟨j,e⟩))) := by
  rw [qLowerWith_query_inr]
  refine OracleComp.mem_supportWith_map_iff.mpr
    ⟨iJ.reply p.secParam j r, ?_, iJ.decodeReply_reply p.secParam j r⟩
  refine OracleComp.mem_supportWith_map_iff.mpr
    ⟨iJ.reply p.secParam j r, ?_, List.take_of_length_le hr⟩
  simp [ProbOracleComp.query]

private theorem support_device {W V : Type} (pos : WirePos W) (pos' : WirePos V)
    (f : W ↪ V) (op : QOp W) :
    OracleComp.support (lowerOp (Ch := iI.Channel) pos' (op.map f)) ⊆
      OracleComp.support (lowerOp (Ch := iJ.Channel) pos op) := by
  classical
  let φ (i : ℕ) := if h : ∃ v, pos v = i then pos' (f (Classical.choose h)) else 0
  have hp (v : W) : (f.trans pos') v = φ (pos v) := by
    have h : ∃ u, pos u = pos v := ⟨v, rfl⟩
    simp only [φ, dite_eq_left h, Function.Embedding.trans_apply]
    rw [pos.injective (Classical.choose_spec h)]
  let d : (DeviceOperation ⊕ iJ.Channel) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool) := fun r =>
    Sum.elim (fun k => id <$> remapQuery (Ch := iI.Channel) φ (.inl k, r.2)) (fun _ => pure []) r.1
  rw [lowerOp_map,
      ← simulate_lowerOp_of_remap d φ id (fun _ _ => rfl) (fun _ => rfl) pos (f.trans pos') hp]
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _

private theorem runFrom_measure (b : DepQPTCertificate B iI iJ li lj) (p : PPTParam n)
    (cap g : ℕ) (fits : ∀ j (r : J p.secParam j), (iJ.reply p.secParam j r).length ≤ cap)
    (measure : (B p.secParam p.corrupted).State → ℕ) (cost : ιJ p.secParam → ℕ)
    (step : ∀ j s (out : J p.secParam j × (B p.secParam p.corrupted).State),
      out ∈ OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam)
          (WirePos.frame (b.own p.secParam) (cj p.secParam j) (lj p.secParam j)) p.replyBound
          (((B p.secParam p.corrupted).handle j).run s)) →
      measure out.2 ≤ measure s + cost j * g)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    {prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α} {k : ℕ}
    (hk : Cslib.OracleComp.IsCostBounded (portCost (WZ := W) cost) prog k)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog) ∧
      measure out.2 ≤ measure s + k * g := by
  induction hk generalizing s out with
  | pure r k =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact ho)
    exact ⟨by simp, Nat.le_add_right _ _⟩
  | liftBind qry cont k hcont ih =>
    rcases qry with k' | op | ⟨j,e⟩
    · change _ ∈ OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
          (((B p.secParam p.corrupted).host W).runFrom
            (ProbOracleComp.sample (ProbComp.unifFin k') >>= cont) s)) at ho
      rw [Machine.runFrom_bind, Machine.runFrom_sample] at ho
      simp only [bind_map_left, qLowerWith_bind, qLowerWith_sample] at ho
      obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      obtain ⟨hq, hs⟩ := ih v s out hout
      change out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap
        (ProbOracleComp.sample (ProbComp.unifFin k') >>= cont)) ∧ _
      rw [qLowerWith_bind, qLowerWith_sample]
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr ⟨v, hv, hq⟩, hs⟩
    · change _ ∈ OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
          (((B p.secParam p.corrupted).host W).runFrom
            (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam))
              (.inl op) >>= cont) s)) at ho
      rw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inl, bind_map_left,
        qLowerWith_bind, qLowerWith_query_inl] at ho
      obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      obtain ⟨hq, hs⟩ := ih v s out hout
      change out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap
        (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam))
          (.inl op) >>= cont)) ∧ _
      rw [qLowerWith_bind, qLowerWith_query_inl]
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨v, support_device pos pos' Function.Embedding.inl op hv, hq⟩, hs⟩
    · change _ ∈ OracleComp.support
        (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
          (((B p.secParam p.corrupted).host W).runFrom
            (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam))
              (.inr ⟨j,e⟩) >>= cont) s)) at ho
      rw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.host_handle_inr,
        qLowerWith_bind, qLowerWith_simulate_wireMap] at ho
      obtain ⟨v, hv, hout⟩ := OracleComp.mem_supportWith_bind_iff.mp ho
      obtain ⟨hq, hs⟩ := ih v.1 v.2 out hout
      let canonical := WirePos.frame (b.own p.secParam) (cj p.secParam j) (lj p.secParam j)
      have hb := step j s v (support_changePos canonical ((resolve e).trans pos') p _ hv)
      change out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap
        (ProbOracleComp.query (spec := QPorts W (LJ p.secParam) (J p.secParam))
          (.inr ⟨j,e⟩) >>= cont)) ∧ _
      rw [qLowerWith_bind]
      refine ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨v.1, mem_lowerQuery p pos cap j e v.1 (fits j v.1), hq⟩, ?_⟩
      change _ ≤ _ + (k + cost j) * g
      rw [Nat.add_mul]
      omega

/-- The caller result is in the support of its own certified lowering, and
only actual calls of the callee contribute to the callee's additive growth. -/
theorem runFrom_growth (b : DepQPTCertificate B iI iJ li lj) (p : PPTParam n)
    (cap g : ℕ) (fits : ∀ j (r : J p.secParam j), (iJ.reply p.secParam j r).length ≤ cap)
    (hg : ∀ j, b.growth p (iJ.request p.secParam j) ≤ g)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    {prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α} {k : ℕ}
    (hk : Cslib.OracleComp.IsCostBounded (portCost (WZ := W) (fun _ => 1)) prog k)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog) ∧
      ((b.codec p.secParam p.corrupted).enc out.2).length ≤
        ((b.codec p.secParam p.corrupted).enc s).length + k * g := by
  refine runFrom_measure b p cap g fits
    (fun s => ((b.codec p.secParam p.corrupted).enc s).length) (fun _ => 1)
    (fun j s out h => ?_) pos pos' hk s out ho
  rw [Nat.one_mul]
  refine (b.preserve p (iJ.channel p.secParam j, iJ.request p.secParam j) s
    (iJ.reply p.secParam j out.1, (b.codec p.secParam p.corrupted).enc out.2) ?_).trans
    (Nat.add_le_add_left (hg j) _)
  unfold qWordHandleDep qWordHandle
  dsimp only
  generalize hd : iJ.decodeQuery p.secParam (iJ.channel p.secParam j)
    (iJ.request p.secParam j) = j'
  obtain rfl := hd.symm.trans (iJ.decodeQuery_request p.secParam j)
  rw [WordCodec.decode_enc]
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨out, h, rfl⟩

/-- Every result of the linked caller is also possible when its imported replies may be arbitrary
well-encoded replies of length at most `cap`. No clock is needed for this support inclusion. -/
theorem runFrom_support (b : DepQPTCertificate B iI iJ li lj) (p : PPTParam n)
    (cap : ℕ) (fits : ∀ j (r : J p.secParam j), (iJ.reply p.secParam j r).length ≤ cap)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    (prog : ProbOracleComp (QPorts W (LJ p.secParam) (J p.secParam)) α)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos cap prog) :=
  (runFrom_measure b p cap 0 fits (fun _ => 0) (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _)
    pos pos' (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by
      rcases q with _ | _ | _ <;> rfl) prog) s out ho).1

end
end Cslib.Crypto.Protocols.UC.Quantum.AsymComp
