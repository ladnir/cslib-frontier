/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MapReply
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.CallCap
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Map

/-!
# Reply normalization for typed quantum programs

The typed continuation receives precisely the decoded prefix that word lowering would pass it.
The cap is supplied by the surrounding activation. Device operations and private samples are
unchanged. Against a stateful oracle, this transformation preserves the joint output and
oracle state if every reached imported reply fits the cap.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open Cslib.Probability
open Turing.MultiTapeTM

variable {ι V α σ : Type} {LI I : ι → Type}

/-- Decode the prefix of the encoded reply read by the word activation. -/
def normalizeImportedReply (iI : WordInterface I) (limit : ℕ) (i : ι) (r : I i) : I i :=
  iI.decodeReply i ((iI.reply i r).take limit)

theorem normalizeImportedReply_eq (iI : WordInterface I) {limit : ℕ} {i : ι} {r : I i}
    (h : (iI.reply i r).length ≤ limit) :
    normalizeImportedReply iI limit i r = r := by
  rw [normalizeImportedReply, List.take_of_length_le h, iI.decodeReply_reply]

/-- Normalize the replies seen by an activation, independently of the handler's actual state. -/
def normalizeImports (iI : WordInterface I) (limit : ℕ)
    (p : ProbOracleComp (QPorts V LI I) α) : ProbOracleComp (QPorts V LI I) α :=
  Extraction.liftReply (normalizeImportedReply iI limit) p

/-- The decoded reply injected by normalization can always be reproduced by a prefix of a
word reply, even when re-encoding the decoded value would exceed the cap. -/
theorem exists_word_normalizeImportedReply (iI : WordInterface I) (limit : ℕ) (i : ι)
    (r : I i) :
    ∃ w : List Bool, w.length ≤ limit ∧
      iI.decodeReply i (w.take limit) = normalizeImportedReply iI limit i r := by
  let w := (iI.reply i r).take limit
  have h : w.length ≤ limit := by simp [w]
  exact ⟨w, h, by rw [List.take_of_length_le h]; rfl⟩

/-- Stateful execution agrees through normalization when the cap holds on supported replies
at the reached calls. The invariant is on the original continuation and handler state. -/
theorem runWith_normalizeImports (iI : WordInterface I) (limit : ℕ)
    (oracle : (q : QOp V ⊕ (Σ i, LI i ↪ V)) → StateT σ PMF (QPorts V LI I q))
    (Inv : ProbOracleComp (QPorts V LI I) α → σ → Prop)
    (step : ∀ (q : ℕ ⊕ (QOp V ⊕ (Σ i, LI i ↪ V)))
      (cont : probOracleSpec (QPorts V LI I) q → ProbOracleComp (QPorts V LI I) α) (s : σ),
      Inv (PFunctor.FreeM.liftBind q cont) s →
        (∀ x ∈ (OracleComp.sumHandler (m := fun β => σ → PMF (β × σ))
          (fun j t => (ProbComp.unifOracle j).map (·, t)) oracle q s).support, Inv (cont x.1) x.2) ∧
        match q with
        | .inr (.inr ⟨i, e⟩) =>
          ∀ x ∈ (oracle (.inr ⟨i, e⟩) s).support, (iI.reply i x.1).length ≤ limit
        | _ => True)
    {p : ProbOracleComp (QPorts V LI I) α} {s : σ} (h : Inv p s) :
    ProbOracleComp.runWith oracle (normalizeImports iI limit p) s =
      ProbOracleComp.runWith oracle p s := by
  rw [normalizeImports, Extraction.liftReply, ProbOracleComp.runWith_simulate]
  symm
  unfold ProbOracleComp.runWith
  apply OracleComp.runWith_congr_of_reach Inv _ h
  intro q cont t ht
  obtain ⟨hnext, hfit⟩ := step q cont t ht
  refine ⟨?_, hnext⟩
  rcases q with j | op | ⟨i, e⟩
  · rfl
  · change oracle (.inl op) t =
      ProbOracleComp.runWith oracle (ProbOracleComp.query (.inl op)) t
    rw [ProbOracleComp.runWith_query]
  · change oracle (.inr ⟨i, e⟩) t =
      ProbOracleComp.runWith oracle (Extraction.replyMap (normalizeImportedReply iI limit)
        (.inr ⟨i, e⟩)) t
    rw [Extraction.replyMap, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    have he : (oracle (.inr ⟨i, e⟩) t).map
        (Prod.map (normalizeImportedReply iI limit i) id) =
        (oracle (.inr ⟨i, e⟩) t).map id :=
      Cslib.Probability.PMF.map_congr_on_support _ _ _ fun x hx =>
        Prod.ext (normalizeImportedReply_eq iI (hfit x hx)) rfl
    rw [he, PMF.map_id]


/-- The budget of a sequence bounds each continuation at a structurally possible result. -/
private theorem bounded_continuation {Q A B : Type} {spec : Q → Type} {cost : Q → ℕ}
    {p : OracleComp spec A} {next : A → OracleComp spec B} {n : ℕ}
    (h : OracleComp.IsCostBounded cost (p >>= next) n) {a : A}
    (ha : a ∈ OracleComp.support p) : OracleComp.IsCostBounded cost (next a) n := by
  induction p generalizing n with
  | pure b =>
    obtain rfl : a = b := ha
    exact h
  | liftBind q cont ih =>
    obtain ⟨hcost, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change a ∈ ⋃ x ∈ (Set.univ : Set (spec q)),
      OracleComp.supportWith (fun _ => Set.univ) (cont x) at ha
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const] at ha
    obtain ⟨x, hx⟩ := ha
    exact (ih x (hcont x) hx).mono (Nat.sub_le _ _)

private theorem mem_support_measureBits {Ch : Type} (k : ℕ) (p : Fin k → ℕ) (b : Fin k → Bool) :
    b ∈ OracleComp.support (measureBits (Ch := Ch) k p) := by
  induction k with
  | zero =>
    have he : b = Fin.elim0 := funext fun i => i.elim0
    rw [he]
    rfl
  | succ k ih =>
    rw [measureBits]
    apply OracleComp.mem_supportWith_bind_iff.mpr
    refine ⟨b 0, ?_, OracleComp.mem_supportWith_bind_iff.mpr
      ⟨fun i => b i.succ, ih (fun i => p i.succ) (fun i => b i.succ), ?_⟩⟩
    · change b 0 ∈ OracleComp.supportWith (fun _ => Set.univ)
        (DeviceProgram.requestBit (.inl .measure : DeviceOperation ⊕ Ch) (encUnary (p 0)))
      rw [DeviceProgram.requestBit, OracleComp.mem_supportWith_map_iff]
      refine ⟨[b 0], OracleComp.mem_supportWith_map_iff.mpr ⟨[b 0], ?_, rfl⟩, rfl⟩
      change [b 0] ∈ OracleComp.supportWith (fun _ => Set.univ)
        (ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool => List Bool)
          (.inl .measure, encUnary (p 0)))
      rw [ProbOracleComp.query, OracleComp.supportWith_query]
      exact Set.mem_univ _
    · have he : b = Fin.cons (b 0) (fun i => b i.succ) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      exact he

private theorem mem_support_lowerOp {V Ch : Type} (pos : WirePos V) (op : QOp V)
    (r : QDevice V op) : r ∈ OracleComp.support (lowerOp (Ch := Ch) pos op) := by
  rcases op with ⟨k, wires, U | h⟩
  · cases r
    classical
    simp only [lowerOp]
    split
    · rw [DeviceProgram.gate, DeviceProgram.command]
      apply OracleComp.mem_supportWith_map_iff.mpr
      refine ⟨[], OracleComp.mem_supportWith_map_iff.mpr ⟨[], ?_, rfl⟩, rfl⟩
      rw [ProbOracleComp.query, OracleComp.supportWith_query]
      exact Set.mem_univ _
    · rfl
  · exact mem_support_measureBits k _ r

/-- Every path of the reply-normalized program has at most as many imported port calls as the
word-program budget. Device calls are free for the typed port count. -/
theorem isCostBounded_normalizeImports (iI : WordInterface I) {card : ι → ℕ}
    (lend : ∀ i, LI i ≃ Fin (card i)) (pos : WirePos V) (limit : ℕ)
    (p : ProbOracleComp (QPorts V LI I) α) {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (qLowerWith iI lend pos limit p) n) :
    OracleComp.IsCostBounded (portCost (fun _ => 1)) (normalizeImports iI limit p) n := by
  induction p using ProbOracleComp.induction generalizing n with
  | pure a => exact .pure a n
  | sample_bind j next ih =>
    rw [qLowerWith_bind, qLowerWith_sample] at h
    change OracleComp.IsCostBounded _ (PFunctor.FreeM.liftBind (Sum.inl j)
      (fun a => qLowerWith iI lend pos limit (next a))) n at h
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le n, fun a => ?_⟩
    exact ih a (by simpa [portCost] using (OracleComp.IsCostBounded.liftBind_iff.mp h).2 a)
  | query_bind q next ih =>
    rw [qLowerWith_bind, qLowerWith, ProbOracleComp.simulate_query] at h
    unfold normalizeImports Extraction.liftReply
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rcases q with op | ⟨i, e⟩
    · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le n, fun a => ?_⟩
      exact ih a (bounded_continuation h (mem_support_lowerOp pos op a))
    · let req : (DeviceOperation ⊕ iI.Channel) × List Bool := (.inr (iI.channel i),
        encProd encBits (encList encUnary) (iI.request i, lentPositions pos (lend i) e))
      change OracleComp.IsCostBounded _ (PFunctor.FreeM.liftBind (Sum.inr req)
        (fun w => qLowerWith iI lend pos limit (next (iI.decodeReply i (w.take limit))))) n at h
      obtain ⟨hle, hnext⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hle, fun r => ?_⟩
      exact ih _ (hnext (iI.reply i r))


/-- The same uniform word-handler clock bounds imported calls after normalization at the
certificate's actual reply cap. The clock charges the parameter, request, and encoded state. -/
theorem QPTCertificate.exists_normalized_port_bound {ιI ιE : Type} {N : ℕ}
    {O : ℕ → Type} {L : ℕ → ιI → Type} {J : ιI → Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin N) → QMachine (O κ) (L κ) J (LE κ) E}
    {iI : WordInterface J} {iE : WordInterface E} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, L κ i ≃ Fin (cardI κ i)} {cardE : ℕ → ιE → ℕ}
    {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (cert : QPTCertificate M iI iE lendI lendE) :
    ∃ c d : ℕ, ∀ (p : PPTParam N) (q : ιE) (s : (M p.secParam p.corrupted).State),
      let x := (p, (iE.channel q, iE.request q), (cert.codec p.secParam p.corrupted).enc s)
      let input := encHandlerCall (encPPTParam N) (encFinite iE.Channel) encBits
      OracleComp.IsCostBounded (portCost (fun _ => 1))
        (normalizeImports iI p.replyBound (((M p.secParam p.corrupted).handle q).run s))
        (c * ((input x).length + 1) ^ d) := by
  obtain ⟨c, d, hb⟩ := cert.handle.query_bounds
  refine ⟨c, d, fun p q s => ?_⟩
  have h := (hb (p, (iE.channel q, iE.request q),
    (cert.codec p.secParam p.corrupted).enc s)).1
  simp only [qWordHandle, (cert.codec _ _).decode_enc, OracleComp.isCostBounded_map_iff] at h
  let req := (iE.channel q, iE.request q)
  let bound := c * (((encHandlerCall (encPPTParam N) (encFinite iE.Channel) encBits)
    (p, req, (cert.codec p.secParam p.corrupted).enc s)).length + 1) ^ d
  let P : ιE → Prop := fun j => OracleComp.IsCostBounded (portCost (fun _ => 1))
    (normalizeImports iI p.replyBound (((M p.secParam p.corrupted).handle j).run s)) bound
  have h' : P (iE.decodeQuery req.1 req.2) :=
    isCostBounded_normalizeImports iI (lendI p.secParam) _ p.replyBound _ h
  exact Eq.mp (congrArg P (iE.decodeQuery_request q)) h'

end Cslib.Crypto.Protocols.UC.Quantum

