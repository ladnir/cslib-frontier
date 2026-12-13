/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Normalize
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Imported calls of a QPT activation

Instantiate the caller's interpreter at the actual reply width. The external call
budget can depend on its incoming classical state. Factor that dependence out as a
fixed power, leaving a polynomial in the public parameter and request length.
-/

public section
namespace Cslib.Crypto.Protocols.UC.Quantum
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


private theorem normalizeImports_eq {ι W α : Type} {L S : ι → Type}
    (i : WordInterface S) (m : ℕ) (fits : ∀ q r, (i.reply q r).length ≤ m)
    (x : ProbOracleComp (QPorts W L S) α) : normalizeImports i m x = x := by
  unfold normalizeImports Extraction.liftReply
  induction x using ProbOracleComp.induction with
  | pure => rfl
  | sample_bind j f ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    exact congrArg _ (funext ih)
  | query_bind q f ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, funext ih]
    rcases q with op | ⟨j,e⟩
    · rfl
    · rw [Extraction.replyMap, show normalizeImportedReply i m j = id from
        funext fun r => normalizeImportedReply_eq i (fits j r), id_map]

/-- The activated caller's own word interpreter bounds its imported calls at every
state and every request, provided the typed replies fit the limit. -/
theorem DepQPTCertificate.importClock (a : DepQPTCertificate A iJ iE lj le)
    (cap : Polynomial ℕ) (fits : ∀ k j r, (iJ.reply k j r).length ≤ cap.eval k) :
    ∃ (d : ℕ) (g : PPTParam n → List Bool → ℕ),
      PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
        (fun x => g x.1 x.2) ∧
      ∀ (p : PPTParam n) (req : iE.Channel × List Bool) (s : (A p.secParam p.corrupted).State),
        OracleComp.IsCostBounded (portCost (fun _ => 1))
          (((A p.secParam p.corrupted).handle (iE.decodeQuery p.secParam req.1 req.2)).run s)
          ((((a.codec p.secParam p.corrupted).enc s).length + 1)^d * g p req.2) := by
  obtain ⟨c,d,hc⟩ := a.handle.query_bounds
  let g (p : PPTParam n) (w : List Bool) :=
    c * (2 * (encPPTParam n (FullComp.rebase p (cap.eval p.secParam))).length +
      4 * Nat.card iE.Channel + 2 * w.length + 5) ^ d
  refine ⟨d,g,?_,?_⟩
  · have hcap := ComputableInPolyTime.unary_eval cap
    have hp : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
        FullComp.rebase x.1 (cap.eval x.1.secParam))
        (encProd (encPPTParam n) encBits) (encPPTParam n) := by
      unfold FullComp.rebase
      realize_ppt
    have hw := (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length
    unfold g
    growth_poly [hp.polyBounded_length, hw]
  intro p req s
  let k := p.secParam
  let par := FullComp.rebase p (cap.eval k)
  let word := (a.codec k p.corrupted).enc s
  let q := iE.decodeQuery k req.1 req.2
  let x := (par,req,word)
  let size := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have h := (hc x).1
  change ProbOracleComp.IsQueryBounded (qWordHandleDep A iJ iE lj le a.own a.codec
    par req ((a.codec par.secParam par.corrupted).enc s)) (c * ((size x).length + 1) ^ d) at h
  simp only [qWordHandleDep, qWordHandle, WordCodec.decode_enc,
    OracleComp.isCostBounded_map_iff] at h
  have hn := isCostBounded_normalizeImports (iJ.atParam k) (lj k)
    (WirePos.frame (a.own k) (ce k q) (le k q)) (cap.eval k)
    (((A k p.corrupted).handle q).run s) h
  rw [normalizeImports_eq _ _ (fits k)] at hn
  apply hn.mono
  change c * ((size x).length + 1) ^ d ≤ (word.length + 1)^d * (c * _)
  rw [mul_left_comm, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have htag := length_encFinite_lt req.1
  simp only [size, x, encHandlerCall, length_encProd, encBits, Function.Embedding.refl_apply]
  change _ ≤ (word.length + 1) * (2 * (encPPTParam n par).length +
    4 * Nat.card iE.Channel + 2 * req.2.length + 5)
  nlinarith

end
end Cslib.Crypto.Protocols.UC.Quantum
