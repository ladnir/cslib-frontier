/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompGrowth

/-!
# State growth in composed quantum-machine activations

`FullComp.runFrom_growth` bounds the growth of the encoded callee state by
the number of imported calls times the per-call growth allowance. It also
relates the caller result to the support of the caller's certified lowering.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.FullComp

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

variable {n : ℕ} {OB : ℕ → Type} {ιI ιJ : Type}
  {LI : ℕ → ιI → Type} {LJ : ℕ → ιJ → Type}
  {I : ιI → Type} {J : ιJ → Type}
  {ci : ℕ → ιI → ℕ} {cj : ℕ → ιJ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) I (LJ κ) J}
  {iI : WordInterface I} {iJ : WordInterface J}

/-- The caller result is in the support of its own certified lowering, and
only actual calls of the callee contribute to the callee's additive growth. -/
theorem runFrom_growth (b : QPTCertificate B iI iJ li lj) (p : PPTParam n)
    (cap g : ℕ) (fits : ∀ j (r : J j), (iJ.reply j r).length ≤ cap)
    (hg : ∀ j, b.growth p (iJ.request j) ≤ g)
    {W α : Type} (pos : WirePos W) (pos' : WirePos (W ⊕ OB p.secParam))
    {prog : ProbOracleComp (QPorts W (LJ p.secParam) J) α} {k : ℕ}
    (hk : Cslib.OracleComp.IsCostBounded (portCost (WZ := W) (fun _ => 1)) prog k)
    (s : (B p.secParam p.corrupted).State) (out : α × (B p.secParam p.corrupted).State)
    (ho : out ∈ OracleComp.support (qLowerWith iI (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host W).runFrom prog s))) :
    out.1 ∈ OracleComp.support (qLowerWith iJ (lj p.secParam) pos cap prog) ∧
      ((b.codec p.secParam p.corrupted).enc out.2).length ≤
        ((b.codec p.secParam p.corrupted).enc s).length + k * g :=
  AsymComp.runFrom_growth b.toDep p cap g fits hg pos pos' hk s out ho

end
end Cslib.Crypto.Protocols.UC.Quantum.FullComp
