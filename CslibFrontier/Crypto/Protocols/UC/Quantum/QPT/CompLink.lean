/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompLink
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering an activation of a composed quantum machine

`FullComp.link_word` relates the word interpreter for a callee to substitution
in the native activation. `FullComp.handle_ppt` certifies the actual composed
handler after placing the two private registers and the lent wires.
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

/-- The word linker is an exact source-program transformation when all typed
internal replies fit. This equality includes the encoded successor state. -/
theorem link_word (b : QPTCertificate B iI iJ li lj) (p : PPTParam n) (cap : ℕ)
    (fits : ∀ j (r : J j), (iJ.reply j r).length ≤ cap)
    {W α : Type} (pos : WirePos W) (prog : ProbOracleComp (QPorts W (LJ p.secParam) J) α)
    (sB : (B p.secParam p.corrupted).State) :
    (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (qLinkHandleWith (List.take 1) B iI iJ li lj b.own b.codec p))
      (qLowerWith iJ (lj p.secParam) pos cap prog)).run ((b.codec p.secParam p.corrupted).enc sB) =
      (fun x => (x.1, (b.codec p.secParam p.corrupted).enc x.2)) <$>
        qLowerWith iI (li p.secParam) (WirePos.interleave pos (b.own p.secParam)) p.replyBound
          (((B p.secParam p.corrupted).host W).runFrom prog sB) := by
  have he : qLinkHandleWith (List.take 1) B iI iJ li lj b.own b.codec p =
      qLinkHandleDepWith (I := fun _ => I) (S := fun _ => J) (List.take 1) B
        (DepWordInterface.const iI) (DepWordInterface.const iJ) li lj b.own b.codec p := by
    funext req state
    rcases req with ⟨d | c, w⟩ <;> rfl
  rw [he]
  exact AsymComp.link_word b.toDep p cap fits pos prog sB

section Position

variable {OA : ℕ → Type} {ιE : Type} {LE : ℕ → ιE → Type} {E : ιE → Type}
  {ce : ℕ → ιE → ℕ} {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) J (LE κ) E}
  {iE : WordInterface E}

/-- The actual composed handler is strict oracle PPT after placing the private and lent wires. -/
theorem handle_ppt (a : QPTCertificate A iJ iE lj le) (b : QPTCertificate B iI iJ li lj)
    (cap : ℕ) (fits : ∀ j (r : J j), (iJ.reply j r).length ≤ cap) :
    IsOraclePPTOn (inputEnc n iE.Channel) (encProd encBits encBits)
      (fun x => qWordHandle (joined A B) iI iE li le
        (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (codec a.codec b.codec)
        x.1 x.2.1 x.2.2) :=
  AsymComp.handle_ppt a.toDep b.toDep (fun _ => cap) (by realize_ppt) (fun _ => fits)

end Position
end
end Cslib.Crypto.Protocols.UC.Quantum.FullComp
