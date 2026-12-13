/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
public import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.RealizePPT

/-!
# Word programs for quantum-machine composition

`WordCodec.qprod` encodes the outer state followed by the inner state. The
outer word is delimited. The caller runs with a separate reply limit for
the inner port, and the result is packed back into the same product codec.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum
open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

/-- Encode two states by delimiting the first state word and appending the second. -/
def _root_.Cslib.Crypto.Protocols.UC.WordCodec.qprod
    {α β : Type} (a : WordCodec α) (b : WordCodec β) : WordCodec (α × β) where
  enc := encProd a.enc b.enc
  decode w := (a.decode (undelimit w), b.decode (dropDelimited w))
  decode_enc x := by
    rcases x with ⟨u, v⟩
    simp [undelimit_delimit_append, dropDelimited_delimit_append, a.decode_enc, b.decode_enc]

namespace FullComp

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : Type}
  {LI : ℕ → ιI → Type} {LJ : ℕ → ιJ → Type} {LE : ℕ → ιE → Type}
  {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) J (LE κ) E}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) I (LJ κ) J}

/-- The public activation parameters, channel and request, and the encoded state. -/
abbrev Input (n : ℕ) (ch : Type) := PPTParam n × (ch × List Bool) × List Bool

/-- Encode the activation parameters, channel and request, then the state word. -/
abbrev inputEnc (n : ℕ) (ch : Type) [Finite ch] : Input n ch ↪ List Bool :=
  encHandlerCall (encPPTParam n) (encFinite ch) encBits

/-- Compose the outer and inner machine for each security parameter and corruption set. -/
abbrev joined (A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) J (LE κ) E)
    (B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) I (LJ κ) J) :=
  fun κ C => (A κ C).comp (B κ C)

/-- Use the two component codecs to represent the composed state. -/
abbrev codec (ca : QStateCodec A) (cb : QStateCodec B) : QStateCodec (joined A B) :=
  fun κ C => (ca κ C).qprod (cb κ C)

private def pack (x : List Bool × List Bool) : List Bool := encProd encBits encBits x

private theorem pack_ppt : ComputableInPolyTime pack (encProd encBits encBits) encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Run the outer handler with the supplied inner reply limit. -/
abbrev rebase (p : PPTParam n) (cap : ℕ) : PPTParam n := ⟨p.secParam, cap, p.corrupted⟩

/-- Keep the outer reply and pack the two final state words. -/
def finish (x : (List Bool × List Bool) × List Bool) : List Bool × List Bool :=
  (x.1.1, encProd encBits encBits (x.1.2, x.2))

/-- Packing the two final state words takes polynomial time. -/
theorem finish_ppt : ComputableInPolyTime finish
    (encProd (encProd encBits encBits) encBits) (encProd encBits encBits) := by
  have hp := pack_ppt
  change ComputableInPolyTime
    (fun x : (List Bool × List Bool) × List Bool => (x.1.1, pack (x.1.2, x.2))) _ _
  realize_ppt

end FullComp
end
end Cslib.Crypto.Protocols.UC.Quantum
