/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompLink
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompGrowth
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp

/-!
# Strict QPT composition with an imported-call bound

`QPTCertificate.compOfImportedBound` certifies actual composition of two
quantum-machine families. The middle interface has a fixed reply-width
bound. A polynomial bound on the caller's imported calls controls the
callee's state growth.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

open FullComp

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : Type}
  {LI : ℕ → ιI → Type} {LJ : ℕ → ιJ → Type} {LE : ℕ → ιE → Type}
  {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {ci : ℕ → ιI → ℕ} {cj : ℕ → ιJ → ℕ} {ce : ℕ → ιE → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) J (LE κ) E}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) I (LJ κ) J}
  {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

/-- The actual composite is strict QPT when its inner replies fit a fixed
prefix and each outer activation makes a uniformly bounded number of calls.
The inner calls are counted independently of device operations and sampling. -/
def QPTCertificate.compOfImportedBound [Finite ιJ]
    (a : QPTCertificate A iJ iE lj le) (b : QPTCertificate B iI iJ li lj)
    (cap : ℕ) (fits : ∀ j (r : J j), (iJ.reply j r).length ≤ cap)
    (budget : Polynomial ℕ) (hA : ∀ κ C, ImportedBound (A κ C) (budget.eval κ)) :
    QPTCertificate (joined A B) iI iE li le := by
  classical
  let _ : Fintype ιJ := Fintype.ofFinite ιJ
  let W := Finset.univ.sup (fun j => (iJ.request j).length)
  exact DepQPTCertificate.compOfImportedBound a.toDep b.toDep (Polynomial.C cap)
    (fun κ j r => by simpa only [Polynomial.eval_C] using fits j r)
    (Polynomial.C W) (fun κ j => by
      rw [Polynomial.eval_C]
      exact Finset.le_sup (f := fun j => (iJ.request j).length) (Finset.mem_univ j))
    budget hA

/-- Existential strict-QPT closure under the same typed imported-call budget. -/
theorem QPTCertificate.isQPT_comp_of_importedBound [Finite ιJ]
    (a : QPTCertificate A iJ iE lj le) (b : QPTCertificate B iI iJ li lj)
    (cap : ℕ) (fits : ∀ j (r : J j), (iJ.reply j r).length ≤ cap)
    (budget : Polynomial ℕ) (hA : ∀ κ C, ImportedBound (A κ C) (budget.eval κ)) :
    QMachine.IsQPTFamily (joined A B) iI iE li le :=
  ⟨a.compOfImportedBound b cap fits budget hA⟩

end
end Cslib.Crypto.Protocols.UC.Quantum
