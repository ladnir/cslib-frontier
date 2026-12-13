/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.CoherentRouting

/-!
# Placing a coherently routed query

The public query may occupy any subset of a device's wires, in any order. Treat the other
device wires and the external reference as one retained register when applying the
routing identity. This identifies the public action with the device's placed XOR gate.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.CoherentRouting

open Cslib.Quantum Matrix
open scoped Kronecker

variable {a b m p : ℕ} {κ : Type*}

/-- Wires outside the public query, together with the external reference. -/
abbrev Retained {k : ℕ} (e : Fin k ↪ Fin m) (κ : Type*) :=
  ({j // ¬∃ i, e i = j} → Bool) × κ

/-- Read the query at the specified wires and retain the rest of the joint state. -/
def publicSplit {k : ℕ} (e : Fin k ↪ Fin m) (κ : Type*) :
    BitString m × κ ≃ BitString k × Retained e κ :=
  (Equiv.prodCongr (splitEquiv e) (Equiv.refl κ)).trans (Equiv.prodAssoc _ _ _)

/-- Read scratch from the first wires and the query from its placement in the original
device wires. The unused original wires and the external reference remain together. -/
def routedSplit (e : Fin (a + b) ↪ Fin m) (p : ℕ) (κ : Type*) :
    BitString ((p + b) + m) × κ ≃ Workspace p a b × Retained e κ :=
  (Equiv.prodCongr (Fin.appendEquiv (p + b) m).symm (Equiv.refl κ)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (publicSplit e κ)).trans (Equiv.prodAssoc _ _ _).symm))

variable [DecidableEq κ]

/-- The ordinary joint XOR acting on the selected wires is the native placed gate. -/
theorem queryMatrix_place [Finite κ] (e : Fin (a + b) ↪ Fin m) (f : BitString a → BitString b) :
    (queryMatrix (Ref := Retained e κ) f).submatrix (publicSplit e κ) (publicSplit e κ) =
      (place e (xorGate f) : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) := by
  let := Fintype.ofFinite κ
  ext ⟨x, r⟩ ⟨y, s⟩
  have h : (splitEquiv e x).2 = (splitEquiv e y).2 ↔
      ∀ j, (¬∃ i, e i = j) → x j = y j := by
    simp only [splitEquiv_apply_snd, funext_iff, Subtype.forall]
  have hq (z t : BitString (a + b) × Retained e κ) :
      queryMatrix f z t = if t = (xorPerm f z.1, z.2) then 1 else 0 := by
    have hv := query_apply f (Pi.single t 1) z.1 z.2
    rw [query] at hv
    simpa [mulVec_single_one, Pi.single_apply, eq_comm] using hv
  change queryMatrix f ((splitEquiv e x).1, ((splitEquiv e x).2, r))
    ((splitEquiv e y).1, ((splitEquiv e y).2, s)) = _
  simp only [hq, kroneckerMap_apply, Matrix.one_apply, place_apply, Prod.mk.injEq,
    splitEquiv_apply_fst, ← h, xorGate_apply]
  have hxy : (y ∘ e) = xorPerm f (x ∘ e) ↔ (x ∘ e) = xorPerm f (y ∘ e) := by
    exact eq_comm.trans (xorPerm_involutive f).eq_iff
  by_cases hu : (fun j : {j // ¬∃ i, e i = j} => x j.val) = fun j => y j.val <;>
    by_cases hr : r = s <;> simp [hxy, hu, hr, eq_comm]

/-- Scratch initialization for a device with embedded query wires. -/
def placedPrepareMatrix (e : Fin (a + b) ↪ Fin m) (p : ℕ) (κ : Type*) [DecidableEq κ] :
    Matrix (BitString ((p + b) + m) × κ) (BitString m × κ) ℂ :=
  (prepareMatrix p a b (Retained e κ)).submatrix (routedSplit e p κ) (publicSplit e κ)

variable [Fintype κ]

/-- Placed initialization preserves density matrices of the original device and reference. -/
theorem placedPrepareMatrix_isometry (e : Fin (a + b) ↪ Fin m) (p : ℕ) :
    (placedPrepareMatrix e p κ)ᴴ * placedPrepareMatrix e p κ = 1 := by
  rw [placedPrepareMatrix, conjTranspose_submatrix, submatrix_mul_equiv,
    prepareMatrix_isometry, submatrix_one_equiv]

/-- If a product of routing stages performs one public query and restores scratch, then it
implements the corresponding native placed gate on any joint density matrix. This includes
density operators entangled with the unselected device wires and the external reference. -/
theorem routed_density_place (e : Fin (a + b) ↪ Fin m) (f : BitString a → BitString b)
    (U : Matrix (Workspace p a b × Retained e κ) (Workspace p a b × Retained e κ) ℂ)
    (h : U * prepareMatrix p a b (Retained e κ) =
      prepareMatrix p a b (Retained e κ) * queryMatrix f)
    (ρ : Matrix (BitString m × κ) (BitString m × κ) ℂ) :
    densityConj (U.submatrix (routedSplit e p κ) (routedSplit e p κ))
        (densityConj (placedPrepareMatrix e p κ) ρ) =
      densityConj (placedPrepareMatrix e p κ)
        (densityConj ((place e (xorGate f) : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) ρ) := by
  have h' := congrArg (fun A => A.submatrix (routedSplit e p κ) (publicSplit e κ)) h
  rw [← submatrix_mul_equiv _ _ _ (routedSplit e p κ) (publicSplit e κ),
    ← submatrix_mul_equiv _ _ _ (publicSplit e κ) (publicSplit e κ), queryMatrix_place] at h'
  rw [← densityConj_mul, placedPrepareMatrix, h', densityConj_mul]

end Cslib.Crypto.Protocols.UC.Quantum.CoherentRouting
