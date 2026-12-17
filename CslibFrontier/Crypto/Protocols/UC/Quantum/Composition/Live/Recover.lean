/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.LocalView

/-!
# Empty-port equivalence for authenticated security
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

open LocalAmbient

variable {AQ AR : Type} {LA : ℕ → AQ → Type} [∀ k, Wires (O k)]

open scoped NNReal

@[expose] def dropA
    (A : ScopedAdv n D owner In Out NetQ NetR AQ AR (fun _ => vac Empty) (vac Empty) LP LN LA) :
    QExecAdversary n In Out NetQ NetR AQ AR LP LN LA where
  Reg := A.Reg
  machine k C := restrict (H := ↥(access D owner C) × Empty) (A.machine k C)

@[expose] def dropZ {C : Finset (Fin n)} (Z : QGlobalEnvironment n In Out AQ AR
      (fun _ => vac (↥(outside D owner C) × Empty)) (vac (↥(outside D owner C) × Empty)) LP LA) :
    QEnvironment n In Out AQ AR LP LA where
  Reg := Z.Reg
  init := Z.init
  prog k z := ProbOracleComp.simulate (remove (H := ↥(outside D owner C) × Empty)) (Z k z)

theorem cancelA
    (A : ScopedAdv n D owner In Out NetQ NetR AQ AR (fun _ => vac Empty) (vac Empty) LP LN LA) :
    addA D owner (dropA A) = A := by
  unfold addA dropA
  simp only [extend_restrict]

theorem cancelZ {C : Finset (Fin n)} (Z : QGlobalEnvironment n In Out AQ AR
      (fun _ => vac (↥(outside D owner C) × Empty)) (vac (↥(outside D owner C) × Empty)) LP LA) :
    addZ D owner C (dropZ Z) = Z := by
  unfold addZ dropZ
  simp only [extra_remove]

theorem costA (D : Set I) (owner : I → Option (Fin n))
    (A : QExecAdversary n In Out NetQ NetR AQ AR LP LN LA)
    (p : Polynomial ℕ) : budget (addA D owner A) p ↔ A.PolyBounded p :=
  forall_congr' fun k => forall_congr' fun C =>
    and_congr_right fun _ => forall_congr' fun q => forall_congr' fun s =>
      bound_extra (↥(access D owner C) × Empty) (((A k C).handle q).run s) _

theorem costZ (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AQ AR LP LA) (p : Polynomial ℕ) :
    (addZ D owner C Z).PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun k => forall_congr' fun z =>
    bound_extra (↥(outside D owner C) × Empty) (Z k z) _

/-- This equivalence ranges over all scoped machines and all outside contexts at
the empty service. Every call bound, auxiliary input and initial state is preserved. -/
theorem empty_iff [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
    [∀ k p, Finite (LS k p)] [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
    (D : Set I) (owner : I → Option (Fin n))
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁)
    (φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    QEmulatesWithin π φ g ε ↔
      Within (B := vac Empty) D owner (fun _ => vac Empty)
        (idle (Caller I × Empty)) (expand D π) (expand D φ) g ε := by
  constructor
  · intro h AQ AR LA _ A pA hA
    have ha : (dropA A).PolyBounded pA := by
      rw [← costA D owner, cancelA]
      exact hA
    obtain ⟨S, pS, hS, hg, he⟩ := h AQ AR LA _ pA ha
    refine ⟨addA D owner S, pS, (costA D owner S pS).mpr hS, hg, ?_⟩
    intro C Z pZ hZ k z
    have hz : (dropZ (D := D) (owner := owner) (C := C) Z).PolyBounded pZ := by
      rw [← costZ D owner C, cancelZ]
      exact hZ
    have ht := he C _ pZ hz k z
    unfold qAdvantage at ht
    rw [← exec_empty D owner, ← exec_empty D owner, cancelA, cancelZ] at ht
    exact ht
  · intro h AQ AR LA _ A pA hA
    obtain ⟨S, pS, hS, hg, he⟩ := h AQ AR LA _ pA ((costA D owner A pA).mpr hA)
    refine ⟨dropA S, pS, ?_, hg, ?_⟩
    · rw [← costA D owner, cancelA]
      exact hS
    intro C Z pZ hZ k z
    have ht := he C _ pZ ((costZ D owner C Z pZ).mpr hZ) k z
    unfold qAdvantage
    rw [← exec_empty D owner, ← exec_empty D owner, cancelA]
    exact ht

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
