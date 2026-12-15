/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security

/-!
# Laws of quantum UC emulation

Proofs of the obligations stated in `CslibFrontier.Crypto.Protocols.UC.Quantum.Security`, from the
execution laws of `Execution` and `Embedding`, which are taken as hypotheses.

The proofs follow `UC.EmulatesWithin.refl` and `UC.EmulatesWithin.trans`. The reflexive simulator
is `A.pad 0`. The transitive simulator runs the second simulator on the wires
`wA + m₁ + m₂` realigned to `wA + (m₁ + m₂)` by `onWires` along `finCongr`; relay invisibility
removes that layer, and padding by `m₁ + m₂` wires is padding by `m₁`, then by `m₂`, up to that
realignment. Running an adversary behind one `relabel` layer costs `2 p + 1` calls per activation.

## Main results

* `QEmulatesWithin.refl_of`: `QexecPad → QEmulatesWithin.Refl`.
* `QEmulatesWithin.trans_of`: `QexecOnWiresRefl → QEmulatesWithin.Trans`.
* `QEmulatesWithin.classical_iff_of`: `QexecClassical → QEmulatesWithin.ClassicalIff`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

namespace SecurityLaws

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG ιh : Type} {Ih : ιh → Type}
  {LG QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-! ### Budgets -/

theorem eval_two_mul_add_one (p : Polynomial ℕ) (x : ℕ) :
    (2 * p + 1).eval x = 2 * p.eval x + 1 := by
  simp

/-- The relabelling machine makes one call per activation and none at initialization. -/
theorem isBounded_relabel {ιQ ιJ W W' : Type} {L Q : ιQ → Type} {J : ιJ → Type} (f : W ↪ W') :
    (relabel (L := L) (Q := Q) (J := J) f).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with (op | ⟨i, e⟩) | j <;>
  · simp only [relabel]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Running an adversary on sub-wires costs one `relabel` layer: `2 p + 1` calls. -/
theorem polyBounded_onWires {A : QAdversary n In Out NetQ NetR AdvQ AdvR kE wA LG QG}
    {p : Polynomial ℕ} (hA : A.PolyBounded p) {wS : ℕ → ℕ} (ι : ∀ κ, Fin (wA κ) ↪ Fin (wS κ)) :
    (A.onWires ι).PolyBounded (2 * p + 1) := fun κ C =>
  ((hA κ C).comp (isBounded_relabel _)).mono (le_of_eq (by rw [eval_two_mul_add_one]; ring))

/-- One `relabel` layer on top of a simulator budget bounded by `g`. -/
theorem simPolyBound_two_mul_add_one {g pA pS : Polynomial ℕ} (h : SimPolyBound g pA pS) :
    SimPolyBound ((2 * Polynomial.X + 1).comp g) pA (2 * pS + 1) := fun κ => by
  simp only [Polynomial.eval_comp, eval_two_mul_add_one, Polynomial.eval_X]
  have := h κ
  omega

/-! ### Realigning widths -/

/-- Reindex a joint state along a propositional equality of widths. -/
def castEquiv {k N : ℕ} (h : k = N) (R : Type) : (Fin k → Bool) × R ≃ (Fin N → Bool) × R :=
  Equiv.prodCongr (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) (Equiv.refl R)

theorem castEquiv_self {k : ℕ} (h : k = k) (R : Type) : castEquiv h R = Equiv.refl _ :=
  Equiv.ext fun p => Prod.ext (funext fun j => by simp [castEquiv]) (by simp [castEquiv])

theorem reindex_castEquiv_self {k : ℕ} {R σ : Type} [Fintype R] (h : k = k)
    (s : DeviceState k R σ) : QInit.reindex (castEquiv h R) s = s := by
  refine DeviceState.ext ?_ rfl
  ext i j
  simp [QInit.reindex, castEquiv_self]

/-- Running an adversary along `finCongr` of a pointwise width equality is running it on the
reindexed state. -/
theorem qexec_onWires_finCongr (hRefl : QexecOnWiresRefl) {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (π : OpenProtocol Ih n In Out NetQ NetR) (G : ℕ → QFunctionality Ih LG QG)
    {a b : ℕ → ℕ} (h : ∀ κ, a κ = b κ) (B : QAdversary n In Out NetQ NetR AdvQ AdvR kE a LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (b κ) Ref) :
    qexec π G (B.onWires fun κ => (finCongr (h κ)).toEmbedding) C Z κ z ρ =
      qexec π G B C Z κ z (QInit.reindex (castEquiv (congrArg (wZ κ + ·) (h κ)) Ref) ρ) := by
  obtain rfl : a = b := funext h
  have hι : (fun κ => (finCongr (h κ)).toEmbedding) =
      fun κ => Function.Embedding.refl (Fin (a κ)) := by
    funext κ
    ext i
    simp
  rw [hι, hRefl π G B C Z κ z ρ, reindex_castEquiv_self]

/-! ### Padding in two steps -/

theorem embedMatrix_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    QInit.embedMatrix g * QInit.embedMatrix f = QInit.embedMatrix (g ∘ f) := by
  ext z x
  simp [QInit.embedMatrix, Matrix.mul_apply]

theorem embedMatrix_submatrix {X Y Y' : Type} [DecidableEq Y] [DecidableEq Y'] (f : X → Y)
    (e : Y' ≃ Y) :
    (QInit.embedMatrix f).submatrix e id = QInit.embedMatrix (e.symm ∘ f) := by
  ext y x
  simp [QInit.embedMatrix, Equiv.eq_symm_apply]

theorem submatrix_densityConj {ι ι' ι'' : Type} [Fintype ι] (V : Matrix ι' ι ℂ)
    (M : Matrix ι ι ℂ) (e : ι'' → ι') :
    (densityConj V M).submatrix e e = densityConj (V.submatrix e id) M := by
  ext i j
  simp [densityConj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Padding by `m₁ + m₂` wires is padding by `m₁`, then by `m₂`, up to realignment. -/
theorem reindex_padAdv_add {wZ wA m₁ m₂ : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : QInit wZ wA Ref) (h : wZ + (wA + m₁ + m₂) = wZ + (wA + (m₁ + m₂))) :
    QInit.reindex (castEquiv h Ref) (ρ.padAdv (m₁ + m₂)) = (ρ.padAdv m₁).padAdv m₂ := by
  have hfun : ⇑(castEquiv h Ref).symm ∘
        Prod.map (QInit.padIndex (wZ := wZ) (wA := wA) (m := m₁ + m₂)) (id : Ref → Ref) =
      Prod.map (QInit.padIndex (wZ := wZ) (wA := wA + m₁) (m := m₂)) (id : Ref → Ref) ∘
        Prod.map (QInit.padIndex (wZ := wZ) (wA := wA) (m := m₁)) (id : Ref → Ref) := by
    funext p
    rcases p with ⟨x, r⟩
    refine Prod.ext (funext fun j => ?_) (by simp [castEquiv])
    by_cases h1 : (j : ℕ) < wZ + wA
    · have h2 : (j : ℕ) < wZ + (wA + m₁) := by omega
      simp [castEquiv, QInit.padIndex, h1, h2]
    · simp [castEquiv, QInit.padIndex, h1]
  refine DeviceState.ext ?_ rfl
  simp only [QInit.reindex, QInit.padAdv]
  rw [← densityConj_mul, embedMatrix_mul, submatrix_densityConj, embedMatrix_submatrix, hfun]

/-! ### Classical participants -/

/-- For classical participants and the trivial joint state, the quantum advantage is the
classical one. -/
theorem qadvantage_classical (hC : QexecClassical) {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    qadvantage π (fun _ => QFunctionality.none) φ (fun _ => QFunctionality.none)
        (ExecAdversary.toQ (kE := fun _ => 0) (wA := fun _ => 0) A) (fun _ => 0)
        (ExecAdversary.toQ S) C (Environment.toQ (wZ := fun _ => 0) Z) κ z QInit.trivial =
      UC.advantage π φ A S C Z κ z := by
  have h1 := hC (wZ := fun _ => 0) (wA := fun _ => 0) π A C Z κ z QInit.trivial
  have h2 := hC (wZ := fun _ => 0) (wA := fun _ => 0 + 0) φ S C Z κ z (QInit.trivial.padAdv 0)
  unfold qadvantage UC.advantage
  rw [← h1, ← h2]

end SecurityLaws

open SecurityLaws

/-! ### The obligations -/

/-- Reflexivity, from `QexecPad`: the simulator `A.pad 0` costs `2 pA + 1` calls. -/
theorem QEmulatesWithin.refl_of (hPad : QexecPad) : QEmulatesWithin.Refl := by
  intro n In Out NetQ NetR ιh ιG Ih LG QG π G AdvQ AdvR kE wA A pA hA
  refine ⟨fun _ => 0, A.pad fun _ => 0, 2 * pA + 1, polyBounded_onWires hA _, fun κ => ?_, ?_⟩
  · simp only [eval_two_mul_add_one, Polynomial.eval_X]
    omega
  · intro C wZ Z pZ hZ κ z Ref _ _ ρ
    exact le_of_eq (by
      change Game.advantage _ _ = 0
      rw [hPad π G A (fun _ => 0) C Z.lift κ z ρ, Game.advantage_self])

/-- Transitivity, from relay invisibility `QexecOnWiresRefl`: the composed simulator runs the
second simulator on wires realigned by `finCongr`, at the cost of one `relabel` layer. -/
theorem QEmulatesWithin.trans_of (hRefl : QexecOnWiresRefl) : QEmulatesWithin.Trans := by
  intro n In Out NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ ιh₁ ιh₂ ιh₃ ιG₁ ιG₂ ιG₃ Ih₁ Ih₂ Ih₃
    LG₁ QG₁ LG₂ QG₂ LG₃ QG₃ π₁ G₁ π₂ G₂ π₃ G₃ g₁₂ g₂₃ ε₁₂ ε₂₃ h₁₂ h₂₃ hmono AdvQ AdvR kE wA A pA hA
  obtain ⟨m₁, S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR kE wA A pA hA
  obtain ⟨m₂, S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ := h₂₃ AdvQ AdvR kE (fun κ => wA κ + m₁ κ) S₂ pS₂ hS₂
  have hw : ∀ κ, wA κ + m₁ κ + m₂ κ = wA κ + (m₁ κ + m₂ κ) := fun κ => Nat.add_assoc _ _ _
  refine ⟨fun κ => m₁ κ + m₂ κ, S₃.onWires fun κ => (finCongr (hw κ)).toEmbedding,
    2 * pS₃ + 1, polyBounded_onWires hS₃ _, simPolyBound_two_mul_add_one (hS₂g.trans hS₃g), ?_⟩
  intro C wZ Z pZ hZ κ z Ref _ _ ρ
  have hS : qexec π₃ G₃ (S₃.onWires fun κ => (finCongr (hw κ)).toEmbedding) C Z.lift κ z
      (ρ.padAdv (m₁ κ + m₂ κ)) =
        qexec π₃ G₃ S₃ C Z.lift κ z ((ρ.padAdv (m₁ κ)).padAdv (m₂ κ)) := by
    rw [qexec_onWires_finCongr hRefl π₃ G₃ hw S₃ C Z.lift κ z, reindex_padAdv_add]
  change Game.advantage _ _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ
  rw [hS]
  exact (Game.advantage_triangle _ (qexec π₂ G₂ S₂ C Z.lift κ z (ρ.padAdv (m₁ κ))) _).trans
    (add_le_add (hadv₁₂ C wZ Z pZ hZ κ z Ref ρ)
      ((hadv₂₃ C wZ Z pZ hZ κ z Ref (ρ.padAdv (m₁ κ))).trans
        (hmono _ _ pZ κ hS₂g.le_eval_comp)))

/-- The classical reduction at the level of the notion, from `QexecClassical`. -/
theorem QEmulatesWithin.classical_iff_of (hC : QexecClassical) :
    QEmulatesWithin.ClassicalIff := by
  intro n In Out NetQ₁ NetR₁ NetQ₂ NetR₂ π φ g ε
  constructor
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qadvantage_classical hC π φ A S C Z κ z).symm.trans_le (hadv C Z pZ hZ κ z)⟩
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qadvantage_classical hC π φ A S C Z κ z).trans_le (hadv C Z pZ hZ κ z)⟩

end Cslib.Crypto.Protocols.UC.Quantum
