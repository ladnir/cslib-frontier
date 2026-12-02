/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Device
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Laws of the quantum device

Proofs of the three device obligations of `Quantum.Device`. Both rest on one principle: a map of
device states that acts on the joint density matrix by a trace-preserving map `Φ`, commuting with
the active-register unitaries and with the classical readout branches, commutes with the device
handler. Two such maps are used:

* moving the wires off an embedding into the reference (`QInit.reindex` along
  `QInit.wireSplit`), which carries a placement on `w` to the placement on `w.trans ι`;
* replacing the reference by `Unit`, keeping only the reduced state of the active register.

The device semantics is used only through the public laws `DeviceState.evolve_density`,
`DeviceState.evolve_serviceState`, `DeviceState.measure_bind`, `place_apply` and
`map_measureDensity_basis_apply`; no upstream definition is unfolded.

## Main results

* `qHandler_map`: device naturality (`QHandlerMap`).
* `runWith_relabelDevice`: naturality of whole device programs (`RunWithRelabelDevice`).
* `runWith_reference`: the reference is unobservable (`RunWithReference`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Matrix
open scoped Kronecker ComplexOrder

namespace DeviceLaws

/-! ### Matrix algebra along an equivalence -/

/-- Supported continuations of equal laws agree when they agree pointwise. -/
theorem bindOnSupport_congr {α β : Type*} {p q : PMF α} (h : p = q)
    {f : ∀ a ∈ p.support, PMF β} {g : ∀ a ∈ q.support, PMF β}
    (hfg : ∀ a (ha : a ∈ p.support) (hb : a ∈ q.support), f a ha = g a hb) :
    p.bindOnSupport f = q.bindOnSupport g := by
  subst h
  congr 1
  funext a ha
  exact hfg a ha ha

/-- Reindexing along an equivalence preserves the trace. -/
theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β β ℂ)
    (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

/-- Conjugation commutes with reindexing along an equivalence. -/
theorem densityConj_submatrix {α β : Type*} [Fintype α] [Fintype β] (A M : Matrix α α ℂ)
    (e : β ≃ α) :
    densityConj (A.submatrix e e) (M.submatrix e e) = (densityConj A M).submatrix e e := by
  rw [densityConj_apply, densityConj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv]

/-- A classical readout branch commutes with reindexing along an equivalence. -/
theorem classicalDensityBranch_submatrix {α β A : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableEq A] (f : β → A) (y : A) (e : α ≃ β)
    (M : Matrix β β ℂ) :
    (classicalDensityBranch f y M).submatrix e e =
      classicalDensityBranch (f ∘ e) y (M.submatrix e e) := by
  ext i j
  simp only [submatrix_apply, classicalDensityBranch_apply, Function.comp_apply]

/-! ### State maps that commute with the device -/

variable {σ : Type}

/-- A map of device states acting on densities by `Φ` commutes with a unitary, if `Φ` intertwines
the two conjugations. -/
theorem evolve_map_of_density {m m' : ℕ} {R R' : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R']
    (V : unitaryGroup (Fin m → Bool) ℂ) (V' : unitaryGroup (Fin m' → Bool) ℂ)
    (Φ : Matrix ((Fin m → Bool) × R) ((Fin m → Bool) × R) ℂ →
      Matrix ((Fin m' → Bool) × R') ((Fin m' → Bool) × R') ℂ)
    (hconj : ∀ M, Φ (densityConj ((V : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ)) M) =
      densityConj ((V' : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R' R' ℂ)) (Φ M))
    (T : DeviceState m R σ → DeviceState m' R' σ) (hT : ∀ s, (T s).density = Φ s.density)
    (hTs : ∀ s, (T s).serviceState = s.serviceState) (s : DeviceState m R σ) :
    T (s.evolve V) = (T s).evolve V' := by
  apply DeviceState.ext
  · rw [hT, DeviceState.evolve_density, DeviceState.evolve_density, hconj, hT]
  · simp only [hTs, DeviceState.evolve_serviceState]

/-- A map of device states acting on densities by a trace-preserving, real-homogeneous `Φ` that
carries each readout branch of `read` to the branch of `read'` commutes with the readout. -/
theorem measure_map_of_density {m m' : ℕ} {R R' O : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R'] [DecidableEq O]
    (read : (Fin m → Bool) → O) (read' : (Fin m' → Bool) → O)
    (Φ : Matrix ((Fin m → Bool) × R) ((Fin m → Bool) × R) ℂ →
      Matrix ((Fin m' → Bool) × R') ((Fin m' → Bool) × R') ℂ)
    (hsmul : ∀ (c : ℝ) M, Φ (c • M) = c • Φ M)
    (htrace : ∀ M, (Φ M).trace = M.trace)
    (hbranch : ∀ y M, Φ (classicalDensityBranch (read ∘ Prod.fst) y M) =
      classicalDensityBranch (read' ∘ Prod.fst) y (Φ M))
    (T : DeviceState m R σ → DeviceState m' R' σ) (hT : ∀ s, (T s).density = Φ s.density)
    (hTs : ∀ s, (T s).serviceState = s.serviceState) (s : DeviceState m R σ) :
    (s.measure read).map (fun p => (p.1, T p.2)) = (T s).measure read' := by
  have hl := DeviceState.measure_bind read s (fun y t => PMF.pure (y, T t))
  have hr := DeviceState.measure_bind read' (T s) (fun y t => PMF.pure (y, t))
  have hr' : ((T s).measure read').bind (fun p => PMF.pure (p.1, p.2)) = (T s).measure read' :=
    PMF.bind_pure _
  refine (hl.trans ?_).trans (hr.symm.trans hr')
  refine bindOnSupport_congr ?_ ?_
  · ext y
    rw [map_measureDensity_basis_apply, map_measureDensity_basis_apply, hT s, ← hbranch, htrace]
  · intro y _ _
    refine congrArg (fun t => PMF.pure (y, t)) (DeviceState.ext ?_ ?_)
    · simp only [hT]
      rw [← hbranch, normalizeDensity_apply, normalizeDensity_apply, hsmul, htrace]
    · simp only [hTs]

/-! ### Moving wires into the reference -/

@[simp] theorem reindex_density {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R']
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    (QInit.reindex e s).density = s.density.submatrix e e := rfl

@[simp] theorem reindex_serviceState {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R']
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    (QInit.reindex e s).serviceState = s.serviceState := rfl

/-- Reindexing back along the inverse equivalence recovers the state. -/
theorem reindex_symm_reindex {k N : ℕ} {R R' : Type} [Fintype R] [Fintype R']
    (e : (Fin k → Bool) × R' ≃ (Fin N → Bool) × R) (s : DeviceState N R σ) :
    QInit.reindex e.symm (QInit.reindex e s) = s := by
  apply DeviceState.ext
  · simp only [reindex_density, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  · rfl

/-- The inverse of `wireSplit` restricts a basis index to the wires of `ι` and to the others. -/
theorem wireSplit_symm_apply {k N : ℕ} {R : Type} (ι : Fin k ↪ Fin N) (x : Fin N → Bool)
    (r : R) :
    (QInit.wireSplit ι).symm (x, r) = (x ∘ ι, (fun j => x j.val, r)) := rfl

/-- **Placement along a composed embedding**: placing `U` on `w.trans ι` is placing it on `w`
with the wires off `ι` moved into the reference. -/
theorem place_trans_kronecker_one {k' k N : ℕ} {R : Type} [DecidableEq R]
    (w : Fin k' ↪ Fin k) (ι : Fin k ↪ Fin N) (U : Gate k') :
    (place (w.trans ι) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ) =
      ((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ((QInit.Off ι → Bool) × R) _ ℂ)).submatrix
        (QInit.wireSplit ι).symm (QInit.wireSplit ι).symm := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  rw [submatrix_apply, wireSplit_symm_apply, wireSplit_symm_apply, kroneckerMap_apply,
    kroneckerMap_apply, place_apply, place_apply]
  have hiff : (∀ j, (¬∃ i, (w.trans ι) i = j) → x j = y j) ↔
      (∀ j, (¬∃ i, w i = j) → (x ∘ ι) j = (y ∘ ι) j) ∧
        ∀ j : QInit.Off ι, x j.val = y j.val := by
    constructor
    · intro h
      refine ⟨fun j hj => h (ι j) ?_, fun j => h j.val ?_⟩
      · rintro ⟨i, hi⟩
        exact hj ⟨i, ι.injective hi⟩
      · rintro ⟨i, hi⟩
        exact j.property ⟨w i, hi⟩
    · rintro ⟨h₂, h₃⟩ j hj
      by_cases hj' : ∃ i, ι i = j
      · obtain ⟨i, rfl⟩ := hj'
        exact h₂ i (fun ⟨i', hi'⟩ => hj ⟨i', congrArg ι hi'⟩)
      · exact h₃ ⟨j, hj'⟩
  by_cases h₁ : ∀ j, (¬∃ i, (w.trans ι) i = j) → x j = y j
  · obtain ⟨h₂, h₃⟩ := hiff.1 h₁
    have hoff : (fun j : QInit.Off ι => x j.val) = fun j => y j.val := funext h₃
    rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true h₂), hoff]
    by_cases hr : r = r'
    · subst hr
      simp only [Matrix.one_apply_eq]
      rfl
    · rw [Matrix.one_apply_ne hr, Matrix.one_apply_ne (fun h => hr (Prod.ext_iff.1 h).2),
        mul_zero, mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁), zero_mul]
    by_cases h₂ : ∀ j, (¬∃ i, w i = j) → (x ∘ ι) j = (y ∘ ι) j
    · have h₃ : ¬ ∀ j : QInit.Off ι, x j.val = y j.val := fun h₃ => h₁ (hiff.2 ⟨h₂, h₃⟩)
      rw [Matrix.one_apply_ne (fun h => h₃ (fun j => congrFun (Prod.ext_iff.1 h).1 j)),
        mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₂), zero_mul]

/-- The handler step behind `qHandler_map`, in the direction used by `runWith_map_state`. -/
theorem qHandler_map_reindex {k N : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ι : Fin k ↪ Fin N) (op : QOp (Fin k))
    (t : DeviceState k ((QInit.Off ι → Bool) × Ref) σ) :
    (qHandler op t).map (fun p => (p.1, QInit.reindex (QInit.wireSplit ι).symm p.2)) =
      qHandler (op.map ι) (QInit.reindex (QInit.wireSplit ι).symm t) := by
  obtain ⟨k', w, a⟩ := op
  cases a with
  | unitary U =>
    have h := evolve_map_of_density (place w U) (place (w.trans ι) U)
      (fun M => M.submatrix (QInit.wireSplit ι).symm (QInit.wireSplit ι).symm)
      (fun M => by rw [place_trans_kronecker_one, densityConj_submatrix])
      (QInit.reindex (QInit.wireSplit ι).symm) (fun _ => rfl) (fun _ => rfl) t
    exact (PMF.pure_map _ _).trans (congrArg (fun t => PMF.pure ((), t)) h)
  | measure =>
    exact measure_map_of_density (O := Fin k' → Bool) (fun x => x ∘ w)
      (fun x => x ∘ (w.trans ι))
      (fun M => M.submatrix (QInit.wireSplit ι).symm (QInit.wireSplit ι).symm)
      (fun _ _ => rfl) (fun M => trace_submatrix_equiv M _)
      (fun y M => by rw [classicalDensityBranch_submatrix]; rfl)
      (QInit.reindex (QInit.wireSplit ι).symm) (fun _ => rfl) (fun _ => rfl) t

/-! ### Forgetting the reference -/

/-- The reduced state of the active register, as a density matrix with the trivial reference. -/
noncomputable def reduceDensity {X R : Type} [Fintype R] (M : Matrix (X × R) (X × R) ℂ) :
    Matrix (X × Unit) (X × Unit) ℂ :=
  (partialTraceRight M).submatrix (Equiv.prodPUnit X) (Equiv.prodPUnit X)

theorem reduceDensity_trace {X R : Type} [Fintype X] [Fintype R]
    (M : Matrix (X × R) (X × R) ℂ) : (reduceDensity M).trace = M.trace := by
  unfold reduceDensity
  rw [trace_submatrix_equiv, trace_partialTraceRight]

theorem reduceDensity_smul {X R : Type} [Fintype R] (c : ℝ) (M : Matrix (X × R) (X × R) ℂ) :
    reduceDensity (c • M) = c • reduceDensity M := by
  ext i j
  simp [reduceDensity, partialTraceRight_apply, Finset.smul_sum]

theorem reduceDensity_branch {X R A : Type} [Fintype X] [DecidableEq X] [Fintype R]
    [DecidableEq R] [DecidableEq A] (f : X → A) (y : A) (M : Matrix (X × R) (X × R) ℂ) :
    reduceDensity (classicalDensityBranch (f ∘ Prod.fst) y M) =
      classicalDensityBranch (f ∘ Prod.fst) y (reduceDensity M) := by
  ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
  simp only [reduceDensity, submatrix_apply, partialTraceRight_apply,
    classicalDensityBranch_apply, Function.comp_apply, Equiv.prodPUnit_apply]
  by_cases h : f x = y ∧ f x' = y <;> simp [h]

theorem reduceDensity_densityConj {X R : Type} [Fintype X] [Fintype R] [DecidableEq R]
    (V : Matrix X X ℂ) (M : Matrix (X × R) (X × R) ℂ) :
    reduceDensity (densityConj (V ⊗ₖ (1 : Matrix R R ℂ)) M) =
      densityConj (V ⊗ₖ (1 : Matrix Unit Unit ℂ)) (reduceDensity M) := by
  have h1 : V ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      V.submatrix (Equiv.prodPUnit X) (Equiv.prodPUnit X) := by
    ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
    simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, submatrix_apply,
      Equiv.prodPUnit_apply]
  unfold reduceDensity
  rw [h1, densityConj_submatrix, densityConj_apply, densityConj_apply, conjTranspose_kronecker,
    conjTranspose_one, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul]

/-- Forget the reference, keeping the reduced state of the active register. -/
noncomputable def reduce {N : ℕ} {R : Type} [Fintype R] (s : DeviceState N R σ) :
    DeviceState N Unit σ where
  density := reduceDensity s.density
  isDensityMatrix :=
    ⟨(posSemidef_partialTraceRight s.isDensityMatrix.posSemidef).submatrix _,
      (reduceDensity_trace s.density).trans s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

/-- The handler commutes with forgetting the reference. -/
theorem qHandler_reduce {N : ℕ} {R : Type} [Fintype R] [DecidableEq R] (op : QOp (Fin N))
    (s : DeviceState N R σ) :
    (qHandler op s).map (fun p => (p.1, reduce p.2)) = qHandler op (reduce s) := by
  obtain ⟨k, w, a⟩ := op
  cases a with
  | unitary U =>
    have h := evolve_map_of_density (place w U) (place w U)
      (reduceDensity (X := Fin N → Bool) (R := R)) (fun M => reduceDensity_densityConj _ M)
      (reduce (R := R)) (fun _ => rfl) (fun _ => rfl) s
    exact (PMF.pure_map _ _).trans (congrArg (fun t => PMF.pure ((), t)) h)
  | measure =>
    exact measure_map_of_density (O := Fin k → Bool) (fun x => x ∘ w) (fun x => x ∘ w)
      (reduceDensity (X := Fin N → Bool) (R := R)) reduceDensity_smul reduceDensity_trace
      (fun y M => reduceDensity_branch _ y M) (reduce (R := R)) (fun _ => rfl) (fun _ => rfl) s

end DeviceLaws

open DeviceLaws

/-- **Device naturality**: an operation on the wires `ι` of a register is the same operation on a
register of those wires whose reference also holds the other wires. -/
theorem qHandler_map : QHandlerMap := by
  unfold QHandlerMap
  intro k N Ref σ _ _ ι op s
  have h := qHandler_map_reindex ι op (QInit.reindex (QInit.wireSplit ι) s)
  rw [reindex_symm_reindex] at h
  exact h.symm

/-- A device program run on the wires `ι` of a register is the same program run on those wires,
with the other wires in the reference. -/
theorem runWith_relabelDevice : RunWithRelabelDevice := by
  unfold RunWithRelabelDevice
  intro k N Ref σ α _ _ ι p s
  have hsim : ProbOracleComp.runWith qHandler (relabelDevice ι p) s =
      ProbOracleComp.runWith (fun (op : QOp (Fin k)) =>
        (qHandler (op.map ι) : StateT (DeviceState N Ref σ) PMF (QDevice (Fin k) op))) p s := by
    refine (ProbOracleComp.runWith_simulate (spec' := QDevice (Fin k)) qHandler
      (fun op => ProbOracleComp.query (spec := QDevice (Fin N)) (op.map ι)) p s).trans ?_
    congr 1
    funext op t
    exact ProbOracleComp.runWith_query _ _ _
  rw [hsim]
  have h := ProbOracleComp.runWith_map_state qHandler
    (fun (op : QOp (Fin k)) =>
      (qHandler (op.map ι) : StateT (DeviceState N Ref σ) PMF (QDevice (Fin k) op)))
    (QInit.reindex (QInit.wireSplit ι).symm) (fun op t => qHandler_map_reindex ι op t) p
    (QInit.reindex (QInit.wireSplit ι) s)
  rw [reindex_symm_reindex] at h
  exact h.symm

/-- **The reference is unobservable**: the output law of a device program depends only on the
reduced state of the wires and on the service state. -/
theorem runWith_reference : RunWithReference := by
  unfold RunWithReference
  intro N R₁ R₂ σ α _ _ _ _ p s₁ s₂ hρ hσ
  have h (R : Type) [Fintype R] [DecidableEq R] (s : DeviceState N R σ) :
      (ProbOracleComp.runWith qHandler p s).map Prod.fst =
        (ProbOracleComp.runWith qHandler p (reduce s)).map Prod.fst := by
    rw [← ProbOracleComp.runWith_map_state qHandler qHandler reduce
      (fun op t => qHandler_reduce op t) p s, PMF.map_comp]
    rfl
  rw [h R₁ s₁, h R₂ s₂]
  have hred : reduce s₁ = reduce s₂ := by
    apply DeviceState.ext
    · change reduceDensity s₁.density = reduceDensity s₂.density
      unfold reduceDensity
      rw [hρ]
    · exact hσ
  rw [hred]

end Cslib.Crypto.Protocols.UC.Quantum
