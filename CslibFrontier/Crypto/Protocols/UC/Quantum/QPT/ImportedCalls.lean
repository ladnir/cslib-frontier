/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential
import CslibFrontier.Crypto.Protocols.UC.Machine.Potential
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Imported calls in quantum-machine activations

Only queries to imported ports are charged. The bound applies to every
state and request of a single activation.

* `ImportedBound.ofBounded` forgets the cost of device operations and coins.
* `ImportedBound.comp` multiplies the component allowances under composition.
* `keepRight_imports` bounds a closed backend with an additional forwarded port.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open OracleComp (IsCostBounded IsCostBoundedPot)

section PortBounds

variable {OA OB O ιI ιJ ιE : Type}
  {LI I : ιI → Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

/-- Maximal number of calls to imported ports per activation, with all local device operations
and private samples assigned zero cost. Initialization is a private sampler. -/
def ImportedBound (M : QMachine O LI I LE E) (n : ℕ) : Prop :=
  ∀ q (s : M.State), IsCostBounded (portCost (WZ := O ⊕ LE q) (fun _ => 1))
    ((M.handle q).run s) n

/-- Enlarging the call allowance preserves an imported-call bound. -/
theorem ImportedBound.mono {M : QMachine O LI I LE E} {n m : ℕ}
    (h : ImportedBound M n) (hn : n ≤ m) : ImportedBound M m :=
  fun q s => (h q s).mono hn

/-- A bound on all queries of an activation also bounds the calls to imported ports. -/
theorem ImportedBound.ofBounded {M : QMachine O LI I LE E} {n : ℕ}
    (h : M.IsBounded n) : ImportedBound M n :=
  fun q s => (h.2 q s).of_le (by rintro (_ | _ | _) <;> simp [portCost])

/-- Relabeling the wires of a program preserves its port cost. -/
theorem portCost_simulate_wireMap {V V' α : Type} (f : V ↪ V')
    {cost : ιI → ℕ} {p : ProbOracleComp (QPorts V LI I) α} {n : ℕ}
    (h : IsCostBounded (portCost (WZ := V) cost) p n) :
    IsCostBounded (portCost (WZ := V') cost)
      (ProbOracleComp.simulate (wireMap f) p) n := by
  simpa only [Nat.zero_add] using ((IsCostBoundedPot.of_isCostBounded (m := 0) (Φ := fun _ => 0) h
    (fun _ => le_rfl)).simulate_wireMap f).toIsCostBounded

/-- The imported-call bound for sequential composition is the product of the two bounds. -/
theorem ImportedBound.comp {A : QMachine OA LJ J LE E} {B : QMachine OB LI I LJ J}
    {n m : ℕ} (hA : ImportedBound A n) (hB : ImportedBound B m) :
    ImportedBound (A.comp B) (n * m) := by
  intro q s
  rw [QMachine.comp_handle_run_below]
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  have h := (hA q s.1).mul_of_le (c := m)
    (by rintro (_ | _ | _) <;> simp [portCost] :
      ∀ i, portCost (LE := LJ) (WZ := OA ⊕ LE q) (fun _ => m) i ≤
        portCost (fun _ => 1) i * m)
  let M := B.below OA (Function.Embedding.refl ((OA ⊕ OB) ⊕ LE q))
  have hb : ∀ j (t : M.State),
      IsCostBounded (portCost (LE := LI) (WZ := (OA ⊕ OB) ⊕ LE q) (fun _ => 1))
        ((M.handle j).run t) (portCost (LE := LJ) (WZ := OA ⊕ LE q) (fun _ => m) (.inr j)) := by
    rintro (op | ⟨j, f⟩) t
    · change IsCostBounded _ (((B.below OA _).handle (.inl op)).run t) _
      rw [QMachine.below_handle_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
    · change IsCostBounded _ (((B.below OA _).handle (.inr ⟨j, f⟩)).run t) _
      rw [QMachine.below_handle_inr]
      exact portCost_simulate_wireMap _ (hB j t)
  have hr := Machine.isCostBoundedPot_runFrom M (fun _ => rfl) (fun _ => 0)
    (fun j t => by
      simpa only [Nat.add_zero, Nat.zero_add] using
        (IsCostBoundedPot.of_isCostBounded (m := 0) (hb j t) (fun _ => le_rfl))) h s.2
  simpa only [Nat.add_zero, Nat.zero_add] using hr.toIsCostBounded

/-- A closed backend with a forwarded port uses at most one imported call per activation. -/
theorem keepRight_imports (B : QMachine.Parallel.Closed O LJ J)
    (LI I : ιI → Type) : ImportedBound (QMachine.Parallel.keepRight B LI I) 1 := by
  intro q s
  cases q with
  | inl q =>
    change IsCostBounded _ ((StateT.lift (ProbOracleComp.query
      (spec := QPorts (O ⊕ LI q) LI I) (.inr ⟨q, Function.Embedding.inr⟩))).run s) 1
    rw [StateT.run_lift]
    exact (IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ _)
  | inr q =>
    change IsCostBounded (portCost (LE := LI) (WZ := O ⊕ LJ q) (fun _ => 1))
      (ProbOracleComp.simulate (deviceAt (Function.Embedding.refl (O ⊕ LJ q)))
        ((B.handle q).run s)) 1
    apply IsCostBounded.mono _ (Nat.zero_le 1)
    have hc : portCost (LE := LI) (WZ := O ⊕ LJ q) (fun _ => 1) =
        Sum.elim (fun _ => 0) (fun i => portCost (fun _ => 1) (.inr i)) := by
      funext i
      cases i <;> rfl
    rw [hc]
    apply ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 0)
    · rintro (op | ⟨i, _⟩)
      · exact IsCostBounded.query _
      · exact i.elim
    · exact IsCostBounded.of_forall_cost_eq_zero (fun i => by cases i <;> rfl) _

end PortBounds

end Cslib.Crypto.Protocols.UC.Quantum
