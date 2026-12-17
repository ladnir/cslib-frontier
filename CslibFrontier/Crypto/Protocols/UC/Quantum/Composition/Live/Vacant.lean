/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Game
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Empty
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Removing an uninhabited dependent service
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

open LocalAmbient

abbrev vac (H : Type) (_ : H) := Empty

variable {W O ιI ιE H : Type} {LI I : ιI → Type} {LE E : ιE → Type}
  {α : Type} [IsEmpty H]

/-- Erase an impossible extra call, preserving all device calls and wire embeddings. -/
@[expose] def remove :
    (q : QOp W ⊕ (Σ j : ιI ⊕ H, Sum.elim LI (vac H) j ↪ W)) →
      ProbOracleComp (QPorts W LI I)
        ((QPorts W (Sum.elim LI (vac H)) (I ⊕ₒ (vac H))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts W LI I) (.inl op)
  | .inr ⟨.inl g, e⟩ => ProbOracleComp.query (spec := QPorts W LI I) (.inr ⟨g, e⟩)
  | .inr ⟨.inr g, _⟩ => isEmptyElim g

theorem extra_remove
    (p : ProbOracleComp (QPorts W (Sum.elim LI (vac H)) (I ⊕ₒ (vac H))) α) :
    ProbOracleComp.simulate (extra (vac H) (vac H)) (ProbOracleComp.simulate (remove (H := H)) p)
      = p := by
  rw [ProbOracleComp.simulate_simulate]
  refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
  congr 1
  funext q
  rcases q with op | ⟨g | g, e⟩
  · erw [remove, ProbOracleComp.simulate_query]
    rfl
  · erw [remove, ProbOracleComp.simulate_query]
    rfl
  · exact isEmptyElim g

theorem remove_extra (H : Type) [IsEmpty H] (p : ProbOracleComp (QPorts W LI I) α) :
    ProbOracleComp.simulate (remove (H := H)) (ProbOracleComp.simulate (extra (vac H) (vac H)) p)
      = p := by
  rw [ProbOracleComp.simulate_simulate]
  refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
  congr 1
  funext q
  rcases q with op | ⟨g, e⟩ <;> erw [extra, ProbOracleComp.simulate_query] <;> rfl

/-- Erase an empty import from a quantum machine. -/
@[expose] def restrict (M : QMachine O (Sum.elim LI (vac H))
    (I ⊕ₒ (vac H)) LE E) : QMachine O LI I LE E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate (remove (H := H)) ((M.handle q).run s)

theorem extend_restrict (M : QMachine O (Sum.elim LI (vac H))
    (I ⊕ₒ (vac H)) LE E) :
    extend (vac H) (vac H) (restrict M) = M := by
  unfold extend restrict
  simp only [StateT.run, extra_remove]

theorem restrict_extend (H : Type) [IsEmpty H] (M : QMachine O LI I LE E) :
    restrict (extend (vac H) (vac H) M) = M := by
  unfold extend restrict
  simp only [StateT.run, remove_extra]

theorem bound_extra (H : Type) (p : ProbOracleComp (QPorts W LI I) α) (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate (extra (vac H) (vac H)) p) m ↔
      OracleComp.IsQueryBounded p m := by
  induction p using OracleComp.induction generalizing m with
  | pure a => exact ⟨fun _ => .pure a m, fun _ => .pure a m⟩
  | query_bind q cont ih =>
    refine Iff.trans ?_ OracleComp.IsCostBounded.liftBind_iff.symm
    rcases q with k | op | ⟨i, e⟩ <;>
      exact OracleComp.IsCostBounded.liftBind_iff.trans
        (and_congr_right fun _ => forall_congr' fun a => ih a _)

@[expose] def nullMap (H : Type) :
    (q : QOp W ⊕ (Σ _ : Empty, Empty ↪ W)) →
      ProbOracleComp (QPorts W (vac H) (vac H))
        ((QPorts W (vac Empty) OracleSpec.empty) q)
  | .inl op => ProbOracleComp.query (spec := QPorts W (vac H) (vac H)) (.inl op)
  | .inr ⟨i, _⟩ => i.elim

/-- Pass a closed local machine through a setup that has no requests. -/
abbrev silent (H : Type) (M : QMachine O (vac Empty) OracleSpec.empty LE E) :=
  transform (fun {_} => nullMap H) M

omit [IsEmpty H] in
theorem silent_link (M : QMachine O (vac Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts W LE E) α) :
    ((silent H M).host W).link Z =
      ProbOracleComp.simulate (nullMap H) ((M.host W).link Z) := by
  refine Machine.link_simulate ((silent H M).host W) (M.host W) id
    (nullMap H) (id_map _).symm ?_ Z
  intro q s
  refine Eq.trans ?_ (id_map _).symm
  rcases q with op | ⟨j,e⟩
  · erw [host_handle_inl, host_handle_inl, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    rfl
  · erw [host_handle_inr, host_handle_inr]
    simp only [silent, transform, StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    congr 1
    funext q
    rcases q with op | ⟨g, _⟩
    · exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
    · exact g.elim

@[expose] def idle (H : Type) [IsEmpty H] : QGlobalSetup (fun _ => vac H) (vac H) :=
  fun _ => { State := Unit, init := pure (), handle := fun q => isEmptyElim q }

theorem idle_run (H : Type) [IsEmpty H] [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (k : ℕ) (Z : ProbOracleComp (QPorts W (vac Empty) OracleSpec.empty) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (idle H k).run (ProbOracleComp.simulate (nullMap H) Z) ρ =
      (emptySetup k).run Z ρ := by
  have h : ((idle H k).host W).link
      (ProbOracleComp.simulate (nullMap H) Z) =
      ((emptySetup k).host W).link Z := by
    refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
    refine Machine.link_simulate_left ((idle H k).host W) ((emptySetup k).host W) id
      (nullMap H) (fun q => ProbOracleComp.query q)
      (id_map _).symm ?_ Z
    intro q s
    rw [ProbOracleComp.simulate_query_self]
    refine Eq.trans ?_ (id_map _).symm
    rcases q with op | ⟨g, _⟩
    · erw [nullMap, Machine.runFrom_query]
      rfl
    · exact g.elim
  unfold QMachine.run
  rw [h]

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
