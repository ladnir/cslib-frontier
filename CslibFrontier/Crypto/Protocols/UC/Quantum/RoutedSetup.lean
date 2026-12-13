/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Quantum.SessionTables
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalHistory
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ForeignWrites

/-!
# Global execution with immutable tables and adaptive overwrites

Separate the initial draw from two sparse histories of accepted batches. The
state map below is used only in the proof. A routed query consults the lists
and the five component oracles directly. Neither the protocol nor the simulator
observes the environment's direct calls.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position Writes)

variable {Sid X : Type} [DecidableEq Sid] {t : Sid} {tag : X → Fin 4}
  {V : X → Type} {n a b : ℕ}

/-- Immutable, independently sampled slices and separate logs for each side of
the session boundary. Only one foreign log is needed. -/
structure Memory (t : Sid) (tag : X → Fin 4) (V : X → Type) where
  tables : ∀ j, Slice t tag V j
  localWrites : ForeignWrites Sid V
  foreignWrites : ForeignWrites Sid V

namespace Memory

section Write

variable (m : Memory t tag V)

/-- Only the controller's authenticated session selects the log to change. -/
def program (c : Caller (Position Sid n)) (w : Writes V) : Bool × Memory t tag V :=
  match c with
  | .component ⟨i, none⟩ =>
    if i = t then (true, { m with localWrites := (m.localWrites.program c w).2 })
    else (true, { m with foreignWrites := (m.foreignWrites.program c w).2 })
  | _ => (false, m)

/-- No direct outside call can modify the target's history. -/
theorem outside_local (C : Finset (Fin n)) (c : Caller (Position Sid n))
    (h : c ∈ outside (held t n) Position.party C) (w : Writes V) :
    (m.program c w).2.localWrites = m.localWrites := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · have hi : i ≠ t := by
      intro he
      subst i
      exact (controller_private t C).2 h
    simp [program, hi]
  · rfl

/-- Storage is charged to the number of assignments and does not depend on
the size of the SID space. -/
theorem entries_le (c : Caller (Position Sid n)) (w : Writes V) :
    (m.program c w).2.localWrites.size + (m.program c w).2.foreignWrites.size ≤
      m.localWrites.size + m.foreignWrites.size + w.length := by
  have l := m.localWrites.size_program_le c w
  have r := m.foreignWrites.size_program_le c w
  rcases c with _ | _ | ⟨i, _ | p⟩
  · exact Nat.le_add_right ..
  · exact Nat.le_add_right ..
  · by_cases hi : i = t
    · subst i
      simp only [program, ↓reduceIte]
      omega
    · simp only [program, hi, ↓reduceIte]
      omega
  · exact Nat.le_add_right ..

end Write

variable [DecidableEq X] (m : Memory t tag V)

/-- A single address lookup scans only the relevant history. -/
def cache (i : Sid) (x : X) : Option (V x) :=
  if i = t then m.localWrites.lookup i x else m.foreignWrites.lookup i x

/-- Proof projection to the native state. -/
def project : State Sid V := ⟨(split t tag V).symm m.tables, ⟨m.cache⟩⟩

/-- Projection commutes with every authorized or rejected write. -/
theorem project_program (c : Caller (Position Sid n)) (w : Writes V) :
    Prod.map id project (m.program c w) = m.project.program c w := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · by_cases hi : i = t <;>
      simp only [program, hi, ↓reduceIte, Prod.map_apply, id_eq, State.program,
        UC.ProgrammableRO.program, UC.ProgrammableRO.commit, project, Prod.mk.injEq, true_and]
    all_goals
      congr 2
      funext j x
      by_cases h : j = i
      · subst j
        simp [cache, hi, ForeignWrites.lookup_program, UC.ProgrammableRO.patch_apply]
      · by_cases hj : j = t <;>
          simp only [Function.update_of_ne h, cache, hj, ↓reduceIte,
            ForeignWrites.lookup_program, h] <;> simp_all [cache]
  · rfl

end Memory

variable [DecidableEq X] [Fintype Sid] [Fintype X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
  (t : Sid) (tag : X → Fin 4) (n : ℕ) (enc : ∀ x, V x ↪ (Fin b → Bool))
  (addr : (Fin a → Bool) → Option (Sid × X))

/-- Initialized logical resource. The gate is specified by the masked-port schedule. -/
abbrev routed : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
    (Stamped (Position Sid n) (Lend (V := V) a b)) (Stamped (Position Sid n) (Reply V)) where
  State := Memory t tag V
  init := (fun tables => ⟨tables, .empty, .empty⟩) <$> ProbComp.uniform _
  handle
    | (_, .eval) => fun m => (fun _ => ((), m)) <$>
        ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin (a + b)) (fun _ : Empty => Empty)
          OracleSpec.empty)
          (.inl ⟨a + b, Function.Embedding.inr,
            .unitary (xorGate (answer t tag enc addr m.tables m.cache))⟩)
    | (c, .program w) => fun m => pure (m.program c w)

/-- The comparison starts before the first activation, with independently sampled
component tables. It holds for adaptive programs and arbitrary reference systems. -/
theorem routed_runEq :
    QMachine.RunEq (routed t tag n enc addr) (resource n enc addr) := by
  apply QMachine.RunEq.of_stateMap Memory.project
  · simp only [routed, resource, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    rw [← Probability.PMF.pi_uniformOfFintype (α := Slice t tag V),
      ← split_uniform, PMF.map_comp]
    congr 1
    funext H
    suffices (fun (_ : Sid) x => (none : Option (V x))) =
        (Memory.mk ((split t tag V) H) .empty .empty).cache by
      simpa only [Function.comp_apply, Memory.project, UC.ProgrammableRO.empty,
        Equiv.symm_apply_apply] using congrArg (fun f => State.mk H ⟨f⟩) this
    funext i x
    unfold Memory.cache
    split <;> rfl
  · rintro ⟨c, _ | w⟩ m
    · rw [handle_eval]
      simp only [routed, StateT.run, Functor.map_map]
      erw [answer_eq t tag enc addr m.tables (Memory.cache m)]
      rfl
    · rw [handle_program]
      change Prod.map id Memory.project <$> pure (m.program c w) = _
      rw [map_pure, Memory.project_program]

/-- Exact authenticated execution, including the initial draw, arbitrary adaptive
outside controllers and all subsequent observations by the same environment.
No restriction on the number or order of calls enters this equality. -/
theorem exec_eq {In Out NQ NR AQ AR : Type} {O : ℕ → Type}
    [∀ k, Wires (O k)] {LP : ℕ → Fin n × In → Type}
    {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}
    (π : QGlobalProtocol n In Out NQ NR
      (fun _ => Inside (held t n) (Lend a b)) (Inside (held t n) (Reply V)) O LP LN)
    (A : Quantum.GlobalPort.ScopedAdv n (held t n) Position.party In Out NQ NR AQ AR
      (fun _ => Lend a b) (Reply V) LP LN LA) (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun _ => Inside (outside (held t n) Position.party C) (Lend a b))
      (Inside (outside (held t n) Position.party C) (Reply V)) LP LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (LG := fun _ => Lend a b) (B := Reply V)
        (fun _ => routed t tag n enc addr) π A C Z k z =
      Quantum.GlobalPort.exec (LG := fun _ => Lend a b) (B := Reply V)
        (fun _ => resource n enc addr) π A C Z k z :=
  Quantum.GlobalPort.exec_eq_of_setup_runEq (LG := fun _ => Lend a b) (B := Reply V)
    (G := fun _ => routed t tag n enc addr) (G' := fun _ => resource n enc addr)
    (κ := k) (routed_runEq t tag n enc addr) π A C Z z

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
