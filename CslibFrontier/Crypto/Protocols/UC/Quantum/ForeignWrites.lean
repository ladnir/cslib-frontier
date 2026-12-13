/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammingWrapper

/-!
# Sparse foreign writes for an authenticated programmable quantum oracle

The reduction keeps only nonempty batches from the controllers outside its target
session. It searches the newest batches first and takes the first match in a batch.
Neither the dictionary update nor a lookup enumerates the session or key space.

`ForeignWrites.Represents` relates the dictionary to the foreign cells of the ideal
resource. `ForeignWrites.program_outside` preserves this relation and matches the
resource's reply. `ForeignWrites.represents_program_target` lets the target be updated
independently. `ForeignWrites.lookup_state` combines the views for coherent evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO

open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position Writes)

variable {Sid X : Type} {V : X → Type} {n : ℕ}

/-- A sparse dictionary of assignments from foreign controllers. -/
structure ForeignWrites (Sid : Type) (V : X → Type) where
  /-- Batches and their authenticated session identifiers, newest first. -/
  batches : List (Sid × Writes V)

namespace ForeignWrites

/-- Before the first accepted write, no assignments are stored. -/
@[expose] def empty : ForeignWrites Sid V := ⟨[]⟩

/-- Number of stored assignments, including shadowed and repeated entries. -/
@[expose] def size (d : ForeignWrites Sid V) : ℕ :=
  (d.batches.map fun p => p.2.length).sum

/-- Process the actual stamped origin. Only a controller can add a batch, and an
accepted empty batch needs no storage. -/
@[expose] def program (d : ForeignWrites Sid V) (c : Caller (Position Sid n))
    (w : Writes V) : Bool × ForeignWrites Sid V :=
  match c with
  | .component ⟨i, none⟩ => (true, match w with
    | [] => d
    | _ :: _ => ⟨(i, w) :: d.batches⟩)
  | _ => (false, d)

/-- A call stamped with a controller position succeeds for every batch. -/
@[simp] theorem program_controller_fst (d : ForeignWrites Sid V) (i : Sid) (w : Writes V) :
    (d.program (.component (⟨i, none⟩ : Position Sid n)) w).1 = true := rfl

/-- A rejected write leaves the dictionary untouched. -/
theorem program_rejected (d : ForeignWrites Sid V) (c : Caller (Position Sid n))
    (w : Writes V) (h : (d.program c w).1 = false) : d.program c w = (false, d) := by
  rcases c with _ | _ | ⟨i, _ | p⟩ <;> simp [program] at h ⊢

/-- One call adds at most the number of assignments it carries. -/
theorem size_program_le (d : ForeignWrites Sid V) (c : Caller (Position Sid n))
    (w : Writes V) : (d.program c w).2.size ≤ d.size + w.length := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · exact Nat.le_add_right ..
  · exact Nat.le_add_right ..
  · cases w <;> simp [program, size, Nat.add_comm]
  · exact Nat.le_add_right ..

/-- An update preserves the storage bound of one session identifier per assignment. -/
theorem batches_length_program_le (d : ForeignWrites Sid V) (c : Caller (Position Sid n))
    (w : Writes V) (h : d.batches.length ≤ d.size) :
    (d.program c w).2.batches.length ≤ (d.program c w).2.size := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · exact h
  · exact h
  · cases w with
    | nil => exact h
    | cons e rest =>
      change d.batches.length + 1 ≤ rest.length + 1 + d.size
      omega
  · exact h

variable [DecidableEq Sid] [DecidableEq X]

/-- Find the first matching entry in the newest batch containing the key. -/
@[expose] def lookup (d : ForeignWrites Sid V) (j : Sid) (x : X) : Option (V x) :=
  find d.batches
where
  find : List (Sid × Writes V) → Option (V x)
    | [] => none
    | (i, w) :: rest =>
      if j = i then
        match w.dlookup x with
        | some v => some v
        | none => find rest
      else find rest

/-- The newest controller batch overrides earlier entries, with the library's
first-occurrence convention inside the batch. -/
theorem lookup_program (d : ForeignWrites Sid V) (i : Sid) (w : Writes V) (j : Sid) (x : X) :
    (d.program (.component (⟨i, none⟩ : Position Sid n)) w).2.lookup j x =
      if j = i then (w.dlookup x).or (d.lookup j x) else d.lookup j x := by
  cases w with
  | nil => simp [program]
  | cons e rest =>
    by_cases hij : j = i
    · simp only [program, lookup, lookup.find, hij, ↓reduceIte]
      cases (e :: rest).dlookup x <;> rfl
    · simp [program, lookup, lookup.find, hij]

/-- A dictionary records exactly the foreign cells and stores no target batches.
The original sample and the target cells may be arbitrary. -/
structure Represents (d : ForeignWrites Sid V) (t : Sid) (s : State Sid V) : Prop where
  /-- Every stored batch belongs to a foreign session. -/
  foreign : ∀ p ∈ d.batches, p.1 ≠ t
  /-- The dictionary gives precisely the programmed values outside the target. -/
  cells : ∀ i x, i ≠ t → d.lookup i x = s.writes.cells i x

/-- The empty dictionary represents the freshly sampled resource. -/
theorem represents_init (t : Sid) (base : (p : Sid × X) → V p.2) :
    (empty : ForeignWrites Sid V).Represents t ⟨base, UC.ProgrammableRO.empty⟩ :=
  ⟨fun _ hp => (List.not_mem_nil hp).elim, fun _ _ _ => rfl⟩

/-- No target assignment is found, even when the target has programmed its own cells. -/
theorem lookup_target {d : ForeignWrites Sid V} {t : Sid} {s : State Sid V}
    (h : d.Represents t s) (x : X) : d.lookup t x = none := by
  have hforeign := h.foreign
  unfold lookup
  generalize hd : d.batches = batches at hforeign ⊢
  clear h hd
  induction batches with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, w⟩ := p
    have hi : t ≠ i := (hforeign _ List.mem_cons_self).symm
    rw [lookup.find, ite_eq_right hi]
    exact ih (fun p hp => hforeign p (List.mem_cons_of_mem _ hp))

/-- The routed combination agrees with the ideal lookup on every session and key. -/
theorem lookup_state {d : ForeignWrites Sid V} {t : Sid} {s : State Sid V}
    (h : d.Represents t s) (i : Sid) (x : X) :
    (if i = t then s.lookup (t, x) else (d.lookup i x).getD (s.base (i, x))) =
      s.lookup (i, x) := by
  by_cases hi : i = t
  · subst i
    simp
  · rw [ite_eq_right hi, h.cells i x hi]
    rfl

/-- A stamped outside write gives the ideal reply and preserves exact foreign-cell
agreement, for every corruption set and every admissible outside caller. -/
theorem program_outside {d : ForeignWrites Sid V} {t : Sid} {s : State Sid V}
    (h : d.Represents t s) (C : Finset (Fin n)) {c : Caller (Position Sid n)}
    (hc : c ∈ outside (held t n) Position.party C) (w : Writes V) :
    (d.program c w).1 = (s.program c w).1 ∧
      (d.program c w).2.Represents t (s.program c w).2 := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩
  · have hit : i ≠ t := by
      rintro rfl
      exact (controller_private i C).2 hc
    refine ⟨rfl, ⟨?_, ?_⟩⟩
    · cases w with
      | nil => exact h.foreign
      | cons e rest =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hit
        · exact h.foreign p hp
    · intro j x hj
      rw [lookup_program d i w j x, h.cells j x hj]
      change (if j = i then (w.dlookup x).or (s.writes.cells j x) else s.writes.cells j x) =
        Function.update s.writes.cells i (UC.ProgrammableRO.patch w (s.writes.cells i)) j x
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl, Function.update_self, UC.ProgrammableRO.patch_apply]
      · rw [ite_eq_right hji, Function.update_of_ne hji]
  · exact ⟨rfl, h⟩

/-- Target-controller updates change only its own cells. The foreign dictionary still
represents all other cells without storing the target write. -/
theorem represents_program_target {d : ForeignWrites Sid V} {t : Sid} {s : State Sid V}
    (h : d.Represents t s) (w : Writes V) :
    d.Represents t (s.program (.component (⟨t, none⟩ : Position Sid n)) w).2 := by
  refine ⟨h.foreign, fun j x hj => ?_⟩
  change d.lookup j x =
    Function.update s.writes.cells t (UC.ProgrammableRO.patch w (s.writes.cells t)) j x
  rw [Function.update_of_ne hj, h.cells j x hj]

end ForeignWrites

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO
