/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedEvaluation
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammableROPort

/-!
# Query and storage bounds for global routing

The schedule is the port list consumed by the physical circuit. Accounting is
pathwise, so calls may depend on all earlier replies and measurements. The port
count excludes the local table lookup. We bound the lookup's input size separately
by the number of assignment bits transmitted. A gate cost for the lookup requires
a circuit for the chosen codecs.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position)

variable {Sid X : Type} {n : ℕ} {V : X → Type}

/-- The public origin is classical and the address remains on the lent wires. -/
abbrev Event (Sid : Type) (n : ℕ) (V : X → Type) := Caller (Position Sid n) × Request V

/-- Oracle stages of the public gate, listed in the order they act. -/
def ports : Request V → List Port
  | .eval => schedule.reverse
  | .program _ => []

/-- Number of evaluations in a transcript of stamped setup requests. -/
def reads (xs : List (Event Sid n V)) : ℕ :=
  xs.countP fun e => match e.2 with
    | .eval => true
    | .program _ => false

/-- Each of the four target domains incurs exactly one call per public evaluation.
The same identity holds for the aggregate foreign domain. -/
theorem calls (xs : List (Event Sid n V)) (j : Port) :
    (xs.flatMap fun e => ports e.2).count j = reads xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨c, _ | w⟩ <;>
      simp [ports, count_schedule, ih, reads, Nat.add_comm] at *

/-- Private evaluations in a reduction are charged in addition to public calls. -/
theorem calls_le (xs : List (Event Sid n V)) (j : Port) (internal : List Port)
    {Q I : ℕ} (hQ : reads xs ≤ Q) (hI : internal.count j ≤ I) :
    ((xs.flatMap fun e => ports e.2) ++ internal).count j ≤ Q + I := by
  rw [List.count_append, calls]
  exact Nat.add_le_add hQ hI

/-- Number of transmitted assignments, including repeats and rejected requests. -/
def entries : Request V → ℕ
  | .eval => 0
  | .program w => w.length

variable [DecidableEq Sid] {t : Sid} {tag : X → Fin 4}

/-- Storage evolves on writes only, including writes before any OT interaction. -/
def advance (m : Memory t tag V) (e : Event Sid n V) : Memory t tag V :=
  match e.2 with
  | .eval => m
  | .program w => (m.program e.1 w).2

/-- Assignment count under arbitrary insertion, overwriting and rejection. -/
theorem storage (xs : List (Event Sid n V)) (m : Memory t tag V) :
    let y := xs.foldl advance m
    y.localWrites.size + y.foreignWrites.size ≤
      m.localWrites.size + m.foreignWrites.size + (xs.map fun e => entries e.2).sum := by
  induction xs generalizing m with
  | nil => simp
  | cons e xs ih =>
    have one : (advance m e).localWrites.size + (advance m e).foreignWrites.size ≤
        m.localWrites.size + m.foreignWrites.size + entries e.2 := by
      rcases e with ⟨c, _ | w⟩
      · exact Nat.le_add_right ..
      · exact m.entries_le c w
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact (ih _).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right one _)

/-- A caller cannot transmit a long list for the cost of a short handle. -/
theorem encoded_entries {S K : ℕ → Type} {W : ∀ k, K k → Type}
    (code : Code n S W) (k : ℕ) (xs : List (Event (S k) n (W k))) :
    (xs.map fun e => entries e.2).sum ≤
      (xs.map fun e => (code.words.request k e).length).sum := by
  apply List.sum_le_sum
  rintro ⟨c, _ | w⟩ _
  · exact Nat.zero_le _
  · exact code.batch_length k c w

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
