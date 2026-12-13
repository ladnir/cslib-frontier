/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammableRO

/-!
# Separating a target session from the other sessions

A public address selects one of four target domains or the common foreign domain.
The distributional proof uses an equivalence of typed tables. Evaluation takes
only the selected domain and a single decoded address, including in the foreign
case. The finite table distribution describes the ideal experiment.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Probability

/-- A target port or the single port for the rest of the address space. -/
abbrev Port := Option (Fin 4)

/-- Fixed schedule of unconditional calls. All other work is local. -/
def schedule : List Port := [some 0, some 1, some 2, some 3, none]

/-- Exactly one call per port, even when the caller is in a superposition of SIDs. -/
theorem count_schedule (j : Port) : schedule.count j = 1 := by
  revert j
  decide

variable {Sid X : Type} [DecidableEq Sid] (t : Sid) (tag : X → Fin 4) (V : X → Type)

/-- Session ownership and the partition of the target's typed keys. -/
def owner (p : Sid × X) : Port := if p.1 = t then some (tag p.2) else none

/-- Each component contains exactly the cells of that domain. -/
abbrev Slice (j : Port) :=
  (p : { p : Sid × X // owner t tag p = j }) → V p.val.2

/-- The table reindexing does not duplicate any cell. -/
def split : ((p : Sid × X) → V p.2) ≃ ((j : Port) → Slice t tag V j) where
  toFun H _ q := H q.val
  invFun H p := H (owner t tag p) ⟨p, rfl⟩
  left_inv _ := rfl
  right_inv H := by
    funext j q
    rcases q with ⟨p, rfl⟩
    rfl

/-- The four target tables and the foreign table are independent, with their own
typed uniform laws. Empty domains require no default typed input. -/
theorem split_uniform [Fintype Sid] [Fintype X] [DecidableEq X]
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] :
    (PMF.uniformOfFintype ((p : Sid × X) → V p.2)).map (split t tag V) =
      Probability.PMF.pi (fun j => PMF.uniformOfFintype (Slice t tag V j)) := by
  rw [Probability.PMF.pi_uniformOfFintype]
  exact PMF.uniformOfFintype_map_equiv _

variable {V} {a b : ℕ} (enc : ∀ x, V x ↪ (Fin b → Bool))
  (addr : (Fin a → Bool) → Option (Sid × X))

/-- An unmodified component oracle. Outside its domain a padded input
returns zero. It does not inspect any write history or any other port. -/
def raw (j : Port) (H : Slice t tag V j) (u : Fin a → Bool) : Fin b → Bool :=
  match addr u with
  | none => 0
  | some p => if h : owner t tag p = j then enc p.2 (H ⟨p, h⟩) else 0

/-- The local part of a query. On a hit all five ports are bypassed.
An invalid input bypasses the same ports and has a zero correction. -/
def select (cache : Sid → (x : X) → Option (V x)) (u : Fin a → Bool) :
    Option Port × (Fin b → Bool) :=
  match addr u with
  | none => (none, 0)
  | some p =>
    match cache p.1 p.2 with
    | some v => (none, enc p.2 v)
    | none => (some (owner t tag p), 0)

/-- Logical response of a sequence of controlled XORs and the local correction. -/
def combine (plan : (Fin a → Bool) → Option Port × (Fin b → Bool))
    (f : Port → (Fin a → Bool) → Fin b → Bool) (js : List Port)
    (u : Fin a → Bool) : Fin b → Bool :=
  js.foldr (fun j y => (if (plan u).1 = some j then f j u else 0) + y) (plan u).2

/-- At most one port contributes to the answer on any basis address. -/
theorem combine_schedule (plan : (Fin a → Bool) → Option Port × (Fin b → Bool))
    (f : Port → (Fin a → Bool) → Fin b → Bool) (u : Fin a → Bool) :
    combine plan f schedule u =
      (plan u).1.elim 0 (fun j => f j u) + (plan u).2 := by
  have h (j : Option Port) (v : Fin b → Bool) :
      schedule.foldr (fun i y => (if j = some i then f i u else 0) + y) v =
        j.elim 0 (fun i => f i u) + v := by
    rcases j with _ | (_ | j)
    · simp [schedule]
    · simp [schedule]
    · fin_cases j <;> simp [schedule, Fin.reduceFinMk]
  exact h _ _

/-- The routed evaluation, expressed only in terms of disjoint tables and the
local record of assignments. -/
def answer (H : ∀ j, Slice t tag V j) (cache : Sid → (x : X) → Option (V x)) :=
  combine (select t tag enc addr cache) (fun j => raw t tag enc addr j (H j)) schedule

/-- Agreement at every address for any initial sample and any history of writes. -/
theorem answer_eq (H : ∀ j, Slice t tag V j) (cache : Sid → (x : X) → Option (V x)) :
    answer t tag enc addr H cache =
      (State.mk ((split t tag V).symm H) ⟨cache⟩).answer enc addr := by
  funext u
  rw [answer, combine_schedule]
  cases h : addr u with
  | none =>
    simp only [select, State.answer, Cslib.Quantum.CompressedOracle.typedTableAnswer, h]
    exact zero_add _
  | some p =>
    rw [State.answer_some _ _ h]
    cases e : cache p.1 p.2 <;>
      simp [select, h, e, raw, State.lookup, split]

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
