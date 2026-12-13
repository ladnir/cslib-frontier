/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutingPlacement
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedSetup

/-!
# A clean circuit for an adaptive public query

The local correction uses only the current assignment lists and public encodings.
Each entry of the schedule contributes one switched call to its own immutable
table. All stages share one zero-address, plus-answer register. The matrix
identity includes that register and every external reference.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Quantum CoherentRouting Matrix

variable {a b : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]

private theorem queryMatrix_mul (f g : BitString a → BitString b) :
    queryMatrix (Ref := Ref) f * queryMatrix g = queryMatrix (fun u => f u + g u) := by
  have h (ψ : BitString (a + b) × Ref → ℂ) :
      query f (query g ψ) = query (fun u => f u + g u) ψ := by
    funext ⟨u, r⟩
    rw [query_apply, query_apply, query_apply, xorPerm_apply g,
      fstBits_xorPerm, sndBits_xorPerm, xorPerm_apply, add_assoc]
  ext i j
  have hw := congrFun (h (Pi.single j 1)) i
  unfold query at hw
  rw [mulVec_mulVec] at hw
  simpa only [mulVec_single_one, col_apply] using hw

variable (plan : BitString a → Option Port × BitString b)
  (f : Port → BitString a → BitString b)

/-- Physical product, acting right to left. The base case computes the classical
history's correction coherently, without reading a component oracle. Each
inductive step invokes its specified component once, even on a bypass. -/
@[expose] def circuit : List Port →
    Matrix (Workspace a a b × Ref) (Workspace a a b × Ref) ℂ
  | [] => routedMatrix (fun _ => true) id (fun u => (plan u).2)
  | j :: js =>
    routedMatrix (fun u => decide ((plan u).1 = some j)) id (f j) * circuit js

/-- Every stage restores the shared scratch space. -/
theorem circuit_prepare (js : List Port) :
    circuit plan f js * prepareMatrix a a b Ref =
      prepareMatrix a a b Ref * queryMatrix (combine plan f js) := by
  induction js with
  | nil =>
    rw [circuit, routedMatrix_prepareMatrix]
    rfl
  | cons j js ih =>
    rw [circuit, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, routedMatrix_prepareMatrix,
      Matrix.mul_assoc, queryMatrix_mul]
    simp only [decide_eq_true_eq]
    rfl

variable {Sid X : Type} [DecidableEq Sid] [DecidableEq X] {V : X → Type}
  {t : Sid} {tag : X → Fin 4}
  (enc : ∀ x, V x ↪ BitString b) (addr : BitString a → Option (Sid × X))
  (m : Memory t tag V)

/-- Public routing after any transcript, using just one slice at each stage. -/
@[expose] def implementation : Matrix (Workspace a a b × Ref) (Workspace a a b × Ref) ℂ :=
  circuit (select t tag enc addr m.cache) (fun j => raw t tag enc addr j (m.tables j)) schedule

/-- The compiled operation implements the exact gate used by the native resource. -/
theorem implementation_prepare :
    implementation enc addr m * prepareMatrix a a b Ref =
      prepareMatrix a a b Ref * queryMatrix (m.project.answer enc addr) := by
  rw [implementation, circuit_prepare]
  change prepareMatrix a a b Ref * queryMatrix (answer t tag enc addr m.tables m.cache) = _
  rw [answer_eq]
  rfl

/-- Off-diagonal entries between distinct queried sessions are preserved. -/
theorem implementation_density (ρ : Matrix (BitString (a + b) × Ref)
    (BitString (a + b) × Ref) ℂ) :
    densityConj (implementation enc addr m) (densityConj (prepareMatrix a a b Ref) ρ) =
      densityConj (prepareMatrix a a b Ref)
        (densityConj (queryMatrix (m.project.answer enc addr)) ρ) := by
  rw [← densityConj_mul, implementation_prepare, densityConj_mul]

/-- The scratch register is restored even when the query wires are a nonconsecutive
subset of a larger device, entangled with the remaining wires and a reference. -/
theorem implementation_place {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {k : ℕ} (e : Fin (a + b) ↪ Fin k)
    (ρ : DeviceState k Ref Unit) :
    let E := placedPrepareMatrix e a Ref
    let U := (implementation (Ref := Retained e Ref) enc addr m).submatrix
      (routedSplit e a Ref) (routedSplit e a Ref)
    densityConj U (densityConj E ρ.density) =
      densityConj E (ρ.evolve (place e (xorGate (m.project.answer enc addr)))).density := by
  dsimp only
  rw [DeviceState.evolve_density]
  exact routed_density_place e _ _ (implementation_prepare enc addr m) ρ.density

open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position)

variable [Fintype Sid] [Fintype X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- After a native evaluation, adjoining fresh scratch gives precisely the joint
state of the physical implementation. The output also retains the caller's
classical reply and the complete mutable state. -/
theorem eval_implementation {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {n : ℕ} {W : Type} [Wires W] (c : Caller (Position Sid n))
    (f : Empty ⊕ Fin (a + b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    let e := (Function.Embedding.inr.trans f).trans Wires.equiv.toEmbedding
    let E := placedPrepareMatrix e a Ref
    let U := (implementation (Ref := Retained e Ref) enc addr m).submatrix
      (routedSplit e a Ref) (routedSplit e a Ref)
    (ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap f)
        (((resource n enc addr).handle (c, .eval)).run m.project)) ρ).map
        (fun r => (r.1, densityConj E r.2.density)) =
      PMF.pure (((), m.project), densityConj U (densityConj E ρ.density)) := by
  dsimp only
  rw [runWith_eval, PMF.pure_map, implementation_place]

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
