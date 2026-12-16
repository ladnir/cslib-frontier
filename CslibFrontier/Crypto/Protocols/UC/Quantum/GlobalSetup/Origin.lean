/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Authenticated
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Ambient origin transport across quantum absorption

The visible request transformation is the same function as in classical
`GlobalPort.onRight`. Only the treatment of local operations and wire embeddings is new.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Ambient

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

variable {Q R J V W α : Type} {B L : R → Type} {E K : J → Type}

/-- Act on the index of the common resource. The local interface stays fixed. -/
def onRight (K E : J → Type) (f : Q → R) :
    (q : QOp V ⊕ (Σ i : J ⊕ Q, Sum.elim K (fun a => L (f a)) i ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim K L) (E ⊕ₒ B))
        ((QPorts V (Sum.elim K (fun a => L (f a))) (E ⊕ₒ (fun a => B (f a)))) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inl op)
  | .inr ⟨.inl j, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inr ⟨.inl j, e⟩)
  | .inr ⟨.inr q, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inr ⟨.inr (f q), e⟩)

/-- The quantum index map implements the existing classical map on every classical
program, retaining its replies and private sampling. -/
theorem onRight_liftC (V : Type) [∀ j, IsEmpty (K j)] [∀ r, IsEmpty (L r)] (f : Q → R)
    (p : ProbOracleComp (E ⊕ₒ (fun a => B (f a))) α) :
    ProbOracleComp.simulate (onRight (L := L) (B := B) K E f)
        (ProbOracleComp.simulate (liftC (V := V) (L := Sum.elim K (fun a => L (f a)))) p) =
      ProbOracleComp.simulate (liftC (V := V) (L := Sum.elim K L))
        (ProbOracleComp.simulate (UC.GlobalPort.onRight (B := B) E f) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  cases q <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

/-- Stamping and placement commute, including on arbitrary adaptive continuations. -/
theorem placement (f : Q → R) (g : V ↪ W)
    (p : ProbOracleComp (QPorts V (Sum.elim K (fun a => L (f a)))
      (E ⊕ₒ (fun a => B (f a)))) α) :
    ProbOracleComp.simulate (wireMap g)
        (ProbOracleComp.simulate (onRight (B := B) (L := L) K E f) p) =
      ProbOracleComp.simulate (onRight (B := B) (L := L) K E f)
        (ProbOracleComp.simulate (wireMap g) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨i | j, e⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

variable {O In Out NQ NR AQ AR : Type} {n : ℕ}
  {LP : Fin n × In → Type} {LN : NQ → Type} {LA : AQ → Type}

/-- Bind the adversary's direct imports to the ambient service. -/
def bind (B L : R → Type) (f : Q → R)
    (A : QMachine O (Sum.elim LN (fun a => L (f a)))
      (netSpec NQ NR ⊕ₒ (fun a => B (f a))) LA (netSpec AQ AR)) :
    QMachine O (Sum.elim LN L) (netSpec NQ NR ⊕ₒ B) LA (netSpec AQ AR) where
  State := A.State
  init := A.init
  handle q s := ProbOracleComp.simulate (onRight (B := B) (L := L) LN (netSpec NQ NR) f)
    ((A.handle q).run s)

/-- Change the ambient caller view before or after absorbing the adversary into its
environment. The equality holds before running the setup or closing the quantum device. -/
theorem absorb (f : Q → R)
    (A : QMachine O (Sum.elim LN (fun a => L (f a)))
      (netSpec NQ NR ⊕ₒ (fun a => B (f a))) LA (netSpec AQ AR))
    (Z : ProbOracleComp (QPorts W (Sum.elim (Sum.elim LP LA) (fun a => L (f a)))
      (execSpec n In Out AQ AR ⊕ₒ (fun a => B (f a)))) α) :
    (((bind B L f A).gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W).link
        (ProbOracleComp.simulate (onRight (B := B) (L := L)
          (Sum.elim LP LA) (execSpec n In Out AQ AR) f) Z) =
      ProbOracleComp.simulate (onRight (B := B) (L := L)
        (Sum.elim LP LN) (protocolSpec n In Out NQ NR) f)
        (((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W).link Z) := by
  refine Machine.link_simulate_left
    (((bind B L f A).gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W)
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W) id
    (onRight (B := B) (L := L) _ _ f) (onRight (B := B) (L := L) _ _ f) (id_map _).symm ?_ Z
  intro q s
  refine Eq.trans ?_ (id_map _).symm
  rcases q with op | ⟨(p | a) | g, e⟩
  · erw [onRight, Machine.runFrom_query, QMachine.host_handle_inl, QMachine.host_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [onRight, Machine.runFrom_query, QMachine.host_handle_inr, QMachine.host_handle_inr,
      QMachine.gLiftAdversary_handle_party, QMachine.gLiftAdversary_handle_party,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  · erw [onRight, Machine.runFrom_query, QMachine.host_handle_inr, QMachine.host_handle_inr,
      QMachine.gLiftAdversary_handle_adv, QMachine.gLiftAdversary_handle_adv]
    unfold bind
    simp only [StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate,
      ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    congr 1
    funext q
    rcases q with op | ⟨i | j, u⟩ <;>
      simp only [onRight, liftNetImportsWithG, wireMap, ProbOracleComp.simulate_query] <;>
      erw [ProbOracleComp.simulate_query]
  · erw [onRight, Machine.runFrom_query, QMachine.host_handle_inr, QMachine.host_handle_inr,
      QMachine.gLiftAdversary_handle_setup, QMachine.gLiftAdversary_handle_setup,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]

variable {I : Type} {D : Set I} {owner : I → Option (Fin n)} {C : Finset (Fin n)}

/-- Retain the adversary's actual origin when regarding it as part of the environment. -/
def widen (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    access D owner C × R → outside D owner C × R :=
  fun r => (⟨r.1.val, access_subset_outside D owner C r.1.property⟩, r.2)

/-- The concrete authenticated wrapper uses exactly the lifted classical install map. -/
theorem stamp_eq (P : Set (Caller I)) (V : Type) :
    GlobalPort.stamp (V := V) (R := E) (B := B) (K := K) (L := L) P =
      onRight (V := V) (B := Stamped I B) (L := Stamped I L) K E (install (Q := R) P) := by
  funext q
  rcases q with op | ⟨i | j, e⟩ <;> rfl

/-- Widening an authorized adversary call, then installing the context's view,
is exactly installing the original view, including on adaptive programs. -/
theorem widen_stamp (B L : R → Type)
    (p : ProbOracleComp (QPorts V (Sum.elim K (Inside (access D owner C) L))
      (E ⊕ₒ Inside (access D owner C) B)) α) :
    ProbOracleComp.simulate (GlobalPort.stamp (R := E) (B := B) (K := K) (L := L)
      (outside D owner C))
      (ProbOracleComp.simulate (onRight (B := Inside (outside D owner C) B)
        (L := Inside (outside D owner C) L) K E (widen D owner C)) p) =
    ProbOracleComp.simulate (GlobalPort.stamp (R := E) (B := B) (K := K) (L := L)
      (access D owner C)) p := by
  erw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨i | j, e⟩ <;> exact ProbOracleComp.simulate_query _ _

/-- Absorption with different views, as in the authenticated interface.
Only the authorization witness changes. The caller's origin survives. -/
theorem authenticated (B L : R → Type)
    (A : QMachine O (Sum.elim LN (Inside (access D owner C) L))
      (netSpec NQ NR ⊕ₒ Inside (access D owner C) B) LA (netSpec AQ AR))
    (Z : ProbOracleComp (QPorts W (Sum.elim (Sum.elim LP LA) (Inside (outside D owner C) L))
      (execSpec n In Out AQ AR ⊕ₒ Inside (outside D owner C) B)) α) :
    (((bind (Stamped I B) (Stamped I L) (install (access D owner C)) A).gLiftAdversary
        (LP := LP) (In := In) (Out := Out)).host W).link
        (ProbOracleComp.simulate (GlobalPort.stamp (R := execSpec n In Out AQ AR)
          (K := Sum.elim LP LA) (L := L) (B := B) (outside D owner C)) Z) =
      ProbOracleComp.simulate (GlobalPort.stamp (R := protocolSpec n In Out NQ NR)
        (K := Sum.elim LP LN) (L := L) (B := B) (outside D owner C))
        ((((bind (Inside (outside D owner C) B) (Inside (outside D owner C) L)
          (widen D owner C) A).gLiftAdversary
            (LP := LP) (In := In) (Out := Out)).host W).link Z) := by
  let small := bind (Inside (outside D owner C) B) (Inside (outside D owner C) L)
    (widen D owner C) A
  have h : bind (Stamped I B) (Stamped I L) (install (outside D owner C)) small =
      bind (Stamped I B) (Stamped I L) (install (access D owner C)) A := by
    refine congrArg (QMachine.mk A.State A.init) (funext fun q => funext fun s => ?_)
    have hs := widen_stamp B L ((A.handle q).run s)
    rw [stamp_eq, stamp_eq] at hs
    exact hs
  rw [← h, stamp_eq, stamp_eq]
  exact absorb (B := Stamped I B) (L := Stamped I L) (install (outside D owner C)) small Z

end Cslib.Crypto.Protocols.UC.Quantum.Ambient
