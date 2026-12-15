/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Execution
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict QPT for executions with security-dependent ports

Reachable reply caps allow a uniform word interpreter to close an actual linked execution.
The port types and wire layout can grow with the security parameter.

## Main results

* `Computational.DepReplyCap.of_global` derives a reachable cap from a global reply bound.
* `DepQEnvironmentOn.IsQPT.absorbAdversary_of_reachable` preserves strict QPT after absorption.
* `DepQEnvironmentOn.IsQPT.isQPT_run_of_reachable` certifies the output law of a closed execution.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

section ReplyCap

variable {n : ℕ} {O ιI ιS : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LS S : (κ : ℕ) → ιS κ → Type}

/-- A single polynomial-time word cap covers reachable replies with any layout, word oracle and
supported initial machine state, uniformly over the security parameter and tester input. -/
@[expose] def Computational.DepReplyCap
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LS κ) (S κ))
    (iI : DepWordInterface I) (iS : DepWordInterface S) {cardI : ∀ κ, ιI κ → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) (C : Finset (Fin n))
    (Z : DepQEnvironmentOn LS S) : Prop :=
  ∃ cap : EnvParam → ℕ, ComputableInPolyTime cap encEnvParam encUnary ∧
    ∀ (e : EnvParam) (pos : WirePos (Z.Reg e.secParam ⊕ O e.secParam)) (State : Type)
      (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      QRepliesFitOn (M e.secParam C) (iI.atParam e.secParam) (iS.atParam e.secParam)
        (lendI e.secParam) pos e.replyBound (cap e) oracle
        (Z e.secParam e.aux) s0 sO

/-- A uniform global reply bound yields a cap on reachable replies. -/
theorem Computational.DepReplyCap.of_global
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LS κ) (S κ)}
    {iI : DepWordInterface I} {iS : DepWordInterface S} {cardI : ∀ κ, ιI κ → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} (Z : DepQEnvironmentOn LS S)
    (C : Finset (Fin n)) (hMR : QMachine.IsDepReplyBounded M iI iS lendI) :
    Computational.DepReplyCap M iI iS lendI C Z := by
  obtain ⟨bound, hpoly, hle⟩ := hMR
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let cap : EnvParam → ℕ := fun e => c * ((encPPTParam n (param e)).length + 1) ^ d
  refine ⟨cap, by realize_ppt [cap, param], fun e pos _ oracle sO s0 _ => ?_⟩
  apply QRepliesFitOn.mono_cap _ (hcd (param e))
  exact QRepliesFitOn.of_global (M e.secParam C) (iI.atParam e.secParam) (iS.atParam e.secParam)
    (lendI e.secParam) pos e.replyBound (bound (param e)) oracle
    (fun q _ s x hx => hle (param e) q _ s x hx) _ _ _

/-- Dependent reachable caps specialize to the existing fixed-interface cuts. -/
theorem Computational.depReplyCap_const_iff
    {ιI ιS : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {LS : ℕ → ιS → Type} {S : ιS → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LS κ) S}
    {iI : WordInterface I} {iS : WordInterface S} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} {C : Finset (Fin n)}
    {Z : QEnvironmentOn LS S} :
    Computational.DepReplyCap M (DepWordInterface.const iI) (DepWordInterface.const iS)
      lendI C (DepQEnvironmentOn.ofFixed Z) ↔ Computational.QReplyCap M iI iS lendI C Z := by
  rw [Computational.DepReplyCap, Computational.QReplyCap]

end ReplyCap

section Absorb

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (κ : ℕ) → ιL κ → Type} {LR R : (κ : ℕ) → ιR κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  [∀ κ, Wires (O κ)]
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ κ, ιL κ → ℕ} {lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)}
  {cardR : ∀ κ, ιR κ → ℕ} {lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q)}
  {cardE : ∀ κ, ιE κ → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}

/-- Absorbing the lifted adversary preserves the uniform environment certificate under the
reachable reply cap at the environment–adversary interface. -/
theorem DepQEnvironmentOn.IsQPT.absorbAdversary_of_reachable
    {Z : DepQEnvironmentOn (fun κ => Sum.elim (LL κ) (LE κ)) (fun κ => L κ ⊕ₒ E κ)}
    (hZ : Z.IsQPT (iL.sum iE) (lendSum lendL lendE))
    (hnorm : iL.UniformNormalization) (hcard : DepLift.HasLendCard n iL cardL)
    (hA : QMachine.IsDepQPTFamily M iR iE lendR lendE)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap (DepLift.machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) C Z) :
    (Z.link (DepLift.machine M L LL) C).IsQPT (iL.sum iR) (lendSum lendL lendR) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  obtain ⟨cert⟩ := hA
  exact hZ.link_of_reachable ⟨cert.liftRight iL lendL hnorm hcard⟩ C cap hcapPoly hreach

end Absorb

section Run

variable {n : ℕ} {O ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type}
  [∀ κ, Wires (O κ)] {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
  {cardS : ∀ κ, ι κ → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
  {M : (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (L κ) (S κ)}

/-- Running a strict-QPT dependent environment against a closed strict-QPT machine family
under a reachable reply cap gives the native output law on sufficiently large zero-initialized
devices, with one uniform strict-QPT program. -/
theorem DepQEnvironmentOn.IsQPT.isQPT_run_of_reachable
    (hZ : Z.IsQPT iS lendS)
    (hM : QMachine.IsDepQPTFamily M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lendS)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) C Z) :
    Cslib.Crypto.Protocols.UC.Quantum.IsQPT encBool
      (fun κ z => (M κ C).run (Z κ z) (Z.init κ z)) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  let linked := Z.link M C
  let closed : QEnvironmentOn (fun _ _ => Empty) OracleSpec.empty :=
    { Reg := linked.Reg, init := linked.init, prog := linked.prog }
  exact isQPT_closed closed (hZ.link_of_reachable hM C cap hcapPoly hreach)

end Run

end Cslib.Crypto.Protocols.UC.Quantum
end
