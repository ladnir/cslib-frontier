/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete computational security for quantum UC

A concrete witness bounds the sampled distinguishing advantage at each admitted resource
budget and carries the same test to a transformed budget. To recover an asymptotic witness,
the caller supplies strict QPT admission and eventual concrete schedules for the admitted
tests and uniform strict-PPT auxiliary-input samplers.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {n : ℕ} {B : Boundary n} {N N' N'' : Network}
  {Res₁ Res₂ Res₃ : Type*}

/-- Admission of native adversary families and resource-indexed admission of tests. -/
structure ConcreteProfile (B : Boundary n) (N : Network) (Res : Type*) where
  adversary : Adversary B N → Prop
  tester : ℕ → Res → Adversary B N → Corruptions n → Tester B → Sampler → Prop

/-- A designated simulator with a cost transformer and a concrete error bound. -/
structure ConcreteWitness (p : ConcreteProfile B N Res₁) (t : ConcreteProfile B N' Res₂)
    (X : Family B N) (F : Family B N') (A : Adversary B N) (S : Adversary B N')
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  eligible : t.adversary S
  carry : ∀ k r C Z draw, p.tester k r A C Z draw → t.tester k (Φ k r) S C Z draw
  bound : ∀ k r C Z draw, p.tester k r A C Z draw →
    Game.advantage (sampled (run X A C Z) draw k) (sampled (run F S C Z) draw k) ≤ ε k r

namespace ConcreteWitness

variable {p : ConcreteProfile B N Res₁} {t : ConcreteProfile B N' Res₂}
  {u : ConcreteProfile B N'' Res₃} {X : Family B N} {F : Family B N'} {G : Family B N''}
  {A : Adversary B N} {S : Adversary B N'} {T : Adversary B N''}
  {Φ : ℕ → Res₁ → Res₂} {Ψ : ℕ → Res₂ → Res₃}
  {ε : ℕ → Res₁ → ℝ≥0} {δ : ℕ → Res₂ → ℝ≥0}

/-- Compose the resource transforms and charge the second error at the transformed budget. -/
theorem trans (first : ConcreteWitness p t X F A S Φ ε)
    (second : ConcreteWitness t u F G S T Ψ δ) :
    ConcreteWitness p u X G A T (fun k r => Ψ k (Φ k r))
      (fun k r => ε k r + δ k (Φ k r)) :=
  ⟨second.eligible,
    fun k r C Z draw h => second.carry k (Φ k r) C Z draw (first.carry k r C Z draw h),
    fun k r C Z draw h => (Game.advantage_triangle _ _ _).trans
      (add_le_add (first.bound k r C Z draw h)
        (second.bound k (Φ k r) C Z draw (first.carry k r C Z draw h)))⟩

/-- Recover a computational witness from concrete schedules for admitted tests and samplers. -/
theorem toWitness {pAsym : Profile B N} {tAsym : Profile B N'}
    (IsPoly : (ℕ → Res₁) → Prop) (w : ConcreteWitness p t X F A S Φ ε)
    (hsim : t.adversary S → tAsym.Eligible S)
    (hcarry : ∀ C Z, pAsym.Tests A C Z →
      (∃ k r draw, t.tester k r S C Z draw) → tAsym.Tests S C Z)
    (hsched : ∀ C Z, pAsym.Tests A C Z → ∀ draw, IsPPTOn encUnary encBits draw →
      ∃ r : ℕ → Res₁, IsPoly r ∧ ∀ᶠ k in Filter.atTop, p.tester k (r k) A C Z draw)
    (hneg : ∀ r : ℕ → Res₁, IsPoly r → Negligible (fun k => ε k (r k))) :
    Witness pAsym tAsym X F A S := by
  refine ⟨hsim w.eligible, fun C Z hz => ?_, fun C Z hz => ?_⟩
  · have hnil : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
      (ComputableInPolyTime.const []).isPPTOn
    obtain ⟨r, _, hEv⟩ := hsched C Z hz _ hnil
    obtain ⟨k, hk⟩ := hEv.exists
    exact hcarry C Z hz ⟨k, Φ k (r k), _, w.carry k (r k) C Z _ hk⟩
  · exact Game.IndistinguishableWithin.indistinguishable
      (Within := fun k r draw => p.tester k r A C Z draw) (ε := ε) IsPoly
      (fun k r draw h => w.bound k r C Z draw h) (hsched C Z hz) hneg

end ConcreteWitness

end Cslib.Crypto.Protocols.UC.Quantum.Computational
