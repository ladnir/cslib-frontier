/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local

/-!
# Classical security without a global setup

The empty global port preserves each participant's budget and the security quantifiers.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Ambient

open scoped NNReal

variable {n : ℕ} {In Out NQ NR AQ AR J α : Type} {I : J → Type}

private def remove : (j : J ⊕ Empty) → ProbOracleComp I ((I ⊕ₒ OracleSpec.empty) j)
  | .inl i => ProbOracleComp.query i
  | .inr e => e.elim

private theorem extra_remove (p : ProbOracleComp (I ⊕ₒ OracleSpec.empty) α) :
    ProbOracleComp.simulate (extra OracleSpec.empty) (ProbOracleComp.simulate remove p)
      = p := by
  rw [ProbOracleComp.simulate_simulate]
  refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
  congr 1
  funext q
  rcases q with i | e
  · erw [remove, ProbOracleComp.simulate_query]
    rfl
  · exact e.elim

private theorem bound_extra (p : ProbOracleComp I α) (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate (extra OracleSpec.empty) p) m ↔
      OracleComp.IsQueryBounded p m := by
  induction p using OracleComp.induction generalizing m with
  | pure a => exact ⟨fun _ => .pure a m, fun _ => .pure a m⟩
  | query_bind q cont ih =>
    refine Iff.trans ?_ OracleComp.IsCostBounded.liftBind_iff.symm
    rcases q with k | i <;>
      exact OracleComp.IsCostBounded.liftBind_iff.trans
        (and_congr_right fun _ => forall_congr' fun a => ih a _)

private def restrict (M : Machine (I ⊕ₒ OracleSpec.empty) (netSpec AQ AR)) :
    Machine I (netSpec AQ AR) where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate remove ((M.handle q).run s)

private def localAdv (A : GlobalExecAdversary n In Out NQ NR AQ AR OracleSpec.empty) :
    ExecAdversary n In Out NQ NR AQ AR := fun κ C => restrict (A κ C)

private def localEnv (Z : GlobalEnvironment n In Out AQ AR OracleSpec.empty) :
    Environment n In Out AQ AR := fun κ z => ProbOracleComp.simulate remove (Z κ z)

private theorem adversary_localAdv
    (A : GlobalExecAdversary n In Out NQ NR AQ AR OracleSpec.empty) :
    adversary (localAdv A) = A := by
  unfold adversary localAdv extend restrict
  simp only [StateT.run, extra_remove]

private theorem environment_localEnv (Z : GlobalEnvironment n In Out AQ AR OracleSpec.empty) :
    environment (localEnv Z) = Z := by
  unfold environment localEnv
  simp only [extra_remove]

/-- The injected adversary retains its exact activation bound. -/
theorem adversary_polyBounded (A : ExecAdversary n In Out NQ NR AQ AR) (p : Polynomial ℕ) :
    (adversary A).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C =>
    and_congr_right fun _ => forall_congr' fun q => forall_congr' fun s =>
      bound_extra (((A κ C).handle q).run s) _

/-- The injected environment retains its exact execution bound. -/
theorem environment_polyBounded (Z : Environment n In Out AQ AR) (p : Polynomial ℕ) :
    (environment Z).PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun z => bound_extra (Z κ z) _

private theorem localAdv_polyBounded
    (A : GlobalExecAdversary n In Out NQ NR AQ AR OracleSpec.empty) (p : Polynomial ℕ) :
    (localAdv A).PolyBounded p ↔ A.PolyBounded p := by
  rw [← adversary_polyBounded, adversary_localAdv]

private theorem localEnv_polyBounded
    (Z : GlobalEnvironment n In Out AQ AR OracleSpec.empty) (p : Polynomial ℕ) :
    (localEnv Z).PolyBounded p ↔ Z.PolyBounded p := by
  rw [← environment_polyBounded, environment_localEnv]

/-- Empty global setup preserves and reflects emulation with the same concrete bounds. -/
theorem gEmulatesWithin_empty_iff {MQ MR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out MQ MR) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    GEmulatesWithin emptySetup π φ g ε ↔ EmulatesWithin π φ g ε := by
  constructor
  · intro h X Y A pA hA
    obtain ⟨S, pS, hS, hg, hs⟩ := h X Y (adversary A) pA ((adversary_polyBounded A pA).mpr hA)
    refine ⟨localAdv S, pS, (localAdv_polyBounded S pS).mpr hS, hg, ?_⟩
    intro C Z pZ hZ κ z
    specialize hs C (environment Z) pZ ((environment_polyBounded Z pZ).mpr hZ) κ z
    unfold advantage
    rw [← globalExec_empty, ← globalExec_empty, adversary_localAdv]
    exact hs
  · intro h X Y A pA hA
    obtain ⟨S, pS, hS, hg, hs⟩ := h X Y (localAdv A) pA ((localAdv_polyBounded A pA).mpr hA)
    refine ⟨adversary S, pS, (adversary_polyBounded S pS).mpr hS, hg, ?_⟩
    intro C Z pZ hZ κ z
    specialize hs C (localEnv Z) pZ ((localEnv_polyBounded Z pZ).mpr hZ) κ z
    unfold advantage at hs
    rw [← globalExec_empty, ← globalExec_empty, adversary_localAdv, environment_localEnv] at hs
    exact hs

end Cslib.Crypto.Protocols.UC.Ambient
