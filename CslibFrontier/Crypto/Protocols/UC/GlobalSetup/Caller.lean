/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Forwarding

/-!
# Absorption preserves caller authority

Moving the adversary into the environment enlarges its available view. Each actual
request keeps its old origin. This applies also to positions delegated by corruption.
The proof uses the existing authenticated global game and disjoint reservations.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

open scoped NNReal

variable {I Q : Type} {B : Q → Type} {D E : Set I}
    {n : ℕ} {In Out N R X Y U V U' V' AQ AR : Type} {owner : I → Option (Fin n)}

/-- Absorb the adversary into the tester at its original authority. The inclusion
changes the proof of permission, retaining the caller, payload and reply type. -/
theorem absorb_install (A : ScopedAdv D owner AQ AR U V B) (C : Finset (Fin n))
    (Z : GlobalEnvironment n X Y AQ AR (Inside (outside D owner C) B)) :
    gAbsorbAdversary C (routeAccess.atSet A C)
        (bindEnv (B := Stamped I B) (install (outside D owner C)) Z) =
      bindEnv (B := Stamped I B) (install (outside D owner C))
        (gAbsorbAdversary C
          (bindAdv (B := Inside (outside D owner C) B)
            (Prod.map (Set.inclusion (access_subset_outside D owner C)) (id : Q → Q))
            (fun k _ => A k C)) Z) := by
  erw [← gAbsorbAdversary_bind, bindAdv_comp]
  rfl

variable {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {ρ : GlobalHybridProtocol n In Out N R X Y (Inside E B)}

/-- A positive allowance for the scoped dummy simulator also pays for forwarding.
The simulator has the same access as the original adversary for each corruption set. -/
theorem AuthEmulatesDummyWithin.attach {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AuthEmulatesDummyWithin G owner π φ pD ε) (hp : ∀ k, 1 ≤ pD.eval k) :
    AuthEmulatesWithin G owner π φ (compSimPoly pD)
      (fun pA pZ => ε (absorbPoly pZ pA)) := by
  obtain ⟨S, hS, hadv⟩ := h
  intro Aq Ar A pA hA
  refine ⟨fun k C => gCompSim (fun j _ => S j C) (fun j _ => A j C) k C,
    pA * (pD + 1) + pD, ?_, simPolyBound_compSim pD pA, ?_⟩
  · intro k C
    have hb := Ambient.gCompSim_bound (D := fun j _ => S j C) (A := fun j _ => A j C)
      (k := k) (C := C) (hS k C) (hA k C)
    rw [Ambient.simBound, Ambient.forwardBound_pos _ (hp k)] at hb
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using hb
  intro C Z pZ hZ k z
  let f := Prod.map (Set.inclusion (access_subset_outside D owner C)) (id : Q → Q)
  have ha := bindAdv_polyBounded (n := n) (B := Inside (outside D owner C) B) f
    (A := fun j _ => A j C) (p := pA) (fun j _ => hA j C)
  change gAdvantage G _ _ (routeAccess.atSet A C) (routeAccess.atSet (fun j c =>
    gCompSim (fun i _ => S i c) (fun i _ => A i c) j c) C) C _ k z ≤ _
  rw [routeAccess_atSet_gCompSim S A C, gAdvantage_gCompSim, absorb_install]
  exact hadv C _ _ (gAbsorbAdversary_polyBounded C ha hZ) k z

/-- Replacement under disjoint reservations with the plain single-child overhead. -/
theorem AuthEmulatesWithin.compose_tight {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesWithin G owner π φ g ε)
    (hρ : ρ.PolyBounded pρ) (hd : Disjoint D E) :
    AuthEmulatesWithin G owner (GlobalPort.compose ρ π) (GlobalPort.compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  obtain ⟨pD, hg, S, hS, hadv⟩ := h.dummy
  have hD : AuthEmulatesDummyWithin G owner π φ (g.comp (Polynomial.X + 1)) (ε 1) :=
    ⟨S, fun k C => (hS k C).mono (hg.le_eval_comp k), hadv⟩
  apply (hD.compose hρ hd).attach
  intro k
  rw [Polynomial.eval_add, Polynomial.eval_one]
  exact Nat.le_add_left 1 _

end Cslib.Crypto.Protocols.UC.GlobalPort
