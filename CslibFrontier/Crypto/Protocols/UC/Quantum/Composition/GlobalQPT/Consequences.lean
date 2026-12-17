/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Security

/-!
# Admission and regression checks for authenticated computational replacement
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {d : Global.Deployment n} {E : ∀ k, Set (d.position k)}
    {x y : Face n} {a b m : Net} {u : Control} {ρ : CallerMachine d E x y m}

/-- A witness for advised tests also works for zero-initialized testers and
uniformly sampled auxiliary inputs. The target admits the very same test. -/
theorem zero_advice {B : Boundary n} {N N' : Network} {w : RoutedPort B N}
    {v : RoutedPort B N'} {G : Global.Setup d}
    {X : Global.Family d B N} {F : Global.Family d B N'}
    (h : Global.EmulatesOn G (Global.Profile.all w) (Global.Profile.all v) X F)
    (A : Global.Adversary d B N) (ha : (Global.Profile.all w).Eligible A) :
    ∃ S : Global.Adversary d B N', (Global.Profile.all v).Eligible S ∧
      ∀ (C : Corruptions n) (Z : Global.Tester d B C),
        (Global.Tester.stamped Z).IsQPT
          ((B.party.words.sum B.control.words).sum d.port.words)
          (lendSum (lendSum B.party.lend B.control.lend) d.port.lend) →
        (Global.Profile.all v).Tests S C Z ∧
          Close (Global.run G X A C Z) (Global.run G F S C Z) := by
  obtain ⟨S, hs⟩ := h A ha
  refine ⟨S, hs.eligible, ?_⟩
  intro C Z hz
  have ht : (Global.Profile.all w).Tests A C Z :=
    ⟨Global.UniformTester.of_advice hz.withEmptyAdvice, trivial⟩
  exact ⟨hs.carry C Z ht, (hs.close C Z ht).toClose⟩

variable {G : Global.Setup d} {X : Global.Family d (inner y a) a.api}
  {F : Global.Family d (inner y a) b.api}

/-- A second replacement consumes the simulator and tester admission of the first. -/
theorem compose_trans (hρ : Efficient ρ) (hd : Separate d E) (p : Ports d x y m a)
    (hz : (routed y b).word.replyDecoder.decode [] = .inl none)
    (child : Global.EmulatesOn G (Global.Profile.all (edge y a a)) (stable d (edge y a b)) X F)
    (bound : Polynomial ℕ)
    (hb : ∀ k q r, (u.present.words.reply k q r).length ≤ bound.eval k)
    {N : Network} {t : Global.Profile (wide d E) (boundary x u) N}
    {Y : Global.Family (wide d E) (boundary x u) N}
    (next : Global.EmulatesOn (d := wide d E) G
      (Global.Profile.all (external x u (join m y b))) t (deploy ρ u F) Y) :
    Global.EmulatesOn (d := wide d E) G
      (Global.Profile.all (external x u (join m y a))) t (deploy ρ u X) Y :=
  (compose (u := u) hρ hd p hz child bound hb).trans next

-- Exercise the reduction with the actual child forwarder.
example (hρ : Efficient ρ) (hd : Separate d E) (p : Ports d x y m a)
    (hz : (routed y a).word.replyDecoder.decode [] = .inl none)
    (bound : Polynomial ℕ)
    (hb : ∀ k q r, (u.present.words.reply k q r).length ≤ bound.eval k) :
    Global.EmulatesOn (d := wide d E) G
      (Global.Profile.all (external x u (join m y a)))
      (Global.Profile.all (external x u (join m y a)))
      (deploy ρ u X) (deploy ρ u X) := by
  obtain ⟨he, hs⟩ := dummy_certified (d := d) (edge y a a)
    (UniformNormalization.const (WordInterface.net (routed y a).word)) p.child
  refine compose_dummy (D := Global.dummyAdversary (edge y a a)) hρ hd p hz hs ?_ bound hb
  refine ⟨he, fun _ _ h => h, ?_⟩
  intro C Z _ z _
  simp only [Game.advantage_self]
  exact negligible_zero

/-- Specialize the composite to empty advice without changing the adversary policy. -/
theorem compose_zero (hρ : Efficient ρ) (hd : Separate d E) (p : Ports d x y m a)
    (hz : (routed y b).word.replyDecoder.decode [] = .inl none)
    (child : Global.EmulatesOn G (Global.Profile.all (edge y a a)) (stable d (edge y a b)) X F)
    (bound : Polynomial ℕ)
    (hb : ∀ k q r, (u.present.words.reply k q r).length ≤ bound.eval k)
    (A : Global.Adversary (wide d E) (boundary x u) (join m y a).api)
    (ha : (Global.Profile.all (external x u (join m y a))).Eligible A) :
    ∃ S : Global.Adversary (wide d E) (boundary x u) (join m y b).api,
      (Global.Profile.all (external x u (join m y b))).Eligible S ∧
      ∀ (C : Corruptions n) (Z : Global.Tester (wide d E) (boundary x u) C),
        (Global.Tester.stamped Z).IsQPT
          (((boundary x u).party.words.sum u.present.words).sum d.port.words)
          (lendSum (lendSum (boundary x u).party.lend u.present.lend) d.port.lend) →
        (Global.Profile.all (external x u (join m y b))).Tests S C Z ∧
          Close (Global.run (d := wide d E) G (deploy ρ u X) A C Z)
            (Global.run (d := wide d E) G (deploy ρ u F) S C Z) :=
  zero_advice (compose (u := u) hρ hd p hz child bound hb) A ha

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
