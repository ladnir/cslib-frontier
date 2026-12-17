/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Lifting
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Testing
import CslibFrontier.Tactic.RealizePPT

/-!
# Advised authenticated replacement from one dummy witness
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {d : Global.Deployment n} {E : ∀ k, Set (d.position k)}
    {x y : Face n} {a b m : Net} {u : Control} {ρ : CallerMachine d E x y m}

theorem widths (hρ : Efficient ρ) (p : Ports d x y m a) :
    HasLendCard n (.const (WordInterface.net x.party.word)) x.party.count ∧
    HasLendCard n (.const (WordInterface.net (routed x (join m y a)).word))
      (routed x (join m y a)).count := by
  obtain ⟨cert⟩ := certify_layer (lendNQ := (routed y a).lend)
    hρ p.index p.setup p.counts p.child
  let X := PPTParam n × (Unit × List Bool)
  exact ⟨cert.lendCard.comp (g := fun z : X => (z.1,
      (Sum.inl (Sum.inl ()) : (Unit ⊕ Unit) ⊕ d.port.words.Channel), z.2.2)) (by realize_ppt),
    cert.lendCard.comp (g := fun z : X => (z.1,
      (Sum.inl (Sum.inr ()) : (Unit ⊕ Unit) ⊕ d.port.words.Channel), z.2.2)) (by realize_ppt)⟩

variable {G : Global.Setup d} {X : Global.Family d (inner y a) a.api}
  {F : Global.Family d (inner y a) b.api} {D : Global.Adversary d (inner y a) b.api}

/-- Transport a child dummy witness to an arbitrary external adversary.
Only the original port widths and the child's own growth invariant are premises. -/
theorem compose_dummy (hρ : Efficient ρ) (hd : Separate d E) (p : Ports d x y m a)
    (hz : (routed y b).word.replyDecoder.decode [] = .inl none)
    (hs : Global.Adversary.Stable (edge y a b) D)
    (child : Global.Witness G (Global.Profile.all (edge y a a)) (Global.Profile.all (edge y a b))
      X F (Global.dummyAdversary (edge y a a)) D)
    (bound : Polynomial ℕ)
    (hb : ∀ k q r, (u.present.words.reply k q r).length ≤ bound.eval k) :
    Global.EmulatesOn (d := wide d E) G
      (Global.Profile.all (external x u (join m y a)))
      (Global.Profile.all (external x u (join m y b)))
      (deploy ρ u X) (deploy ρ u F) := by
  obtain ⟨hp, hc⟩ := widths hρ p
  have hl := lifted_stable (E := E) (x := x) (m := m) hs hz hc
  obtain ⟨r, hr⟩ := p.replies
  refine Global.EmulatesOn.of_dummy_all (D := lifted E x m D) ?_
    ⟨UniformNormalization.const (WordInterface.net x.party.word), p.setup, hp, p.counts⟩ hl
    (Global.Adversary.replyBounded_of_length _ _ (Polynomial.C r) ?_) bound hb
  · refine ⟨stable_eligible hl, fun _ _ h => ⟨h.1, trivial⟩, ?_⟩
    intro C Z hZ
    have ht := child.close C (absorb ρ hd C Z) (admitted hρ hd p hZ)
    have real : Global.run (d := wide d E) G
        ((deploy ρ u X).onDummy (external x u (join m y a)))
        (Global.dummyAdversary (external x u (join m y a))) C Z =
        Global.run G X (Global.dummyAdversary (edge y a a)) C (absorb ρ hd C Z) := by
      funext k z
      exact Live.real (hd k) (G k) (ρ.prog k) (X.protocol k) C (Z k) k z
    have ideal : Global.run (d := wide d E) G
        ((deploy ρ u F).onDummy (external x u (join m y a)))
        (lifted E x m D) C Z = Global.run G F D C (absorb ρ hd C Z) := by
      funext k z
      exact Live.ideal (hd k) (G k) (ρ.prog k) (F.protocol k) (D k) C (Z k) k z
    rw [real, ideal]
    exact ht
  · intro k q v
    rw [Polynomial.eval_C]
    exact hr v

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
