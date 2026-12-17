/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Weakening
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Replace

/-!
# Computational replacement under disjoint reservations
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {d : Global.Deployment n} {E : ∀ k, Set (d.position k)}
    {x y : Face n} {a b m : Net} {u : Control} {ρ : CallerMachine d E x y m}

variable {B : Boundary n} {N : Network}

/-- Stamping the real dummy extends the imports of the local forwarder. -/
theorem dummy_eq (d : Global.Deployment n) (w : RoutedPort B N) :
    Global.Adversary.routed (Global.dummyAdversary (d := d) w) =
      weaken (n := n) (fun k => Stamped (d.position k) (d.lend k k))
        (fun k => Stamped (d.position k) (d.reply k))
        (fun k => Sum.elim (B.partyLend k k) (N.lend k k))
        (fun k => netSpec (RoutedNetQ n (B.input k) (N.query k))
          (RoutedNetR (B.output k) (N.reply k))) := by
  funext k C
  refine congrArg (QMachine.mk Unit (pure ())) (funext fun q => funext fun s => ?_)
  simp only [Global.dummyAdversary, GlobalPort.dummy,
    QMachine.forward, StateT.run, StateT.lift]
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]

/-- The native dummy is eligible even if the setup accepts long requests. -/
theorem dummy_certified (w : RoutedPort B N)
    (hn : w.words.UniformNormalization) (hc : HasLendCard n w.words w.card) :
    (Global.Profile.all (d := d) (B := dummyBoundary w) w).Eligible (Global.dummyAdversary w) ∧
      Global.Adversary.Stable (d := d) (B := dummyBoundary w) w (Global.dummyAdversary w) := by
  obtain ⟨c, _, he⟩ := exists_forwardCertificate (lend := w.lend) hn hc
  have h : ∃ cert : Global.Adversary.Certificate (d := d) (B := dummyBoundary w) w
      (Global.dummyAdversary w), ∀ k C s, ((cert.codec k C).enc s).length = 0 := by
    unfold Global.Adversary.Certificate
    rw [dummy_eq]
    exact ⟨weakenCert (lG := d.port.lend) (iG := d.port.words) c, he⟩
  obtain ⟨cert, hzero⟩ := h
  exact ⟨⟨⟨cert⟩, trivial⟩, .of_width cert (fun _ => 0) (.const _)
    (fun p s => (hzero p.secParam p.corrupted s).le)⟩

/-- Inner simulators have a state threshold. Testers have the full advice policy. -/
@[expose] def stable (d : Global.Deployment n) (w : RoutedPort B N) : Global.Profile d B N where
  network := w
  adversary A := Global.Adversary.Stable w A
  tester _ _ _ := True

variable {G : Global.Setup d} {X : Global.Family d (inner y a) a.api}
  {F : Global.Family d (inner y a) b.api}

/-- Single-session computational replacement with one authenticated setup per world.
The child must furnish a stable simulator. Real routed replies have a constant word
bound and external control replies a polynomial one. Advised testers pay for their
auxiliary input and reply budget. This gives no session-wide time bound for an
arbitrary setup that returns unbounded replies. -/
theorem compose (hρ : Efficient ρ) (hd : Separate d E) (p : Ports d x y m a)
    (hz : (routed y b).word.replyDecoder.decode [] = .inl none)
    (child : Global.EmulatesOn G (Global.Profile.all (edge y a a)) (stable d (edge y a b)) X F)
    (bound : Polynomial ℕ)
    (hb : ∀ k q r, (u.present.words.reply k q r).length ≤ bound.eval k) :
    Global.EmulatesOn (d := wide d E) G
      (Global.Profile.all (external x u (join m y a)))
      (Global.Profile.all (external x u (join m y b)))
      (deploy ρ u X) (deploy ρ u F) := by
  have hdum := (dummy_certified (d := d) (edge y a a)
    (UniformNormalization.const (WordInterface.net (routed y a).word)) p.child).1
  obtain ⟨D, hD⟩ := child _ hdum
  refine compose_dummy (D := D) hρ hd p hz hD.eligible.2 ?_ bound hb
  exact ⟨⟨hD.eligible.1, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, hD.close⟩

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
