/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AttachQPT

/-!
# The dummy-adversary theorem for authenticated quantum global setup

A single core simulator suffices for every eligible adversary. Its supported replies
have a polynomial length bound and its encoded state cannot grow past both its
previous size and a polynomial threshold. The external control port has a polynomial reply width.
The party and setup ports only need efficient forwarding.

The conclusion uses `Profile.all` at both endpoints. It does not impose a separate
call budget on the adversary or restrict the setup's request length.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}
  {w : RoutedPort B N} {v : RoutedPort B N'} {G : Setup d}
  {X : Family d B N} {F : Family d B N'} {D : Adversary d (dummyBoundary w) N'}

/-- From a dummy witness to full emulation with one simulator for each adversary.
The polynomial reply width is on the external control interface. The core simulator
only needs a bound on replies it can actually return on supported activations. -/
theorem EmulatesOn.of_dummy_all
    (child : Witness G (Profile.all (B := dummyBoundary w) w) (Profile.all v)
      (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hf : Forwarding d B)
    (hs : Adversary.Stable (B := dummyBoundary w) v D)
    (hr : Adversary.ReplyBounded (B := dummyBoundary w) v D)
    (b : Polynomial ℕ)
    (hb : ∀ k q r, (B.control.words.reply k q r).length ≤ b.eval k) :
    EmulatesOn G (Profile.all w) (Profile.all v) X F := by
  refine .of_dummy child (fun _ ha => ha.attach hf.setup hf.setupCard hs hr)
    (fun A ha C Z hz => ?_) (fun _ _ _ _ hz _ => ⟨hz.1, trivial⟩)
  exact hz.absorb_of_reachable ha hf
    (.of_control hf (Adversary.replyBounded_of_length w A b hb) Z)

/-- Fixed-width applications can supply bounds on the two control interfaces and
on the core's encoded state. No operational bounds on the composition are required. -/
theorem EmulatesOn.of_dummy_widths
    (child : Witness G (Profile.all (B := dummyBoundary w) w) (Profile.all v)
      (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hf : Forwarding d B)
    (cert : Adversary.Certificate (B := dummyBoundary w) v D)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (bound : ∀ (p : PPTParam n) s, ((cert.codec p.secParam p.corrupted).enc s).length ≤ size p)
    (middle external : Polynomial ℕ)
    (hm : ∀ k q r, (w.words.reply k q r).length ≤ middle.eval k)
    (he : ∀ k q r, (B.control.words.reply k q r).length ≤ external.eval k) :
    EmulatesOn G (Profile.all w) (Profile.all v) X F :=
  .of_dummy_all child hf (.of_width cert size hsize bound)
    (Adversary.replyBounded_of_length (B := dummyBoundary w) v D middle hm) external he

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
