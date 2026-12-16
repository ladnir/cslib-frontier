/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AbsorbQPT
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.PassRight
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp

/-!
# Eligibility after attaching a quantum global simulator

The core simulator can receive many activations inside one adversary activation.
We control the size of its encoded state across those calls. A forwarded setup
request leaves that state unchanged. Its length need not be bounded in advance.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}
  {w : RoutedPort B N} {v : RoutedPort B N'} {A : Adversary d B N}
  {D : Adversary d (dummyBoundary w) N'}

/-- A strict certificate for the stamped machine, with all network and setup calls. -/
abbrev Adversary.Certificate (w : RoutedPort B N) (A : Adversary d B N) :=
  DepQPTCertificate (Adversary.routed A) (w.words.sum d.port.words) B.control.words
    (lendSum w.lend d.port.lend) B.control.lend

/-- On every supported step, the encoded state stays below the threshold or
does not grow. This condition is on the core machine alone. -/
def Adversary.Stable (w : RoutedPort B N) (A : Adversary d B N) : Prop :=
  ∃ (cert : Adversary.Certificate w A) (size : PPTParam n → ℕ),
    PolyBounded (fun p => (encPPTParam n p).length) size ∧
    ∀ (p : PPTParam n) j
      (pos : WirePos ((A p.secParam).Reg p.secParam ⊕ B.controlLend p.secParam p.secParam j))
      (s : (Adversary.routed A p.secParam p.corrupted).State)
      (out : B.reply p.secParam × (Adversary.routed A p.secParam p.corrupted).State),
      out ∈ OracleComp.support
        (qLowerWith ((w.words.sum d.port.words).atParam p.secParam)
          (lendSum w.lend d.port.lend p.secParam) pos p.replyBound
          (((Adversary.routed A p.secParam p.corrupted).handle j).run s)) →
      ((cert.codec p.secParam p.corrupted).enc out.2).length ≤
        max (size p) ((cert.codec p.secParam p.corrupted).enc s).length

/-- A polynomial bound on all encoded states suffices, regardless of the transition. -/
theorem Adversary.Stable.of_width (cert : Adversary.Certificate w A)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (bound : ∀ (p : PPTParam n) s, ((cert.codec p.secParam p.corrupted).enc s).length ≤ size p) :
    Adversary.Stable w A :=
  ⟨cert, size, hsize, fun p _ _ _ out _ => (bound p out.2).trans (le_max_left _ _)⟩

/-- Simulator attachment preserves strict uniform QPT. Only the core simulator needs
the state and control reply bounds. There is no separate call bound on the adversary. -/
theorem Profile.Eligible.attach (ha : (Profile.all w).Eligible A)
    (hn : d.port.words.UniformNormalization) (hc : HasLendCard n d.port.words d.port.card)
    (hs : Adversary.Stable (B := dummyBoundary w) v D)
    (hr : Adversary.ReplyBounded (B := dummyBoundary w) v D) :
    (Profile.all v).Eligible (compSim D A) := by
  obtain ⟨a⟩ := ha.1
  obtain ⟨s, size, hsize, hstep⟩ := hs
  refine ⟨?_, trivial⟩
  change Nonempty (Adversary.Certificate v (compSim D A))
  have he : Adversary.routed (compSim D A) =
      fun k C => (Adversary.routed A k C).comp (Adversary.routed D k C).passRight :=
    funext fun k => funext fun C => Quantum.GlobalPort.routeAccess_compSim (A k) (D k) k C
  unfold Adversary.Certificate
  rw [he]
  refine ⟨a.compOfBoundedState (GlobalPass.certificate s hn hc)
    (QMachine.IsDepReplyBounded.passRight hr hn) size hsize ?_⟩
  intro p j pos st out hout
  rcases j with j | j
  · exact hstep p j pos st out hout
  · erw [Quantum.GlobalPort.passRight_setup, qLowerWith_map] at hout
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
    exact le_max_right _ _

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
