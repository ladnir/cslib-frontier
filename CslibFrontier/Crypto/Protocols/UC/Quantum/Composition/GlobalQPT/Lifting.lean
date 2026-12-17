/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Model
-- Unfold the supported growth predicate to transport its threshold.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AttachQPT

/-!
# Transport of the inner simulator certificate
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {d : Global.Deployment n} {E : ∀ k, Set (d.position k)}
    {x y : Face n} {a b m : Net} {u : Control} {ρ : CallerMachine d E x y m}

theorem routed_lifted (E : ∀ k, Set (d.position k)) (x : Face n) (m : Net)
    (D : Global.Adversary d (inner y a) b.api) :
    Global.Adversary.routed (lifted E x m D) =
      fun k C => Live.controller (x.party.wires k) (m.port.wires k) x.output m.reply
        (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
        id (Global.Adversary.routed D k C) := by
  funext k C
  unfold Global.Adversary.routed lifted
  rw [Live.access_lifted]
  have ha : Live.right (Stamped (d.position k) (d.lend k k))
      (Stamped (d.position k) (d.reply k))
      (install (access (d.held k) (d.owner k) C)) ((D k).machine k C) =
      GlobalPort.routeAccess (D k) k C := by
    refine congrArg (QMachine.mk ((D k).machine k C).State ((D k).machine k C).init)
      (funext fun q => funext fun s => ?_)
    rw [Quantum.Ambient.stamp_eq]
    rfl
  erw [stampController (x.party.wires k) (m.port.wires k) x.output m.reply
    (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
    (install (access (d.held k) (d.owner k) C)) ((D k).machine k C), ha]
  rfl

/-- A stable controller already has the implementation required by the full profile. -/
theorem stable_eligible {B : Boundary n} {N : Network}
    {w : RoutedPort B N} {A : Global.Adversary d B N}
    (h : Global.Adversary.Stable w A) : (Global.Profile.all w).Eligible A := by
  obtain ⟨c, _⟩ := h
  exact ⟨⟨c⟩, trivial⟩

/-- Lifting preserves the same polynomial threshold on supported state growth. -/
theorem lifted_stable {D : Global.Adversary d (inner y a) b.api}
    (hs : Global.Adversary.Stable (edge y a b) D)
    (hz : (routed y b).word.replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (routed x (join m y a)).word))
      (routed x (join m y a)).count) :
    Global.Adversary.Stable (edge x (join m y a) (join m y b)) (lifted E x m D) := by
  obtain ⟨cert, size, hsize, hstep⟩ := hs
  unfold Global.Adversary.Stable Global.Adversary.Certificate
  rw [routed_lifted]
  let l := liftCert x.party.word m.port.word x.party.lend m.port.lend
    (a := (routed y a).word) (b := (routed y b).word) (l₁ := (routed y a).lend)
    (l₂ := (routed y b).lend) (iG := d.port.words) (lG := d.port.lend)
    (S := Global.Adversary.routed D) cert hz hc
  refine ⟨l, size, hsize, ?_⟩
  rintro p (q | q | j) pos s out h
  · erw [StateT.run_lift, bind_pure_comp, qLowerWith_map] at h
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact le_max_right _ _
  · erw [StateT.run_lift, bind_pure_comp, qLowerWith_map] at h
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact le_max_right _ _
  · erw [qLowerWith_map, lower_child x.party.word m.port.word (routed y b).word
      x.party.lend m.port.lend (routed y b).lend (iG := d.port.words) (lG := d.port.lend) hz] at h
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact hstep p j pos s r (support_dispatch _ _ hr)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
