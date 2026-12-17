/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Model

/-!
# Admission of the extra advised tester
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {d : Global.Deployment n} {E : ∀ k, Set (d.position k)}
    {x y : Face n} {a b m : Net} {u : Control} {ρ : CallerMachine d E x y m}

/-- Sizes refer to original port encodings. The setup need not have a fixed request width. -/
structure Ports (d : Global.Deployment n) (x y : Face n) (m a : Net) : Prop where
  setup : d.port.words.UniformNormalization
  counts : HasLendCard n d.port.words d.port.card
  index : ComputableInPolyTime (fun w => (x.party.word.queryDecoder.decode w).1)
    encBits (encFinite (Fin n))
  child : HasLendCard n (.const (WordInterface.net (routed y a).word)) (routed y a).count
  replies : ∃ bound : ℕ, ∀ r, ((routed x (join m y a)).word.reply r).length ≤ bound

abbrev testerLayer (ρ : CallerMachine d E x y m) (a : Net) :=
  layer (routed y a).wires a.reply (stamped ρ)

theorem stamp_absorb (ρ : CallerMachine d E x y m) (hd : Separate d E) (C : Corruptions n)
    (Z : Global.Tester (wide d E) (inner x (join m y a)) C) :
    Global.Tester.stamped (absorb ρ hd C Z) =
      (Global.Tester.stamped Z).link (testerLayer ρ a) C := by
  refine congrArg (DepQEnvironmentOn.mk (fun k => (Z k).Reg k ⊕ ρ.reg k k)
    (fun k z => zeroExtend ((Z k).init k z) (Wires.card (ρ.reg k k)))) ?_
  funext k z
  exact (Live.bind_context (hd k) (ρ.prog k) C (Z k) k z).trans (by
    erw [stampWrap ((routed y a).wires k) a.reply (Stamped (d.position k) (d.lend k k))
      (Stamped (d.position k) (d.reply k)) (inside (E k)) (ρ.prog k k C)]
    rfl)

/-- The absorbed tester uses a single auxiliary word and the same advice in both worlds. -/
theorem admitted (hρ : Efficient ρ) (hd : Separate d E) (p : Ports d x y m a)
    {C : Corruptions n} {Z : Global.Tester (wide d E) (inner x (join m y a)) C}
    (hz : (Global.Profile.all (edge x (join m y a) (join m y a))).Tests
      (Global.dummyAdversary (edge x (join m y a) (join m y a))) C Z) :
    (Global.Profile.all (edge y a a)).Tests (Global.dummyAdversary (edge y a a)) C
      (absorb ρ hd C Z) := by
  refine ⟨?_, trivial⟩
  rw [stamp_absorb]
  have h := certify_layer (lendNQ := (routed y a).lend) hρ p.index p.setup p.counts p.child
  obtain ⟨r, hr⟩ := p.replies
  have hb := layer_reply (ρ := stamped ρ) (party := x.party.word) (net := m.port.word)
    (subParty := y.party.word) (nq := (routed y a).word)
    (lendS := y.party.lend) (lendNQ := (routed y a).lend) (lG := d.port.lend)
    p.setup (Polynomial.C r) (by
      rintro k (j | j) v <;> rw [Polynomial.eval_C]
      · exact (Nat.le_succ _).trans (hr (.inl v))
      · exact hr v)
  exact hz.1.link_of_reachable h C (DepReplyCap.of_global _ _ hb)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
