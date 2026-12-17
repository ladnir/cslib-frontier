/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (quantum composition regression)

import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Endpoints

/-!
# Tests with unequal child ports, adaptive calls and a retained Bell wire
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementTests

open Cslib Cslib.Quantum

abbrev Party := Fin 2 × Bool
abbrev One {α : Type} (_ : ℕ) (_ : α) := Fin 1
abbrev RealQ := RoutedNetQ 2 Bool Unit
abbrev RealR := RoutedNetR Bool Bool
abbrev IdealQ := RoutedNetQ 2 Bool Bool
abbrev IdealR := RoutedNetR Bool Unit
abbrev ViewQ := RoutedNetQ 2 Bool (Unit ⊕ RealQ)
abbrev ViewR := RoutedNetR Bool (Bool ⊕ RealR)
abbrev OuterPorts := QPorts (Fin 1 ⊕ Fin 1) (fun _ : Party => Fin 1) (partySpec 2 Bool Bool)

/-- Relay the lent wire. An outer network call invokes party zero. -/
def outer : QHybridProtocol 2 Bool Bool Unit Bool Bool Bool (fun _ => Fin 1) One One One :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl p => fun s => (fun r => (r, !s)) <$>
            ProbOracleComp.query (spec := OuterPorts) (.inr ⟨p, Function.Embedding.inr⟩)
        | .inr () => fun s => (fun r => (r.getD false, s)) <$>
            ProbOracleComp.query (spec := OuterPorts) (.inr ⟨(0, s), Function.Embedding.inr⟩) }

abbrev ChildPorts :=
  QPorts (Fin 1 ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty

/-- The child acts on the loan and retains a classical bit between calls. -/
noncomputable def child {Q R : Type} (reply : Q → R) :
    QProtocol 2 Bool Bool Q R (fun _ => Fin 1) One One :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl (_, x) => fun s => do
            let _ ← ProbOracleComp.query (spec := ChildPorts)
              (.inl ⟨1, Function.Embedding.inr, .unitary Gate.hadamard⟩)
            pure (some s, x)
        | .inr q => fun s => pure (reply q, !s) }

noncomputable abbrev real := child (fun _ : Unit => true)
noncomputable abbrev ideal := child (fun _ : Bool => ())
abbrev SimPorts := QPorts (Fin 2 ⊕ Fin 1)
  (Sum.elim (One (α := Party) 0) (One (α := Bool) 0)) (netSpec IdealQ IdealR)

/-- The two-wire simulator maps the child's real unit request to a Boolean request. -/
noncomputable def sim : QExecAdversary 2 Bool Bool Bool Unit RealQ RealR
    One One (fun k => Sum.elim (One k) (One k)) where
  Reg _ := Fin 2
  machine _ _ :=
    { State := Bool
      init := pure true
      handle
        | .inl p => fun s => do
            let r ← ProbOracleComp.query (spec := SimPorts)
              (.inr ⟨.inl p, Function.Embedding.inr⟩)
            pure (.inl (r.elim id (fun _ => none)), !s)
        | .inr () => fun s => do
            let _ ← ProbOracleComp.query (spec := SimPorts)
              (.inl ⟨1, Function.Embedding.inr, .unitary Gate.not⟩)
            let _ ← ProbOracleComp.query (spec := SimPorts)
              (.inr ⟨.inr s, Function.Embedding.inr⟩)
            pure (.inr s, !s) }

abbrev viewL (k : ℕ) : ViewQ → Type :=
  Sum.elim (One k) (Sum.elim (One k) (Sum.elim (One k) (One k)))
abbrev Ports := QPorts (Fin 2) (Sum.elim (One 0) (viewL 0)) (execSpec 2 Bool Bool ViewQ ViewR)
def first : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
def second : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Prepare a Bell pair, lend its second wire through the outer protocol and measure
the retained wire. The outcome determines the next honest call. Try the refused direct
route, the corrupted route, the outer network, and both child control paths. -/
noncomputable def adaptive : ProbOracleComp Ports Bool := do
  let _ ← ProbOracleComp.query (spec := Ports) (.inl ⟨1, first, .unitary Gate.hadamard⟩)
  let _ ← ProbOracleComp.query (spec := Ports)
    (.inl ⟨2, Function.Embedding.refl _, .unitary Gate.cnot⟩)
  let _ ← ProbOracleComp.query (spec := Ports) (.inr ⟨.inl (0, false), second⟩)
  let m ← ProbOracleComp.query (spec := Ports) (.inl ⟨1, first, .measure⟩)
  let _ ← ProbOracleComp.query (spec := Ports) (.inr ⟨.inl (0, m 0), second⟩)
  let reject ← ProbOracleComp.query (spec := Ports) (.inr ⟨.inl (1, true), second⟩)
  let _ ← ProbOracleComp.query (spec := Ports) (.inr ⟨.inr (.inl (1, true)), second⟩)
  let _ ← ProbOracleComp.query (spec := Ports) (.inr ⟨.inr (.inr (.inl ())), second⟩)
  let _ ← ProbOracleComp.query (spec := Ports)
    (.inr ⟨.inr (.inr (.inr (.inl (1, m 0)))), second⟩)
  let _ ← ProbOracleComp.query (spec := Ports)
    (.inr ⟨.inr (.inr (.inr (.inr ()))), second⟩)
  let r ← ProbOracleComp.query (spec := Ports) (.inl ⟨1, second, .measure⟩)
  pure (reject.isNone && (m 0 == r 0))

noncomputable def test : QEnvironment 2 Bool Bool ViewQ ViewR One viewL where
  Reg _ := Fin 2
  init _ _ := basis fun _ => false
  prog _ _ := adaptive

def corrupt : Finset (Fin 2) := {1}

theorem real_test (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose outer real) (qDummyAdversary 2 _ _ _) corrupt test k z =
      qExec real (qDummyAdversary 2 _ _ _) corrupt (qAbsorbHybrid corrupt outer test) k z :=
  qExec_compose_dummy outer real corrupt test k z

theorem ideal_test (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose outer ideal) (qHybridSim One One Bool Bool sim) corrupt test k z =
      qExec ideal sim corrupt (qAbsorbHybrid corrupt outer test) k z :=
  qExec_compose_hybridSim outer ideal sim corrupt test k z

/-- Exercise the open swap above a live child with a possibly entangled external reference. -/
theorem reference_test {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (σ : DeviceState (Wires.card (Fin 2)) Ref Unit) :
    let F := (ideal 0 corrupt).routeCorrupt corrupt
    let H := qHybridSimMachine (One 0) (One 0) Bool Bool (sim 0 corrupt)
    let M := outer 0 corrupt
    ((((H.liftRight (One 0) (partySpec 2 Bool Bool)).comp
      (M.hybridWrap.routeCorrupt corrupt)).comp F).run adaptive σ) =
      (((M.hybridWrap.routeCorrupt corrupt).comp
        ((sim 0 corrupt).liftRight (One 0) (partySpec 2 Bool Bool))).comp F).run adaptive σ :=
  QMachine.hybrid_swap_run corrupt (outer 0 corrupt) (sim 0 corrupt)
    ((ideal 0 corrupt).routeCorrupt corrupt) adaptive σ

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementTests
