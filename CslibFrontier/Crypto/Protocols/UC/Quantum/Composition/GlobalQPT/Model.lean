/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Routing
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forward
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Stamp
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed

/-!
# Fixed ports for authenticated composition

The child and outer protocol have fixed request and reply types. Their wire loans,
the setup and the external control interface may vary with the security parameter.
A single setup is shared throughout each execution. The caller and child own
disjoint positions. The tester can use unreserved positions and those reserved
positions whose owner is corrupt, as specified by `GlobalPort.outside`.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ}

/-- Fixed alphabet with a specified encoding and a parameter-dependent lending order. -/
structure Port (A B : Type) where
  word : WordPort A B
  wires : ℕ → A → Type
  count : ℕ → A → ℕ
  lend : ∀ k q, wires k q ≃ Fin (count k q)

/-- The application and adversary ports may have different alphabets. -/
structure Face (n : ℕ) where
  input : Type
  output : Type
  party : Port (Fin n × input) (Option output)

/-- A fixed network interface together with its word and loan presentations. -/
structure Net where
  query : Type
  reply : Type
  port : Port query reply

/-- External control can grow with the parameter. -/
structure Control where
  query : ℕ → Type
  reply : ℕ → Type
  loan : (k : ℕ) → ℕ → query k → Type
  present : Presentation (fun k => loan k k) (fun k => netSpec (query k) (reply k))

abbrev plus {A B C D : Type} (p : Port A B) (q : Port C D) : Port (A ⊕ C) (B ⊕ D) :=
  ⟨p.word.sum q.word, fun k => Sum.elim (p.wires k) (q.wires k),
    fun k => Sum.elim (p.count k) (q.count k), lendSum p.lend q.lend⟩

abbrev Net.api (a : Net) := Network.const a.port.wires a.reply

abbrev routed (x : Face n) (a : Net) := plus x.party a.port

abbrev join (m : Net) (y : Face n) (a : Net) : Net :=
  ⟨_, _, plus m.port (routed y a)⟩

abbrev boundary (x : Face n) (u : Control) :=
  Boundary.withControl (L := u.loan) x.party.word x.party.lend u.present

abbrev external (x : Face n) (u : Control) (m : Net) :
    RoutedPort (boundary x u) m.api :=
  ⟨.const (WordInterface.net (routed x m).word), (routed x m).count, (routed x m).lend⟩

abbrev inner (y : Face n) (a : Net) :=
  Boundary.const y.party.word (routed y a).word y.party.lend (routed y a).lend

abbrev edge (y : Face n) (a b : Net) : RoutedPort (inner y a) b.api :=
  RoutedPort.const y.party.word (routed y a).word y.party.lend (routed y a).lend
    b.port.word b.port.lend

abbrev wide (d : Global.Deployment n) (E : ∀ k, Set (d.position k)) : Global.Deployment n :=
  { d with held := fun k => d.held k ∪ E k }

variable (d : Global.Deployment n) (E : ∀ k, Set (d.position k))
  (x y : Face n) (m : Net)

/-- The caller may use the child party port and its own reserved setup positions. -/
structure CallerMachine where
  reg : ℕ → ℕ → Type
  [wires : ∀ k j, Wires (reg k j)]
  prog : ∀ k, Live.Hybrid (E k) (d.lend k) (d.reply k) x.party.wires m.port.wires
    y.party.wires (reg k) x.output m.reply y.output

attribute [instance] CallerMachine.wires

variable {d E x y m} {a b : Net} {u : Control} (ρ : CallerMachine d E x y m)

/-- The diagonal instance of the outer program after stamping. -/
abbrev stamped := fun k C =>
  Live.right (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
    (inside (E k)) (ρ.prog k k C)

abbrev Efficient :=
  Ready (stamped ρ) d.port.words x.party.word m.port.word y.party.word
    x.party.lend m.port.lend y.party.lend d.port.lend

abbrev deploy (u : Control) (X : Global.Family d (inner y a) b.api) :
    Global.Family (wide d E) (boundary x u) (join m y b).api where
  reg k j := ρ.reg k j ⊕ X.reg k j
  protocol k := Live.deploy (ρ.prog k) (X.protocol k)

abbrev lifted (E : ∀ k, Set (d.position k)) (x : Face n) (m : Net)
    (D : Global.Adversary d (inner y a) b.api) :
    Global.Adversary (wide d E) (inner x (join m y a)) (join m y b).api :=
  fun k => Live.lifted (E k) x.party.wires m.port.wires x.output m.reply (D k)

abbrev Separate (d : Global.Deployment n) (E : ∀ k, Set (d.position k)) :=
  ∀ k, Disjoint (d.held k) (E k)

abbrev absorb (hd : Separate d E) (C : Corruptions n)
    (Z : Global.Tester (wide d E) (inner x (join m y a)) C) :
    Global.Tester d (inner y a) C :=
  fun k => Live.context (hd k) (ρ.prog k) C (Z k)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
