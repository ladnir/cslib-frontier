/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
public import CslibFrontier.Crypto.Negligible.Dyadic
public import CslibFrontier.Crypto.Game

/-! # Quantum tests of classical samples with classical advice

The sample is drawn once. A deterministic polynomial-time function of its encoding
and advice prepares the word returned by every read. The tester starts in the
all-zero state and runs a single strict oracle-PPT program. Both its ordinary
input and the preprocessing advice may be arbitrary polynomial-length strings,
fixed independently of the sample. No oracle for either distribution is supplied.

This definition uses the quantum UC word-machine model. On every well-formed
input the preprocessing equation must hold for every request, including requests
made after earlier observations. Thus reading repeatedly gives no fresh samples.
The time bound covers classical preprocessing and the reader's entire computation.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM

/-- A classical read-only input to a uniform quantum test. All requests give
the same classical word. No wires cross the input port. -/
def readOnlyInput {ι Y : Type} (y : Y) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (fun _ : ι => Empty) (fun _ => Y) where
  State := Y
  init := pure y
  handle := fun _ s => pure (s, s)

/-- Run a test on a fixed sample. Its auxiliary input is independent of that sample. -/
def readOnlyTest {ι Y : Type}
    (D : QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y))
    (k : ℕ) (z : List Bool) (y : Y) : Game :=
  (readOnlyInput y).run (D k z) (D.init k z)

/-- One uniform classical algorithm computes the reply word for every request.
The advice is measured in its specified encoding. -/
def HasPolyTimeView {X Y : ℕ → Type} {ι : Type} (enc : ∀ k, X k → List Bool)
    (port : DepWordInterface (fun k (_ : ι) => Y k)) (view : ∀ k, X k → Y k) : Prop :=
  ∃ (A : Type) (code : A ↪ List Bool) (a : ℕ → A)
    (f : ℕ × A × List Bool → List Bool),
    PolynomiallyBounded (fun k => (code (a k)).length) ∧
    ComputableInPolyTime f (encProd encUnary (encProd code encBits)) encBits ∧
    ∀ k i x, port.reply k i (view k x) = f (k, a k, enc k x)

/-- Quantum indistinguishability of a single classical sample with polynomial
classical advice. The reader has the same efficiency requirement as an environment
in computational quantum UC. The encoding is part of the problem statement. -/
def NonuniformQuantumIndistinguishable {X : ℕ → Type} (enc : ∀ k, X k → List Bool)
    (p q : ∀ k, PMF (X k)) : Prop :=
  ∀ {ι : Type} {Y : ℕ → Type} (port : DepWordInterface (fun k (_ : ι) => Y k))
    (lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0)
    (D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)),
    (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend →
    ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
    ∀ view : ∀ k, X k → Y k, HasPolyTimeView enc port view →
    Negligible fun k =>
      Game.advantage ((p k).bind fun x => readOnlyTest (D k) k (z k) (view k x))
        ((q k).bind fun x => readOnlyTest (D k) k (z k) (view k x))

end Cslib.Crypto
