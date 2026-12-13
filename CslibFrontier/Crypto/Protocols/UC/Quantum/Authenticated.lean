/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated

/-!
# Authenticated global calls in quantum UC

The same classical position sets govern both classical and quantum calls. The execution
installs the permitted origin on a direct call while retaining its exact wire embedding.
Neither the quantum data nor any address held on these wires participates in authorization.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q J V : Type} {B L : Q → Type} {R K : J → Type}
  {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}

/-- Stamp one import. Operations on private wires and calls to the local API are unchanged. -/
def stamp (P : Set (Caller I)) :
    (q : QOp V ⊕ (Σ i : J ⊕ (P × Q), Sum.elim K (Inside P L) i ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim K (Stamped I L)) (R ⊕ₒ Stamped I B))
        ((QPorts V (Sum.elim K (Inside P L)) (R ⊕ₒ Inside P B)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K (Stamped I L)) (R ⊕ₒ Stamped I B)) (.inl op)
  | .inr ⟨.inl j, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K (Stamped I L)) (R ⊕ₒ Stamped I B)) (.inr ⟨.inl j, e⟩)
  | .inr ⟨.inr r, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K (Stamped I L)) (R ⊕ₒ Stamped I B))
      (.inr ⟨.inr (install P r), e⟩)

/-- Direct setup calls have a permitted origin for every continuation of the caller,
including continuations after arbitrary replies. -/
theorem stamp_scoped {α : Type} (P : Set (Caller I))
    (x : ProbOracleComp (QPorts V (Sum.elim K (Inside P L)) (R ⊕ₒ Inside P B)) α) :
    ProbOracleComp.QueriesSatisfy (fun q => match q with
      | .inr ⟨.inr r, _⟩ => r.1 ∈ P
      | _ => True)
      (ProbOracleComp.simulate (stamp (R := R) (B := B) (K := K) (L := L) P) x) := by
  apply ProbOracleComp.queriesSatisfy_simulate
  rintro (op | ⟨j | r, e⟩)
  · exact ProbOracleComp.QueriesSatisfy.query trivial
  · exact ProbOracleComp.QueriesSatisfy.query trivial
  · exact ProbOracleComp.QueriesSatisfy.query r.1.property

/-- Install a reserved position of the protocol. -/
def component (D : Set I) :
    (q : QOp V ⊕ (Σ i : D × Q, Inside D L i ↪ V)) →
      ProbOracleComp (QPorts V (Stamped I L) (Stamped I B)) ((QPorts V (Inside D L) (Inside D B)) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Stamped I L) (Stamped I B)) (.inl op)
  | .inr ⟨r, e⟩ => ProbOracleComp.query (spec := QPorts V (Stamped I L) (Stamped I B))
      (.inr ⟨inside D r, e⟩)

variable {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- The protocol can originate calls only at positions in its reservation. -/
def bindTarget (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B)
    O LP LN) : QGlobalProtocol n In Out NQ NR (fun k => Stamped I (LG k)) (Stamped I B) O LP LN :=
  fun k C => {
    State := (π k C).State
    init := (π k C).init
    handle q s := ProbOracleComp.simulate (component (B := B) (L := LG k) D)
      (((π k C).handle q).run s) }

/-- A single register family and a handler for each static corruption set.
The subnet available to the handler is fixed by the same set as the corruption router. -/
structure ScopedAdv (n : ℕ) (D : Set I) (owner : I → Option (Fin n)) (In Out NQ NR AQ AR : Type)
    (LG : ℕ → Q → Type) (B : Q → Type) (LP : ℕ → Fin n × In → Type)
    (LN : ℕ → NQ → Type) (LA : ℕ → AQ → Type) where
  Reg : ℕ → Type
  [wires : ∀ k, Wires (Reg k)]
  machine : (k : ℕ) → (C : Finset (Fin n)) →
    QMachine (Reg k) (Sum.elim (Sum.elim (LP k) (LN k)) (Inside (access D owner C) (LG k)))
      (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Inside (access D owner C) B)
      (LA k) (netSpec AQ AR)

attribute [instance] ScopedAdv.wires

/-- Use the same direct setup interface in the real and ideal executions. -/
def routeAccess (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA) :
    QGlobalExecAdversary n In Out NQ NR AQ AR (fun k => Stamped I (LG k)) (Stamped I B)
      LP LN LA where
  Reg := A.Reg
  machine k C := {
    State := (A.machine k C).State
    init := (A.machine k C).init
    handle q s := ProbOracleComp.simulate
      (stamp (R := netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (B := B)
        (K := Sum.elim (LP k) (LN k)) (L := LG k) (access D owner C))
      (((A.machine k C).handle q).run s) }

/-- Bind the environment separately. It can invoke other controllers even before the
target protocol's first activation. -/
def bindEnv (P : Set (Caller I)) (Z : QGlobalEnvironment n In Out AQ AR
    (fun k => Inside P (LG k)) (Inside P B) LP LA) :
    QGlobalEnvironment n In Out AQ AR (fun k => Stamped I (LG k)) (Stamped I B) LP LA where
  Reg := Z.Reg
  init := Z.init
  prog k z := ProbOracleComp.simulate
    (stamp (R := execSpec n In Out AQ AR) (B := B)
      (K := Sum.elim (LP k) (LA k)) (L := LG k) P) (Z k z)

/-- The native global experiment with authenticated access. -/
noncomputable def exec [∀ k, Wires (O k)]
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B) O LP LN)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA) (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun k => Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B) LP LA)
    (k : ℕ) (z : List Bool) : PMF Bool :=
  qgExec G (bindTarget (LG := LG) (B := B) (D := D) π) (routeAccess A) C
    (bindEnv (LG := LG) (B := B) (outside D owner C) Z) k z

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
