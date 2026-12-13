/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link

/-! # Uniform word presentations of security-dependent quantum UC ports

Typed queries, replies and lending can depend on the security parameter.
One fixed finite alphabet identifies the word channels for the uniform
interpreter. Each fiber uses the same word semantics as the native library.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

namespace Quantum

open Cslib.Quantum Cslib.Probability

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LE E : (κ : ℕ) → ιE κ → Type}

/-- An environment with security-dependent reply and wire types. -/
structure DepQEnvironmentOn {ι : ℕ → Type}
    (L S : (κ : ℕ) → ι κ → Type) : Type 1 where
  Reg : ℕ → Type
  [wires : ∀ κ, Wires (Reg κ)]
  init : (κ : ℕ) → List Bool → DeviceState (Wires.card (Reg κ)) Unit Unit
  prog : (κ : ℕ) → List Bool → ProbOracleComp (QPorts (Reg κ) (L κ) (S κ)) Bool

attribute [instance] DepQEnvironmentOn.wires

instance {ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type} :
    CoeFun (DepQEnvironmentOn L S)
      (fun Z => (κ : ℕ) → List Bool → ProbOracleComp (QPorts (Z.Reg κ) (L κ) (S κ)) Bool) :=
  ⟨DepQEnvironmentOn.prog⟩

namespace DepQEnvironmentOn

variable {ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type}

/-- Take the diagonal of a family with security-dependent typed interfaces.
This construction imposes no computational assumption on the input family. -/
abbrev diagonal {LL : (κ : ℕ) → ℕ → ι κ → Type}
    (Z : ∀ κ, QEnvironmentOn (LL κ) (S κ)) :
    DepQEnvironmentOn (fun κ => LL κ κ) S where
  Reg κ := (Z κ).Reg κ
  init κ := (Z κ).init κ
  prog κ := Z κ κ

abbrev ofFixed {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}
    (Z : QEnvironmentOn L S) : DepQEnvironmentOn L (fun _ => S) where
  Reg := Z.Reg
  init := Z.init
  prog := Z.prog

/-- One strict oracle-PPT interpreter runs all lowered environment programs. -/
def IsQPT (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S) {cardS : ∀ κ, ι κ → ℕ}
    (lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)) : Prop :=
  ∃ own : ∀ κ, WirePos (Z.Reg κ),
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool (fun e =>
      qLowerWith (iS.atParam e.secParam) (lendS e.secParam) (own e.secParam)
        e.replyBound (Z e.secParam e.aux)) ∧
    (∀ κ z, OracleComp.QueriesSatisfy IsElementaryReq (Z κ z)) ∧
    ∀ κ z, Z.init κ z = basis fun _ => false

/-- Link against the machine at the same security parameter, using the
native hosted machine and adjoining its fresh zero register. -/
def link [∀ κ, Wires (O κ)] (Z : DepQEnvironmentOn LE E)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ))
    (C : Finset (Fin n)) : DepQEnvironmentOn LI I where
  Reg κ := Z.Reg κ ⊕ O κ
  init κ z := zeroExtend (Z.init κ z) (Wires.card (O κ))
  prog κ z := ((M κ C).host (Z.Reg κ)).link (Z κ z)

end DepQEnvironmentOn

/-- Convert a fixed-interface certificate without changing its word programs. -/
def QPTCertificate.toDep {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E}
    {iI : WordInterface I} {iE : WordInterface E} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} {cardE : ℕ → ιE → ℕ}
    {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)} (c : QPTCertificate M iI iE lendI lendE) :
    DepQPTCertificate (I := fun _ => I) (E := fun _ => E) M
      (DepWordInterface.const iI) (DepWordInterface.const iE) lendI lendE := c

section Certificates
variable {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
  {LI : ℕ → ιI → Type} {LE : ℕ → ιE → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E}
  {iI : WordInterface I} {iE : WordInterface E} {ci : ℕ → ιI → ℕ} {ce : ℕ → ιE → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {le : ∀ κ i, LE κ i ≃ Fin (ce κ i)}

/-- Read a certificate on constant ports in the fixed-interface API. -/
def QPTCertificate.ofDep
    (c : DepQPTCertificate (I := fun _ => I) (E := fun _ => E) M
      (DepWordInterface.const iI) (DepWordInterface.const iE) li le) :
    QPTCertificate M iI iE li le := c

/-- The uniform machine predicate specializes to the fixed-port predicate. -/
theorem QMachine.isDepQPTFamily_const_iff :
    QMachine.IsDepQPTFamily (I := fun _ => I) (E := fun _ => E) M
      (DepWordInterface.const iI) (DepWordInterface.const iE) li le ↔
      QMachine.IsQPTFamily M iI iE li le :=
  Iff.rfl

end Certificates

section
variable {ιS : ℕ → Type} {L S : (κ : ℕ) → ιS κ → Type} {cardI : (κ : ℕ) → ιI κ → ℕ}

/-- A single polynomial bound on the encoded replies of the whole dependent family. -/
def QMachine.IsDepReplyBounded
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ))
    (iI : DepWordInterface I) (iS : DepWordInterface S)
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) : Prop :=
  ∃ bound : PPTParam n → ℕ,
    PolyBounded (fun p => (encPPTParam n p).length) bound ∧
    ∀ (p : PPTParam n) (q : ιS p.secParam) (pos : WirePos (O p.secParam ⊕ L p.secParam q))
      (s : (M p.secParam p.corrupted).State),
      ∀ x ∈ OracleComp.support
          (qLowerWith (iI.atParam p.secParam) (lendI p.secParam) pos p.replyBound
            (((M p.secParam p.corrupted).handle q).run s)),
        (iS.reply p.secParam q x.1).length ≤ bound p

end

end Quantum
end Cslib.Crypto.Protocols.UC
end
