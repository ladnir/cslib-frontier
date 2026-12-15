/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Laws
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# SPIKE: quantum UC with a global non-programmable setup

Design spike for option (B): the setup `G : ℕ → QFunctionality Ih LG QG` is reached by the honest
parties (classical port `Ih`), by the adversary (quantum port `QG`) and, through the generalized
`front`, by the environment (the same quantum port). There is one `front`, one `world` and one
`qexec` (in `Execution.lean`); this file defines no execution. A local environment is a
`QEnvironment` at the empty port, entered as `Z.lift`.

## Main definitions

* `QFunctionality.withClassicalPort`: classical queries of `G` as quantum queries lending no wires.
* `GlobalExecAdversary.toQ`, `GlobalEnvironment.toQ`: classical global actors as quantum ones.
* `qgadvantage`, `QGEmulatesWithin`, `QGRealizesWithin`, `QGEmulatesWithin.Classical`.

## Main results

* `QEnvironment.PolyBounded.lift`, `QGEmulatesWithin.mono`, `QGEmulatesWithin.qemulatesWithin`
  (the sanity lemma), `QGEmulatesWithin.refl`, `QGEmulatesWithin.trans`: proved.
* `QexecGlobalClassical`: the classical reduction against `GlobalExec`, stated; its proof is
  `sorry`. `QGEmulatesWithin.classical_iff_of` derives the notion-level reduction from it.
* `nonProgrammable_witness`: a simulator that programs `G` is caught; `sorry`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

/-! ### Classical access to the setup -/

section ClassicalPort

variable {ιh ιG : Type} {Ih : ιh → Type} {LG QG : ιG → Type}

/-- `G` with its classical port added to its quantum port: a call `⟨.inr c, e⟩` lends no wires
(`e : Empty ↪ W`) and runs `onClassical c`. Classical actors reach `G` this way, so `QAdversary`
needs no classical import. -/
def QFunctionality.withClassicalPort (G : QFunctionality Ih LG QG) :
    QFunctionality Ih (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih) where
  State := G.State
  init := G.init
  onClassical := G.onClassical
  onQuantum
    | .inl g => G.onQuantum g
    | .inr c => fun s => ProbOracleComp.sample ((G.onClassical c).run s)

end ClassicalPort

/-! ### Classical global actors as quantum ones -/

section Lifts

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
  {LG QG : ιG → Type} {kE wA wZ : ℕ → ℕ}

/-- How a classical global adversary's call is made by a quantum one: network calls pass, a call
`c` of the setup is the quantum call `⟨.inr c, ∅⟩`. -/
def gAdvCall {W NQ NR : Type} :
    (q : NQ ⊕ ιh) →
      ProbOracleComp (QPorts W (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih) ⊕ₒ
        netSpec NQ NR) ((netSpec NQ NR ⊕ₒ Ih) q)
  | .inl q => ProbOracleComp.query
      (spec := QPorts W (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih) ⊕ₒ netSpec NQ NR)
      (.inr q)
  | .inr c => ProbOracleComp.query
      (spec := QPorts W (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih) ⊕ₒ netSpec NQ NR)
      (.inl (.inr ⟨.inr c, (Function.Embedding.ofIsEmpty : Empty ↪ W)⟩))

/-- A classical global adversary (`gExecMachine`'s `GlobalExecAdversary`) as a quantum one that
never touches a wire, reaching `G` through `withClassicalPort`. -/
def GlobalExecAdversary.toQ (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR Ih) :
    QAdversary n In Out NetQ NetR AdvQ AdvR kE wA (Sum.elim LG (fun _ : ιh => Empty))
      (Sum.elim QG Ih) :=
  fun κ C =>
    { State := (A κ C).State
      init := (A κ C).init
      handle q s := ProbOracleComp.simulate gAdvCall (((A κ C).handle q).run s) }

/-- How a classical global environment's call is made by a quantum one that lends no wires. -/
def gEnvCall {W : Type} :
    (q : ((Fin n × In) ⊕ AdvQ) ⊕ ιh) →
      ProbOracleComp (qexecSpec n In Out AdvQ AdvR W (Fin 0) (Sum.elim LG (fun _ : ιh => Empty))
        (Sum.elim QG Ih)) ((execSpec n In Out AdvQ AdvR ⊕ₒ Ih) q)
  | .inl (.inl p) => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0)
      (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih)) (.inr (.inl p))
  | .inl (.inr a) => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0)
      (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih))
      (.inr (.inr ⟨a, Function.Embedding.ofIsEmpty⟩))
  | .inr c => ProbOracleComp.query (spec := qexecSpec n In Out AdvQ AdvR W (Fin 0)
      (Sum.elim LG (fun _ : ιh => Empty)) (Sum.elim QG Ih))
      (.inl (.inr ⟨.inr c, (Function.Embedding.ofIsEmpty : Empty ↪ W)⟩))

/-- A classical global environment as a quantum one that never touches a wire. -/
def GlobalEnvironment.toQ (Z : GlobalEnvironment n In Out AdvQ AdvR Ih) :
    QEnvironment n In Out AdvQ AdvR (fun _ => 0) wZ (Sum.elim LG (fun _ : ιh => Empty))
      (Sum.elim QG Ih) :=
  fun κ z => ProbOracleComp.simulate gEnvCall (Z κ z)

/-- Lifting a local environment keeps its budget. -/
theorem QEnvironment.PolyBounded.lift {LE QE : Empty → Type}
    {Z : QEnvironment n In Out AdvQ AdvR kE wZ LE QE} {p : Polynomial ℕ} (h : Z.PolyBounded p) :
    (Z.lift (LG := LG) (QG := QG)).PolyBounded p := fun κ z =>
  ProbOracleComp.IsQueryBounded.simulate
    (fun q => by
      rcases q with (op | ⟨g, _⟩) | c
      · exact ProbOracleComp.IsQueryBounded.query _
      · exact g.elim
      · exact ProbOracleComp.IsQueryBounded.query _)
    (h κ z)

end Lifts

/-! ### The global notion -/

section Notion

variable {n : ℕ} {In Out AdvQ AdvR : Type} {kE wA wZ : ℕ → ℕ}
  {NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type} {ιh ιG : Type} {Ih : ιh → Type}
  {LG QG : ιG → Type}

/-- The environment's advantage between `(π, A)` and `(φ, S)`, both with the one setup `G`, which
the environment also calls. -/
noncomputable def qgadvantage (G : ℕ → QFunctionality Ih LG QG)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG QG) (m : ℕ → ℕ)
    (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG QG)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG) (κ : ℕ)
    (z : List Bool) {Ref : Type} [Fintype Ref] [DecidableEq Ref] (ρ : QInit (wZ κ) (wA κ) Ref) :
    ℝ≥0 :=
  Game.advantage (qexec π G A C Z κ z ρ) (qexec φ G S C Z κ z (ρ.padAdv (m κ)))

/-- Concrete quantum UC emulation with a global non-programmable setup `G`, shaped like
`QEmulatesWithin` and `GEmulatesWithin`: one `G` on both sides, called by the protocol, the
adversary or simulator, and the environment. The simulator reaches `G` only through its own
quantum port, so it cannot change `G`'s answers to the environment or the parties. -/
def QGEmulatesWithin (G : ℕ → QFunctionality Ih LG QG)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (kE wA : ℕ → ℕ)
    (A : QAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR kE wA LG QG) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (m : ℕ → ℕ) (S : QAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR kE (fun κ => wA κ + m κ) LG QG)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (wZ : ℕ → ℕ) (Z : QEnvironment n In Out AdvQ AdvR kE wZ LG QG)
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
          (ρ : QInit (wZ κ) (wA κ) Ref),
          qgadvantage G π φ A m S C Z κ z ρ ≤ ε pA pZ κ

/-- Quantum UC realization with a global setup: the ideal protocol ignores `Ih`. -/
abbrev QGRealizesWithin {NetQ NetR BackQ BackR : Type} (G : ℕ → QFunctionality Ih LG QG)
    (π : GlobalProtocol n In Out NetQ NetR Ih) (F : IdealFunctionality n In Out BackQ BackR)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  QGEmulatesWithin G π (F.toGlobalProtocol (GSpec := Ih)) g ε

/-- A larger error bound is still an error bound. -/
theorem QGEmulatesWithin.mono {G : ℕ → QFunctionality Ih LG QG}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih} {φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih}
    {g : Polynomial ℕ} {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : QGEmulatesWithin G π φ g ε) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    QGEmulatesWithin G π φ g ε' := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨m, S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR kE wA A pA hA
  exact ⟨m, S, pS, hS, hSg, fun C wZ Z pZ hZ κ z Ref _ _ ρ =>
    (hadv C wZ Z pZ hZ κ z Ref ρ).trans (hε pA pZ κ)⟩

/-- **Sanity lemma.** Global emulation with `G` gives local emulation with `G` on both sides: a
local environment is a global one that never calls `G`. -/
theorem QGEmulatesWithin.qemulatesWithin {G : ℕ → QFunctionality Ih LG QG}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih} {φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : QGEmulatesWithin G π φ g ε) : QEmulatesWithin π G φ G g ε := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨m, S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR kE wA A pA hA
  exact ⟨m, S, pS, hS, hSg, fun C wZ Z pZ hZ κ z Ref _ _ ρ =>
    hadv C wZ Z.lift pZ hZ.lift κ z Ref ρ⟩

open SecurityLaws in
/-- Reflexivity, as `QEmulatesWithin.refl`: the simulator `A.pad 0`. -/
theorem QGEmulatesWithin.refl (G : ℕ → QFunctionality Ih LG QG)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih) :
    QGEmulatesWithin G π π (2 * Polynomial.X + 1) (fun _ _ _ => 0) := by
  intro AdvQ AdvR kE wA A pA hA
  refine ⟨fun _ => 0, A.pad fun _ => 0, 2 * pA + 1, polyBounded_onWires hA _, fun κ => ?_, ?_⟩
  · simp only [eval_two_mul_add_one, Polynomial.eval_X]
    omega
  · intro C wZ Z pZ hZ κ z Ref _ _ ρ
    exact le_of_eq (by
      change Game.advantage _ _ = 0
      rw [qexec_pad π G A (fun _ => 0) C Z κ z ρ, Game.advantage_self])

open SecurityLaws in
/-- Transitivity, as `QEmulatesWithin.trans`, with one `G` throughout. -/
theorem QGEmulatesWithin.trans {G : ℕ → QFunctionality Ih LG QG}
    {π₁ : GlobalProtocol n In Out NetQ₁ NetR₁ Ih} {π₂ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih}
    {π₃ : GlobalProtocol n In Out NetQ₃ NetR₃ Ih}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : QGEmulatesWithin G π₁ π₂ g₁₂ ε₁₂) (h₂₃ : QGEmulatesWithin G π₂ π₃ g₂₃ ε₂₃)
    (hmono : ∀ p p' pZ κ, (∀ κ', p.eval κ' ≤ p'.eval κ') → ε₂₃ p pZ κ ≤ ε₂₃ p' pZ κ) :
    QGEmulatesWithin G π₁ π₃ ((2 * Polynomial.X + 1).comp (g₂₃.comp (Polynomial.X + g₁₂)))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR kE wA A pA hA
  obtain ⟨m₁, S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR kE wA A pA hA
  obtain ⟨m₂, S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ := h₂₃ AdvQ AdvR kE (fun κ => wA κ + m₁ κ) S₂ pS₂ hS₂
  have hw : ∀ κ, wA κ + m₁ κ + m₂ κ = wA κ + (m₁ κ + m₂ κ) := fun κ => Nat.add_assoc _ _ _
  refine ⟨fun κ => m₁ κ + m₂ κ, S₃.onWires fun κ => (finCongr (hw κ)).toEmbedding,
    2 * pS₃ + 1, polyBounded_onWires hS₃ _, simPolyBound_two_mul_add_one (hS₂g.trans hS₃g), ?_⟩
  intro C wZ Z pZ hZ κ z Ref _ _ ρ
  have hS : qexec π₃ G (S₃.onWires fun κ => (finCongr (hw κ)).toEmbedding) C Z κ z
      (ρ.padAdv (m₁ κ + m₂ κ)) = qexec π₃ G S₃ C Z κ z ((ρ.padAdv (m₁ κ)).padAdv (m₂ κ)) := by
    rw [qexec_onWires_finCongr qexec_onWires_refl π₃ G hw S₃ C Z κ z, reindex_padAdv_add]
  change Game.advantage _ _ ≤ ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ
  rw [hS]
  exact (Game.advantage_triangle _ (qexec π₂ G S₂ C Z κ z (ρ.padAdv (m₁ κ))) _).trans
    (add_le_add (hadv₁₂ C wZ Z pZ hZ κ z Ref ρ)
      ((hadv₂₃ C wZ Z pZ hZ κ z Ref (ρ.padAdv (m₁ κ))).trans
        (hmono _ _ pZ κ hS₂g.le_eval_comp)))

/-- `QGEmulatesWithin` with every participant classical and the trivial joint state. The actors
reach `G` through `withClassicalPort`. -/
def QGEmulatesWithin.Classical (G : ℕ → QFunctionality Ih LG QG)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR Ih)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR Ih) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AdvQ AdvR Ih) (pZ : Polynomial ℕ),
        Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
          qgadvantage (fun κ => (G κ).withClassicalPort) π φ
            (GlobalExecAdversary.toQ (kE := fun _ => 0) (wA := fun _ => 0) A) (fun _ => 0)
            (GlobalExecAdversary.toQ S) C (GlobalEnvironment.toQ (wZ := fun _ => 0) Z) κ z
            QInit.trivial ≤ ε pA pZ κ

end Notion

/-! ### The classical reduction -/

/-- Statement of the **classical reduction with a global setup**: classical global actors, reaching
`G` through `withClassicalPort`, recover `GlobalExec` of `G`'s classical port exactly, for every
joint initial state. `world` associates its state as `(A, (π, G))` and `gExecMachine` as
`((A, π), G)`; the statement compares output laws only, so it typechecks, and a proof intertwines
the two machines along `Equiv.prodAssoc`. -/
def QexecGlobalClassical : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιh ιG : Type} {Ih : ιh → Type}
    {LG QG : ιG → Type} {wZ wA : ℕ → ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : GlobalProtocol n In Out NetQ NetR Ih) (G : ℕ → QFunctionality Ih LG QG)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR Ih) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR Ih) (κ : ℕ) (z : List Bool)
    (ρ : QInit (wZ κ) (wA κ) Ref),
    qexec π (fun κ => (G κ).withClassicalPort)
        (GlobalExecAdversary.toQ (kE := fun _ => 0) (wA := wA) A) C
        (GlobalEnvironment.toQ (wZ := wZ) Z) κ z ρ =
      (GlobalExec (fun κ => (G κ).classical) π A C Z κ z).eval

/-- The classical reduction with a global setup. SPIKE: not proved. -/
theorem qexec_globalClassical : QexecGlobalClassical := by
  sorry

section ClassicalIff

variable {n : ℕ} {In Out AdvQ AdvR : Type} {NetQ₁ NetR₁ NetQ₂ NetR₂ : Type} {ιh ιG : Type}
  {Ih : ιh → Type} {LG QG : ιG → Type}

/-- For classical global actors and the trivial joint state, the quantum advantage is the
classical global one. -/
theorem qgadvantage_classical (hC : QexecGlobalClassical) (G : ℕ → QFunctionality Ih LG QG)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih) (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR Ih)
    (S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR Ih) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR Ih) (κ : ℕ) (z : List Bool) :
    qgadvantage (fun κ => (G κ).withClassicalPort) π φ
        (GlobalExecAdversary.toQ (kE := fun _ => 0) (wA := fun _ => 0) A) (fun _ => 0)
        (GlobalExecAdversary.toQ S) C (GlobalEnvironment.toQ (wZ := fun _ => 0) Z) κ z
        QInit.trivial =
      gAdvantage (fun κ => (G κ).classical) π φ A S C Z κ z := by
  have h1 := hC (wZ := fun _ => 0) (wA := fun _ => 0) π G A C Z κ z QInit.trivial
  have h2 := hC (wZ := fun _ => 0) (wA := fun _ => 0 + 0) φ G S C Z κ z (QInit.trivial.padAdv 0)
  unfold qgadvantage gAdvantage
  rw [← h1, ← h2]

/-- **Classical reduction at the level of the notion**, from `QexecGlobalClassical`. -/
theorem QGEmulatesWithin.classical_iff_of (hC : QexecGlobalClassical)
    (G : ℕ → QFunctionality Ih LG QG) (π : GlobalProtocol n In Out NetQ₁ NetR₁ Ih)
    (φ : GlobalProtocol n In Out NetQ₂ NetR₂ Ih) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    QGEmulatesWithin.Classical G π φ g ε ↔ GEmulatesWithin (fun κ => (G κ).classical) π φ g ε := by
  constructor
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qgadvantage_classical hC G π φ A S C Z κ z).symm.trans_le (hadv C Z pZ hZ κ z)⟩
  · intro h AdvQ AdvR A pA hA
    obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
    exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z =>
      (qgadvantage_classical hC G π φ A S C Z κ z).trans_le (hadv C Z pZ hZ κ z)⟩

end ClassicalIff

/-! ### Non-programmability witness

A deterministic setup holding the bit `true`, an idle protocol, an adversary that reads the bit
through its quantum port, a simulator that runs that adversary but answers its setup queries from
a programmed table (`false`), and an environment that compares the adversary's answer with its own
call to the setup. -/

namespace NonProgrammable

/-- Lent wires of `G` with its classical port. -/
abbrev WL : Empty ⊕ Unit → Type := Sum.elim emptyPort (fun _ : Unit => Empty)

/-- Replies of `G` with its classical port. -/
abbrev WQ : Empty ⊕ Unit → Type := Sum.elim emptyPort (fun _ : Unit => Bool)

/-- The setup: a fixed bit, readable on the classical port. -/
def bitSetup (b : Bool) : QFunctionality (fun _ : Unit => Bool) emptyPort emptyPort where
  State := Unit
  init := pure ()
  onClassical _ s := pure (b, s)
  onQuantum g := g.elim

/-- The setup that answers `true`, with its classical port. -/
abbrev G : ℕ → QFunctionality (fun _ : Unit => Bool) WL WQ :=
  fun _ => (bitSetup true).withClassicalPort

/-- An idle one-party functionality. -/
def idle : IdealFunctionality 1 Unit Unit Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ s := pure (none, s)
  onBackdoor _ s := pure ((), s)

/-- Its ideal protocol, ignoring `G`. -/
abbrev π : GlobalProtocol 1 Unit Unit Unit Unit (fun _ : Unit => Bool) :=
  idle.toGlobalProtocol

/-- The adversary's ports. -/
abbrev AdvPorts (W : Type) :=
  QPorts W WL WQ ⊕ₒ netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)

/-- The adversary: on each activation, reads the setup's bit and reports it. -/
def echo {wA : ℕ → ℕ} :
    QAdversary 1 Unit Unit Unit Unit Unit Bool (fun _ => 0) wA WL WQ :=
  fun κ _ =>
    { State := Unit
      init := pure ()
      handle _ s := (fun b => (b, s)) <$>
        ProbOracleComp.query (spec := AdvPorts (Fin (wA κ) ⊕ Fin 0))
          (.inl (.inr ⟨.inr (), (Function.Embedding.ofIsEmpty : Empty ↪ Fin (wA κ) ⊕ Fin 0)⟩)) }

/-- The programming simulator: it runs `echo` and answers its setup queries with `false`, from a
table of its own, instead of forwarding them to `G`. -/
def programmed : QAdversary 1 Unit Unit Unit Unit Unit Bool (fun _ => 0) (fun _ => 0 + 0) WL WQ :=
  QAdversary.withShim (echo (wA := fun _ => 0 + 0)) fun _ _ =>
    implementPorts (St := Unit) (pure ())
      (fun q => match q with
        | .inl g => g.elim
        | .inr _ => fun s => pure (false, s))
      (fun j s => (fun r => (r, s)) <$>
        ProbOracleComp.query
          (spec := QDevice (Fin (0 + 0) ⊕ Fin 0) ⊕ₒ
            netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)) (.inr j))

/-- The environment's ports. -/
abbrev EnvPorts := qexecSpec 1 Unit Unit Unit Bool (Fin 0) (Fin 0) WL WQ

/-- The environment: asks the adversary for the bit, reads the setup itself, and accepts when the
two agree. -/
def compare : QEnvironment 1 Unit Unit Unit Bool (fun _ => 0) (fun _ => 0) WL WQ := fun _ _ => do
  let a : Bool ← ProbOracleComp.query (spec := EnvPorts)
    (.inr (.inr ⟨(), Function.Embedding.ofIsEmpty⟩))
  let b : Bool ← ProbOracleComp.query (spec := EnvPorts)
    (.inl (.inr ⟨.inr (), (Function.Embedding.ofIsEmpty : Empty ↪ Fin 0)⟩))
  pure (a == b)

/-- **Non-programmability witness.** The environment tells the real execution (it accepts with
probability `1`) from the programming simulator (probability `0`). SPIKE: not proved. -/
theorem nonProgrammable_witness (κ : ℕ) :
    qgadvantage G π π (echo (wA := fun _ => 0)) (fun _ => 0) programmed ∅ compare κ []
      QInit.trivial = 1 := by
  sorry

end NonProgrammable

end Cslib.Crypto.Protocols.UC.Quantum
