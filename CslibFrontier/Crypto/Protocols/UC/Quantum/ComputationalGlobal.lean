/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceOutput

/-!
# Computational quantum UC with authenticated global access

The classical reservation and owner determine which origins a caller can use.
The word programs certify the stamped machines, including generation of the
authenticated requests. A tester can start with arbitrary polynomial-width
quantum advice depending on the classical auxiliary word and fresh zero work wires.
All other private registers start at zero.

The witness chooses the simulator before the environment and static corruption
set. It carries admitted tests to the target profile. The definition uses the
ordinary global execution and does not assume a composition theorem.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open Cslib.Crypto.Protocols.UC.GlobalPort

/-- Public setup interface and static deployment. The setup sees the authenticated
origin on a classical port, regardless of the contents of the borrowed register. -/
structure Deployment (n : ℕ) where
  position : ℕ → Type
  held : ∀ k, Set (position k)
  owner : ∀ k, position k → Option (Fin n)
  query : ℕ → Type
  reply : (k : ℕ) → query k → Type
  lend : (k : ℕ) → ℕ → query k → Type
  port : Presentation (fun k => Stamped (position k) (lend k k))
    (fun k => Stamped (position k) (reply k))

variable {n : ℕ} (d : Deployment n) (B : Boundary n) (N : Network)

/-- A common underlying resource, sampled once per execution. -/
abbrev Setup := ∀ k, QGlobalSetup (fun j => Stamped (d.position k) (d.lend k j))
    (Stamped (d.position k) (d.reply k))

/-- A protocol family can only select positions in its reservation. -/
structure Family where
  reg : ℕ → ℕ → Type
  [wires : ∀ k j, Wires (reg k j)]
  protocol : ∀ k, QGlobalProtocol n (B.input k) (B.output k) (N.query k) (N.reply k)
    (fun j => Inside (d.held k) (d.lend k j)) (Inside (d.held k) (d.reply k))
    (reg k) (B.partyLend k) (N.lend k)

attribute [instance] Family.wires

/-- The adversary may call the global setup without waiting for the protocol. -/
abbrev Adversary := ∀ k, Quantum.GlobalPort.ScopedAdv n (d.held k) (d.owner k)
  (B.input k) (B.output k) (N.query k) (N.reply k) (B.query k) (B.reply k)
  (d.lend k) (d.reply k) (B.partyLend k) (N.lend k) (B.controlLend k)

/-- Outside positions include controllers of all disjoint sessions. -/
abbrev Tester (C : Corruptions n) := ∀ k,
  QGlobalEnvironment n (B.input k) (B.output k) (B.query k) (B.reply k)
    (fun j => Inside (outside (d.held k) (d.owner k) C) (d.lend k j))
    (Inside (outside (d.held k) (d.owner k) C) (d.reply k))
    (B.partyLend k) (B.controlLend k)

/-- Additional restrictions can account for calls or reachable replies. -/
structure Profile where
  network : RoutedPort B N
  adversary : Adversary d B N → Prop
  tester : Adversary d B N → ∀ C, Tester d B C → Prop

variable {d B N} {N' N'' : Network}

/-- Admit every certified participant, with no additional budget predicates. -/
def Profile.all (w : RoutedPort B N) : Profile d B N where
  network := w
  adversary _ := True
  tester _ _ _ := True

/-- Certify one uniform interpreter across every parameter and corruption set.
The interpreter pays for the full stamped query and all local computation. -/
def Profile.Eligible (p : Profile d B N) (A : Adversary d B N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => (Quantum.GlobalPort.routeAccess (A k)) k C)
    (p.network.words.sum d.port.words) B.control.words
    (lendSum p.network.lend d.port.lend) B.control.lend ∧ p.adversary A

/-- A tester with polynomially bounded wire positions admits arbitrary initial
states on the entire register. -/
def FullRegisterTester {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
    (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    {cardS : ∀ k, ι k → ℕ} (lendS : ∀ k s, L k s ≃ Fin (cardS k s)) : Prop :=
  ∃ own : ∀ k, WirePos (Z.Reg k),
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool (fun e =>
      qLowerWith (iS.atParam e.secParam) (lendS e.secParam) (own e.secParam)
        e.replyBound (Z e.secParam e.aux)) ∧
    (∀ k z, OracleComp.QueriesSatisfy IsElementaryReq (Z k z)) ∧
    ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧ ∀ k v, own k v < size k

/-- One uniform program and wire placement work for every auxiliary word. The advice
has a common polynomial width independent of that word. Additional work wires start
at zero, as witnessed by `Placed`. They may be used by an absorbed machine. -/
def UniformTester {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
    (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    {cardS : ∀ k, ι k → ℕ} (lendS : ∀ k s, L k s ≃ Fin (cardS k s)) : Prop :=
  ∃ own : ∀ k, WirePos (Z.Reg k),
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool (fun e =>
      qLowerWith (iS.atParam e.secParam) (lendS e.secParam) (own e.secParam)
        e.replyBound (Z e.secParam e.aux)) ∧
    (∀ k z, OracleComp.QueriesSatisfy IsElementaryReq (Z k z)) ∧
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ ∀ z : ℕ → List Bool,
      ∃ a : QuantumAdvice, a.width = width ∧ ∀ k, a.Placed k (own k) (Z.init k (z k))

/-- Every tester on a polynomially bounded register remains admissible. -/
theorem FullRegisterTester.uniform {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
    {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
    {cardS : ∀ k, ι k → ℕ} {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}
    (h : FullRegisterTester Z iS lendS) : UniformTester Z iS lendS := by
  obtain ⟨own, hp, helem, size, hpoly, hsize⟩ := h
  exact ⟨own, hp, helem, size, hpoly, Z.exists_placed own size hpoly hsize⟩

/-- A single advice state per parameter also works for testers that ignore the
auxiliary word when preparing their register. Fresh work wires may be present. -/
theorem UniformTester.of_advice {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
    {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
    {cardS : ∀ k, ι k → ℕ} {lendS : ∀ k s, L k s ≃ Fin (cardS k s)} {a : QuantumAdvice}
    (h : Z.IsQPTWithAdvice iS lendS a) : UniformTester Z iS lendS := by
  obtain ⟨own, hp, helem, hi⟩ := h
  exact ⟨own, hp, helem, a.width, a.poly, fun z => ⟨a, rfl, fun k => hi k (z k)⟩⟩

/-- Fixing any auxiliary input family yields one advice state per parameter,
without a state preparation algorithm. The challenge is drawn separately. -/
theorem UniformTester.specialize {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
    {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
    {cardS : ∀ k, ι k → ℕ} {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}
    (h : UniformTester Z iS lendS) (z : ℕ → List Bool) :
    ∃ advice : QuantumAdvice,
      ({ Z with init := fun k _ => Z.init k (z k) } : DepQEnvironmentOn L S).IsQPTWithAdvice
        iS lendS advice := by
  obtain ⟨own, hp, helem, _, _, hinit⟩ := h
  obtain ⟨a, _, ha⟩ := hinit z
  exact ⟨a, own, hp, helem, fun k _ => ha k⟩

/-- The diagonal program including the authenticated origin of each setup request. -/
abbrev Tester.stamped {C : Corruptions n} (Z : Tester d B C) :=
  DepQEnvironmentOn.diagonal (fun k =>
    Quantum.GlobalPort.bindEnv (LG := d.lend k) (B := d.reply k)
      (outside (d.held k) (d.owner k) C) (Z k))

/-- Check the environment on the same three interfaces in both executions. -/
def Profile.Tests (p : Profile d B N) (A : Adversary d B N) (C : Corruptions n)
    (Z : Tester d B C) : Prop :=
  UniformTester (Tester.stamped Z)
    ((B.party.words.sum B.control.words).sum d.port.words)
    (lendSum (lendSum B.party.lend B.control.lend) d.port.lend) ∧ p.tester A C Z

/-- Admission for a test whose entire register can be replaced by advice. -/
def Profile.FullTests (p : Profile d B N) (A : Adversary d B N) (C : Corruptions n)
    (Z : Tester d B C) : Prop :=
  FullRegisterTester (Tester.stamped Z)
    ((B.party.words.sum B.control.words).sum d.port.words)
    (lendSum (lendSum B.party.lend B.control.lend) d.port.lend) ∧ p.tester A C Z

/-- Full-register admission implies ordinary admission with the same profile. -/
theorem Profile.FullTests.tests {p : Profile d B N} {A : Adversary d B N}
    {C : Corruptions n} {Z : Tester d B C} (h : p.FullTests A C Z) :
    p.Tests A C Z := ⟨h.1.uniform, h.2⟩

/-- The environment's observable output bit, with a single shared setup. -/
def run (G : Setup d) (X : Family d B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) : Run :=
  fun k z => Quantum.GlobalPort.exec (G k) (X.protocol k) (A k) C (Z k) k z

/-- The chosen simulator must work for every admitted environment with its original
quantum input. The classical word family is quantified in AdviceClose. -/
structure Witness (G : Setup d) (p : Profile d B N) (t : Profile d B N')
    (X : Family d B N) (F : Family d B N') (A : Adversary d B N)
    (S : Adversary d B N') : Prop where
  eligible : t.Eligible S
  carry : ∀ C Z, p.Tests A C Z → t.Tests S C Z
  close : ∀ C Z, p.Tests A C Z → AdviceClose (run G X A C Z) (run G F S C Z)

/-- Computational emulation with authenticated global access and quantum advice. -/
def EmulatesOn (G : Setup d) (p : Profile d B N) (t : Profile d B N')
    (X : Family d B N) (F : Family d B N') : Prop :=
  ∀ A, p.Eligible A → ∃ S, Witness G p t X F A S

/-- Transitivity keeps the deployment and resource fixed. Admission of the middle
test is supplied by the first witness. -/
theorem EmulatesOn.trans {G : Setup d} {p : Profile d B N} {t : Profile d B N'}
    {u : Profile d B N''} {X : Family d B N} {F : Family d B N'} {Y : Family d B N''}
    (h : EmulatesOn G p t X F) (g : EmulatesOn G t u F Y) : EmulatesOn G p u X Y := by
  intro A ha
  obtain ⟨S, hs⟩ := h A ha
  obtain ⟨T, ht⟩ := g S hs.eligible
  refine ⟨T, ht.eligible, fun C Z hz => ht.carry C Z (hs.carry C Z hz), ?_⟩
  intro C Z hz z hlen
  exact negligible_of_le ((hs.close C Z hz z hlen).add
    (ht.close C Z (hs.carry C Z hz) z hlen)) fun k =>
      Game.advantage_triangle _ (run G F S C Z k (z k)) _

open Filter
open scoped NNReal

/-- Fix the input of the instance at index `k`. At execution only the diagonal
entry is used. Full-register admission permits every density operator on those wires. -/
abbrev Tester.Initial {C : Corruptions n} (Z : Tester d B C) (k : ℕ) :=
  ∀ j, DeviceState (Wires.card ((Z k).Reg j)) Unit Unit

/-- Observe the same program on a specified initial state. -/
def observe (G : Setup d) (X : Family d B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) (k : ℕ) (ρ : Tester.Initial Z k) (z : List Bool) :
    Game :=
  Quantum.GlobalPort.exec (G k) (X.protocol k) (A k) C
    { Z k with init := fun j _ => ρ j } k z

/-- On a polynomially bounded register, fix any polynomial input length bound. One
threshold works for all words and all density operators, even those chosen as a function
of the word. With extra work wires, only the advice can be replaced arbitrarily. -/
theorem Witness.uniform {G : Setup d} {w : RoutedPort B N} {t : Profile d B N'}
    {X : Family d B N} {F : Family d B N'} {A : Adversary d B N} {S : Adversary d B N'}
    (h : Witness G (Profile.all w) t X F A S) (C : Corruptions n) (Z : Tester d B C)
    (hz : (Profile.all w).FullTests A C Z) (c d' p : ℕ) :
    ∀ᶠ k in atTop, ∀ z : List Bool, z.length ≤ c * (k + 1) ^ d' →
      ∀ ρ : Tester.Initial Z k, Game.advantage (observe G X A C Z k ρ z)
        (observe G F S C Z k ρ z) ≤ 1 / (k : ℝ≥0) ^ p := by
  classical
  let good (k : ℕ) (z : List Bool) (ρ : Tester.Initial Z k) :=
    Game.advantage (observe G X A C Z k ρ z) (observe G F S C Z k ρ z) ≤ 1 / (k : ℝ≥0) ^ p
  have pick (k : ℕ) : ∃ z : List Bool, ∃ ρ : Tester.Initial Z k,
      z.length ≤ c * (k + 1) ^ d' ∧ (good k z ρ →
        ∀ y : List Bool, y.length ≤ c * (k + 1) ^ d' → ∀ σ, good k y σ) := by
    by_cases hall : ∀ y : List Bool, y.length ≤ c * (k + 1) ^ d' → ∀ σ, good k y σ
    · exact ⟨[], fun j => (Z k).init j [], Nat.zero_le _, fun _ => hall⟩
    · push Not at hall
      obtain ⟨y, hy, σ, hσ⟩ := hall
      exact ⟨y, σ, hy, fun hg => (hσ hg).elim⟩
  choose z ρ hlen hgood using pick
  let Z' : Tester d B C := fun k => { Z k with init := fun j _ => ρ k j }
  have close := h.close C Z' (Profile.FullTests.tests ⟨hz.1, trivial⟩) z
    (PolynomiallyBounded.of_forall_le c d' hlen)
  exact (negligible_iff_eventually_le_inv_pow.mp close p).mono hgood

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
