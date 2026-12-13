/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Sampled
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls

/-!
# Computational emulation of quantum UC protocols

The execution is `qExec`. A boundary fixes the party and control ports in both games.
The network ports and private registers may differ. Port types may grow with the
security parameter, while the certificates use one word program for the family.

As in classical computational UC, a witness must admit the simulator at the target
and carry each admitted test through the replacement. Extra budgets belong to the
profiles. A call bound alone cannot certify polynomial time.

The default auxiliary input comes from a uniform strict-PPT sampler as in classical
computational UC. The stronger advice comparison permits arbitrary polynomial-length
classical words. Both profiles require a uniform QPT implementation of the tester with
a zero-initialized quantum register. Reachable reply caps for the two links of a closed
execution are handled separately in the execution module.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum DepWordInterface

/-- Encoding and wire order of a family of ports. -/
structure Presentation {ι : ℕ → Type} (L S : (k : ℕ) → ι k → Type) where
  words : DepWordInterface S
  card : ∀ k, ι k → ℕ
  lend : ∀ k q, L k q ≃ Fin (card k q)

/-- The environment-facing interface shared across replacements. -/
structure Boundary (n : ℕ) where
  input : ℕ → Type
  output : ℕ → Type
  query : ℕ → Type
  reply : ℕ → Type
  partyLend : (k : ℕ) → ℕ → Fin n × input k → Type
  controlLend : (k : ℕ) → ℕ → query k → Type
  party : Presentation (fun k => partyLend k k) (fun k => partySpec n (input k) (output k))
  control : Presentation (fun k => controlLend k k) (fun k => netSpec (query k) (reply k))

/-- A protocol's network port before routing corrupt parties. -/
structure Network where
  query : ℕ → Type
  reply : ℕ → Type
  lend : (k : ℕ) → ℕ → query k → Type

variable {n : ℕ} (B : Boundary n) (N : Network)

/-- A family of native adversaries with growing port types. -/
abbrev Adversary := ∀ k, QExecAdversary n (B.input k) (B.output k) (N.query k) (N.reply k)
  (B.query k) (B.reply k) (B.partyLend k) (N.lend k) (B.controlLend k)

/-- The same environment type is used on both sides of a witness. -/
abbrev Tester := ∀ k, QEnvironment n (B.input k) (B.output k) (B.query k) (B.reply k)
  (B.partyLend k) (B.controlLend k)

/-- Bundle the protocol's private register with the native protocol. -/
structure Family where
  reg : ℕ → ℕ → Type
  [wires : ∀ k j, Wires (reg k j)]
  protocol : ∀ k, QProtocol n (B.input k) (B.output k) (N.query k) (N.reply k)
    (reg k) (B.partyLend k) (N.lend k)

attribute [instance] Family.wires

/-- One static corruption set for the entire family, as in classical computational UC. -/
abbrev Corruptions (n : ℕ) := Finset (Fin n)

/-- Word channels for the routed port that a protocol exports to an adversary. -/
abbrev RoutedPort :=
  Presentation (fun k => Sum.elim (B.partyLend k k) (N.lend k k))
    (fun k => netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))

/-- The network presentation and additional restrictions on admitted participants. -/
structure Profile where
  network : RoutedPort B N
  adversary : Adversary B N → Prop
  tester : Adversary B N → Corruptions n → Tester B → Prop

variable {B N} {N' N'' : Network}

/-- Admit every uniformly strict-QPT adversary and tester on the given ports. -/
def Profile.all (network : RoutedPort B N) : Profile B N where
  network := network
  adversary _ := True
  tester _ _ _ := True

/-- Impose a condition on the interaction without changing adversary eligibility. -/
def Profile.andTester (p : Profile B N)
    (T : Adversary B N → Corruptions n → Tester B → Prop) : Profile B N :=
  { p with tester := fun A C Z => p.tester A C Z ∧ T A C Z }

/-- Polynomial length of exported replies under the chosen network encoding. -/
def Presentation.ReplyBounded (w : RoutedPort B N) (A : Adversary B N) : Prop :=
  QMachine.IsDepReplyBounded (fun k C => A k k C) w.words B.control.words w.lend

/-- Every request, including a device operation or sample, costs one call. -/
def Adversary.Calls (A : Adversary B N) (budget : Polynomial ℕ) : Prop :=
  ∀ k C, (A k k C).IsBounded (budget.eval k)

/-- Only imported calls contribute to this budget. Private computation is
subject to the separate QPT requirement in `Profile.Eligible`. -/
def Adversary.ImportedCalls (A : Adversary B N) (budget : Polynomial ℕ) : Prop :=
  ∀ k C, ImportedBound (A k k C) (budget.eval k)

/-- For each polynomial-length auxiliary input family, the tester makes at most
polynomially many calls on every execution path. -/
def Tester.PolyCalls (Z : Tester B) : Prop :=
  ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
    ∃ p : Polynomial ℕ, ∀ k, OracleComp.IsQueryBounded (Z k k (z k)) (p.eval k)

/-- An endpoint with bounded adversary replies and a per-activation clock
covering all requests. -/
def Profile.bounded (w : RoutedPort B N) : Profile B N where
  network := w
  adversary A := Presentation.ReplyBounded w A ∧ ∃ p, Adversary.Calls (B := B) (N := N) A p
  tester _ _ Z := Tester.PolyCalls (B := B) Z

/-- An endpoint that counts the adversary's imported calls. The tester retains its
all-request clock. The uniform program also certifies the adversary's private computation. -/
def Profile.importBounded (w : RoutedPort B N) : Profile B N where
  network := w
  adversary A := Presentation.ReplyBounded w A ∧
    ∃ p, Adversary.ImportedCalls (B := B) (N := N) A p
  tester _ _ Z := Tester.PolyCalls (B := B) Z

/-- Evaluate the native execution on the diagonal of the growing family. -/
def run (X : Family B N) (A : Adversary B N) (C : Corruptions n) (Z : Tester B) : Run :=
  fun k z => qExec (X.protocol k) (A k) C (Z k) k z

/-- Uniform strict QPT plus the endpoint's admission condition. -/
def Profile.Eligible (p : Profile B N) (A : Adversary B N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => A k k C) p.network.words B.control.words
    p.network.lend B.control.lend ∧ p.adversary A

/-- Admission of an environment with the common party and control encodings. -/
def Profile.Tests (p : Profile B N) (A : Adversary B N) (C : Corruptions n)
    (Z : Tester B) : Prop :=
  (DepQEnvironmentOn.diagonal Z).IsQPT (B.party.words.sum B.control.words)
    (lendSum B.party.lend B.control.lend) ∧ p.tester A C Z

/-- Under the unrestricted profile only the adversary's uniform QPT certificate is needed. -/
@[simp] theorem Profile.eligible_all_iff (w : RoutedPort B N) (A : Adversary B N) :
    (Profile.all w).Eligible A ↔
      QMachine.IsDepQPTFamily (fun k C => A k k C) w.words B.control.words
        w.lend B.control.lend :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Under the unrestricted profile only the tester's uniform QPT certificate is needed. -/
@[simp] theorem Profile.tests_all_iff (w : RoutedPort B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) :
    (Profile.all w).Tests A C Z ↔ (DepQEnvironmentOn.diagonal Z).IsQPT
      (B.party.words.sum B.control.words) (lendSum B.party.lend B.control.lend) :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Additional tester conditions leave the eligible adversaries unchanged. -/
@[simp] theorem Profile.eligible_andTester_iff (p : Profile B N)
    (T : Adversary B N → Corruptions n → Tester B → Prop) (A : Adversary B N) :
    (p.andTester T).Eligible A ↔ p.Eligible A := Iff.rfl

/-- Split the original test conditions from the additional one. -/
@[simp] theorem Profile.tests_andTester_iff (p : Profile B N)
    (T : Adversary B N → Corruptions n → Tester B → Prop)
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    (p.andTester T).Tests A C Z ↔ p.Tests A C Z ∧ T A C Z := and_assoc.symm

/-- An all-request clock bounds the imported subsequence with the same polynomial. -/
theorem Profile.Eligible.importBounded {w : RoutedPort B N} {A : Adversary B N}
    (h : (Profile.bounded w).Eligible A) : (Profile.importBounded w).Eligible A := by
  obtain ⟨p, hp⟩ := h.2.2
  exact ⟨h.1, h.2.1, p, fun k C => ImportedBound.ofBounded (hp k C)⟩

/-- Identical quantum output laws at every input suffice for sampled indistinguishability. -/
theorem Close.of_eval_eq {x y : Run} (h : ∀ k z, x k z = y k z) : Close x y := by
  have he : x = y := funext fun k => funext (h k)
  subst y
  exact Game.Indistinguishable.refl _ _

/-- A designated simulator. The relation specifies the auxiliary-input policy. -/
structure WitnessWith (rel : Run → Run → Prop) (p : Profile B N) (t : Profile B N')
    (X : Family B N) (F : Family B N') (A : Adversary B N) (S : Adversary B N') : Prop where
  eligible : t.Eligible S
  carry : ∀ C Z, p.Tests A C Z → t.Tests S C Z
  close : ∀ C Z, p.Tests A C Z → rel (run X A C Z) (run F S C Z)

/-- Uniform sampled indistinguishability, matching classical computational UC. -/
abbrev Witness (p : Profile B N) (t : Profile B N') := WitnessWith Close p t

/-- One eligible simulator for each eligible adversary, independent of the tester. -/
def EmulatesOn (p : Profile B N) (t : Profile B N') (X : Family B N) (F : Family B N') : Prop :=
  ∀ A, p.Eligible A → ∃ S, Witness p t X F A S

variable {p : Profile B N} {t : Profile B N'} {u : Profile B N''}
  {X : Family B N} {F : Family B N'} {G : Family B N''}
  {A : Adversary B N} {S : Adversary B N'} {T : Adversary B N''}

/-- Keep the same simulator when restricting arbitrary advice to uniform samplers. -/
theorem WitnessWith.toWitness (h : WitnessWith AdviceClose p t X F A S) :
    Witness p t X F A S :=
  ⟨h.eligible, h.carry, fun C Z hz => (h.close C Z hz).toClose⟩

/-- A single advice witness also covers a choice of static set at each parameter,
provided the same tester is admitted for each fixed set. The simulator and tester
receive no program for the schedule. There are only finitely many fixed sets. -/
theorem WitnessWith.close_varyingCorruptions (w : WitnessWith AdviceClose p t X F A S)
    (C : ℕ → Corruptions n) (Z : Tester B) (hz : ∀ D, p.Tests A D Z) :
    AdviceClose (fun k => run X A (C k) Z k) (fun k => run F S (C k) Z k) := by
  intro z hlen
  have h (D : Corruptions n) := w.close D Z (hz D) z hlen
  refine negligible_of_le (Negligible.sum Finset.univ fun D _ => h D) fun k => ?_
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun D =>
    Game.advantage (run X A D Z k (z k)) (run F S D Z k (z k)))
    (fun _ _ => zero_le) (Finset.mem_univ (C k))

/-- The second witness is applied to the test admitted by the first. -/
theorem Witness.trans (h : Witness p t X F A S) (g : Witness t u F G S T) :
    Witness p u X G A T :=
  ⟨g.eligible, fun C Z hz => g.carry C Z (h.carry C Z hz),
    fun C Z hz => Game.Indistinguishable.trans (h.close C Z hz) (g.close C Z (h.carry C Z hz))⟩

/-- Transitivity needs the same middle profile, including its admission predicates. -/
theorem EmulatesOn.trans (h : EmulatesOn p t X F) (g : EmulatesOn t u F G) :
    EmulatesOn p u X G := by
  intro a ha
  obtain ⟨s, hs⟩ := h a ha
  obtain ⟨b, hb⟩ := g s hs.eligible
  exact ⟨b, Witness.trans hs hb⟩

/-- Restrict real tests and transport this same simulator to a new target profile. -/
theorem Witness.mono {p' : Profile B N} {t' : Profile B N'}
    (w : Witness p t X F A S)
    (htE : t.Eligible S → t'.Eligible S)
    (hpT : ∀ C Z, p'.Tests A C Z → p.Tests A C Z)
    (htT : ∀ C Z, p'.Tests A C Z → t.Tests S C Z → t'.Tests S C Z) :
    Witness p' t' X F A S :=
  ⟨htE w.eligible, fun C Z hz => htT C Z hz (w.carry C Z (hpT C Z hz)),
    fun C Z hz => w.close C Z (hpT C Z hz)⟩

/-- Emulation is contravariant in the source profile and covariant in the target profile. -/
theorem EmulatesOn.mono {p' : Profile B N} {t' : Profile B N'}
    (h : EmulatesOn p t X F)
    (hpE : ∀ A, p'.Eligible A → p.Eligible A)
    (htE : ∀ S, t.Eligible S → t'.Eligible S)
    (hpT : ∀ A, p'.Eligible A → ∀ C Z, p'.Tests A C Z → p.Tests A C Z)
    (htT : ∀ A S, p'.Eligible A → t.Eligible S → ∀ C Z,
      p'.Tests A C Z → t.Tests S C Z → t'.Tests S C Z) :
    EmulatesOn p' t' X F := by
  intro A ha
  obtain ⟨S, w⟩ := h A (hpE A ha)
  exact ⟨S, w.mono (htE S) (hpT A ha) (htT A S ha w.eligible)⟩

/-- The same witness supports every polynomial-length auxiliary word sequence.
This policy allows nonuniform classical advice. -/
def AdviceEmulatesOn (p : Profile B N) (t : Profile B N') (X : Family B N)
    (F : Family B N') : Prop :=
  ∀ A, p.Eligible A → ∃ S, WitnessWith AdviceClose p t X F A S

/-- Forget the stronger auxiliary-input policy without changing any participant. -/
theorem AdviceEmulatesOn.toEmulatesOn (h : AdviceEmulatesOn p t X F) :
    EmulatesOn p t X F := by
  intro a ha
  obtain ⟨s, hs⟩ := h a ha
  exact ⟨s, hs.toWitness⟩

/-- Transport a witness along exact endpoint identities. A dummy-adversary or
single-child proof supplies the linked tester, proves its admission, and identifies
both executions with that same tester. Eligibility and carry refer to the outer
interface. No equality or efficiency of an arbitrary linked tester is presumed. -/
theorem WitnessWith.transport {rel : Run → Run → Prop}
    {m : ℕ} {B' : Boundary m} {N₁ N₂ : Network}
    {p' : Profile B' N₁} {t' : Profile B' N₂}
    {X' : Family B' N₁} {F' : Family B' N₂}
    {A' : Adversary B' N₁} {S' : Adversary B' N₂}
    (h : WitnessWith rel p t X F A S)
    (eligible : t'.Eligible S')
    (carry : ∀ C Z, p'.Tests A' C Z → t'.Tests S' C Z)
    (lift : ∀ C Z, p'.Tests A' C Z → ∃ C₀ Z₀, p.Tests A C₀ Z₀ ∧
      run X' A' C Z = run X A C₀ Z₀ ∧ run F' S' C Z = run F S C₀ Z₀) :
    WitnessWith rel p' t' X' F' A' S' := by
  refine ⟨eligible, carry, fun C Z hz => ?_⟩
  obtain ⟨c, z, ht, hx, hf⟩ := lift C Z hz
  rw [hx, hf]
  exact h.close c z ht

end Cslib.Crypto.Protocols.UC.Quantum.Computational
