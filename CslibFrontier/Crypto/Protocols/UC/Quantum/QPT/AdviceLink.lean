/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceOutput
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Tactic.RealizePPT
-- Placement composition uses the basis description placedBits and padState_density.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceOutput
-- The isometries for nested placements compose by embedMatrix_mul.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.Machine

/-! # Advice through a quantum link

The existing compiler places the caller on the even wires and the hosted machine on the odd
wires. This original extension tracks the caller's single state through that placement.
Only zero wires are added. A reachable reply cap suffices for the linked strict-QPT certificate.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

section Placement

variable {V O Ref : Type} [Wires V] [Wires O] [Fintype Ref] [DecidableEq Ref]

private theorem placedBits_fin (pos : WirePos V) (t : ℕ) (ht : ∀ v, pos v < t)
    (x : Fin (Wires.card V) → Bool) :
    placedBits pos t x =
      Function.extend (posFin pos t ht) (x ∘ Wires.equiv) (fun _ => false) := by
  funext j
  by_cases h : ∃ v, posFin pos t ht v = j
  · obtain ⟨v, rfl⟩ := h
    rw [placedBits, posFin_apply, pos.injective.extend_apply,
      (posFin pos t ht).injective.extend_apply]
  · have h' : ¬∃ v, pos v = j.val := fun ⟨v, hv⟩ => h ⟨v, Fin.ext hv⟩
    rw [placedBits, Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h]

/-- Placing a padded register a second time is one placement along the composite
injection. Unused positions at both stages carry fresh zero wires. -/
theorem padState_comp (pos : WirePos V) (t : ℕ) (ht : ∀ v, pos v < t)
    (q : WirePos (Fin t)) (m : ℕ) (hm : ∀ i, q i < m)
    (s : DeviceState (Wires.card V) Ref Unit) :
    padState q m hm (padState pos t ht s) =
      padState ((posFin pos t ht).trans q) m (fun _ => hm _) s := by
  have hbits (x : Fin (Wires.card V) → Bool) :
      placedBits q m (placedBits pos t x) = placedBits ((posFin pos t ht).trans q) m x := by
    funext j
    rw [placedBits_fin pos t ht]
    exact (congrFun ((posFin pos t ht).injective.extend_comp q.injective
      (x ∘ Wires.equiv) (fun _ => false)) j.val).symm
  apply DeviceState.ext
  · have heq : Prod.map (placedBits q m) (id : Ref → Ref) ∘ Prod.map (placedBits pos t) id =
        Prod.map (placedBits ((posFin pos t ht).trans q) m) id := by
      funext ⟨x, r⟩
      exact Prod.ext (hbits x) rfl
    erw [padState_density, padState_density, padState_density, ← densityConj_mul,
      embedMatrix_mul, heq]
  · rfl

/-- Placing the caller together with an arbitrary fresh register gives exactly the
caller state placed on the left positions. No bound on the fresh register is needed. -/
theorem padState_zeroExtend (pos : WirePos (V ⊕ O)) (m : ℕ) (hm : ∀ v, pos v < m)
    (s : DeviceState (Wires.card V) Ref Unit) :
    padState pos m hm (zeroExtend s (Wires.card O)) =
      padState (Function.Embedding.inl.trans pos) m (fun v => hm (.inl v)) s := by
  have hbits (x : Fin (Wires.card V) → Bool) :
      placedBits pos m (zeroIndex (Wires.card O) x) =
        placedBits (Function.Embedding.inl.trans pos) m x := by
    have he : zeroIndex (Wires.card O) x ∘ Wires.equiv (W := V ⊕ O) =
        Function.extend Sum.inl (x ∘ Wires.equiv) (fun _ => false) := by
      funext v
      rcases v with v | o
      · rw [Function.Injective.extend_apply Sum.inl_injective]
        exact Fin.append_left x (fun _ => false) (Wires.equiv v)
      · rw [Function.extend_apply' _ _ _ (by simp)]
        exact Fin.append_right x (fun _ => false) (Wires.equiv o)
    funext j
    rw [placedBits, he]
    exact (congrFun (Sum.inl_injective.extend_comp pos.injective
      (x ∘ Wires.equiv) (fun _ => false)) j.val).symm
  apply DeviceState.ext
  · have heq : Prod.map (placedBits pos m) (id : Ref → Ref) ∘
        Prod.map (zeroIndex (Wires.card O)) id =
        Prod.map (placedBits (Function.Embedding.inl.trans pos) m) id := by
      funext ⟨x, r⟩
      exact Prod.ext (hbits x) rfl
    erw [padState_density, padState_density]
    change densityConj _ (densityConj (embedMatrix (Prod.map (zeroIndex (Wires.card O))
      (id : Ref → Ref))) s.density) = _
    rw [← densityConj_mul, embedMatrix_mul, heq]
  · rfl

end Placement

namespace QuantumAdvice

/-- The caller's positions after one interleaving link. -/
@[expose] def evenPos (t : ℕ) : WirePos (Fin t) :=
  ⟨fun j => 2 * j.val, fun i j h => Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)⟩

/-- Move each advice qubit to its even position. All odd positions are fresh zeros.
The relocated register depends only on the original advice. -/
@[expose] def interleave (a : QuantumAdvice) : QuantumAdvice where
  width k := 2 * a.width k
  poly := (PolynomiallyBounded.const 2).mul a.poly
  state k := padState (evenPos (a.width k)) (2 * a.width k)
    (fun i => Nat.mul_lt_mul_of_pos_left i.isLt (by decide : 0 < 2)) (a.state k)

variable {V O : Type} [Wires V] [Wires O] {a : QuantumAdvice} {k : ℕ}
    {pos : WirePos V} {s : DeviceState (Wires.card V) Unit Unit}

/-- If the caller occupied its advice positions before a link, the joint register
after the link carries precisely the same advice at even positions. -/
theorem Placed.interleave (h : a.Placed k pos s) (q : WirePos O) :
    a.interleave.Placed k (WirePos.interleave pos q) (zeroExtend s (Wires.card O)) := by
  intro m hm hw
  let t := (m + 1) / 2
  have ht (v : V) : pos v < t := by
    have hv := hm (.inl v)
    rw [WirePos.interleave_inl] at hv
    unfold t
    omega
  have hq (i : Fin t) : evenPos t i < m := by
    change 2 * i.val < m
    unfold t at i
    omega
  have hw' : a.width k ≤ t := by
    change 2 * a.width k ≤ m at hw
    unfold t
    omega
  rw [padState_zeroExtend]
  have h₁ := padState_comp pos t ht (evenPos t) m hq s
  rw [h t ht hw'] at h₁
  unfold extend at *
  erw [padState_comp] at h₁
  refine h₁.symm.trans ?_
  exact (padState_comp (evenPos (a.width k)) (2 * a.width k)
    (fun i => Nat.mul_lt_mul_of_pos_left i.isLt (by decide : 0 < 2)) Fin.valEmbedding m
    (fun i => i.isLt.trans_le hw) (a.state k)).symm

end QuantumAdvice

section Link

variable {n : ℕ} {O : ℕ → Type} {ιI ιS : ℕ → Type}
  {LI I : (k : ℕ) → ιI k → Type} {L S : (k : ℕ) → ιS k → Type}
  {M : (k : ℕ) → Finset (Fin n) → QMachine (O k) (LI k) (I k) (L k) (S k)}
  {iI : DepWordInterface I} {iS : DepWordInterface S}
  {cardI : (k : ℕ) → ιI k → ℕ} {lendI : ∀ k i, LI k i ≃ Fin (cardI k i)}
  {cardS : (k : ℕ) → ιS k → ℕ} {lendS : ∀ k q, L k q ≃ Fin (cardS k q)}
  [∀ k, Wires (O k)] {Z : DepQEnvironmentOn L S} {a : QuantumAdvice}

/-- Linking a certified machine preserves one copy of the advice, uniformly in the
classical auxiliary input. Only reachable replies need fit the polynomial-time cap. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.link_of_reachable
    (hZ : Z.IsQPTWithAdvice iS lendS a) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (C : Finset (Fin n)) (hcap : Computational.DepReplyCap M iI iS lendI C Z) :
    (Z.link M C).IsQPTWithAdvice iI lendI a.interleave := by
  obtain ⟨pos, hp, helem, hi⟩ := hZ
  obtain ⟨cert⟩ := hM
  exact ⟨fun k => WirePos.interleave (pos k) (cert.own k),
    Z.isOraclePPTOn_qLowerWith_link_of_reachable pos hp cert C hcap,
    fun k z => queriesSatisfy_host_link _ _ _ (helem k z) (cert.elementary k C),
    fun k z => (hi k z).interleave (cert.own k)⟩

/-- A global reply bound supplies the cap for the advised link. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.link
    (hZ : Z.IsQPTWithAdvice iS lendS a) (hM : QMachine.IsDepQPTFamily M iI iS lendI lendS)
    (hMR : QMachine.IsDepReplyBounded M iI iS lendI) (C : Finset (Fin n)) :
    (Z.link M C).IsQPTWithAdvice iI lendI a.interleave :=
  hZ.link_of_reachable hM C (.of_global Z C hMR)

end Link

section Absorb

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (k : ℕ) → ιL k → Type} {LR R : (k : ℕ) → ιR k → Type}
  {LE E : (k : ℕ) → ιE k → Type} [∀ k, Wires (O k)]
  {M : (k : ℕ) → Finset (Fin n) → QMachine (O k) (LR k) (R k) (LE k) (E k)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ k, ιL k → ℕ} {lendL : ∀ k q, LL k q ≃ Fin (cardL k q)}
  {cardR : ∀ k, ιR k → ℕ} {lendR : ∀ k q, LR k q ≃ Fin (cardR k q)}
  {cardE : ∀ k, ιE k → ℕ} {lendE : ∀ k q, LE k q ≃ Fin (cardE k q)}
  {Z : DepQEnvironmentOn (fun k => Sum.elim (LL k) (LE k)) (fun k => L k ⊕ₒ E k)}
  {a : QuantumAdvice}

/-- Absorbing the lifted adversary preserves the caller's advice and uniform program
under the same reachable reply cap used for zero-initialized environments. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.absorbAdversary_of_reachable
    (hZ : Z.IsQPTWithAdvice (iL.sum iE) (lendSum lendL lendE) a)
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)
    (hA : QMachine.IsDepQPTFamily M iR iE lendR lendE)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap (DepLift.machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) C Z) :
    (Z.link (DepLift.machine M L LL) C).IsQPTWithAdvice
      (iL.sum iR) (lendSum lendL lendR) a.interleave := by
  obtain ⟨cert⟩ := hA
  exact hZ.link_of_reachable ⟨cert.liftRight iL lendL hnorm hcard⟩ C hcap

end Absorb

section Run

variable {n : ℕ} {O ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
  [∀ k, Wires (O k)] {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
  {cardS : ∀ k, ι k → ℕ} {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}
  {M : (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (fun _ : Empty => Empty) OracleSpec.empty (L k) (S k)}
  {a : QuantumAdvice}

/-- The native closed execution has the output law of a uniform word program on the
relocated advice. Its polynomial device budget includes both the advice and fresh work. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.isQPT_run_of_reachable
    (hZ : Z.IsQPTWithAdvice iS lendS a)
    (hM : QMachine.IsDepQPTFamily M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lendS)
    (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap M (DepWordInterface.const WordInterface.empty) iS
      (cardI := fun _ _ => 0) (fun _ e => e.elim) C Z) :
    Quantum.IsQPTWithAdvice a.interleave encBool
      (fun k z => (M k C).run (Z k z) (Z.init k z)) := by
  obtain ⟨pos, hp, helem, hi⟩ := hZ.link_of_reachable hM C hcap
  let prog k z := qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim)
    (pos k) 0 ((Z.link M C) k z)
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt
  have hprog : IsOraclePPT encBool prog := IsOraclePPTOn.isOraclePPT (hp.preprocess hprep)
  obtain ⟨p, hlaw⟩ := exists_advised_output hprog
  obtain ⟨law, heq⟩ := hlaw a.interleave
  refine ⟨prog, p, hprog, fun k z m hm => ?_⟩
  obtain ⟨m', hm', hout⟩ := (hi k z).exists_closed_run _ (helem k z) (p.eval (k + z.length))
  exact (heq k z m hm).trans ((heq k z m' hm').symm.trans hout)

end Run

end Cslib.Crypto.Protocols.UC.Quantum
