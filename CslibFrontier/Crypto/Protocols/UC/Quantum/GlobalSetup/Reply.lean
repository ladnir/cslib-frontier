/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftWord
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Attach
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb

/-!
# Supported replies of machines with authenticated setup access

Forwarding takes a bounded prefix of the imported reply before normalizing it.
This also works for setup interfaces with unbounded request and reply types.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface GlobalLift
open scoped Cslib.OracleSpec

section Pass

variable {n : ℕ} {O N K R E : ℕ → Type} {G : ℕ → Type}
  {LG GS : ∀ k, G k → Type} {LK : ∀ k, K k → Type} {LE : ∀ k, N k → Type}
  {S : (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (Sum.elim (LK k) (LG k)) (netSpec (K k) (R k) ⊕ₒ GS k)
      (LE k) (netSpec (N k) (E k))}
  {iK : DepWordInterface (fun k => netSpec (K k) (R k))} {iG : DepWordInterface GS}
  {iE : DepWordInterface (fun k => netSpec (N k) (E k))}
  {cK : ∀ k, K k → ℕ} {cG : ∀ k, G k → ℕ}
  {lK : ∀ k q, LK k q ≃ Fin (cK k q)} {lG : ∀ k q, LG k q ≃ Fin (cG k q)}

/-- The extra setup branch returns a normalized prefix of the imported reply. -/
theorem QMachine.IsDepReplyBounded.passRight
    (h : QMachine.IsDepReplyBounded S (iK.sum iG) iE (lendSum lK lG))
    (hg : iG.UniformNormalization) :
    QMachine.IsDepReplyBounded (fun k C => (S k C).passRight)
      (iK.sum iG) (iE.sum iG) (lendSum lK lG) := by
  obtain ⟨b, hb, hfit⟩ := h
  obtain ⟨g, hpoly, hg⟩ := hg.exists_reply_take_bound n
  refine ⟨fun p => b p + g p, hb.add hpoly, fun p q pos s x hx => ?_⟩
  change (S p.secParam p.corrupted).State at s
  rcases q with j | j
  · exact (hfit p j pos s x hx).trans (Nat.le_add_right _ _)
  · erw [GlobalPort.passRight_setup, qLowerWith_map, qLowerWith_query_inr] at hx
    erw [Functor.map_map, Functor.map_map] at hx
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact (hg p j w).trans (Nat.le_add_left _ _)

end Pass

section Lift

variable {n : ℕ} {In Out NQ NR AQ AR G O : ℕ → Type}
  {LP : (k : ℕ) → Fin n × In k → Type} {LN : (k : ℕ) → NQ k → Type}
  {LA : (k : ℕ) → AQ k → Type} {LG GS : (k : ℕ) → G k → Type}
  {iP : DepWordInterface (fun k => partySpec n (In k) (Out k))}
  {iN : DepWordInterface (fun k => netSpec (NQ k) (NR k))}
  {iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))}
  {iG : DepWordInterface GS}
  {cP : ∀ k, Fin n × In k → ℕ} {cN : ∀ k, NQ k → ℕ}
  {cG : ∀ k, G k → ℕ}
  {lP : ∀ k q, LP k q ≃ Fin (cP k q)}
  {lN : ∀ k q, LN k q ≃ Fin (cN k q)}
  {lG : ∀ k q, LG k q ≃ Fin (cG k q)}


variable {M : Base (O := O) (n := n)
  (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR) (LN := LN) (LA := LA) (LG := LG) (GS := GS)}

/-- The control branch uses its original reply bound. Party and setup replies are
bounded by normalization, regardless of which wires the caller lends. -/
theorem QMachine.IsDepReplyBounded.gLiftAdversary
    (h : QMachine.IsDepReplyBounded M (iN.sum iG) iA (lendSum lN lG))
    (hp : iP.UniformNormalization) (hg : iG.UniformNormalization) :
    QMachine.IsDepReplyBounded (machine (LP := LP) (Out := Out) M)
      (input iP iN iG) (output iP iA iG) (lendSum (lendSum lP lN) lG) := by
  obtain ⟨b, hb, hfit⟩ := h
  obtain ⟨g, hgpoly, hg⟩ := hg.exists_reply_take_bound n
  obtain ⟨a, hapoly, hp⟩ := hp.exists_reply_take_bound n
  refine ⟨fun p => a p + b p + g p, (hapoly.add hb).add hgpoly, fun p q pos s x hx => ?_⟩
  change (M p.secParam p.corrupted).State at s
  rcases q with (j | j) | j
  · erw [QMachine.gLiftAdversary_handle_party, qLowerWith_map, qLowerWith_query_inr] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩ := hx
    exact ((hp p j w).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · erw [QMachine.gLiftAdversary_handle_adv,
      lower_imports (iP := iP) (iN := iN) (iG := iG) (lP := lP) (lN := lN) (lG := lG)] at hx
    exact ((hfit p j pos s x (support_retag _ _ hx)).trans
      (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
  · erw [QMachine.gLiftAdversary_handle_setup, qLowerWith_map, qLowerWith_query_inr] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩ := hx
    exact (hg p j w).trans (Nat.le_add_left _ _)

end Lift

end Cslib.Crypto.Protocols.UC.Quantum
