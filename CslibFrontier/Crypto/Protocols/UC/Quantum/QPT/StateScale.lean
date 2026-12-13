/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CounterCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Tactic.RealizePPT

/-!
# Amortized encoding of a pair of machine states

Let the first word have length `a` and the second length `b`. Use a scale at least
`a` and large enough to represent `b` in a fixed number of digits. Increasing `b`
by a degree-`d` polynomial in the scale costs only an additive increase of the scale
when we use `d + 1` digits. Padding makes the length bound independent of digit values.
-/

@[expose] public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.CounterCodec
open Turing.MultiTapeTM

/-- The caller's state is stored literally. The callee's counter words use radix
one greater than this scale. -/
def scale (d a b : ℕ) := max a (Nat.findGreatest (fun r => r ^ (d + 1) ≤ b) b)

theorem left_le_scale (d a b : ℕ) : a ≤ scale d a b := le_max_left ..

theorem right_lt_pow (d a b : ℕ) : b < (scale d a b + 1) ^ (d + 1) := by
  by_contra! h
  have ht := Nat.le_findGreatest (P := fun r => r ^ (d + 1) ≤ b)
    ((Nat.le_self_pow (Nat.succ_ne_zero d) _).trans h) h
  exact (Nat.not_succ_le_self _) (ht.trans (le_max_right ..))

/-- Per-activation growth of the scale. -/
theorem scale_le {d a b a' b' g h : ℕ} (ha : a' ≤ a + g)
    (hb : b' ≤ b + (scale d a b + 1) ^ d * h) :
    scale d a' b' ≤ scale d a b + (1 + g + h) := by
  let t := scale d a b + 1
  have ha0 := left_le_scale d a b
  apply max_le
  · omega
  have hr : (Nat.findGreatest (fun r => r ^ (d + 1) ≤ b') b') ^ (d + 1) ≤ b' :=
    Nat.findGreatest_spec (P := fun r => r ^ (d + 1) ≤ b') (Nat.zero_le b')
      (by simp)
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero d)).mp
  refine hr.trans (hb.trans ?_)
  calc
    b + t ^ d * h ≤ t ^ (d + 1) + t ^ d * h :=
      Nat.add_le_add_right (right_lt_pow d a b).le _
    _ = t ^ d * (t + h) := by rw [pow_succ, ← Nat.mul_add]
    _ ≤ _ := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

open ComputableInPolyTime in
theorem scale_ppt (d : ℕ) : ComputableInPolyTime (fun x : ℕ × ℕ => scale d x.1 x.2)
    (encProd encUnary encUnary) encUnary := by
  have r := snd encUnary encUnary
  have hi : ComputableInPolyTime (fun x : ℕ => x) encUnary encUnary := by fun_prop
  exact unary_max.comp ((fst encUnary encUnary).prod ((findGreatest
    (predicate := fun b i => i ^ (d + 1) ≤ b)
    hi
    (unary_le' ((unary_pow (d + 1)).comp r) (fst _ _))).comp r))

variable {n : ℕ}

/-- A reversible word transformation with a uniform polynomial-time implementation.
Only the left inverse on valid state words is needed. -/
structure Packing (n d : ℕ) where
  width : Polynomial ℕ
  put : Finset (Fin n) → ℕ × Word → Word
  get : Finset (Fin n) → ℕ × Word → Word
  put_ppt : ∀ C, ComputableInPolyTime (put C) (encProd encUnary encBits) encBits
  get_ppt : ∀ C, ComputableInPolyTime (get C) (encProd encUnary encBits) encBits

variable {d : ℕ}

namespace Packing

variable (p : Packing n d)

/-- The callee word round trips and its packed length grows linearly in the scale. -/
def Valid (k : ℕ) (C : Finset (Fin n)) (b : Word) : Prop :=
  ∀ t, b.length < (t + 1) ^ (d + 1) →
    p.get C (t, p.put C (t, b)) = b ∧
    (p.put C (t, b)).length ≤ p.width.eval k * (t + 1)

/-- Choose one polynomial width for the finitely many corruption branches. -/
theorem of_fits {S : ℕ → Finset (Fin n) → Type} {c : ∀ k C, WordCodec (S k C)}
    (h : ∀ C, Fits (fun k => c k C)) (d : ℕ) :
    ∃ p : Packing n d, ∀ k C s, p.Valid k C ((c k C).enc s) := by
  choose r put get hp hg hr using fun C => h C (d + 1)
  refine ⟨⟨∑ C, r C,put,get,hp,hg⟩, fun k C s t ht => ?_⟩
  obtain ⟨ha,hb⟩ := hr C k s t ht
  refine ⟨ha,hb.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [Polynomial.eval_finsetSum]
  exact Finset.single_le_sum (f := fun C => (r C).eval k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ C)

def pack (k : ℕ) (C : Finset (Fin n)) (w : Word) : Word :=
  let a := undelimit w
  let b := dropDelimited w
  let t := scale d a.length b.length
  let data := pair a (p.put C (t, b))
  pair (encUnary t) (pair data (List.replicate
    (2 * ((3 + p.width.eval k) * (t + 1) - data.length)) false))

def unpack (C : Finset (Fin n)) (w : Word) : Word :=
  let t := (undelimit w).length
  let data := undelimit (dropDelimited w)
  pair (undelimit data) (p.get C (t, dropDelimited data))

theorem unpack_pack {k : ℕ} {C : Finset (Fin n)} (a b : Word) (hb : p.Valid k C b) :
    p.unpack C (p.pack k C (pair a b)) = pair a b := by
  simp only [unpack, pack, fst_pair, snd_pair, unary_length,
    (hb _ (right_lt_pow d a.length b.length)).1]

theorem length_pack {k : ℕ} {C : Finset (Fin n)} (a b : Word) (hb : p.Valid k C b) :
    (p.pack k C (pair a b)).length =
      (8 + 2 * p.width.eval k) * (scale d a.length b.length + 1) := by
  have ha := left_le_scale d a.length b.length
  have h := (hb _ (right_lt_pow d a.length b.length)).2
  simp only [pack, fst_pair, snd_pair, length_pair, unary_length, List.length_replicate]
  rw [Nat.add_mul 3, Nat.add_mul 8, Nat.mul_assoc]
  omega

open ComputableInPolyTime in
theorem pack_ppt :
    ComputableInPolyTime (fun x : PPTParam n × Word =>
      p.pack x.1.secParam x.1.corrupted x.2) (encProd (encPPTParam n) encBits) encBits := by
  have hk : ComputableInPolyTime (fun x : PPTParam n × Word => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun x : PPTParam n × Word => x.1.corrupted)
      (encProd (encPPTParam n) encBits) (encFinite _) := by fun_prop
  have w := snd (encPPTParam n) encBits
  have a := ComputableInPolyTime.undelimit.comp w
  have b := ComputableInPolyTime.dropDelimited.comp w
  have t := (scale_ppt d).comp ((length_bits.comp a).prod (length_bits.comp b))
  have y := finite_cases (branch := fun C (x : PPTParam n × Word) => p.put C
    (scale d (Encoding.undelimit x.2).length (Encoding.dropDelimited x.2).length,
      Encoding.dropDelimited x.2)) hc (fun C => (p.put_ppt C).comp (t.prod b))
  have m := pair_ppt.comp (a.prod y)
  have l := unary_mul' (unary_add' (const 3) ((unary_eval p.width).comp hk))
    (unary_add' t (const 1))
  exact pair_ppt.comp (t.encoding_comp.prod (pair_ppt.comp (m.prod
    ((bitsReplicate false).comp (unary_mul' (const 2) (unary_sub' l (length_bits.comp m)))))))

open ComputableInPolyTime in
theorem unpack_ppt :
    ComputableInPolyTime (fun x : PPTParam n × Word =>
      p.unpack x.1.corrupted x.2) (encProd (encPPTParam n) encBits) encBits := by
  have hc : ComputableInPolyTime (fun x : PPTParam n × Word => x.1.corrupted)
      (encProd (encPPTParam n) encBits) (encFinite _) := by fun_prop
  have w := snd (encPPTParam n) encBits
  have a := length_bits.comp (ComputableInPolyTime.undelimit.comp w)
  have b := ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp w)
  refine finite_cases (branch := fun C x => p.unpack C x.2) hc (fun C => ?_)
  exact pair_ppt.comp ((ComputableInPolyTime.undelimit.comp b).prod
    ((p.get_ppt C).comp (a.prod (ComputableInPolyTime.dropDelimited.comp b))))

end Packing
end Cslib.Crypto.Protocols.UC.Quantum.CounterCodec
