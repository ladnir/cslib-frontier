/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.EncLen

/-!
# Encoding a bounded number of unary counters

For a scale `t`, a counter below `(t + 1) ^ d` fits in `d` unary digits of radix
`t + 1`. The degree is fixed by the caller's clock. Decoding an arbitrary word
still costs polynomial time because the radix is supplied in unary.
-/

@[expose] public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Turing.MultiTapeTM

namespace CounterCodec

abbrev Word := List Bool

/-- Frame two words. -/
def pair (x y : Word) : Word := encProd encBits encBits (x, y)

@[simp] theorem fst_pair (x y : Word) : undelimit (pair x y) = x :=
  undelimit_delimit_append _ _

@[simp] theorem snd_pair (x y : Word) : dropDelimited (pair x y) = y :=
  dropDelimited_delimit_append _ _

@[simp] theorem length_pair (x y : Word) : (pair x y).length = 2 * x.length + 1 + y.length :=
  length_encProd encBits encBits (x, y)

@[fun_prop] theorem pair_ppt : ComputableInPolyTime (fun x : Word × Word => pair x.1 x.2)
    (encProd encBits encBits) encBits := ComputableInPolyTime.of_eq fun _ => rfl

private def digits (t : ℕ) : ℕ → ℕ → Word
  | 0, _ => []
  | d + 1, x => pair (encUnary (x % (t + 1))) (digits t d (x / (t + 1)))

private def number (t : ℕ) : ℕ → Word → ℕ
  | 0, _ => 0
  | d + 1, w => (undelimit w).length + (t + 1) * number t d (dropDelimited w)

@[simp] theorem unary_length (x : ℕ) : (encUnary x).length = x := List.length_replicate

private theorem number_digits (t d x : ℕ) (h : x < (t + 1) ^ d) :
    number t d (digits t d x) = x := by
  induction d generalizing x with
  | zero => simp at h; simp [number, h]
  | succ d ih =>
    rw [pow_succ] at h
    simp only [number, digits, fst_pair, unary_length, snd_pair,
      ih _ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mpr h), Nat.mod_add_div]

private theorem digits_len (t d x : ℕ) : (digits t d x).length ≤ (3 * d) * (t + 1) := by
  induction d generalizing x with
  | zero => simp [digits]
  | succ d ih =>
    rw [digits, length_pair, unary_length, Nat.mul_add 3 d, Nat.add_mul]
    have := ih (x / (t + 1))
    have hm : x % (t + 1) < t + 1 := Nat.mod_lt x (Nat.succ_pos t)
    omega

open ComputableInPolyTime in
private theorem digits_ppt (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ => digits x.1 d x.2)
      (encProd encUnary encUnary) encBits := by
  induction d with
  | zero => exact const []
  | succ d ih =>
    have t := fst encUnary encUnary
    have x := snd encUnary encUnary
    have b := unary_add' t (const 1)
    exact pair_ppt.comp (((unary_mod' x b).encoding_comp).prod
      (ih.comp (t.prod (unary_div' x b))))

open ComputableInPolyTime in
private theorem number_ppt (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ × Word => number x.1 d x.2)
      (encProd encUnary encBits) encUnary := by
  induction d with
  | zero => exact const 0
  | succ d ih =>
    have t := fst encUnary encBits
    have w := snd encUnary encBits
    exact unary_add' (length_bits.comp (ComputableInPolyTime.undelimit.comp w))
      (unary_mul' (unary_add' t (const 1)) (ih.comp
        (t.prod (ComputableInPolyTime.dropDelimited.comp w))))

/-- A codec supports polynomially bounded payloads and a fixed number of counters.
At fixed degree, the representation has length at most linear in the scale. -/
def Fits {S : ℕ → Type} (c : ∀ k, WordCodec (S k)) : Prop :=
  ∀ d : ℕ, ∃ (p : Polynomial ℕ) (put get : ℕ × Word → Word),
    ComputableInPolyTime put (encProd encUnary encBits) encBits ∧
    ComputableInPolyTime get (encProd encUnary encBits) encBits ∧
    ∀ k s t, ((c k).enc s).length < (t + 1) ^ d →
      get (t, put (t, (c k).enc s)) = (c k).enc s ∧
      (put (t, (c k).enc s)).length ≤ p.eval k * (t + 1)

variable {S T : ℕ → Type} {c : ∀ k, WordCodec (S k)} {e : ∀ k, WordCodec (T k)}

/-- Any polynomial-width state may be stored verbatim. -/
theorem Fits.bounded (p : Polynomial ℕ) (h : ∀ k s, ((c k).enc s).length ≤ p.eval k) :
    Fits c := by
  intro d
  refine ⟨p, Prod.snd, Prod.snd, ComputableInPolyTime.snd _ _, ComputableInPolyTime.snd _ _,
    fun k s t _ => ⟨rfl, (h k s).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos t))⟩⟩

/-- A unary counter, with no a priori bound on its value. -/
theorem Fits.counter {c : ℕ → WordCodec ℕ} (h : ∀ k i, (c k).enc i = encUnary i) :
    Fits c := by
  intro d
  refine ⟨Polynomial.C (3 * d), fun x => digits x.1 d x.2.length,
    fun x => encUnary (number x.1 d x.2), ?_, (number_ppt d).encoding_comp, ?_⟩
  · exact (digits_ppt d).comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)))
  · intro k i t hi
    rw [h, unary_length] at hi
    simp only [h, unary_length, number_digits t d i hi, Polynomial.eval_C]
    exact ⟨trivial, digits_len t d i⟩

/-- Products use the same scale on both components. -/
theorem Fits.prod (hc : Fits c) (he : Fits e) :
    Fits (fun k => (c k).qprod (e k)) := by
  intro d
  obtain ⟨p,u,v,hu,hv,hx⟩ := hc d
  obtain ⟨q,w,y,hw,hy,hz⟩ := he d
  let combine (a b : ℕ × Word → Word) (x : ℕ × Word) :=
    pair (a (x.1, undelimit x.2)) (b (x.1, dropDelimited x.2))
  have hp (a b : ℕ × Word → Word)
      (ha : ComputableInPolyTime a (encProd encUnary encBits) encBits)
      (hb : ComputableInPolyTime b (encProd encUnary encBits) encBits) :
      ComputableInPolyTime (combine a b) (encProd encUnary encBits) encBits := by
    have t := ComputableInPolyTime.fst encUnary encBits
    have s := ComputableInPolyTime.snd encUnary encBits
    exact pair_ppt.comp ((ha.comp (t.prod (ComputableInPolyTime.undelimit.comp s))).prod
      (hb.comp (t.prod (ComputableInPolyTime.dropDelimited.comp s))))
  refine ⟨Polynomial.C 2 * p + 1 + q, combine u w, combine v y,
    hp _ _ hu hw, hp _ _ hv hy, ?_⟩
  rintro k ⟨a,b⟩ t
  change (pair ((c k).enc a) ((e k).enc b)).length < _ →
    combine v y (t, combine u w (t, pair ((c k).enc a) ((e k).enc b))) = _ ∧
    (combine u w (t, pair ((c k).enc a) ((e k).enc b))).length ≤ _
  rw [length_pair]
  intro h
  obtain ⟨h1,h2⟩ := hx k a t (by omega)
  obtain ⟨h3,h4⟩ := hz k b t (by omega)
  simp only [combine, fst_pair, snd_pair, h1, h3, length_pair, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨rfl, ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end CounterCodec
end Cslib.Crypto.Protocols.UC.Quantum
