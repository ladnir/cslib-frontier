/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
public import CslibFrontier.Crypto.Computational.Quantum.Advice
public import CslibFrontier.Crypto.Negligible.Dyadic

/-! # Quantum indistinguishability on classical words -/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- One closed, uniform quantum polynomial-time test receives the unary
security parameter and one word encoding a pair of classical strings.
The first string is polynomial-length advice fixed independently of the
draw. The second is the challenge. Both worlds use the same test and advice.

The clock is polynomial in the total input length. For polynomial-time
security in the parameter alone, the sample lengths must also be polynomial
in that parameter. No advice state or external challenge oracle is supplied. -/
def NonuniformQPTIndistinguishable (p q : ℕ → PMF (List Bool)) : Prop :=
  ∀ D : ℕ → List Bool → PMF Bool, IsQPT encBool D →
    Game.WithClassicalAdvice p q D

/-! ## Extending encoded tests to all input words

The same finite machine runs on arbitrary input bits. No decision procedure
for valid advice or sample encodings is required. The polynomial address
bound ensures that the law stabilizes even on malformed inputs.
-/

/-- Extend a Boolean oracle program on encoded inputs to a program on
all words. Preserve the joint law of the output and the external state. -/
theorem exists_word_program {X Op : Type} [DecidableEq Op] {code : X ↪ List Bool}
    {test : ℕ × X → FunctionOracleComp Op Bool}
    (h : IsOraclePPTOn (encProd encUnary code) encBool test) :
    ∃ p : ℕ → List Bool → FunctionOracleComp Op Bool,
      IsOraclePPT encBool p ∧
      ∀ k x (S : Type) (oracle : Op × List Bool → StateT S PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (p k (code x)) s =
          ProbOracleComp.runWith oracle (test (k,x)) s := by
  obtain ⟨hOp, tapes, control, hf, machine, c, d, hmachine⟩ := h
  let run (w : List Bool) := machine.runOracle (c * (w.length + 1) ^ d) w
  let decode := fun w : List Bool => w == [true]
  have hdecode : ComputableInPolyTime decode encBits encBool :=
    ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const [true])
  refine ⟨fun k w => decode <$> run (encProd encUnary encBits (k,w)),
    (IsOraclePPTOn.of_machine (input := encProd encUnary encBits) machine c d).map hdecode, ?_⟩
  intro k x S oracle s
  change ProbOracleComp.runWith oracle (decode <$> run (encProd encUnary code (k,x))) s = _
  have heq : ProbOracleComp.runWith oracle (encBool <$> test (k,x)) s =
      ProbOracleComp.runWith oracle (run (encProd encUnary code (k,x))) s :=
    hmachine (k,x) S oracle s
  rw [ProbOracleComp.runWith_map, ← heq, ProbOracleComp.runWith_map, PMF.map_comp]
  have hid : Prod.map decode (id : S → S) ∘ Prod.map encBool id = id := by
    funext ⟨v,st⟩
    cases v <;> rfl
  rw [hid, PMF.map_id]

/-- Realize a typed, closed Boolean computation as a single ordinary QPT
word test. The result agrees on all encoded inputs even when the bound on
the native register has no efficient description. -/
theorem exists_word_test {X : Type} {code : X ↪ List Bool}
    {test : ℕ × X → FunctionOracleComp (DeviceOperation ⊕ Empty) Bool}
    (h : IsOraclePPTOn (encProd encUnary code) encBool test) :
    ∃ D : ℕ → List Bool → PMF Bool, IsQPT encBool D ∧
      ∀ k x, ∃ b : ℕ, ∀ m, b ≤ m →
        (ProbOracleComp.runWith (deviceOracle m Unit) (test (k,x))
          (basis fun _ => false)).map Prod.fst = D k (code x) := by
  obtain ⟨p, hp, heq⟩ := exists_word_program h
  obtain ⟨bound, hbound⟩ := IsOraclePPT.exists_addressesBelow hp
  let size (k : ℕ) (w : List Bool) := bound.eval (k + w.length)
  let law (k : ℕ) (w : List Bool) :=
    (ProbOracleComp.runWith (deviceOracle (size k w) Unit) (p k w)
      (basis fun _ => false)).map Prod.fst
  have eq (k w m) (hm : size k w ≤ m) :
      (ProbOracleComp.runWith (deviceOracle m Unit) (p k w)
        (basis fun _ => false)).map Prod.fst = law k w :=
    map_fst_runWith_deviceOracle_basis_of_le hm _ (hbound k w)
  refine ⟨law, ⟨p, size, hp, eq⟩, fun k x => ⟨size k (code x), fun m hm => ?_⟩⟩
  rw [← heq k x _ (deviceOracle m Unit)]
  exact eq k (code x) m hm

end Cslib.Crypto
