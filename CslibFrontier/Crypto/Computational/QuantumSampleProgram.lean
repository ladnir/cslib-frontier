/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSampleElimination
public import CslibFrontier.Crypto.Computational.QuantumWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-! # Strict oracle PPT for fixed-word substitution -/

public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- A uniform strict oracle-PPT word program stays strict oracle PPT when its
classical port returns a word computed in polynomial time from the caller input.
Its environment reply limit is the length of that word. The controller's clock
bounds the inspected prefixes even for arbitrary stateful device handlers. -/
theorem isOraclePPTOn_answerWord {α β Ch : Type} [DecidableEq Ch] [Finite Ch]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : EnvParam → FunctionOracleComp (DeviceOperation ⊕ Ch) β}
    {k : α → ℕ} {z w : α → List Bool}
    (hprog : IsOraclePPTOn encEnvParam output prog)
    (hk : ComputableInPolyTime k input encUnary)
    (hz : ComputableInPolyTime z input encBits)
    (hw : ComputableInPolyTime w input encBits) :
    IsOraclePPTOn input output
      (fun x => ProbOracleComp.simulate (answerWord (w x)) (prog ⟨k x, (w x).length, z x⟩)) := by
  let prep (x : α) : EnvParam := ⟨k x, (w x).length, z x⟩
  have hprep : ComputableInPolyTime prep input encEnvParam := by
    realize_ppt [prep]
  obtain ⟨_, _, _, hcontrol, machine, c, d, hrun⟩ := hprog.preprocess hprep
  let _ := hcontrol
  let fuel (x : α) := c * ((input x).length + 1) ^ d
  let capped (x : α) (q : (DeviceOperation ⊕ Ch) × List Bool) :=
    List.take (fuel x) <$> answerWord (w x) q
  have hfuel : ComputableInPolyTime fuel input encUnary := by
    realize_ppt [fuel]
  let Req := (DeviceOperation ⊕ Ch) × List Bool
  let request := encProd (encFinite (DeviceOperation ⊕ Ch)) encBits
  let call := encStatelessHandlerCall input (encFinite (DeviceOperation ⊕ Ch))
  have hfuelCall : ComputableInPolyTime (fun p : α × Req => fuel p.1) call encUnary :=
    hfuel.comp (ComputableInPolyTime.fst input request)
  have hhandler : IsOraclePPTOn call encBits (fun p => capped p.1 p.2) := by
    refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (DeviceOperation ⊕ Ch))
      (tag := fun p : α × Req => p.2.1)
      (branch := fun t p => capped p.1 (t, p.2.2)) ?_ ?_
    · exact (ComputableInPolyTime.fst (encFinite _) encBits).comp
        (ComputableInPolyTime.snd input request)
    · rintro (op | ch)
      · exact IsOraclePPTOn.query_take (Sum.inl op : DeviceOperation ⊕ Empty)
          ((ComputableInPolyTime.snd (encFinite _) encBits).comp
            (ComputableInPolyTime.snd input request))
          hfuelCall
      · have hword := hw.comp (ComputableInPolyTime.fst input request)
        exact (ComputableInPolyTime.bitsTakeWithInput hword hfuelCall).isOraclePPTOn.of_eq
          (fun p => by simp [capped, answerWord])
  have hsim := (IsOraclePPTOn.of_machine (input := input) machine c d).isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ Ch)) (handler := capped)
    (prepare := id) ComputableInPolyTime.id' hhandler
  refine IsOraclePPTOn.iff_encoded.mpr (hsim.congr fun x State oracle s => ?_)
  change ProbOracleComp.runWith oracle
    (ProbOracleComp.simulate (capped x) (machine.runOracle (fuel x) (input x))) s =
    ProbOracleComp.runWith oracle
      (output <$> ProbOracleComp.simulate (answerWord (w x)) (prog (prep x))) s
  have hstep :
      ProbOracleComp.simulate (capped x) (machine.runOracle (fuel x) (input x)) =
      ProbOracleComp.simulate (answerWord (w x)) (machine.runOracle (fuel x) (input x)) := by
    conv_rhs => rw [machine.runOracle_eq_simulate_take (fuel x) (input x)]
    rw [ProbOracleComp.simulate_simulate]
    congr 1
    funext q
    simp only [capped, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hstep, ProbOracleComp.runWith_simulate, ← hrun x State _ s,
    ← ProbOracleComp.runWith_simulate, ProbOracleComp.simulate_map]

open ComputableInPolyTime

/-- A word algorithm computes the classical reply from an advice code and a
challenge. The reader's own auxiliary bits travel beside the advice code.
The resulting closed test is uniform over all choices of both strings.
In particular the choice of advice is external to the test. -/
theorem exists_reader_program {A Ch : Type} [DecidableEq Ch] [Finite Ch]
    {code : A ↪ List Bool} {f : ℕ × A × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary (encProd code encBits)) encBits)
    {prog : EnvParam → FunctionOracleComp (DeviceOperation ⊕ Ch) Bool}
    (hp : IsOraclePPTOn encEnvParam encBool prog) :
    ∃ D : ℕ → List Bool → PMF Bool, IsQPT encBool D ∧
      ∀ k a z u, ∃ b : ℕ, ∀ m, b ≤ m →
        let w := f (k, a, u)
        (ProbOracleComp.runWith (deviceOracle m Unit)
          (ProbOracleComp.simulate (answerWord w) (prog ⟨k, w.length, z⟩))
          (basis fun _ => false)).map Prod.fst =
        D k (encProd encBits encBits (encProd code encBits (a, z), u)) := by
  let input := encProd encUnary (encProd (encProd code encBits) encBits)
  have x := id' (encIn := input)
  have hword := hf.comp (x.fst'.prod (x.snd'.fst'.fst'.prod x.snd'.snd'))
  have hs := isOraclePPTOn_answerWord hp x.fst' x.snd'.fst'.snd' hword
  obtain ⟨D, hD, heq⟩ := exists_word_test hs
  exact ⟨D, hD, fun k a z u => heq k ((a,z),u)⟩

end Cslib.Crypto
