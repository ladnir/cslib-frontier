/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-!
# Running a program against the evaluated activations of a closed machine

For every starting state, evaluating a closed machine's activations as they occur gives the same
joint distribution of the caller's output and the machine's final state as evaluating the whole
run. Both executions keep the caller's private samples.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ι α : Type} {E : ι → Type}

/-- Sampling the endpoint's closed activation at each request gives the joint law of the
caller's output and the final machine state in the native execution. -/
theorem runWith_closeHandle (M : Machine OracleSpec.empty E) (p : ProbOracleComp E α)
    (s : M.State) :
    ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) p s =
      Machine.closeEval (M.runFrom p s) := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure x => simp
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, Machine.runFrom_bind, Machine.runFrom_sample,
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
      Function.comp_def, ih]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.closeEval_bind, ih]

end Cslib.Crypto.Protocols.UC.Machine
