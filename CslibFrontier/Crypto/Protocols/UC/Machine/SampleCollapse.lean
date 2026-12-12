/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.SampleCollapse
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Probability.PMF.Bind

/-!
# Collapsing the private samples of a machine and of an environment

`Machine.IsBounded` counts every call at unit cost, private samples included, while a budget on
the external calls (`ProbOracleComp.IsQueryBounded`) does not count private samples. So a machine
with few imported calls per activation may still fail `Machine.IsBounded` by drawing many coins.
`Machine.collapseSamples M` is a copy of `M` with the same state whose initial sampler makes one
call and whose activations make one private sample before each imported call and before returning
(`ProbOracleComp.collapseSamples`). An activation with at most `n` imported calls then makes at most
`2 * n + 1` calls in all (`Machine.isQueryBounded_collapseSamples_handle`), so the collapsed
machine has budget `2 * n + 1` (`Machine.isBounded_collapseSamples`), with no hypothesis on the
initial sampler.

The collapsed machine is equal in law to `M`: each activation has, against every stateful oracle,
the run of the activation of `M` (`Machine.runWith_collapseSamples_handle_run`), so every run
against it, from any state, against any stateful oracle answering the imports, is the run against
`M` (`Machine.runWith_runFrom_collapseSamples`), and so are closed runs
(`Machine.eval_run_collapseSamples`) and closed runs of a composition with a closed machine
(`Machine.eval_run_comp_collapseSamples`). Unlike the call cap of
`CslibFrontier.Crypto.Protocols.UC.Machine.CallCap`, no reachability hypothesis is needed.

An environment is a program, budgeted in total (`Environment.PolyBounded`).
`Environment.collapseSamples Z` collapses its program at every security parameter and input.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.collapseSamples`: the machine with every activation and its
  initial sampler collapsed.
* `Cslib.Crypto.Protocols.UC.Environment.collapseSamples`: the environment with its program
  collapsed.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.isBounded_collapseSamples`: `n` imported calls per activation
  give the budget `2 * n + 1`.
* `Cslib.Crypto.Protocols.UC.Machine.runWith_runFrom_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_comp_collapseSamples`: runs against the collapsed
  machine are runs against the machine.
* `Cslib.Crypto.Protocols.UC.Environment.isQueryBounded_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Environment.externalQueryBounded_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Environment.runWith_collapseSamples`: the same for environments.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

namespace Machine

variable {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-- Closing a collapsed program with no external calls gives the law of the program. -/
theorem closeEval_collapseSamples {α : Type} (p : ProbOracleComp OracleSpec.empty α) :
    closeEval (ProbOracleComp.collapseSamples p) = closeEval p := by
  unfold closeEval closeProgram
  rw [ProbOracleComp.eval_interpret, ProbOracleComp.eval_interpret,
    ← OracleComp.evalWith_eq_interpret, ← OracleComp.evalWith_eq_interpret,
    ProbOracleComp.evalWith_collapseSamples]

/-- **The machine with its private samples collapsed.** The same state; the initial sampler makes
one call (`ProbComp.collapseSamples`), and each activation makes one private sample before each
imported call and before returning (`ProbOracleComp.collapseSamples`), with the law of `M`. -/
def collapseSamples (M : Machine I E) : Machine I E where
  State := M.State
  init := ProbComp.collapseSamples M.init
  handle q := fun s => ProbOracleComp.collapseSamples ((M.handle q).run s)

/-- The collapsed machine samples its initial state by the collapsed initial sampler of `M`. -/
@[simp] theorem collapseSamples_init (M : Machine I E) :
    M.collapseSamples.init = ProbComp.collapseSamples M.init := rfl

/-- One activation of the collapsed machine is the collapsed activation of `M`. -/
@[simp] theorem collapseSamples_handle_run (M : Machine I E) (q : ιE) (s : M.State) :
    (M.collapseSamples.handle q).run s = ProbOracleComp.collapseSamples ((M.handle q).run s) :=
  rfl

/-- **An activation with `n` imported calls makes at most `2 * n + 1` calls once collapsed**,
private samples included. -/
theorem isQueryBounded_collapseSamples_handle {M : Machine I E} {n : ℕ} {q : ιE} {s : M.State}
    (h : ProbOracleComp.IsQueryBounded ((M.handle q).run s) n) :
    OracleComp.IsQueryBounded ((M.collapseSamples.handle q).run s) (2 * n + 1) :=
  ProbOracleComp.isQueryBounded_collapseSamples h

/-- **The collapsed machine has budget `2 * n + 1`** when every activation of `M`, from every state,
makes at most `n` imported calls. The initial sampler makes one call. -/
theorem isBounded_collapseSamples {M : Machine I E} {n : ℕ}
    (h : ∀ q s, ProbOracleComp.IsQueryBounded ((M.handle q).run s) n) :
    M.collapseSamples.IsBounded (2 * n + 1) :=
  ⟨(ProbComp.isQueryBounded_collapseSamples M.init).mono (by omega),
    fun q s => isQueryBounded_collapseSamples_handle (h q s)⟩

/-- An activation of the collapsed machine runs as the activation of `M`, against every stateful
oracle answering the imports. -/
theorem runWith_collapseSamples_handle_run {τ : Type} (M : Machine I E)
    (oracle : (i : ιI) → StateT τ PMF (I i)) (q : ιE) (s : M.State) (t : τ) :
    ProbOracleComp.runWith oracle ((M.collapseSamples.handle q).run s) t =
      ProbOracleComp.runWith oracle ((M.handle q).run s) t :=
  ProbOracleComp.runWith_collapseSamples oracle _ t

/-- **A run against the collapsed machine is the run against the machine**, from every state,
against every stateful oracle answering the imports. -/
theorem runWith_runFrom_collapseSamples {τ β : Type} (M : Machine I E)
    (oracle : (i : ιI) → StateT τ PMF (I i)) (Z : ProbOracleComp E β) (s : M.State) (t : τ) :
    ProbOracleComp.runWith oracle (M.collapseSamples.runFrom Z s) t =
      ProbOracleComp.runWith oracle (M.runFrom Z s) t := by
  refine (runWith_runFrom M.collapseSamples oracle Z s t).trans
    (Eq.trans ?_ (runWith_runFrom M oracle Z s t).symm)
  refine congrArg (PMF.map _) (congrArg (fun O => ProbOracleComp.runWith O Z (s, t)) ?_)
  funext q st
  exact congrArg (PMF.map _) (runWith_collapseSamples_handle_run M oracle q st.1 st.2)

/-- Linking a program against the collapsed machine runs as linking it against the machine. -/
theorem runWith_link_collapseSamples {τ β : Type} (M : Machine I E)
    (oracle : (i : ιI) → StateT τ PMF (I i)) (Z : ProbOracleComp E β) (t : τ) :
    ProbOracleComp.runWith oracle (M.collapseSamples.link Z) t =
      ProbOracleComp.runWith oracle (M.link Z) t := by
  simp only [link, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map]
  change (ProbComp.collapseSamples M.init).eval.bind _ = _
  rw [ProbComp.eval_collapseSamples]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  exact congrArg (PMF.map _) (runWith_runFrom_collapseSamples M oracle Z s t)

/-- **A closed run against the collapsed machine** has the law of the closed run against the
machine. -/
theorem eval_run_collapseSamples {β : Type} (M : Machine OracleSpec.empty E)
    (Z : ProbOracleComp E β) : (M.collapseSamples.run Z).eval = (M.run Z).eval := by
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval]
  change (ProbComp.collapseSamples M.init).eval.bind _ = _
  rw [ProbComp.eval_collapseSamples]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.map Prod.fst) ?_)
  refine (closeEval_runFrom M.collapseSamples Z s).trans
    (Eq.trans ?_ (closeEval_runFrom M Z s).symm)
  exact congrArg (fun O => ProbOracleComp.runWith O Z s)
    (funext fun q => funext fun t => closeEval_collapseSamples ((M.handle q).run t))

/-- **A closed run of a composition with the collapsed machine**, as
`Machine.eval_run_comp_capCalls` with no reachability hypothesis: for a closed machine `P`
answering the imports, the run against `A.collapseSamples.comp P` has the law of the run against
`A.comp P`. -/
theorem eval_run_comp_collapseSamples {β : Type} (A : Machine J E)
    (P : Machine OracleSpec.empty J) (Z : ProbOracleComp E β) :
    ((A.collapseSamples.comp P).run Z).eval = ((A.comp P).run Z).eval := by
  rw [run_comp, run_comp, eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  rw [closeEval_runFrom, closeEval_runFrom]
  exact congrArg (PMF.map Prod.fst) (runWith_link_collapseSamples A
    (fun j => (fun t' => closeEval ((P.handle j).run t') : StateT P.State PMF (J j))) Z t)

end Machine

namespace Environment

variable {n : ℕ} {In Out AdvQ AdvR : Type}

/-- **The environment with its private samples collapsed**: at security parameter `κ` and
auxiliary input `z`, the program of `Z` collapsed (`ProbOracleComp.collapseSamples`). -/
def collapseSamples (Z : Environment n In Out AdvQ AdvR) : Environment n In Out AdvQ AdvR :=
  fun κ z => ProbOracleComp.collapseSamples (Z κ z)

/-- The collapsed environment at `κ` and `z` is the collapsed program of `Z`. -/
@[simp] theorem collapseSamples_apply (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (z : List Bool) : Z.collapseSamples κ z = ProbOracleComp.collapseSamples (Z κ z) := rfl

/-- **The collapsed environment makes at most `2 * m + 1` calls** at `κ` and `z`, private samples
included, when the program of `Z` makes at most `m` calls to the execution there. -/
theorem isQueryBounded_collapseSamples {Z : Environment n In Out AdvQ AdvR} {κ : ℕ}
    {z : List Bool} {m : ℕ} (h : ProbOracleComp.IsQueryBounded (Z κ z) m) :
    OracleComp.IsQueryBounded (Z.collapseSamples κ z) (2 * m + 1) :=
  ProbOracleComp.isQueryBounded_collapseSamples h

/-- The collapsed environment makes as many calls to the execution as `Z`. -/
theorem externalQueryBounded_collapseSamples {Z : Environment n In Out AdvQ AdvR} {κ : ℕ}
    {z : List Bool} {m : ℕ} (h : ProbOracleComp.IsQueryBounded (Z κ z) m) :
    ProbOracleComp.IsQueryBounded (Z.collapseSamples κ z) m :=
  ProbOracleComp.IsQueryBounded.collapseSamples h

/-- **The collapsed environment runs as `Z`**, against every stateful oracle answering its calls
to the execution, with fresh private samples. -/
theorem runWith_collapseSamples {σ : Type} (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (z : List Bool)
    (oracle : (q : (Fin n × In) ⊕ AdvQ) → StateT σ PMF (execSpec n In Out AdvQ AdvR q))
    (s : σ) :
    ProbOracleComp.runWith oracle (Z.collapseSamples κ z) s =
      ProbOracleComp.runWith oracle (Z κ z) s :=
  ProbOracleComp.runWith_collapseSamples oracle (Z κ z) s

end Environment

end Cslib.Crypto.Protocols.UC
