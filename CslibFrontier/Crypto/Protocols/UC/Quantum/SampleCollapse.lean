/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
public import CslibFrontier.Languages.Probabilistic.Oracle.SampleCollapse
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind

/-!
# Collapsing the private samples of a quantum machine and of a quantum environment

The quantum counterpart of `CslibFrontier.Crypto.Protocols.UC.Machine.SampleCollapse`.
`QMachine.IsBounded` counts device operations, port calls and private samples alike, while a
budget on the external calls (`ProbOracleComp.IsQueryBounded`) counts device operations and port
calls only. `QMachine.collapseSamples M` is a copy of `M` with the same register and state whose
initial sampler makes one call and whose activations make one private sample before each device
operation or port call and before returning (`ProbOracleComp.collapseSamples`). Device operations
are external calls and are kept, in order. An activation with at most `n` external calls then makes
at most `2 * n + 1` calls in all, and the collapsed machine has budget `2 * n + 1`
(`QMachine.isBounded_collapseSamples`).

The collapsed machine is equal in law to `M`: hosted below any caller, against any stateful oracle
answering the hosted imports, every run is the run against `M`
(`QMachine.runWith_host_runFrom_collapseSamples`); closed runs are equal
(`QMachine.run_collapseSamples`, `QMachine.runEq_collapseSamples`), and so are closed runs of a
composition with a closed machine (`QMachine.runEq_comp_collapseSamples`), also after
`QMachine.liftRight` (`QMachine.runEq_comp_liftRight_collapseSamples`), which is the shape of
`qExecMachine`. No reachability hypothesis is needed.

`QEnvironmentOn.collapseSamples Z` collapses the program of `Z`; its register and initial state are
those of `Z`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.collapseSamples`: the quantum machine with every
  activation and its initial sampler collapsed.
* `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.collapseSamples`: the quantum environment with
  its program collapsed.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.isBounded_collapseSamples`: `n` external calls per
  activation give the budget `2 * n + 1`.
* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.runWith_host_runFrom_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QMachine.run_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QMachine.runEq_comp_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QMachine.runEq_comp_liftRight_collapseSamples`: runs against
  the collapsed machine are runs against the machine.
* `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.isQueryBounded_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.externalQueryBounded_collapseSamples`,
  `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.runWith_collapseSamples`: the same for quantum
  environments.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

namespace QMachine

variable {O : Type} {ιI ιE ιL : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- **The quantum machine with its private samples collapsed**, as `Machine.collapseSamples`. The
same register and state; the initial sampler makes one call, and each activation makes one private
sample before each device operation or port call and before returning, with the law of `M`. -/
def collapseSamples (M : QMachine O LI I LE E) : QMachine O LI I LE E where
  State := M.State
  init := ProbComp.collapseSamples M.init
  handle q := fun s => ProbOracleComp.collapseSamples ((M.handle q).run s)

/-- The collapsed machine samples its initial state by the collapsed initial sampler of `M`. -/
@[simp] theorem collapseSamples_init (M : QMachine O LI I LE E) :
    M.collapseSamples.init = ProbComp.collapseSamples M.init := rfl

/-- One activation of the collapsed machine is the collapsed activation of `M`. -/
@[simp] theorem collapseSamples_handle_run (M : QMachine O LI I LE E) (q : ιE) (s : M.State) :
    (M.collapseSamples.handle q).run s = ProbOracleComp.collapseSamples ((M.handle q).run s) :=
  rfl

/-- **An activation with `n` external calls makes at most `2 * n + 1` calls once collapsed**,
private samples included. -/
theorem isQueryBounded_collapseSamples_handle {M : QMachine O LI I LE E} {n : ℕ} {q : ιE}
    {s : M.State} (h : ProbOracleComp.IsQueryBounded ((M.handle q).run s) n) :
    OracleComp.IsQueryBounded ((M.collapseSamples.handle q).run s) (2 * n + 1) :=
  ProbOracleComp.isQueryBounded_collapseSamples h

/-- **The collapsed machine has budget `2 * n + 1`** when every activation of `M`, from every state,
makes at most `n` device operations and port calls. The initial sampler makes one call. -/
theorem isBounded_collapseSamples {M : QMachine O LI I LE E} {n : ℕ}
    (h : ∀ q s, ProbOracleComp.IsQueryBounded ((M.handle q).run s) n) :
    M.collapseSamples.IsBounded (2 * n + 1) :=
  ⟨(ProbComp.isQueryBounded_collapseSamples M.init).mono (by omega),
    fun q s => isQueryBounded_collapseSamples_handle (h q s)⟩

/-- An activation of the collapsed machine runs as the activation of `M`, against every stateful
oracle answering its device operations and port calls. -/
theorem runWith_collapseSamples_handle_run {τ : Type} (M : QMachine O LI I LE E) (q : ιE)
    (oracle : (i : QOp (O ⊕ LE q) ⊕ (Σ g : ιI, LI g ↪ O ⊕ LE q)) →
      StateT τ PMF (QPorts (O ⊕ LE q) LI I i))
    (s : M.State) (t : τ) :
    ProbOracleComp.runWith oracle ((M.collapseSamples.handle q).run s) t =
      ProbOracleComp.runWith oracle ((M.handle q).run s) t :=
  ProbOracleComp.runWith_collapseSamples oracle _ t

/-- **A run against the hosted collapsed machine is the run against the hosted machine**, as
`Machine.runWith_runFrom_collapseSamples`: below a caller with wires `WC`, from every state, against
every stateful oracle answering the hosted imports. -/
theorem runWith_host_runFrom_collapseSamples {WC τ β : Type} (M : QMachine O LI I LE E)
    (oracle : (i : QOp (WC ⊕ O) ⊕ (Σ g : ιI, LI g ↪ WC ⊕ O)) →
      StateT τ PMF (QPorts (WC ⊕ O) LI I i))
    (Z : ProbOracleComp (QPorts WC LE E) β) (s : M.State) (t : τ) :
    ProbOracleComp.runWith oracle ((M.collapseSamples.host WC).runFrom Z s) t =
      ProbOracleComp.runWith oracle ((M.host WC).runFrom Z s) t := by
  refine (Machine.runWith_runFrom (M.collapseSamples.host WC) oracle Z s t).trans
    (Eq.trans ?_ (Machine.runWith_runFrom (M.host WC) oracle Z s t).symm)
  refine congrArg (PMF.map _) (congrArg (fun O => ProbOracleComp.runWith O Z (s, t)) ?_)
  funext x st
  refine congrArg (PMF.map _) ?_
  rcases x with op | ⟨q, e⟩
  · rfl
  · change ProbOracleComp.runWith oracle (ProbOracleComp.simulate (wireMap (resolve e))
        (ProbOracleComp.collapseSamples ((M.handle q).run st.1))) st.2 =
      ProbOracleComp.runWith oracle (ProbOracleComp.simulate (wireMap (resolve e))
        ((M.handle q).run st.1)) st.2
    rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
      ProbOracleComp.runWith_collapseSamples]

/-- Linking a program against the hosted collapsed machine runs as linking it against the hosted
machine. -/
theorem runWith_host_link_collapseSamples {WC τ β : Type} (M : QMachine O LI I LE E)
    (oracle : (i : QOp (WC ⊕ O) ⊕ (Σ g : ιI, LI g ↪ WC ⊕ O)) →
      StateT τ PMF (QPorts (WC ⊕ O) LI I i))
    (Z : ProbOracleComp (QPorts WC LE E) β) (t : τ) :
    ProbOracleComp.runWith oracle ((M.collapseSamples.host WC).link Z) t =
      ProbOracleComp.runWith oracle ((M.host WC).link Z) t := by
  simp only [Machine.link, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map]
  change (ProbComp.collapseSamples M.init).eval.bind _ = _
  rw [ProbComp.eval_collapseSamples]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  exact congrArg (PMF.map _) (runWith_host_runFrom_collapseSamples M oracle Z s t)

section Closed

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}

/-- **Programs with the same runs have the same run against a closed machine**: if two programs
over the ports of `M` have equal runs against every stateful oracle, from every state, their runs
against `M` are equal. -/
theorem run_congr_of_runWith (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    {Z Z' : ProbOracleComp (QPorts WZ LE E) β}
    (h : ∀ {τ : Type} (oracle : (i : QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ)) →
      StateT τ PMF (QPorts WZ LE E i)) (t : τ),
      ProbOracleComp.runWith oracle Z t = ProbOracleComp.runWith oracle Z' t)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run Z ρ = M.run Z' ρ := by
  rw [run_eq_bind, run_eq_bind]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.map Prod.fst) ?_)
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
  refine congrArg (PMF.map _) ?_
  rw [Machine.runWith_runFrom, Machine.runWith_runFrom]
  exact congrArg (PMF.map _) (h _ _)

/-- **A closed run against the collapsed machine is the run against the machine.** -/
theorem run_collapseSamples (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) β) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.collapseSamples.run Z ρ = M.run Z ρ := by
  rw [run_eq_bind, run_eq_bind]
  change (ProbComp.collapseSamples M.init).eval.bind _ = _
  rw [ProbComp.eval_collapseSamples]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.map Prod.fst) ?_)
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
  exact congrArg (PMF.map _)
    (runWith_host_runFrom_collapseSamples M (closedHandler (WZ ⊕ O)) Z s _)

end Closed

/-- **A closed collapsed machine is run-equal to the machine.** -/
theorem runEq_collapseSamples [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) :
    RunEq M.collapseSamples M := by
  intro W Ref α _ _ _ Z ρ
  exact run_collapseSamples M Z ρ

/-- **A composition with the collapsed machine over a closed machine is run-equal to the
composition with the machine.** -/
theorem runEq_comp_collapseSamples {OA ιS : Type} {L S : ιS → Type} [Wires OA] [Wires O]
    (A : QMachine OA L S LE E) (P : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S) :
    RunEq (A.collapseSamples.comp P) (A.comp P) := by
  intro W Ref α _ _ _ Z ρ
  rw [run_comp, run_comp]
  exact run_congr_of_runWith P (fun oracle t => runWith_host_link_collapseSamples A oracle Z t) _

/-! ### After `liftRight` -/

section LiftRight

variable {ιR : Type} {LR : ιR → Type} {R : ιR → Type}

/-- A run against the hosted `liftRight` of the collapsed machine is the run against the hosted
`liftRight` of the machine. -/
theorem runWith_host_runFrom_liftRight_collapseSamples (LL : ιL → Type) (L : ιL → Type)
    {WC τ β : Type} (M : QMachine O LR R LE E)
    (oracle : (i : QOp (WC ⊕ O) ⊕ (Σ g : ιL ⊕ ιR, Sum.elim LL LR g ↪ WC ⊕ O)) →
      StateT τ PMF (QPorts (WC ⊕ O) (Sum.elim LL LR) (L ⊕ₒ R) i))
    (Z : ProbOracleComp (QPorts WC (Sum.elim LL LE) (L ⊕ₒ E)) β) (s : M.State) (t : τ) :
    ProbOracleComp.runWith oracle (((M.collapseSamples.liftRight LL L).host WC).runFrom Z s) t =
      ProbOracleComp.runWith oracle (((M.liftRight LL L).host WC).runFrom Z s) t := by
  refine (Machine.runWith_runFrom ((M.collapseSamples.liftRight LL L).host WC) oracle Z s t).trans
    (Eq.trans ?_ (Machine.runWith_runFrom ((M.liftRight LL L).host WC) oracle Z s t).symm)
  refine congrArg (PMF.map _) (congrArg (fun O => ProbOracleComp.runWith O Z (s, t)) ?_)
  funext x st
  refine congrArg (PMF.map _) ?_
  rcases x with op | ⟨p | q, e⟩
  · rfl
  · rfl
  · change ProbOracleComp.runWith oracle (ProbOracleComp.simulate (wireMap (resolve e))
        (ProbOracleComp.simulate (liftImports LL L)
          (ProbOracleComp.collapseSamples ((M.handle q).run st.1)))) st.2 =
      ProbOracleComp.runWith oracle (ProbOracleComp.simulate (wireMap (resolve e))
        (ProbOracleComp.simulate (liftImports LL L) ((M.handle q).run st.1))) st.2
    rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
    exact (ProbOracleComp.runWith_collapseSamples _ _ _).trans
      ((ProbOracleComp.runWith_simulate _ _ _ _).trans
        (ProbOracleComp.runWith_simulate _ _ _ _)).symm

/-- Linking a program against the hosted `liftRight` of the collapsed machine runs as linking it
against the hosted `liftRight` of the machine. -/
theorem runWith_host_link_liftRight_collapseSamples (LL : ιL → Type) (L : ιL → Type)
    {WC τ β : Type} (M : QMachine O LR R LE E)
    (oracle : (i : QOp (WC ⊕ O) ⊕ (Σ g : ιL ⊕ ιR, Sum.elim LL LR g ↪ WC ⊕ O)) →
      StateT τ PMF (QPorts (WC ⊕ O) (Sum.elim LL LR) (L ⊕ₒ R) i))
    (Z : ProbOracleComp (QPorts WC (Sum.elim LL LE) (L ⊕ₒ E)) β) (t : τ) :
    ProbOracleComp.runWith oracle (((M.collapseSamples.liftRight LL L).host WC).link Z) t =
      ProbOracleComp.runWith oracle (((M.liftRight LL L).host WC).link Z) t := by
  simp only [Machine.link, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map]
  change (ProbComp.collapseSamples M.init).eval.bind _ = _
  rw [ProbComp.eval_collapseSamples]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  exact congrArg (PMF.map _) (runWith_host_runFrom_liftRight_collapseSamples LL L M oracle Z s t)

/-- **After `liftRight`, a composition with the collapsed machine over a closed machine is run-equal
to the composition with the machine**: the shape of `qExecMachine`, whose adversary is lifted by
`QMachine.liftRight` and composed with the closed routed protocol. -/
theorem runEq_comp_liftRight_collapseSamples (LL : ιL → Type) (L : ιL → Type) {OA : Type}
    [Wires OA] [Wires O] (A : QMachine OA LR R LE E)
    (P : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim LL LR) (L ⊕ₒ R)) :
    RunEq ((A.collapseSamples.liftRight LL L).comp P) ((A.liftRight LL L).comp P) := by
  intro W Ref α _ _ _ Z ρ
  rw [run_comp, run_comp]
  exact run_congr_of_runWith P
    (fun oracle t => runWith_host_link_liftRight_collapseSamples LL L A oracle Z t) _

end LiftRight

end QMachine

namespace QEnvironmentOn

variable {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}

/-- **The quantum environment with its private samples collapsed**, as
`Environment.collapseSamples`: at security parameter `κ` and input `z`, the program of `Z`
collapsed. The register and the initial state are those of `Z`. -/
def collapseSamples (Z : QEnvironmentOn L S) : QEnvironmentOn L S where
  Reg := Z.Reg
  wires := Z.wires
  init := Z.init
  prog κ z := ProbOracleComp.collapseSamples (Z.prog κ z)

/-- The collapsed environment's program at `κ` and `z` is the collapsed program of `Z`. -/
@[simp] theorem collapseSamples_prog (Z : QEnvironmentOn L S) (κ : ℕ) (z : List Bool) :
    Z.collapseSamples.prog κ z = ProbOracleComp.collapseSamples (Z.prog κ z) := rfl

/-- **The collapsed environment makes at most `2 * m + 1` calls** at `κ` and `z`, private samples
included, when the program of `Z` makes at most `m` device operations and port calls there. -/
theorem isQueryBounded_collapseSamples {Z : QEnvironmentOn L S} {κ : ℕ} {z : List Bool} {m : ℕ}
    (h : ProbOracleComp.IsQueryBounded (Z κ z) m) :
    OracleComp.IsQueryBounded (Z.collapseSamples κ z) (2 * m + 1) :=
  ProbOracleComp.isQueryBounded_collapseSamples h

/-- The collapsed environment makes as many device operations and port calls as `Z`. -/
theorem externalQueryBounded_collapseSamples {Z : QEnvironmentOn L S} {κ : ℕ} {z : List Bool}
    {m : ℕ} (h : ProbOracleComp.IsQueryBounded (Z κ z) m) :
    ProbOracleComp.IsQueryBounded (Z.collapseSamples κ z) m :=
  ProbOracleComp.IsQueryBounded.collapseSamples h

/-- **The collapsed environment runs as `Z`**, against every stateful oracle answering its device
operations and port calls, with fresh private samples. -/
theorem runWith_collapseSamples {σ : Type} (Z : QEnvironmentOn L S) (κ : ℕ) (z : List Bool)
    (oracle : (q : QOp (Z.Reg κ) ⊕ (Σ g : ι, L κ g ↪ Z.Reg κ)) →
      StateT σ PMF (QPorts (Z.Reg κ) (L κ) S q))
    (s : σ) :
    ProbOracleComp.runWith oracle (Z.collapseSamples κ z) s =
      ProbOracleComp.runWith oracle (Z κ z) s :=
  ProbOracleComp.runWith_collapseSamples oracle (Z κ z) s

end QEnvironmentOn

end Cslib.Crypto.Protocols.UC.Quantum
