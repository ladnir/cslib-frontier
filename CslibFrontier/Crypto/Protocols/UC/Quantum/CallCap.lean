/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.CallCap
import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Probability.PMF.Bind

/-!
# Capping the calls of a quantum machine and of a quantum environment

The quantum counterpart of `CslibFrontier.Crypto.Protocols.UC.Machine.CallCap`. A quantum machine
is call-bounded (`QMachine.IsBounded`) when every activation, from **every** state, makes at most
`n` calls, counting device operations, port calls and private samples alike, as
`Machine.IsBounded` counts private samples and imported calls. `QMachine.capCalls n fallback M` is
a copy of `M` that is bounded on every state and agrees with `M` on every run in which no
activation of `M` exceeds the cap.

Each activation of the capped machine runs the activation of `M` capped at `n` calls
(`OracleComp.capCalls`). If the activation would make a call beyond the cap, the capped machine
replies `fallback q` and keeps the classical state the activation **started** from, as
`Machine.capCalls`; the device operations made before the cut have been made. The initial sampler
is not capped, so the capped machine has budget `n` when the initial sampler of `M` has
(`QMachine.isBounded_capCalls`), and its activations have budget `n` in any case
(`QMachine.isQueryBounded_capCalls_handle`).

**Runs within the cap.** As for classical machines, "every activation reached on a supported path
is within the cap" is stated with a relation `R` between the rest of the caller's program, the
machine's classical state and the state of the oracle answering the imports of the hosted machine:
`R` holds at the start, each private sample and each device operation of the caller keeps it, and
at each port call of the caller from a related triple the activation is within the cap and every
supported outcome leads to a related triple. Under it the run against the hosted capped machine is
the run against the hosted machine, against any stateful oracle answering the hosted imports
(`QMachine.runWith_host_runFrom_capCalls`), and the closed run against a closed capped machine is
the closed run against the machine (`QMachine.run_capCalls`), where the oracle is the closed device.

A quantum environment is budgeted in total (`QEnvironmentOn.PolyBounded`).
`QEnvironmentOn.capCalls t Z` caps its program at security parameter `κ` and input `z` at `t κ z`
calls in total, outputting `false` when the cap is hit. Its register and initial state are those of
`Z`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.capCalls`: the quantum machine with every activation
  capped at `n` calls.
* `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.capCalls`: the quantum environment capped at
  `t κ z` calls.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.isBounded_capCalls`: the capped machine is bounded
  on every state.
* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.capCalls_eq_of_isBounded`: a bounded machine is its
  own cap.
* `Cslib.Crypto.Protocols.UC.Quantum.QMachine.runWith_host_runFrom_capCalls`,
  `Cslib.Crypto.Protocols.UC.Quantum.QMachine.run_capCalls`: a run in which every reached
  activation is within the cap is the run against the capped machine.
* `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.isQueryBounded_capCalls`,
  `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.capCalls_eq_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.Quantum.QEnvironmentOn.runWith_capCalls`: the same three for quantum
  environments.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

namespace QMachine

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- **The quantum machine capped at `n` calls per activation**, as `Machine.capCalls`. Each
activation runs the activation of `M` while it has made at most `n` calls, counting device
operations, port calls and private samples alike, as `QMachine.IsBounded` does. In place of a call
beyond the cap it replies `fallback q` and keeps the classical state the activation started from.
The register and the initial sampler are those of `M`. -/
def capCalls (n : ℕ) (fallback : ∀ q, E q) (M : QMachine O LI I LE E) : QMachine O LI I LE E where
  State := M.State
  init := M.init
  handle q := fun s => (fun r => r.getD (fallback q, s)) <$>
    OracleComp.capCalls (fun _ => 1) n ((M.handle q).run s)

/-- The capped machine samples its initial state as `M` does. -/
@[simp] theorem capCalls_init (n : ℕ) (fallback : ∀ q, E q) (M : QMachine O LI I LE E) :
    (M.capCalls n fallback).init = M.init := rfl

/-- One activation of the capped machine is the activation of `M` capped at `n` calls. -/
@[simp] theorem capCalls_handle_run (n : ℕ) (fallback : ∀ q, E q) (M : QMachine O LI I LE E)
    (q : ιE) (s : M.State) :
    ((M.capCalls n fallback).handle q).run s =
      (fun r => r.getD (fallback q, s)) <$>
        OracleComp.capCalls (fun _ => 1) n ((M.handle q).run s) := rfl

/-- **Every activation of the capped machine makes at most `n` calls**, from every state. -/
theorem isQueryBounded_capCalls_handle (n : ℕ) (fallback : ∀ q, E q) (M : QMachine O LI I LE E)
    (q : ιE) (s : M.State) :
    OracleComp.IsQueryBounded (((M.capCalls n fallback).handle q).run s) n :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.capCalls _ n _)

/-- **The capped machine has budget `n`** when the initial sampler of `M` makes at most `n`
calls. -/
theorem isBounded_capCalls {M : QMachine O LI I LE E} {n : ℕ}
    (hinit : OracleComp.IsQueryBounded M.init n) (fallback : ∀ q, E q) :
    (M.capCalls n fallback).IsBounded n :=
  ⟨hinit, isQueryBounded_capCalls_handle n fallback M⟩

/-- An activation within the cap is not changed by the cap. -/
theorem capCalls_handle_run_of_isQueryBounded {M : QMachine O LI I LE E} {n : ℕ}
    (fallback : ∀ q, E q) {q : ιE} {s : M.State}
    (h : OracleComp.IsQueryBounded ((M.handle q).run s) n) :
    ((M.capCalls n fallback).handle q).run s = (M.handle q).run s := by
  rw [capCalls_handle_run, OracleComp.capCalls_eq_of_isCostBounded h, Functor.map_map]
  exact id_map _

/-- **A quantum machine with budget `n` is its own cap.** -/
theorem capCalls_eq_of_isBounded {M : QMachine O LI I LE E} {n : ℕ} (h : M.IsBounded n)
    (fallback : ∀ q, E q) : M.capCalls n fallback = M := by
  have key : ∀ q, (M.capCalls n fallback).handle q = M.handle q := fun q =>
    funext fun s => capCalls_handle_run_of_isQueryBounded fallback (h.2 q s)
  cases M
  exact congrArg (QMachine.mk _ _) (funext key)

/-- **A run in which every reached activation is within the cap is the run against the hosted
capped machine**, as `Machine.runWith_runFrom_capCalls`. Against a stateful oracle answering the
imports of the machine hosted below a caller with wires `WC`, suppose a relation `R` between the
rest of the caller's program, the machine's classical state and the oracle's state holds at the
start, each private sample and each device operation of the caller keeps it, and at each port call
`q` of the caller from a related triple the activation of `M` makes at most `n` calls and every
supported outcome of it leads to a related triple. Then running against the hosted
`M.capCalls n fallback` is running against the hosted `M`. -/
theorem runWith_host_runFrom_capCalls {WC τ β : Type} (M : QMachine O LI I LE E) (n : ℕ)
    (fallback : ∀ q, E q)
    (oracle : (i : QOp (WC ⊕ O) ⊕ (Σ g : ιI, LI g ↪ WC ⊕ O)) →
      StateT τ PMF (QPorts (WC ⊕ O) LI I i))
    (R : ProbOracleComp (QPorts WC LE E) β → M.State → τ → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (QPorts WC LE E) β) (s : M.State)
      (t : τ),
      R (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp WC ⊕ (Σ q : ιE, LE q ↪ WC))) cont) s t →
        ∀ a, R (cont a) s t)
    (device : ∀ (op : QOp WC) (cont : QDevice WC op → ProbOracleComp (QPorts WC LE E) β)
      (s : M.State) (t : τ),
      R (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WC ⊕ (Σ q : ιE, LE q ↪ WC)))
          cont) s t →
        ∀ x ∈ (ProbOracleComp.runWith oracle (((M.host WC).handle (.inl op)).run s) t).support,
          R (cont x.1.1) x.1.2 x.2)
    (port : ∀ (q : ιE) (e : LE q ↪ WC) (cont : E q → ProbOracleComp (QPorts WC LE E) β)
      (s : M.State) (t : τ),
      R (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WC ⊕ (Σ q : ιE, LE q ↪ WC))) cont) s t →
        OracleComp.IsQueryBounded ((M.handle q).run s) n ∧
          ∀ x ∈ (ProbOracleComp.runWith oracle (((M.host WC).handle (.inr ⟨q, e⟩)).run s)
              t).support,
            R (cont x.1.1) x.1.2 x.2)
    {Z : ProbOracleComp (QPorts WC LE E) β} {s : M.State} {t : τ} (hZ : R Z s t) :
    ProbOracleComp.runWith oracle (((M.capCalls n fallback).host WC).runFrom Z s) t =
      ProbOracleComp.runWith oracle ((M.host WC).runFrom Z s) t := by
  refine (Machine.runWith_runFrom ((M.capCalls n fallback).host WC) oracle Z s t).trans
    (Eq.trans ?_ (Machine.runWith_runFrom (M.host WC) oracle Z s t).symm)
  refine congrArg (PMF.map _) ?_
  unfold ProbOracleComp.runWith
  refine OracleComp.runWith_congr_of_reach (fun Z' st => R Z' st.1 st.2) ?_ hZ
  intro x cont st hR
  rcases x with k | op | ⟨q, e⟩
  · refine ⟨rfl, fun y hy => ?_⟩
    change y ∈ ((ProbComp.unifOracle k).map (·, st)).support at hy
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact coin k cont st.1 st.2 hR a
  · refine ⟨rfl, fun y hy => ?_⟩
    change y ∈ ((ProbOracleComp.runWith oracle (((M.host WC).handle (.inl op)).run st.1)
        st.2).map _).support at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact device op cont st.1 st.2 hR z hz
  · obtain ⟨hb, hnext⟩ := port q e cont st.1 st.2 hR
    have hrun : (((M.capCalls n fallback).host WC).handle (.inr ⟨q, e⟩)).run st.1 =
        ((M.host WC).handle (.inr ⟨q, e⟩)).run st.1 :=
      congrArg (ProbOracleComp.simulate (wireMap (resolve e)))
        (capCalls_handle_run_of_isQueryBounded fallback hb)
    refine ⟨?_, fun y hy => ?_⟩
    · change (ProbOracleComp.runWith oracle
          ((((M.capCalls n fallback).host WC).handle (.inr ⟨q, e⟩)).run st.1) st.2).map _ =
        (ProbOracleComp.runWith oracle (((M.host WC).handle (.inr ⟨q, e⟩)).run st.1) st.2).map _
      rw [hrun]
      rfl
    · change y ∈ ((ProbOracleComp.runWith oracle
          ((((M.capCalls n fallback).host WC).handle (.inr ⟨q, e⟩)).run st.1) st.2).map
            _).support at hy
      rw [hrun] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact hnext z hz

/-- **A closed run in which every reached activation is within the cap**, as
`Machine.eval_run_comp_capCalls`: for a closed quantum machine, with the closed device answering
the imports of the hosted machine, if `R` holds from every initial state and the program's state
with the machine's register appended in `|0⟩`, the run against `M.capCalls n fallback` has the law
of the run against `M`. -/
theorem run_capCalls {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {β : Type} (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (n : ℕ) (fallback : ∀ q, E q)
    (R : ProbOracleComp (QPorts WZ LE E) β → M.State →
      DeviceState (Wires.card (WZ ⊕ O)) Ref Unit → Prop)
    (coin : ∀ (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (QPorts WZ LE E) β) (s : M.State)
      (t : DeviceState (Wires.card (WZ ⊕ O)) Ref Unit),
      R (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) cont) s t →
        ∀ a, R (cont a) s t)
    (device : ∀ (op : QOp WZ) (cont : QDevice WZ op → ProbOracleComp (QPorts WZ LE E) β)
      (s : M.State) (t : DeviceState (Wires.card (WZ ⊕ O)) Ref Unit),
      R (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ)))
          cont) s t →
        ∀ x ∈ (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
            (((M.host WZ).handle (.inl op)).run s) t).support,
          R (cont x.1.1) x.1.2 x.2)
    (port : ∀ (q : ιE) (e : LE q ↪ WZ) (cont : E q → ProbOracleComp (QPorts WZ LE E) β)
      (s : M.State) (t : DeviceState (Wires.card (WZ ⊕ O)) Ref Unit),
      R (PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inr ⟨q, e⟩) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) cont) s t →
        OracleComp.IsQueryBounded ((M.handle q).run s) n ∧
          ∀ x ∈ (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
              (((M.host WZ).handle (.inr ⟨q, e⟩)).run s) t).support,
            R (cont x.1.1) x.1.2 x.2)
    (Z : ProbOracleComp (QPorts WZ LE E) β) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (hinit : ∀ s ∈ M.init.eval.support, R Z s (zeroExtend ρ (Wires.card O))) :
    (M.capCalls n fallback).run Z ρ = M.run Z ρ := by
  rw [run_eq_bind, run_eq_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  refine congrArg (PMF.map Prod.fst) ?_
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
  refine congrArg (PMF.map _) ?_
  exact runWith_host_runFrom_capCalls M n fallback (closedHandler (WZ ⊕ O)) R coin device port
    (hinit s hs)

end QMachine

namespace QEnvironmentOn

variable {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}

/-- **The quantum environment capped at `t κ z` calls**, as `Environment.capCalls`: at security
parameter `κ` and input `z`, the program of `Z` run while it has made at most `t κ z` calls in
total, counting device operations, port calls and private samples alike, as
`QEnvironmentOn.PolyBounded` does. It outputs `false` in place of a call beyond the cap. The
register and the initial state are those of `Z`. -/
def capCalls (t : ℕ → List Bool → ℕ) (Z : QEnvironmentOn L S) : QEnvironmentOn L S where
  Reg := Z.Reg
  wires := Z.wires
  init := Z.init
  prog κ z := (fun r => r.getD false) <$> OracleComp.capCalls (fun _ => 1) (t κ z) (Z.prog κ z)

/-- The capped environment's program at `κ` and `z` is the program of `Z` capped at `t κ z`
calls. -/
@[simp] theorem capCalls_prog (t : ℕ → List Bool → ℕ) (Z : QEnvironmentOn L S) (κ : ℕ)
    (z : List Bool) :
    (Z.capCalls t).prog κ z =
      (fun r => r.getD false) <$> OracleComp.capCalls (fun _ => 1) (t κ z) (Z.prog κ z) := rfl

/-- **The capped environment makes at most `t κ z` calls**, whatever its inputs. -/
theorem isQueryBounded_capCalls (t : ℕ → List Bool → ℕ) (Z : QEnvironmentOn L S) (κ : ℕ)
    (z : List Bool) : OracleComp.IsQueryBounded ((Z.capCalls t) κ z) (t κ z) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.capCalls _ _ _)

/-- **A quantum environment within the cap is its own cap.** -/
theorem capCalls_eq_of_isQueryBounded {Z : QEnvironmentOn L S} {t : ℕ → List Bool → ℕ}
    (h : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (t κ z)) : Z.capCalls t = Z := by
  have key : (Z.capCalls t).prog = Z.prog := by
    funext κ z
    rw [capCalls_prog, OracleComp.capCalls_eq_of_isCostBounded (h κ z), Functor.map_map]
    exact id_map _
  cases Z
  exact congrArg (@QEnvironmentOn.mk _ _ _ _ _ _) key

/-- **A run within the cap is the run of the capped environment**, as
`Environment.runWith_capCalls`. Against a stateful oracle answering the private samples and the
calls of the environment's program at `κ` and `z`, from the state `s`, if every supported run
records at most `t κ z` calls, the capped environment runs as `Z`. -/
theorem runWith_capCalls {σ : Type} (t : ℕ → List Bool → ℕ) (Z : QEnvironmentOn L S) (κ : ℕ)
    (z : List Bool)
    (oracle : (q : ℕ ⊕ (QOp (Z.Reg κ) ⊕ (Σ g : ι, L κ g ↪ Z.Reg κ))) →
      StateT σ PMF (probOracleSpec (QPorts (Z.Reg κ) (L κ) S) q))
    {s : σ}
    (h : ∀ (result : Bool) (s' : σ)
      (transcript : OracleComp.Transcript (probOracleSpec (QPorts (Z.Reg κ) (L κ) S))),
      (result, s', transcript) ∈
          (OracleComp.runWith (OracleComp.withTranscript oracle) (Z κ z) (s, [])).support →
        transcript.length ≤ t κ z) :
    OracleComp.runWith oracle ((Z.capCalls t) κ z) s = OracleComp.runWith oracle (Z κ z) s := by
  have hid : (Prod.map (fun r : Option Bool => r.getD false) id ∘ Prod.map some id :
      Bool × σ → Bool × σ) = id := funext fun _ => rfl
  change OracleComp.runWith oracle ((Z.capCalls t).prog κ z) s = _
  rw [capCalls_prog, OracleComp.runWith_map,
    OracleComp.runWith_capCalls (cost := fun _ => 1) oracle (by simpa using h), PMF.map_comp, hid,
    PMF.map_id]

end QEnvironmentOn

end Cslib.Crypto.Protocols.UC.Quantum
