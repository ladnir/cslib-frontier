/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Wrappers
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.PolyTime

/-!
# Word programs for parallel quantum machines

## Main definitions

* `sumLend` picks the lending equivalence for a request's summand.
* `renameQuery` relabels a word program's channel.

## Main results

* `renameQuery_ppt` preserves strict oracle PPT under channel relabeling.
* `qLowerWith_deviceAt` relates typed wire placement to word program relabeling.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum
namespace FullParallel

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The vacuous lending equivalence on a closed machine's imported port. -/
abbrev emptyLend (_ : ℕ) (q : Empty) : Empty ≃ Fin 0 := q.elim

/-- Use the lending equivalence for the summand selected by a request. -/
@[expose] def sumLend {nA nB : Type} {LA : ℕ → nA → Type} {LB : ℕ → nB → Type}
    {cardA : ℕ → nA → ℕ} {cardB : ℕ → nB → ℕ}
    (lendA : ∀ κ q, LA κ q ≃ Fin (cardA κ q)) (lendB : ∀ κ q, LB κ q ≃ Fin (cardB κ q))
    (κ : ℕ) (q : nA ⊕ nB) : Sum.elim (LA κ) (LB κ) q ≃ Fin (Sum.elim (cardA κ) (cardB κ) q) :=
  Sum.rec (motive := fun q => Sum.elim (LA κ) (LB κ) q ≃ Fin (Sum.elim (cardA κ) (cardB κ) q))
    (lendA κ) (lendB κ) q

/-- Relabel an exported word request without imposing a reply cap on the underlying word program. -/
@[expose] def renameQuery {Op Op' : Type} (f : Op → Op') (q : Op × List Bool) :
    FunctionOracleComp Op' (List Bool) :=
  ProbOracleComp.query (f q.1, q.2)

/-- Relabeling oracle channels can only restrict the set of possible outcomes. -/
theorem support_renameQuery_subset {Op Op' α : Type} (f : Op → Op')
    (prog : FunctionOracleComp Op α) :
    OracleComp.support (ProbOracleComp.simulate (renameQuery f) prog)
      ⊆ OracleComp.support prog := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

/-- Channel relabeling is strict oracle PPT. The original clock bounds inspected reply prefixes. -/
theorem renameQuery_ppt {Op Op' α β : Type} [DecidableEq Op] [DecidableEq Op'] [Finite Op']
    {input : α ↪ List Bool} {output : β ↪ List Bool} {prog : α → FunctionOracleComp Op β}
    (h : IsOraclePPTOn input output prog) (f : Op → Op') :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate (renameQuery f) (prog a)) := by
  obtain ⟨hfinite, k, C, hC, machine, c, d, hrealize⟩ := h
  let _ := hfinite
  let _ := hC
  let e := encProd (encFinite Op) encBits
  let fuel (a : α) := c * ((input a).length + 1) ^ d
  let capped (a : α) (q : Op × List Bool) : FunctionOracleComp Op' (List Bool) :=
    List.take (fuel a) <$> renameQuery f q
  have hfuel : ComputableInPolyTime fuel input encUnary := by
    unfold fuel
    polytime
  have hhandler : IsOraclePPTOn (encProd input e) encBits fun p => capped p.1 p.2 := by
    have ho : ComputableInPolyTime f (encFinite Op) (encFinite Op') := of_finite _
    exact IsOraclePPTOn.query_take_with (ho.comp ((fst _ _).comp (snd _ _)))
      ((snd _ _).comp (snd _ _)) (hfuel.comp (fst _ _))
  have hsim := (IsOraclePPTOn.of_machine (input := input) machine c d).isOraclePPTOn_simulate
    (operationEncoding := encFinite Op) (handler := capped) (prepare := id) id' hhandler
  refine IsOraclePPTOn.iff_encoded.mpr (hsim.congr fun a State oracle s => ?_)
  change ProbOracleComp.runWith oracle
    (ProbOracleComp.simulate (capped a) (machine.runOracle (fuel a) (input a))) s =
    ProbOracleComp.runWith oracle (output <$> ProbOracleComp.simulate (renameQuery f) (prog a)) s
  have hstep : ProbOracleComp.simulate (capped a) (machine.runOracle (fuel a) (input a)) =
      ProbOracleComp.simulate (renameQuery f) (machine.runOracle (fuel a) (input a)) := by
    conv_rhs => rw [machine.runOracle_eq_simulate_take (fuel a) (input a)]
    rw [ProbOracleComp.simulate_simulate]
    congr 1
  rw [hstep, ProbOracleComp.runWith_simulate, ← hrealize a State _ s,
    ← ProbOracleComp.runWith_simulate, ProbOracleComp.simulate_map]

/-- A device-only closed word program can run in any larger word interface. -/
@[expose] def addChannels {Ch : Type} : DeviceOperation ⊕ WordInterface.empty.Channel →
  DeviceOperation ⊕ Ch :=
  Sum.elim Sum.inl Empty.elim

/-- Lowering after placing a closed activation agrees with relabeling its device words. -/
theorem qLowerWith_deviceAt {ι V V' α : Type} {L E : ι → Type} (iE : WordInterface E)
    {card : ι → ℕ} (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V') (f : V ↪ V')
    (limit : ℕ) (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α) :
    qLowerWith iE lend pos limit (ProbOracleComp.simulate (deviceAt f) prog) =
      ProbOracleComp.simulate (renameQuery addChannels)
        (qLowerWith WordInterface.empty (emptyLend 0)
          (f.trans pos) limit prog) := by
  rw [qLowerWith, qLowerWith, ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h prog) ?_
  funext q
  rcases q with op | ⟨i, _⟩
  · simp only [deviceAt, ProbOracleComp.simulate_query]
    rw [show qLowerQuery iE lend pos limit (.inl (op.map f)) =
        lowerOp pos (op.map f) from rfl,
      show qLowerQuery WordInterface.empty (emptyLend 0) (f.trans pos) limit (.inl op) =
        lowerOp (f.trans pos) op from rfl,
      lowerOp_map]
    rcases op with ⟨k, wires, gate⟩
    cases gate with
    | unitary U =>
      simp only [lowerOp]
      split
      · simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, renameQuery]
        rfl
      · rfl
    | measure =>
      suffices ∀ (n : ℕ) (p : Fin n → ℕ),
          (measureBits (Ch := iE.Channel) n p) =
            ProbOracleComp.simulate (renameQuery addChannels)
              (measureBits (Ch := WordInterface.empty.Channel) n p) from this _ _
      intro n p
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [measureBits, DeviceProgram.requestBit, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
        rw [← ih]
        rfl
  · exact i.elim

/-- Placing a closed typed activation in an open frame preserves elementary gates. -/
theorem elementary_deviceAt {ι V V' α : Type} {L E : ι → Type} (f : V ↪ V')
    (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq prog) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (deviceAt (L := L) (E := E) f) prog) := by
  induction prog using OracleComp.induction with
  | pure a => exact OracleComp.QueriesSatisfy.pure a
  | query_bind q cont ih =>
    obtain ⟨hq, hs⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    cases q with
    | inl u =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl u)) cont =
          ProbOracleComp.sample (ProbComp.unifFin u) >>= cont by
            rw [ProbOracleComp.sample_unifFin, PFunctor.FreeM.bind_eq_bind],
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      refine OracleComp.QueriesSatisfy.bind ?_ fun a => ih a (hs a)
      rw [ProbOracleComp.sample_unifFin]
      exact OracleComp.QueriesSatisfy.query trivial
    | inr q =>
      rcases q with op | ⟨i, _⟩
      · change OracleComp.QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate
          (deviceAt (L := L) (E := E) f) (PFunctor.FreeM.bind
            (ProbOracleComp.query (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl op)) cont))
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query]
        refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query ?_) fun a =>
          ih a (hs a)
        rcases op with ⟨_, _, u | _⟩
        · exact hq
        · trivial
      · exact i.elim

end FullParallel
end Cslib.Crypto.Protocols.UC.Quantum
