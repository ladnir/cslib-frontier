/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Prefix
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Wrappers
-- The zero-state padding lemma uses the definitions of padding and basis-index relabeling.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import all CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict QPT for closed quantum UC executions

A linked environment runs on a device with a register large enough for its wire positions.
The elementary-gate and zero-initialization clauses of the certificate identify the resulting
word program's output law with the typed execution. The wire-prefix theorem gives a polynomial
bound on the size of the device.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- As `Cslib.Probability.IsPPT`, for laws produced on a quantum device: one uniform strict
oracle-PPT word program over the device channels alone (unary security parameter, auxiliary word),
and a device size, such that on every device of at least that many wires, started in `|0⟩`, the
program's output has the law `law κ z`. The threshold can depend on the input.
`IsQPT.exists_polyBounded_size` shows that a polynomial threshold always suffices. -/
def IsQPT {β : Type} (output : β ↪ List Bool) (law : ℕ → List Bool → PMF β) : Prop :=
  ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (size : ℕ → List Bool → ℕ),
    IsOraclePPT output program ∧
    ∀ κ z m, size κ z ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z) (basis fun _ => false)).map
        Prod.fst = law κ z

/-- A uniform strict-QPT law has a polynomial wire bound in the unary security parameter and
auxiliary input length. -/
theorem IsQPT.exists_polyBounded_size {β : Type} {output : β ↪ List Bool}
    {law : ℕ → List Bool → PMF β} (h : IsQPT output law) :
    ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
      (p : Polynomial ℕ), IsOraclePPT output program ∧
      ∀ κ z m, p.eval (κ + z.length) ≤ m →
        (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z)
          (basis fun _ => false)).map Prod.fst = law κ z :=
  (exists_polyBounded_size_iff output law).mp h

private theorem padState_zero {V : Type} [Wires V] (pos : WirePos V) (m : ℕ)
    (hm : ∀ v, pos v < m) :
    padState pos m hm (basis fun _ => false) = basis fun _ => false := by
  let _ := padWires pos m
  unfold padState
  rw [zeroExtend_basis, zeroIndex_zeros]
  apply DeviceState.ext
  · ext ⟨a, u⟩ ⟨b, v⟩
    simp only [relabelState_density, Matrix.submatrix_apply, bitsEquiv_apply, basis,
      pureState_apply, ket_apply, Prod.mk.injEq, and_true]
    have h (x : Fin m → Bool) :
        x ∘ posEquiv (padEquiv pos m hm) = (fun _ => false) ↔ x = (fun _ => false) :=
      ⟨fun h => funext fun i => by
        obtain ⟨j, rfl⟩ := (posEquiv (padEquiv pos m hm)).surjective i
        exact congrFun h j, fun h => by rw [h]; rfl⟩
    congr 1
    · exact if_congr (h a) rfl rfl
    · exact congrArg star (if_congr (h b) rfl rfl)
  · rfl

/-! ## Closed runs -/

/-- A closed, zero-initialized environment has a strict-QPT output law. This step applies
after the last link, independently of the types of the original ports. -/
theorem isQPT_closed (linked : QEnvironmentOn (fun _ _ => Empty) OracleSpec.empty)
    (h : linked.IsQPT WordInterface.empty (cardS := fun _ _ => 0) (fun _ e => e.elim)) :
    IsQPT encBool (fun κ z => (ProbOracleComp.runWith (closedHandler (linked.Reg κ))
      (linked κ z) (linked.init κ z)).map Prod.fst) := by
  classical
  obtain ⟨pos, hword, helem, hzero⟩ := h
  let program κ z := qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim)
    (pos κ) 0 (linked κ z)
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt
  let bound (κ : ℕ) := Finset.univ.sup (fun i : Fin (Wires.card (linked.Reg κ)) =>
    pos κ ((Wires.equiv (W := linked.Reg κ)).symm i) + 1)
  refine ⟨program, fun κ _ => bound κ, IsOraclePPTOn.isOraclePPT (hword.preprocess hprep), ?_⟩
  intro κ z m hm
  have hpos (v : linked.Reg κ) : pos κ v < m := by
    have h := Finset.le_sup (f := fun i : Fin (Wires.card (linked.Reg κ)) =>
      pos κ (Wires.equiv.symm i) + 1) (Finset.mem_univ (Wires.equiv v))
    exact Nat.lt_of_succ_le (by simpa only [Equiv.symm_apply_apply] using h.trans hm)
  have h := runWith_qLowerWith_closed (pos κ) m hpos 0 (linked κ z) (helem κ z)
    (linked.init κ z)
  rw [show linked.init κ z = basis fun _ => false from hzero κ z, padState_zero] at h
  change _ = (ProbOracleComp.runWith (closedHandler (linked.Reg κ)) (linked κ z)
    (linked.init κ z)).map Prod.fst
  rw [show linked.init κ z = basis fun _ => false from hzero κ z]
  exact h

section Run

variable {n : ℕ} {O : ℕ → Type} {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}
  [∀ κ, Wires (O κ)] {Z : QEnvironmentOn L S} {iS : WordInterface S}
  {cardS : ℕ → ι → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
  {M : (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (L κ) S}

/-- As `Environment.IsPPT.isPPT_run_of_reachable`: running a strict-QPT environment against a
closed strict-QPT machine family under a reachable reply cap is QPT in `(1^κ, z)`. -/
theorem QEnvironmentOn.IsQPT.isQPT_run_of_reachable
    (hZ : Z.IsQPT iS lendS)
    (hM : QMachine.IsQPTFamily M WordInterface.empty iS (cardI := fun _ _ => 0)
      (fun _ e => e.elim) lendS)
    (C : Finset (Fin n))
    (hcap : Computational.QReplyCap M WordInterface.empty iS (cardI := fun _ _ => 0)
      (fun _ e => e.elim) C Z) :
    Cslib.Crypto.Protocols.UC.Quantum.IsQPT encBool
      (fun κ z => (M κ C).run (Z κ z) (Z.init κ z)) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  exact isQPT_closed (Z.link M C) (hZ.link_of_reachable hM C cap hcapPoly hreach)

/-- As `Environment.IsPPT.isPPT_run`. -/
theorem QEnvironmentOn.IsQPT.isQPT_run
    (hZ : Z.IsQPT iS lendS)
    (hM : QMachine.IsQPTFamily M WordInterface.empty iS (cardI := fun _ _ => 0)
      (fun _ e => e.elim) lendS)
    (hMR : QMachine.IsReplyBounded M WordInterface.empty iS (cardI := fun _ _ => 0)
      (fun _ e => e.elim))
    (C : Finset (Fin n)) :
    Cslib.Crypto.Protocols.UC.Quantum.IsQPT encBool
      (fun κ z => (M κ C).run (Z κ z) (Z.init κ z)) := by
  exact hZ.isQPT_run_of_reachable hM C (Computational.QReplyCap.of_global Z C hMR)

end Run

/-! ## Adversary absorption and execution -/

section Exec

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- As `absorbAdversary`: the environment that runs the adversary `A` internally, lifted past the
party port (`QMachine.liftRight`, the quantum `liftAdversary`), for the corrupted parties `C`. Its
register is `Z`'s beside `A`'s. -/
@[expose] noncomputable def qAbsorbAdversary (C : Finset (Fin n))
    (A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv)
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) : QEnvironment n In Out NetQ NetR LP LN :=
  Z.link (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out)) C

/-- As `exec_eq_exec_dummy` followed by `exec_dummyAdversary`: the execution is the absorbed
environment run against the corruption-routed protocol. (`QMachine.run_comp`.) -/
theorem qExec_eq_run_qAbsorbAdversary [∀ κ, Wires (O κ)]
    (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qExec π A C Z κ z =
      ((π κ C).routeCorrupt C).run ((qAbsorbAdversary C A Z) κ z)
        ((qAbsorbAdversary C A Z).init κ z) := by
  exact QMachine.run_comp _ _ _ _

/-- Support transfer (classical `Machine.IsReplyBounded.routeCorrupt`), needed by `isQPT_exec`. -/
theorem QMachine.IsReplyBounded.routeCorrupt {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {iI : WordInterface I} {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    (h : QMachine.IsReplyBounded M iI (WordInterface.protocol party netPort) lendI) :
    QMachine.IsReplyBounded (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI := by
  obtain ⟨bound, hpoly, hle⟩ := h
  refine ⟨fun p => bound p + (party.reply none).length + 1, (hpoly.add (.const _)).add (.const _),
    fun p q => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq <;> intro pos s x hx
  · by_cases hi : i ∈ p.corrupted
    · simp only [QMachine.routeCorrupt, hi, ↓reduceIte] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · simp only [QMachine.routeCorrupt, hi, ↓reduceIte] at hx
      exact (hle p (.inl (i, inp)) pos s x hx).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · by_cases hi : i ∈ p.corrupted
    · simp only [QMachine.routeCorrupt, hi, ↓reduceIte] at hx
      erw [StateT.run_map (m := ProbOracleComp _), qLowerWith_map,
        OracleComp.mem_supportWith_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      change (encSum party.reply netPort.reply (Sum.inl y.1)).length ≤ _
      rw [encSum_inl, List.length_cons]
      exact Nat.succ_le_succ ((hle p (.inl (i, inp)) pos s y hy).trans (Nat.le_add_right _ _))
    · simp only [QMachine.routeCorrupt, hi, ↓reduceIte] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      change (encSum party.reply netPort.reply (Sum.inl none)).length ≤ _
      rw [encSum_inl, List.length_cons]
      exact Nat.succ_le_succ (Nat.le_add_left _ _)
  · simp only [QMachine.routeCorrupt] at hx
    erw [StateT.run_map (m := ProbOracleComp _), qLowerWith_map,
        OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (encSum party.reply netPort.reply (Sum.inr y.1)).length ≤ _
    rw [encSum_inr, List.length_cons]
    exact Nat.succ_le_succ ((hle p (.inr nq) pos s y hy).trans (Nat.le_add_right _ _))

/-- Support transfer (classical `Machine.IsReplyBounded.liftRight`), needed by `isQPT_exec`. -/
theorem QMachine.IsReplyBounded.liftRight {ιL ιR ιE : Type} {LL : ℕ → ιL → Type}
    {Lt : ιL → Type} {LR : ℕ → ιR → Type} {R : ιR → Type} {LE : ℕ → ιE → Type} {E : ιE → Type}
    {iL : WordInterface Lt} {iR : WordInterface R} {iE : WordInterface E}
    {cardL : ℕ → ιL → ℕ} {lendL : ∀ κ l, LL κ l ≃ Fin (cardL κ l)}
    {cardR : ℕ → ιR → ℕ} {lendR : ∀ κ r, LR κ r ≃ Fin (cardR κ r)}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) R (LE κ) E}
    (h : QMachine.IsReplyBounded M iR iE lendR) :
    QMachine.IsReplyBounded (fun κ C => (M κ C).liftRight (LL κ) Lt) (iL.sum iR) (iL.sum iE)
      (cardI := fun κ => Sum.elim (cardL κ) (cardR κ))
      (fun κ i => Sum.rec (motive := fun i => Sum.elim (LL κ) (LR κ) i ≃
        Fin (Sum.elim (cardL κ) (cardR κ) i)) (lendL κ) (lendR κ) i) := by
  obtain ⟨bound, hpoly, hle⟩ := h
  obtain ⟨leftBound, leftPoly, hleft⟩ := iL.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + leftBound p, hpoly.add leftPoly, fun p q pos s x hx => ?_⟩
  cases q with
  | inl q =>
    rw [QMachine.liftRight_handle_inl, qLowerWith_map] at hx
    simp only [qLowerWith, ProbOracleComp.simulate_query, qLowerQuery] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩ := hx
    exact (hleft p q w).trans (Nat.le_add_left _ _)
  | inr q =>
    rw [QMachine.liftRight_handle_inr] at hx
    let prog := ((M p.secParam p.corrupted).handle q).run s
    have heq : (WordInterface.PortMap.inr iL iR).qAdapt
        (LK := Sum.elim (LL p.secParam) (LR p.secParam)) prog =
        ProbOracleComp.simulate (liftImports (LL p.secParam) Lt) prog :=
      congrArg (ProbOracleComp.simulate · prog)
        (funext fun | .inl _ => rfl | .inr _ => id_map _)
    let lend (i) : Sum.elim (LL p.secParam) (LR p.secParam) i ≃
        Fin (Sum.elim (cardL p.secParam) (cardR p.secParam) i) :=
      Sum.rec (motive := fun i => Sum.elim (LL p.secParam) (LR p.secParam) i ≃
        Fin (Sum.elim (cardL p.secParam) (cardR p.secParam) i))
        (lendL p.secParam) (lendR p.secParam) i
    have hs := (WordInterface.PortMap.inr iL iR).support_qLowerWith_adapt
      (fun _ _ => rfl) lend pos p.replyBound prog
    erw [heq] at hs
    have hx := (Set.ext_iff.mp hs x).mp hx
    exact (hle p q pos s x hx).trans (Nat.le_add_right _ _)

variable {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {adv : WordPort AdvQ AdvR} {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
  {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
  {cardA : ℕ → AdvQ → ℕ} {lendA : ∀ κ a, LAdv κ a ≃ Fin (cardA κ a)}

/-- As `Environment.IsPPT.absorbAdversary_of_reachable`. The proof uses Q3a's
`QAdversary.IsQPT.liftAdversary`, whose port-form lendCard `hcardP` it takes. -/
theorem QEnvironmentOn.IsQPT.absorbAdversary_of_reachable
    {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv}
    (hZ : Z.IsQPT (WordInterface.exec party adv) (cardS := fun κ => Sum.elim (cardP κ) (cardA κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LAdv κ) q ≃
        Fin (Sum.elim (cardP κ) (cardA κ) q)) (lendP κ) (lendA κ) q))
    (hcardP : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (hA : A.IsQPT (WordInterface.net net) adv lendN lendA) (C : Finset (Fin n))
    (hcap : Computational.QReplyCap (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out))
      (WordInterface.protocol party net) (WordInterface.exec party adv)
      (cardI := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q) C Z) :
    (qAbsorbAdversary C A Z).IsQPT (WordInterface.exec party net)
      (cardS := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q) := by
  obtain ⟨cap, hpoly, hreach⟩ := hcap
  exact hZ.link_of_reachable (hA.liftAdversary lendP hcardP) C cap hpoly hreach

/-- As `Environment.IsPPT.absorbAdversary`. The proof uses Q3a's
`QAdversary.IsQPT.liftAdversary`, whose port-form lendCard `hcardP` it takes. -/
theorem QEnvironmentOn.IsQPT.absorbAdversary
    {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv}
    (hZ : Z.IsQPT (WordInterface.exec party adv) (cardS := fun κ => Sum.elim (cardP κ) (cardA κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LAdv κ) q ≃
        Fin (Sum.elim (cardP κ) (cardA κ) q)) (lendP κ) (lendA κ) q))
    (hcardP : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (hA : A.IsQPT (WordInterface.net net) adv lendN lendA)
    (hAR : QMachine.IsReplyBounded A.machine (WordInterface.net net) (WordInterface.net adv) lendN)
    (C : Finset (Fin n)) :
    (qAbsorbAdversary C A Z).IsQPT (WordInterface.exec party net)
      (cardS := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q) := by
  exact hZ.absorbAdversary_of_reachable hcardP hA C
    (Computational.QReplyCap.of_global Z C (hAR.liftRight (iL := WordInterface.net party)))

variable [∀ κ, Wires (O κ)]

/-- As `isPPT_exec_of_reachable`. The proof uses Q3a's `QAdversary.IsQPT.liftAdversary`,
`QProtocol.IsQPT.routeCorrupt`, and Q3a's lemma deriving `hcardP` from `hπ`. -/
theorem isQPT_exec_of_reachable
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv}
    {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsQPT party net lendP lendN)
    (hA : A.IsQPT (WordInterface.net (WordPort.sum party net)) adv
      (cardI := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q) lendA)
    (hZ : Z.IsQPT (WordInterface.exec party adv) (cardS := fun κ => Sum.elim (cardP κ) (cardA κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LAdv κ) q ≃
        Fin (Sum.elim (cardP κ) (cardA κ) q)) (lendP κ) (lendA κ) q))
    (C : Finset (Fin n))
    (capA : Computational.QReplyCap (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out))
      (WordInterface.protocol party (WordPort.sum party net)) (WordInterface.exec party adv)
      (cardI := fun κ => Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)) q ≃
          Fin (Sum.elim (cardP κ) (Sum.elim (cardP κ) (cardN κ)) q)) (lendP κ)
        (fun r => Sum.rec (motive := fun r => Sum.elim (LP κ) (LN κ) r ≃
          Fin (Sum.elim (cardP κ) (cardN κ) r)) (lendP κ) (lendN κ) r) q) C Z)
    (capπ : Computational.QReplyCap (fun κ C => (π κ C).routeCorrupt C) WordInterface.empty
      (WordInterface.exec party (WordPort.sum party net)) (cardI := fun _ _ => 0)
      (fun _ e => e.elim) C (qAbsorbAdversary C A Z)) :
    Cslib.Crypto.Protocols.UC.Quantum.IsQPT encBool (fun κ z => qExec π A C Z κ z) := by
  simp only [qExec_eq_run_qAbsorbAdversary]
  exact (hZ.absorbAdversary_of_reachable hπ.lendCard_party hA C capA).isQPT_run_of_reachable
    (hπ.routeCorrupt hparty) C capπ

/-- As `isPPT_exec`. The proof uses Q3a's `QAdversary.IsQPT.liftAdversary`,
`QProtocol.IsQPT.routeCorrupt`, and Q3a's lemma deriving `hcardP` from `hπ`. -/
theorem isQPT_exec
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv}
    {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsQPT party net lendP lendN)
    (hπR : QMachine.IsReplyBounded π WordInterface.empty (WordInterface.protocol party net)
      (cardI := fun _ _ => 0) (fun _ e => e.elim))
    (hA : A.IsQPT (WordInterface.net (WordPort.sum party net)) adv
      (cardI := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q) lendA)
    (hAR : QMachine.IsReplyBounded A.machine (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv) (cardI := fun κ => Sum.elim (cardP κ) (cardN κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LN κ) q ≃
        Fin (Sum.elim (cardP κ) (cardN κ) q)) (lendP κ) (lendN κ) q))
    (hZ : Z.IsQPT (WordInterface.exec party adv) (cardS := fun κ => Sum.elim (cardP κ) (cardA κ))
      (fun κ q => Sum.rec (motive := fun q => Sum.elim (LP κ) (LAdv κ) q ≃
        Fin (Sum.elim (cardP κ) (cardA κ) q)) (lendP κ) (lendA κ) q))
    (C : Finset (Fin n)) :
    Cslib.Crypto.Protocols.UC.Quantum.IsQPT encBool (fun κ z => qExec π A C Z κ z) := by
  exact isQPT_exec_of_reachable hparty hπ hA hZ C
    (Computational.QReplyCap.of_global Z C (hAR.liftRight (iL := WordInterface.net party)))
    (Computational.QReplyCap.of_global _ C hπR.routeCorrupt)

end Exec

end Cslib.Crypto.Protocols.UC.Quantum
