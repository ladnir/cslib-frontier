/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security

/-!
# A random-oracle-shaped hybrid shared by honest parties and the adversary

`roHybrid` is a small functionality shaped like a random oracle; it is defined here and not
exported. Its state is a table `Bool → Bool` sampled uniformly at initialization. Honest parties
look entries up on its classical port; the adversary queries it on its quantum port, which applies
the oracle unitary `|x, y⟩ ↦ |x, y ⊕ H x⟩` to two wires the adversary lends.

The honest party of `lookupProtocol` answers an input `a` with the table entry at `a`. The
environment asks the party for the entry at `a`, then has the adversary query the hybrid's quantum
port at `a` and read the answer wire. Both answers are the same entry of the same table:
`lookup_law` gives the joint law of the two answers as the law of `(H a, H a)` for a uniform table
`H`, and `lookup_agree` says they always agree.

In the ideal world a simulator built with `implementPorts` answers the adversary's oracle queries
from its own table and programs an entry when the adversary makes a network call. Because its two
ports share one state, an oracle query made after the network activation sees the programmed
value, while the answer given before it is unchanged (`programmed_law`).
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumSharedOracle

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### Helpers -/

/-- A linked machine whose initial state is a function of a sample runs the program from it. -/
theorem link_of_init_map {ιI ιE α β : Type} {I : ιI → Type} {E : ιE → Type} (M : Machine I E)
    (X : ProbComp β) (g : β → M.State) (h : M.init = g <$> X) (Z : ProbOracleComp E α) :
    M.link Z = ProbOracleComp.sample X >>= fun x => Prod.fst <$> M.runFrom Z (g x) := by
  unfold Machine.link
  rw [h, ProbOracleComp.sample_map, bind_map_left]

theorem jointHandler_unitary {a b k : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (w : Fin k ↪ Fin a ⊕ Fin b) (U : Gate k) (s : DeviceState (a + b) Ref σ) :
    jointHandler ⟨k, w, .unitary U⟩ s =
      PMF.pure (α := QDevice (Fin a ⊕ Fin b) ⟨k, w, .unitary U⟩ × DeviceState (a + b) Ref σ)
        ((), s.evolve (place (w.trans finSumFinEquiv.toEmbedding) U)) :=
  rfl

theorem jointHandler_measure {a b k : ℕ} {Ref σ : Type} [Fintype Ref] [DecidableEq Ref]
    (w : Fin k ↪ Fin a ⊕ Fin b) (s : DeviceState (a + b) Ref σ) :
    jointHandler ⟨k, w, .measure⟩ s =
      s.measure (fun x => x ∘ (w.trans finSumFinEquiv.toEmbedding)) :=
  rfl

/-- A computational basis state with a trivial reference. -/
noncomputable def basis {N : ℕ} (x : Fin N → Bool) : DeviceState N Unit Unit :=
  ⟨pureState (ket (x, ())), isDensityMatrix_pureState (norm_ket _), ()⟩

theorem measure_basis {N : ℕ} {O : Type} [DecidableEq O] (x : Fin N → Bool)
    (read : (Fin N → Bool) → O) : (basis x).measure read = PMF.pure (read x, basis x) := by
  apply DeviceState.measure_eq_pure_of_branch
  ext ⟨u, _⟩ ⟨v, _⟩
  rw [classicalDensityBranch_apply]
  simp only [basis, pureState_apply, ket_apply, Function.comp_apply, Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

/-- A placed classical reversible gate sends a basis state to the basis state `y` that agrees with
the permuted bits on the gate's wires and with the old ones elsewhere. -/
theorem evolve_basis_ofPerm {N k : ℕ} (w : Fin k ↪ Fin N) (σ : Equiv.Perm (Fin k → Bool))
    (x y : Fin N → Bool) (hy : ∀ i, y (w i) = σ (x ∘ w) i)
    (hoff : ∀ j, (¬∃ i, w i = j) → y j = x j) :
    (basis x).evolve (place w (Gate.ofPerm σ)) = basis y := by
  have hy' : (splitEquiv w).symm (σ (x ∘ w), (splitEquiv w x).2) = y := by
    funext j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [splitEquiv_symm_apply_wire, hy]
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, hoff j hj, splitEquiv_apply_snd]
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    simp only [basis]
    rw [← prodState_ket x (), densityConj_kronecker_pureState, ← prodState_ket y ()]
    congr 2
    rw [← hy', ← PlacedGate.eval_ofPerm_ket σ w x]
    rfl
  · rfl

/-! ### The hybrid -/

/-- The oracle permutation `|x, y⟩ ↦ |x, y ⊕ H x⟩` on two bits. -/
def xorBits (H : Bool → Bool) (x : Fin 2 → Bool) : Fin 2 → Bool := ![x 0, x 1 ^^ H (x 0)]

theorem xorBits_involutive (H : Bool → Bool) : Function.Involutive (xorBits H) := fun x => by
  funext i
  fin_cases i <;> simp [xorBits]

/-- The oracle unitary of the table `H`. -/
noncomputable def oracleGate (H : Bool → Bool) : Gate 2 :=
  Gate.ofInvolutive (xorBits H) (xorBits_involutive H)

/-- A random-oracle-shaped functionality: a uniform table, classical lookups for honest parties,
and the oracle unitary on two lent wires for the adversary. -/
noncomputable def roHybrid :
    QFunctionality (fun _ : Bool => Bool) (fun _ : Unit => Fin 2) (fun _ : Unit => Unit) where
  State := Bool → Bool
  init := ProbComp.uniform (Bool → Bool)
  onClassical a := fun H => pure (H a, H)
  onQuantum _ := fun H => do
    let _ ← ProbOracleComp.query (spec := QDevice (Fin 2))
      ⟨2, Function.Embedding.refl _, .unitary (oracleGate H)⟩
    pure ((), H)

/-! ### The protocol, the adversary and the environment -/

/-- One honest party that answers an input `a` with the hybrid's entry at `a`. -/
abbrev lookupProtocol : GlobalProtocol 1 Bool Bool Unit Unit (fun _ : Bool => Bool) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (_, a) => fun s => do
          let v ← ProbOracleComp.query (spec := fun _ : Bool => Bool) a
          pure (some v, s)
      | .inr _ => fun s => pure ((), s) }

/-- Flip a bit when `a` is set. -/
def flipIf (a : Bool) (x : Fin 1 → Bool) : Fin 1 → Bool := fun _ => x 0 ^^ a

theorem flipIf_involutive (a : Bool) : Function.Involutive (flipIf a) := fun x => by
  funext i
  fin_cases i
  simp [flipIf]

/-- Prepare the address `a` on a wire in state `0`. -/
noncomputable def setGate (a : Bool) : Gate 1 := Gate.ofInvolutive (flipIf a) (flipIf_involutive a)

abbrev AdvPorts := QPorts (Fin 2 ⊕ Fin 0) (fun _ : Unit => Fin 2) (fun _ : Unit => Unit) ⊕ₒ
  netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)

/-- The adversary's first wire. -/
def wire₀ : Fin 1 ↪ Fin 2 ⊕ Fin 0 := ⟨fun _ => .inl 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The adversary's second wire. -/
def wire₁ : Fin 1 ↪ Fin 2 ⊕ Fin 0 := ⟨fun _ => .inl 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- On `a`, prepare `|a, 0⟩` on its two wires, query the hybrid on them, and read the answer. -/
noncomputable abbrev querier :
    QAdversary 1 Bool Bool Unit Unit Bool Bool (fun _ => 0) (fun _ => 2)
      (fun _ : Unit => Fin 2) (fun _ : Unit => Unit) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle a s := do
      let _ ← ProbOracleComp.query (spec := AdvPorts)
        (.inl (.inl ⟨1, wire₀, .unitary (setGate a)⟩))
      let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inr ⟨(), Function.Embedding.inl⟩))
      let v ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl ⟨1, wire₁, .measure⟩))
      pure (v 0, s) }

abbrev EnvPorts := qexecSpec 1 Bool Bool Bool Bool (Fin 0) (Fin 0)

/-- The environment has no wires and lends none. -/
def lend : Fin 0 ↪ Fin 0 := Function.Embedding.refl _

/-- Ask the honest party for the entry at `a`, then the adversary, and report `f` of the two
answers. -/
def lookupEnv (a : Bool) (f : Bool → Bool → Bool) :
    QEnvironment 1 Bool Bool Bool Bool (fun _ => 0) (fun _ => 0) := fun _ _ => do
  let v ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inl (0, a)))
  let w ← ProbOracleComp.query (spec := EnvPorts) (.inr (.inr ⟨a, lend⟩))
  pure (f (v.getD false) w)

/-! ### Running the world -/

noncomputable abbrev LookupWorld (κ : ℕ) :=
  world lookupProtocol (fun _ => roHybrid) querier ∅ 0 κ

/-- The world's state when the hybrid holds the table `H`. -/
noncomputable def tableState (κ : ℕ) (H : Bool → Bool) : (LookupWorld κ).State := ((), (), H)

theorem init_world (κ : ℕ) :
    (LookupWorld κ).init = tableState κ <$> ProbComp.uniform (Bool → Bool) := by
  rfl

/-- Where the adversary's wires lie in the joint register. -/
abbrev advWires : Fin 2 ↪ Fin 0 ⊕ Fin 2 := Function.Embedding.inl.trans (resolve lend)

theorem step_party (κ : ℕ) (H : Bool → Bool) (a : Bool) :
    ((LookupWorld κ).handle (.inr (.inl (0, a)))).run (tableState κ H) =
      pure (some (H a), tableState κ H) := by
  rfl

theorem step_query (κ : ℕ) (H : Bool → Bool) (a : Bool) :
    ((LookupWorld κ).handle (.inr (.inr ⟨a, lend⟩))).run (tableState κ H) = (do
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
        ⟨1, wire₀.trans (resolve lend), .unitary (setGate a)⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
        ⟨2, (Function.Embedding.refl _).trans advWires, .unitary (oracleGate H)⟩
      let v ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
        ⟨1, wire₁.trans (resolve lend), .measure⟩
      pure (v 0, tableState κ H)) := by
  rfl

theorem run_lookup (κ : ℕ) (z : List Bool) (a : Bool) (f : Bool → Bool → Bool)
    (H : Bool → Bool) :
    (LookupWorld κ).runFrom (lookupEnv a f κ z) (tableState κ H) = (do
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
        ⟨1, wire₀.trans (resolve lend), .unitary (setGate a)⟩
      let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
        ⟨2, (Function.Embedding.refl _).trans advWires, .unitary (oracleGate H)⟩
      let v ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
        ⟨1, wire₁.trans (resolve lend), .measure⟩
      pure (f (H a) (v 0), tableState κ H)) := by
  simp only [lookupEnv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rw [step_party]
  simp only [pure_bind]
  rw [step_query]
  simp only [bind_assoc, pure_bind, Option.getD_some]

/-! ### The device computation -/

/-- Flipping the first of two wires by `a`. -/
theorem set_first (w : Fin 1 ↪ Fin (0 + 2)) (hw : w 0 = 0) (x y a : Bool) :
    (basis (N := 0 + 2) ![x, y]).evolve (place w (setGate a)) = basis ![x ^^ a, y] := by
  apply evolve_basis_ofPerm
  · refine Fin.forall_fin_one.mpr ?_
    change ![x ^^ a, y] (w 0) = (![x, y] (w 0) ^^ a)
    rw [hw]
    rfl
  · intro j hj
    fin_cases j
    · exact absurd ⟨0, hw⟩ hj
    · rfl

/-- Flipping the second of two wires by `a`. -/
theorem set_second (w : Fin 1 ↪ Fin (0 + 2)) (hw : w 0 = 1) (x y a : Bool) :
    (basis (N := 0 + 2) ![x, y]).evolve (place w (setGate a)) = basis ![x, y ^^ a] := by
  apply evolve_basis_ofPerm
  · refine Fin.forall_fin_one.mpr ?_
    change ![x, y ^^ a] (w 0) = (![x, y] (w 0) ^^ a)
    rw [hw]
    rfl
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd ⟨0, hw⟩ hj

/-- The oracle unitary on two wires in a basis state. -/
theorem oracle_wires (w : Fin 2 ↪ Fin (0 + 2)) (hw : ∀ i, w i = i) (H : Bool → Bool)
    (x y : Bool) :
    (basis (N := 0 + 2) ![x, y]).evolve (place w (oracleGate H)) = basis ![x, y ^^ H x] := by
  apply evolve_basis_ofPerm
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change ![x, y ^^ H x] (w 0) = ![x, y] (w 0)
      rw [hw]
      rfl
    · change ![x, y ^^ H x] (w 1) = (![x, y] (w 1) ^^ H (![x, y] (w 0)))
      rw [hw, hw]
      rfl
  · intro j hj
    exact absurd ⟨j, hw j⟩ hj

/-! ### Results -/

/-- **One table behind both ports.** The honest party's classical answer and the adversary's
quantum query at the same address have the joint law of `(H a, H a)` for a uniform table `H`. -/
theorem lookup_law (κ : ℕ) (z : List Bool) (a : Bool) (f : Bool → Bool → Bool) :
    qexec lookupProtocol (fun _ => roHybrid) querier ∅ (lookupEnv a f) κ z
        (basis ![false, false]) =
      (Probability.PMF.uniformOfFintype (Bool → Bool)).map fun H => f (H a) (H a) := by
  unfold qexec
  rw [link_of_init_map _ _ _ (init_world κ), ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_uniform, PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1
  funext H
  rw [run_lookup]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, jointHandler_unitary, jointHandler_measure, PMF.pure_bind]
  rw [set_first _ rfl, oracle_wires _ (fun i => by fin_cases i <;> rfl), measure_basis]
  erw [PMF.pure_bind, PMF.pure_map]
  simp only [Bool.false_xor]
  rfl

/-- The two answers always agree. -/
theorem lookup_agree (κ : ℕ) (z : List Bool) (a : Bool) :
    qexec lookupProtocol (fun _ => roHybrid) querier ∅ (lookupEnv a (· == ·)) κ z
        (basis ![false, false]) = PMF.pure true := by
  rw [lookup_law]
  simp only [beq_self_eq_true]
  exact PMF.map_const _ _

/-! ### A simulator that programs its copy of the oracle

In the ideal world a simulator runs the adversary and answers its oracle queries from a private
table, through `implementPorts`. `programmer p` starts from the all-`false` table and, on every
network call of the adversary, programs the entry at `p` to `true`. Its oracle port and its network
port share one state, so the write made in a network activation is seen by every later oracle
query (`programmed_law`), while an answer the adversary already reported stays as it was. -/

/-- The adversary's commands: query the oracle at an address, or make a network call. -/
inductive Cmd | ask (a : Bool) | ping

/-- On `ask a`, query the oracle at `a` on its two wires, read the answer and reset the wires to
`|00⟩`; on `ping`, make one network call. -/
noncomputable abbrev asker :
    QAdversary 1 Bool Bool Unit Unit Cmd Bool (fun _ => 0) (fun _ => 2)
      (fun _ : Unit => Fin 2) (fun _ : Unit => Unit) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .ask a => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts)
            (.inl (.inl ⟨1, wire₀, .unitary (setGate a)⟩))
          let _ ← ProbOracleComp.query (spec := AdvPorts)
            (.inl (.inr ⟨(), Function.Embedding.inl⟩))
          let v ← ProbOracleComp.query (spec := AdvPorts) (.inl (.inl ⟨1, wire₁, .measure⟩))
          let _ ← ProbOracleComp.query (spec := AdvPorts)
            (.inl (.inl ⟨1, wire₀, .unitary (setGate a)⟩))
          let _ ← ProbOracleComp.query (spec := AdvPorts)
            (.inl (.inl ⟨1, wire₁, .unitary (setGate (v 0))⟩))
          pure (v 0, s)
      | .ping => fun s => do
          let _ ← ProbOracleComp.query (spec := AdvPorts) (.inr (.inr ()))
          pure (false, s) }

/-- The ideal protocol: one dummy party and a trivial network port. -/
abbrev idealProtocol : Protocol 1 Bool Bool Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure ((), s) }

/-- No hybrid in the ideal world. -/
abbrev noHybrid : ℕ → QFunctionality OracleSpec.empty (fun _ : Empty => Empty)
    OracleSpec.empty := fun _ => QFunctionality.none

/-- The simulator's own ports: its device, no oracle port, and the network port. -/
abbrev SimPorts := QPorts (Fin 2 ⊕ Fin 0) (fun _ : Empty => Empty) OracleSpec.empty ⊕ₒ
  netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)

/-- The machine a simulator puts behind the adversary: it serves the oracle port with the oracle
unitary of its own table on the wires the adversary lends, and answers each network call by
programming the entry at `p` to `true`. Device calls pass through. -/
noncomputable def programmer (p : Bool) :
    Machine (QPorts (Fin 2 ⊕ Fin 0) (fun _ : Empty => Empty) OracleSpec.empty ⊕ₒ
        netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (QPorts (Fin 2 ⊕ Fin 0) (fun _ : Unit => Fin 2) (fun _ : Unit => Unit) ⊕ₒ
        netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) :=
  implementPorts (St := Bool → Bool) (pure fun _ => false)
    (fun _ e T => do
      let _ ← ProbOracleComp.query (spec := SimPorts)
        (.inl (.inl ⟨2, (Function.Embedding.refl _).trans e, .unitary (oracleGate T)⟩))
      pure ((), T))
    (fun _ T => pure (.inr (), Function.update T p true))

/-- The simulator: the adversary run behind `programmer p`. -/
noncomputable abbrev simulator (p : Bool) :
    QAdversary 1 Bool Bool Unit Unit Cmd Bool (fun _ => 0) (fun _ => 2)
      (fun _ : Empty => Empty) OracleSpec.empty :=
  fun κ C => (asker κ C).comp (programmer p)

/-! The two other shapes of shim: one that forwards every oracle query of the adversary, with its
lent wires, to the simulator's own oracle port, and one that answers queries at `true` itself on
the lent wires and forwards the others. -/

/-- The simulator's ports when it has an oracle port shaped like the adversary's. -/
abbrev OraclePorts := QPorts (Fin 2 ⊕ Fin 0) (fun _ : Bool => Fin 2) (fun _ : Bool => Unit) ⊕ₒ
  netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)

/-- Forward every oracle query, with the lent wires, to the simulator's own oracle port. -/
example : Machine OraclePorts OraclePorts :=
  implementPorts (St := PUnit) (pure PUnit.unit)
    (fun q e => StateT.lift (ProbOracleComp.query (spec := OraclePorts) (.inl (.inr ⟨q, e⟩))))
    (fun j => StateT.lift (ProbOracleComp.query (spec := OraclePorts) (.inr j)))

/-- Answer queries at `true` with the oracle unitary of the private table `T` on the lent wires,
and forward queries at `false` to the simulator's own oracle port. -/
noncomputable example : Machine OraclePorts OraclePorts :=
  implementPorts (St := Bool → Bool) (pure fun _ => false)
    (fun q e T => match q with
      | true => do
          let _ ← ProbOracleComp.query (spec := OraclePorts)
            (.inl (.inl ⟨2, e, .unitary (oracleGate T)⟩))
          pure ((), T)
      | false => do
          let r ← ProbOracleComp.query (spec := OraclePorts) (.inl (.inr ⟨false, e⟩))
          pure (r, T))
    (fun j T => do
      let r ← ProbOracleComp.query (spec := OraclePorts) (.inr j)
      pure (r, T))

abbrev SimEnvPorts := qexecSpec 1 Bool Bool Cmd Bool (Fin 0) (Fin 0)

/-- Query the oracle at `a` through the adversary, let it make a network call, query `a` again,
and report `f` of the two answers. -/
def programEnv (a : Bool) (f : Bool → Bool → Bool) :
    QEnvironment 1 Bool Bool Cmd Bool (fun _ => 0) (fun _ => 0) := fun _ _ => do
  let w₁ ← ProbOracleComp.query (spec := SimEnvPorts) (.inr (.inr ⟨.ask a, lend⟩))
  let _ ← ProbOracleComp.query (spec := SimEnvPorts) (.inr (.inr ⟨.ping, lend⟩))
  let w₂ ← ProbOracleComp.query (spec := SimEnvPorts) (.inr (.inr ⟨.ask a, lend⟩))
  pure (f w₁ w₂)

noncomputable abbrev SimWorld (κ : ℕ) (p : Bool) :=
  world idealProtocol noHybrid (simulator p) ∅ 0 κ

/-- The world's state when the simulator's table is `T`. -/
noncomputable def simState (κ : ℕ) (p : Bool) (T : Bool → Bool) : (SimWorld κ p).State :=
  (((), T), (), PUnit.unit)

/-- The joint wires of the simulated oracle unitary. -/
abbrev simOracleWires : Fin 2 ↪ Fin 0 ⊕ Fin 2 :=
  ((Function.Embedding.refl _).trans Function.Embedding.inl).trans (resolve lend)

/-- One `ask a` activation of the simulator, as a device program. -/
noncomputable def askProgram (a : Bool) (T : Bool → Bool) :
    ProbOracleComp (QDevice (Fin 0 ⊕ Fin 2)) Bool := do
  let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
    ⟨1, wire₀.trans (resolve lend), .unitary (setGate a)⟩
  let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
    ⟨2, simOracleWires, .unitary (oracleGate T)⟩
  let v ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
    ⟨1, wire₁.trans (resolve lend), .measure⟩
  let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
    ⟨1, wire₀.trans (resolve lend), .unitary (setGate a)⟩
  let _ ← ProbOracleComp.query (spec := QDevice (Fin 0 ⊕ Fin 2))
    ⟨1, wire₁.trans (resolve lend), .unitary (setGate (v 0))⟩
  pure (v 0)

theorem step_ask (κ : ℕ) (p a : Bool) (T : Bool → Bool) :
    ((SimWorld κ p).handle (.inr (.inr ⟨.ask a, lend⟩))).run (simState κ p T) =
      (fun v => (v, simState κ p T)) <$> askProgram a T := by
  rfl

theorem step_ping (κ : ℕ) (p : Bool) (T : Bool → Bool) :
    ((SimWorld κ p).handle (.inr (.inr ⟨.ping, lend⟩))).run (simState κ p T) =
      pure (false, simState κ p (Function.update T p true)) := by
  rfl

theorem run_program (κ : ℕ) (z : List Bool) (p a : Bool) (f : Bool → Bool → Bool) :
    (SimWorld κ p).runFrom (programEnv a f κ z) (simState κ p fun _ => false) = (do
      let v ← askProgram a fun _ => false
      let w ← askProgram a (Function.update (fun _ => false) p true)
      pure (f v w, simState κ p (Function.update (fun _ => false) p true))) := by
  simp only [programEnv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rw [step_ask]
  simp only [bind_map_left]
  rw [step_ping]
  simp only [pure_bind]
  rw [step_ask]
  simp only [bind_map_left]

/-- An `ask` activation from `|00⟩` returns the table entry and resets the wires. -/
theorem runWith_askProgram (a : Bool) (T : Bool → Bool) :
    ProbOracleComp.runWith jointHandler (askProgram a T) (basis (N := 0 + 2) ![false, false]) =
      PMF.pure (T a, basis ![false, false]) := by
  simp only [askProgram, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, jointHandler_unitary, jointHandler_measure, PMF.pure_bind]
  rw [set_first _ rfl, oracle_wires _ (fun i => by fin_cases i <;> rfl), measure_basis]
  erw [PMF.pure_bind]
  rw [set_first _ rfl, set_second _ rfl]
  refine congrArg PMF.pure (Prod.ext ?_ (congrArg basis ?_))
  · change (false ^^ T (false ^^ a)) = T a
    simp
  · change ![false ^^ a ^^ a, (false ^^ T (false ^^ a)) ^^ (false ^^ T (false ^^ a))] =
      ![false, false]
    simp

/-- **The simulator's write is seen by later queries.** Asked at `p` before and after a network
call, the simulated oracle first answers from the initial table (`false`) and then from the table
the simulator programmed during the network activation (`true`). -/
theorem programmed_law (κ : ℕ) (z : List Bool) (p : Bool) (f : Bool → Bool → Bool) :
    qexec idealProtocol noHybrid (simulator p) ∅ (programEnv p f) κ z
        (basis ![false, false]) = PMF.pure (f false true) := by
  unfold qexec
  rw [link_of_init_map _ (pure ()) (fun _ => simState κ p fun _ => false) rfl,
    ProbOracleComp.runWith_sample_bind, ProbComp.eval_pure, PMF.pure_bind, run_program]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    runWith_askProgram, PMF.pure_bind, PMF.pure_map, Function.update_self]

end CslibFrontierTests.Crypto.UCQuantumSharedOracle
