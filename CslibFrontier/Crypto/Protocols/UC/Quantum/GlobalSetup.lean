/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup

/-!
# Native quantum UC execution with one global setup

A direct setup call lends the caller's wires to a shared resource. The execution
places the resource below the corruption router and both communication ports,
as in the classical global execution. In particular a direct environment call
leaves the protocol and adversary states untouched.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

section Share
variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

namespace QMachine

/-- `shareRight` of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`: the imports are also exported,
re-lent. -/
@[expose] def shareRight (M : QMachine O LI I LE E) :
    QMachine O LI I (Sum.elim LE LI) (E ⊕ₒ I) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query (spec := QPorts (O ⊕ LI i) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩))

@[simp] theorem shareRight_handle_inl (M : QMachine O LI I LE E) (q : ιE) :
    M.shareRight.handle (.inl q) = M.handle q :=
  rfl

@[simp] theorem shareRight_handle_inr (M : QMachine O LI I LE E) (i : ιI)
    (s : M.shareRight.State) :
    (M.shareRight.handle (.inr i)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (O ⊕ Sum.elim LE LI (.inr i)) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end QMachine

end Share

/-! ### Global setups -/

section Global
variable {O : Type}

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {LG : ιG → Type}
  {GSpec : ιG → Type} {V : Type} {LP : Fin n × In → Type} {LN : NetQ → Type} {LAdv : AdvQ → Type}

/-- `liftNetWithG` of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`, for the imports of an
adversary: the network port goes to the protocol's network port, the global port stays direct, both
keeping their lending. -/
@[expose] def liftNetImportsWithG :
    (q : QOp V ⊕ (Σ j : NetQ ⊕ ιG, Sum.elim LN LG j ↪ V)) →
      ProbOracleComp
        (QPorts V (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        ((QPorts V (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inl op)
  | .inr ⟨.inl nq, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inl (.inr nq), e⟩)
  | .inr ⟨.inr g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inr g, e⟩)

/-- `gLiftAdversary` of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`: the party port and the
global port pass by the adversary, re-lent. -/
@[expose] def QMachine.gLiftAdversary
    (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR)) :
    QMachine O (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)
      (Sum.elim (Sum.elim LP LAdv) LG) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) where
  State := A.State
  init := A.init
  handle
    | .inl (.inl p) => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LP p) (Sum.elim (Sum.elim LP LN) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩))
    | .inl (.inr q) => fun s =>
        ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (In := In) (Out := Out) (n := n))
          ((A.handle q).run s)
    | .inr g => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LG g) (Sum.elim (Sum.elim LP LN) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩))

@[simp] theorem liftNetImportsWithG_inl (op : QOp V) :
    liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP) (LN := LN) (LG := LG)
        (NetR := NetR) (GSpec := GSpec) (.inl op) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inl op) :=
  rfl

@[simp] theorem liftNetImportsWithG_net (nq : NetQ) (e : LN nq ↪ V) :
    liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP) (LG := LG) (NetR := NetR)
        (GSpec := GSpec) (.inr ⟨.inl nq, e⟩) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inl (.inr nq), e⟩) :=
  rfl

@[simp] theorem liftNetImportsWithG_setup (g : ιG) (e : LG g ↪ V) :
    liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP) (LN := LN) (NetR := NetR)
        (GSpec := GSpec) (.inr ⟨.inr g, e⟩) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inr g, e⟩) :=
  rfl

namespace QMachine

variable (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))

/-- A party call passes by the adversary, re-lent. -/
@[simp] theorem gLiftAdversary_handle_party (p : Fin n × In)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inl (.inl p))).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ Sum.elim (Sum.elim LP LAdv) LG (.inl (.inl p)))
          (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- An adversary activation runs the adversary, its network calls going to the protocol's network
port and its calls of the setup to the setup. -/
@[simp] theorem gLiftAdversary_handle_adv (q : AdvQ)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inl (.inr q))).run s =
      ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (In := In) (Out := Out) (n := n))
        ((A.handle q).run s) :=
  rfl

/-- A call of the setup passes by the adversary, re-lent. -/
@[simp] theorem gLiftAdversary_handle_setup (g : ιG)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inr g)).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ Sum.elim (Sum.elim LP LAdv) LG (.inr g))
          (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end QMachine

end Global

/-- A resource with classical persistent state, able to act on the wires lent to it. -/
abbrev QFunctionality {ιI ιE : Type} (LI : ιI → Type) (I : ιI → Type) (LE : ιE → Type)
    (E : ιE → Type) : Type 1 :=
  QMachine Empty LI I LE E

/-! ### Participants -/

section Participants

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}

/-- A global setup, as `GlobalSetup`: at each security parameter, a closed functionality exporting
`GSpec`, whose call of `g` lends `LG κ g` wires of the caller. It keeps classical state only
(`QFunctionality`), and does not depend on any session's corrupted set. -/
abbrev QGlobalSetup (LG : ℕ → ιG → Type) (GSpec : ιG → Type) : Type 1 :=
  (κ : ℕ) → QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (LG κ) GSpec

/-- An `n`-party protocol in the global-setup model, as `GlobalProtocol`: a quantum machine with
register `O κ` whose activations may call `GSpec`, lending `LG κ` of their wires. -/
abbrev QGlobalProtocol (LG : ℕ → ιG → Type) (GSpec : ιG → Type) (O : ℕ → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (LG κ) GSpec (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)

/-- An adversary in the global-setup execution, as `GlobalExecAdversary`: a `QAdversary` calling
the routed network port and, directly, `GSpec`, lending `LG κ` of its wires to `G`. -/
abbrev QGlobalExecAdversary (LG : ℕ → ιG → Type) (GSpec : ιG → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QAdversary n AdvQ AdvR (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ GSpec)
    (fun κ => Sum.elim (Sum.elim (LP κ) (LN κ)) (LG κ)) LAdv

/-- An environment in the global-setup execution, as `GlobalEnvironment`: a `QEnvironmentOn` the
party port, the adversary and `GSpec`, which it calls directly, lending its own wires; no
adversary or simulator intercepts these calls. -/
abbrev QGlobalEnvironment (LG : ℕ → ιG → Type) (GSpec : ιG → Type)
    (LP : ℕ → Fin n × In → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QEnvironmentOn (fun κ => Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ))
    (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)

end Participants

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {ιG : Type} {LG : ℕ → ιG → Type} {GSpec : ιG → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- The ideal protocol of a quantum ideal functionality in the global-setup model, as
`IdealFunctionality.toGlobalProtocol`: `QIdealFunctionality.toQProtocol`, making no calls to
`GSpec`. -/
@[expose] def QIdealFunctionality.toQGlobalProtocol {BackQ BackR : Type} {LB : ℕ → BackQ → Type}
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) :
    QGlobalProtocol n In Out BackQ BackR LG GSpec (fun _ => Empty) LP LB :=
  fun κ C => {
    State := F.State
    init := F.init κ C
    handle
      | .inl (i, x) => fun s => ProbOracleComp.simulate lentOp ((F.onInput κ i x).run s)
      | .inr q => fun s => ProbOracleComp.simulate lentOp ((F.onBackdoor κ q).run s) }

/-! ### The execution -/

/-- The closed system the environment talks to, as `gExecMachine`: the adversary, lifted past the
party port and the global port, in front of the corruption-routed protocol whose import of `G` is
also exported, all in front of `G`. The registers are the adversary's and the protocol's. -/
@[expose] def qgExecMachine (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (κ : ℕ)
    (C : Finset (Fin n)) :
    QMachine ((A.Reg κ ⊕ O κ) ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ)) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) :=
  (((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
    ((π κ C).routeCorrupt C).shareRight).comp (G κ)

/-- The quantum global-setup UC execution experiment, as `GlobalExec`: the law of the
environment's output bit when it interacts with protocol `π`, adversary `A` and the shared global
setup `G`, with corrupted parties `C`, security parameter `κ` and input `z`. The environment's
wires start in `Z.init κ z`, and the registers of `A` and `π` in `|0⟩`. -/
@[expose] noncomputable def qgExec [∀ κ, Wires (O κ)] (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) : PMF Bool :=
  (qgExecMachine G π A κ C).run (Z κ z) (Z.init κ z)

/-- **The placement of the protocol's register does not matter**: the execution is the same for
every `Wires (O κ)`. -/
theorem qgExec_wires_irrel (w₁ w₂ : ∀ κ, Wires (O κ)) (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) :
    (letI := w₁; qgExec G π A C Z κ z) = (letI := w₂; qgExec G π A C Z κ z) :=
  QMachine.run_wires_irrel (@instWiresSum _ _ (@instWiresSum _ _ (A.wires κ) (w₁ κ)) _)
    (@instWiresSum _ _ (@instWiresSum _ _ (A.wires κ) (w₂ κ)) _) (qgExecMachine G π A κ C)
    (Z κ z) (Z.init κ z)

/-! ### Stepping the execution

As for `qExec`, these lemmas step the closed system placed below an environment with wires `WZ`,
one environment call lending `e` at a time. The closed system is a composition of a composition:
the adversary and the protocol, in front of the setup. So an activation runs against the setup
placed below the composition's register (`QMachine.below _ _ (resolve e)`), and the adversary's
activation, inside it, against the protocol placed below the adversary (`QMachine.below _ _ refl`).
The joint register is `WZ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)`: the environment's, the adversary's and the
protocol's wires (the setup has none). -/

section Steps

variable (G : QGlobalSetup LG GSpec) (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
  (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (κ : ℕ)
  (C : Finset (Fin n)) {WZ : Type}

/-- The initial state of the closed system: the setup's, the protocol's, then the adversary's. -/
theorem qgExecMachine_init :
    (qgExecMachine G π A κ C).init = do
      let sG ← (G κ).init
      let sP ← (π κ C).init
      let sA ← (A κ C).init
      return ((sA, sP), sG) := by
  change ((G κ).init >>= fun sG => ((π κ C).init >>= fun sP => (A κ C).init >>= fun sA =>
    pure (sA, sP)) >>= fun sAP => pure (sAP, sG)) = _
  simp only [bind_assoc, pure_bind]
  rfl

/-- **A direct call of the setup**: the setup answers on the wires the environment lends,
`innerWires (resolve e) inr`; the adversary and the protocol are not activated. -/
theorem qgExecMachine_host_setup (g : ιG)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inr g) ↪ WZ)
    (s : ((qgExecMachine G π A κ C).host WZ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inr g, e⟩)).run s =
      (fun p => (p.1, (s.1, p.2))) <$> ProbOracleComp.simulate
        (wireMap (innerWires (OA := A.Reg κ ⊕ O κ) (OP := Empty) (L' := LG κ g) (resolve e)
          Function.Embedding.inr))
        (((G κ).handle g).run s.2) := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr]
  erw [show ((((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
      ((π κ C).routeCorrupt C).shareRight).handle (.inr g)).run s.1 =
      (fun a => (a, s.1)) <$> ProbOracleComp.query
        (spec := QPorts ((A.Reg κ ⊕ O κ) ⊕ Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inr g))
          (LG κ) GSpec)
        (.inr ⟨g, Function.Embedding.inr⟩) from rfl]
  erw [Machine.runFrom_map, Machine.runFrom_query, QMachine.below_handle_inr, Functor.map_map]
  rfl

/-- **An honest party's activation**: the protocol answers on its own wires and the wires the
environment lends, its calls of the setup answered by the setup placed below
(`QMachine.below`); the adversary's state `sA` is unchanged. In the setup's view, the protocol's
wires are `innerWires refl inr`. -/
theorem qgExecMachine_host_party_of_notMem {i : Fin n} (hi : i ∉ C) (x : In)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x))) ↪ WZ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inl (i, x)), e⟩)).run
        ((sA, sP), sG) =
      (fun ((r, sP'), sG') => (r, ((sA, sP'), sG'))) <$>
        ((G κ).below (A.Reg κ ⊕ O κ) (resolve e)).runFrom (ProbOracleComp.simulate
          (wireMap (innerWires (OA := A.Reg κ) (OP := O κ)
            (L' := Sum.elim (LP κ) (LN κ) (.inl (i, x)))
            (Function.Embedding.refl ((A.Reg κ ⊕ O κ) ⊕
              Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x)))))
            Function.Embedding.inr))
          (((π κ C).handle (.inl (i, x))).run sP)) sG := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_map,
    Machine.runFrom_query, QMachine.below_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inl_of_notMem C _ hi, Machine.runFrom_map]
  simp only [Functor.map_map]
  rfl

/-- **A corrupted party's activation** is refused, and nothing changes. -/
theorem qgExecMachine_host_party_of_mem {i : Fin n} (hi : i ∈ C) (x : In)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x))) ↪ WZ)
    (s : ((qgExecMachine G π A κ C).host WZ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inl (i, x)), e⟩)).run s =
      pure (none, s) := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_map,
    Machine.runFrom_query, QMachine.below_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inl_of_mem C _ hi]
  rfl

/-- **An adversary activation**: the adversary's activation, its imports lifted past the party port
and the setup's port (`QMachine.gLiftAdversary`), runs against the corruption-routed protocol below
it, and that activation, with its calls of the setup, against the setup below it. The adversary's
device calls act on `compWires.trans (outerWires e)`. The states of the adversary, the protocol and
the setup are `sA`, `sP` and `sG`. -/
theorem qgExecMachine_host_adv (a : AdvQ)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inr a)) ↪ WZ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inr a), e⟩)).run ((sA, sP), sG) =
      Equiv.prodAssoc _ _ _ <$> ((G κ).below (A.Reg κ ⊕ O κ) (resolve e)).runFrom
        (Equiv.prodAssoc _ _ _ <$> Machine.runFrom
          (((π κ C).routeCorrupt C).shareRight.below (A.Reg κ) (Function.Embedding.refl
            ((A.Reg κ ⊕ O κ) ⊕ Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inr a)))))
          ((((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).handle
            (.inl (.inr a))).run sA) sP) sG := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below]

end Steps

/-! ### Unfolding the execution -/

section Unfold

variable [∀ κ, Wires (O κ)] (G : QGlobalSetup LG GSpec)
  (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
  (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (C : Finset (Fin n))
  (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ) (z : List Bool)

/-- **The execution, unfolded**, as `qExec_eq_bind`: the joint register is
`Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)`. -/
theorem qgExec_eq_bind :
    qgExec G π A C Z κ z = (qgExecMachine G π A κ C).init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)))
        (Prod.fst <$> ((qgExecMachine G π A κ C).host (Z.Reg κ)).runFrom (Z κ z) s)
        (zeroExtend (Z.init κ z) (Wires.card ((A.Reg κ ⊕ O κ) ⊕ Empty)))).map Prod.fst :=
  QMachine.run_eq_bind _ _ _

/-- `qgExec_eq_bind` when the closed system's initial state is fixed. -/
theorem qgExec_of_init_pure (s₀ : (qgExecMachine G π A κ C).State)
    (h : (qgExecMachine G π A κ C).init = pure s₀) :
    qgExec G π A C Z κ z =
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)))
        (Prod.fst <$> ((qgExecMachine G π A κ C).host (Z.Reg κ)).runFrom (Z κ z) s₀)
        (zeroExtend (Z.init κ z) (Wires.card ((A.Reg κ ⊕ O κ) ⊕ Empty)))).map Prod.fst :=
  QMachine.run_of_init_pure _ _ _ _ h

/-- `qgExec_eq_bind` when the closed system's initial state is a function of a sample. -/
theorem qgExec_of_init_map {β : Type} (X : ProbComp β)
    (g : β → (qgExecMachine G π A κ C).State)
    (h : (qgExecMachine G π A κ C).init = g <$> X) :
    qgExec G π A C Z κ z = X.eval.bind fun x =>
      (ProbOracleComp.runWith (closedHandler (Z.Reg κ ⊕ ((A.Reg κ ⊕ O κ) ⊕ Empty)))
        (Prod.fst <$> ((qgExecMachine G π A κ C).host (Z.Reg κ)).runFrom (Z κ z) (g x))
        (zeroExtend (Z.init κ z) (Wires.card ((A.Reg κ ⊕ O κ) ⊕ Empty)))).map Prod.fst :=
  QMachine.run_of_init_map (qgExecMachine G π A κ C) (Z κ z) (Z.init κ z) X g h

end Unfold

end Cslib.Crypto.Protocols.UC.Quantum
