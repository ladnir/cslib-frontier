/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Device
public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Classical-state functionalities with a quantum port, and simulator shims

A hybrid functionality `QFunctionality Ih L Q` has classical state, a classical port `Ih` for the
honest parties, and a quantum port `Q` whose call of `q` lends `L q` wires of the caller. On a
quantum call it runs a classical program over the device of the lent wires, chosen by its state and
reading its own measurement outcomes. A random oracle (defined outside cslib) is an instance; the
lending depends on the query, so an oracle with inputs of several sizes, or several hybrids as a
sum, fit the same shape.

`implementPorts` is the machine a simulator puts behind the adversary it runs: it implements all
of the adversary's ports, sharing one classical state between its simulated quantum port and its
simulated network port.

## Main definitions

* `QFunctionality`, `QFunctionality.serve`, `QFunctionality.classical`, `QFunctionality.none`.
* `implementPorts`: one machine implementing another's quantum and classical ports.
* `closeWith`: a hybrid-model protocol closed by the hybrid's classical port.

## Main results

* `QFunctionality.serve_device`, `serve_quantum`, `serve_classical`: unfolding laws of `serve`.

The statements below are fixed here; their proofs are open obligations.

* `CorruptRouterComp`: corruption routing commutes with composing a protocol with its hybrids.
* `RelabelComp`: relabelling along `f`, then `g`, intertwines with relabelling along
  `f.trans g`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder

variable {ιQ ιJ : Type} {W : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}

/-! ### Hybrid functionalities -/

/-- A functionality with classical state. Its classical port `Ih` is called by honest parties; its
quantum port `Q` acts on the `L q` wires each call of `q` lends, with operations chosen by its
state. A random oracle is an instance (defined outside cslib). -/
structure QFunctionality {ιh : Type} (Ih : ιh → Type) (L : ιQ → Type) (Q : ιQ → Type) :
    Type 1 where
  /-- Classical state. -/
  State : Type
  /-- Initial state. -/
  init : ProbComp State
  /-- A classical call. -/
  onClassical : (q : ιh) → StateT State ProbComp (Ih q)
  /-- A quantum call of `q`: a classical program over the device of the `L q` lent wires. -/
  onQuantum : (q : ιQ) → StateT State (ProbOracleComp (QDevice (L q))) (Q q)

namespace QFunctionality

variable {ιh : Type} {Ih : ιh → Type}

/-- Implement the functionality's ports for callers with wires `W`. A quantum call of `q` lending
`e : L q ↪ W` runs `onQuantum q` with its operations on `L q` sent to `e`. The callers' own
device calls pass through. -/
def serve (G : QFunctionality Ih L Q) (W : Type) : Machine (QDevice W) (QPorts W L Q ⊕ₒ Ih) where
  State := G.State
  init := G.init
  handle
    | .inl (.inl op) => StateT.lift (ProbOracleComp.query (spec := QDevice W) op)
    | .inl (.inr ⟨q, e⟩) => fun s => relabelDevice e ((G.onQuantum q).run s)
    | .inr c => fun s => ProbOracleComp.sample ((G.onClassical c).run s)

/-- A device call of a caller passes through unchanged. -/
theorem serve_device (G : QFunctionality Ih L Q) (W : Type) (op : QOp W) :
    (G.serve W).handle (.inl (.inl op)) =
      StateT.lift (ProbOracleComp.query (spec := QDevice W) op) :=
  rfl

/-- A quantum call runs the functionality's choice on exactly the lent wires. -/
theorem serve_quantum (G : QFunctionality Ih L Q) (W : Type) (q : ιQ) (e : L q ↪ W)
    (s : G.State) :
    ((G.serve W).handle (.inl (.inr ⟨q, e⟩))).run s =
      relabelDevice e ((G.onQuantum q).run s) :=
  rfl

/-- A classical call samples the classical activation. -/
theorem serve_classical (G : QFunctionality Ih L Q) (W : Type) (c : ιh) (s : G.State) :
    ((G.serve W).handle (.inr c)).run s = ProbOracleComp.sample ((G.onClassical c).run s) :=
  rfl

/-- The classical port alone, as a closed classical machine. -/
def classical (G : QFunctionality Ih L Q) : Machine OracleSpec.empty Ih where
  State := G.State
  init := G.init
  handle c := fun s => ProbOracleComp.sample ((G.onClassical c).run s)

/-- No hybrid functionality. -/
def none : QFunctionality OracleSpec.empty (fun _ : Empty => Empty) OracleSpec.empty where
  State := PUnit
  init := pure PUnit.unit
  onClassical q := q.elim
  onQuantum q := q.elim

end QFunctionality

/-! ### Implementing another machine's ports -/

/-- One machine implementing another's ports, as a simulator does for the adversary it runs.
A quantum call of `q` lending `e` runs `onQuantum q` on the lent wires (a simulated oracle, for
instance); a classical call runs `onClassical`, which may use the implementer's device and its own
classical ports `J'` (a simulated network port). Device calls pass through. All three share the
state `St`. The implementer's own quantum port `Q'` is unused; a pass-through port is
`relabel`. -/
def implementPorts {ιQ' ιJ' : Type} {L' : ιQ' → Type} {Q' : ιQ' → Type} {J' : ιJ' → Type}
    {St : Type} (init : ProbComp St)
    (onQuantum : (q : ιQ) → StateT St (ProbOracleComp (QDevice (L q))) (Q q))
    (onClassical : (j : ιJ) → StateT St (ProbOracleComp (QDevice W ⊕ₒ J')) (J j)) :
    Machine (QPorts W L' Q' ⊕ₒ J') (QPorts W L Q ⊕ₒ J) where
  State := St
  init := init
  handle
    | .inl (.inl op) =>
        StateT.lift (ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl op)))
    | .inl (.inr ⟨q, e⟩) => fun s => ProbOracleComp.simulate
        (fun (op : QOp (L q)) =>
          ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl (op.map e))))
        ((onQuantum q).run s)
    | .inr j => fun s => ProbOracleComp.simulate
        (fun (c : QOp W ⊕ ιJ') => match c with
          | .inl op => ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl op))
          | .inr c => ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inr c))
        ((onClassical j).run s)

/-- A protocol in the hybrid model of `G`, closed by `G`'s classical port: the classical protocol
that honest parties run when nobody uses the quantum port. -/
def closeWith {ιh ιG : Type} {Ih : ιh → Type} {LG : ιG → Type} {QG : ιG → Type} {n : ℕ}
    {In Out NetQ NetR : Type} (π : OpenProtocol Ih n In Out NetQ NetR)
    (G : ℕ → QFunctionality Ih LG QG) : Protocol n In Out NetQ NetR :=
  fun κ C => (π κ C).comp (G κ).classical

/-! ### Shape check: a random-oracle-like hybrid

Not exported; the random oracle itself is defined outside cslib. This only checks that a
classical-state functionality with one quantum query port is expressible. -/

noncomputable example (x y : ℕ) (H₀ : (Fin x → Bool) → Fin y → Bool) :
    QFunctionality (fun _ : Fin x → Bool => Fin y → Bool) (fun _ : Unit => Fin (x + y))
      (fun _ : Unit => Unit) :=
  { State := (Fin x → Bool) → Fin y → Bool
    init := pure H₀
    onClassical := fun a H => pure (H a, H)
    onQuantum := fun _ H => do
      let g := xorQuery H (Function.Embedding.refl (Fin (x + y)))
      let _ ← ProbOracleComp.query (spec := QDevice (Fin (x + y)))
        ⟨g.arity, g.wires, .unitary g.gate⟩
      pure ((), H) }

/-! ### Open obligations

The statements are fixed. Each `Prop` below is proved by the theorem of the same name in
lower camel case, currently collected in `CslibFrontier.Crypto.Protocols.UC.Quantum.Skeleton`. -/

/-- Statement of `corruptRouter_comp`: static-corruption routing commutes with composing a
protocol with the machine answering its imports (its hybrids). -/
def CorruptRouterComp : Prop :=
  ∀ {n : ℕ} {In Out NetQ NetR : Type} {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type}
    (C : Finset (Fin n)) (M : Machine J (protocolSpec n In Out NetQ NetR)) (P : Machine I J),
    corruptRouter C (M.comp P) = (corruptRouter C M).comp P

/-- Statement of `relabel_comp`: relabelling along `f`, then along `g`, intertwines with
relabelling along `f.trans g` (the hypothesis of `Machine.runFrom_map_state`), so the two have the
same law in every context. -/
def RelabelComp : Prop :=
  ∀ {W W' W'' ιQ ιJ : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}
    (f : W ↪ W') (g : W' ↪ W'') (q : (QOp W ⊕ (Σ i, L i ↪ W)) ⊕ ιJ)
    (s : ((relabel (L := L) (Q := Q) (J := J) f).comp (relabel g)).State),
    ((relabel (L := L) (Q := Q) (J := J) (f.trans g)).handle q).run PUnit.unit =
      Prod.map _root_.id (fun _ => PUnit.unit) <$>
        (((relabel (L := L) (Q := Q) (J := J) f).comp (relabel g)).handle q).run s

end Cslib.Crypto.Protocols.UC.Quantum
