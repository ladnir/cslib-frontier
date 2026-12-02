/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Device
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup

/-!
# Functionalities with a quantum port, and simulator shims

A functionality with a quantum port, `QFunctionality Ih L Q`, has classical state, a classical
port `Ih` for the honest parties, and a quantum port `Q` whose call of `q` lends `L q` wires of the
caller. On a quantum call it runs a classical program over the device of the lent wires, chosen by
its state and reading its own measurement outcomes. A random oracle (defined outside cslib) is an
instance; the lending depends on the query, so an oracle with inputs of several sizes, or several
such functionalities as a sum, fit the same shape. A protocol calling its classical port is a
`GlobalProtocol n In Out NetQ NetR Ih`, cslib's type of protocols with imports.

`implementPorts` is the machine a simulator puts behind the adversary it runs: it implements all
of the adversary's ports, sharing one classical state between its simulated quantum port and its
simulated network port. Both handlers may use the simulator's device, its own quantum port and its
own network port, and the quantum handler also receives the wires the call lends.

## Main definitions

* `QFunctionality`, `QFunctionality.serve`, `QFunctionality.classical`, `QFunctionality.none`.
* `implementPorts`: one machine implementing another's quantum and classical ports.

## Main results

* `QFunctionality.serve_device`, `QFunctionality.serve_quantum`,
  `QFunctionality.serve_classical`: unfolding laws of `serve`.
* `relabel_comp`: relabelling along `f`, then `g`, intertwines with relabelling along
  `f.trans g`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped ComplexOrder

variable {ιQ ιJ : Type} {W : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}

/-! ### Functionalities with a quantum port -/

/-- A functionality with a quantum port and classical state. Its classical port `Ih` is called by
honest parties; its quantum port `Q` acts on the `L q` wires each call of `q` lends, with
operations chosen by its state. A random oracle is an instance (defined outside cslib). -/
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
@[expose] def serve (G : QFunctionality Ih L Q) (W : Type) :
    Machine (QDevice W) (QPorts W L Q ⊕ₒ Ih) where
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
@[expose] def classical (G : QFunctionality Ih L Q) : Machine OracleSpec.empty Ih where
  State := G.State
  init := G.init
  handle c := fun s => ProbOracleComp.sample ((G.onClassical c).run s)

/-- No functionality: no classical port and no quantum port. -/
@[expose] def none : QFunctionality OracleSpec.empty (fun _ : Empty => Empty) OracleSpec.empty where
  State := PUnit
  init := pure PUnit.unit
  onClassical q := q.elim
  onQuantum q := q.elim

end QFunctionality

/-! ### Implementing another machine's ports -/

/-- One machine implementing another's ports, as a simulator does for the adversary it runs.
A quantum call of `q` lending `e : L q ↪ W` runs `onQuantum q e`, and a classical call of `j` runs
`onClassical j`; device calls pass through. Both handlers share the state `St` and may call the
implementer's device on any of its wires `W` (the lent wires `e` among them), its own quantum port
`Q'` and its classical ports `J'` (a network port). So a quantum call may be answered on the lent
wires (a simulated oracle), forwarded to the implementer's own quantum port with the lent wires
(`.inl (.inr ⟨q', e'⟩)` with `e'` built from `e`), or both, depending on the query. -/
@[expose] def implementPorts {ιQ' ιJ' : Type} {L' : ιQ' → Type} {Q' : ιQ' → Type}
    {J' : ιJ' → Type} {St : Type} (init : ProbComp St)
    (onQuantum : (q : ιQ) → (L q ↪ W) → StateT St (ProbOracleComp (QPorts W L' Q' ⊕ₒ J')) (Q q))
    (onClassical : (j : ιJ) → StateT St (ProbOracleComp (QPorts W L' Q' ⊕ₒ J')) (J j)) :
    Machine (QPorts W L' Q' ⊕ₒ J') (QPorts W L Q ⊕ₒ J) where
  State := St
  init := init
  handle
    | .inl (.inl op) =>
        StateT.lift (ProbOracleComp.query (spec := QPorts W L' Q' ⊕ₒ J') (.inl (.inl op)))
    | .inl (.inr ⟨q, e⟩) => onQuantum q e
    | .inr j => onClassical j

/-! ### Shape check: a random-oracle-like functionality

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

/-! ### Relabelling twice -/

/-- Relabelling along `f`, then along `g`, intertwines with relabelling along `f.trans g` (the
hypothesis of `Machine.runFrom_map_state`), so the two have the same law in every context. -/
theorem relabel_comp {W W' W'' ιQ ιJ : Type} {L : ιQ → Type} {Q : ιQ → Type} {J : ιJ → Type}
    (f : W ↪ W') (g : W' ↪ W'') (q : (QOp W ⊕ (Σ i, L i ↪ W)) ⊕ ιJ)
    (s : ((relabel (L := L) (Q := Q) (J := J) f).comp (relabel g)).State) :
    ((relabel (L := L) (Q := Q) (J := J) (f.trans g)).handle q).run PUnit.unit =
      Prod.map _root_.id (fun _ => PUnit.unit) <$>
        (((relabel (L := L) (Q := Q) (J := J) f).comp (relabel g)).handle q).run s := by
  rcases s with ⟨⟨⟩, ⟨⟩⟩
  rcases q with (op | ⟨i, e⟩) | j <;> rfl

end Cslib.Crypto.Protocols.UC.Quantum
