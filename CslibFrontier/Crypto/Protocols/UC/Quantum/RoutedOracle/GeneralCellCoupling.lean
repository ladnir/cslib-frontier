/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.GeneralCell
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCouplingPair

/-! # Compressed oracles with nearby cell states

Two compressed oracles `CompressedROψ ψ …` and `CompressedROψ ψ' …` of
`RoutedOracle/GeneralCell.lean` share the storage, the answer map, the encodings and the routing,
and differ only in their cell states, with `‖ψ x - ψ' x‖ ≤ ε` at every address. Their machines
have the same state (`Unit`), initial law and register, and their activations apply the same
operations except one gate each:

* a query applies `typedQueryGateψ ψ …` on one side and `typedQueryGateψ ψ' …` on the other;
* a read applies `typedReadGateψ (ψ x) …` on one side and `typedReadGateψ (ψ' x) …` on the other,
  then the same measurement of the scratch, the same reset `xorConstGate h` and the same reply
  `typedDecode (enc x) h`.

The two gates are within `4 √2 ε` in operator norm (`sumSqBound_typedQueryGateψ_sub`,
`sumSqBound_typedReadGateψ_sub`), so the activations are coupled without a nonce, with one query
each (`compressedROψ_handlerCoupledWith`), and a caller whose calls cost at most `Q` puts
probabilities within `Q · 4 √2 ε` on every event of its runs against the two oracles
(`abs_sub_run_compressedROψ_le`), by `QMachine.abs_sub_run_withHandle_le_unit`.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.compressedROψ_handlerCoupledWith`: the
  activations of the two oracles are coupled, with relation equality and cost one per call.
* `Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.abs_sub_run_compressedROψ_le`: the run bound.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {X : Type} [Fintype X] [DecidableEq X] {S : X → Type} [∀ x, Fintype (S x)]
  [∀ x, DecidableEq (S x)] {a w wa : ℕ}

/-- **The activations of two compressed oracles with nearby cell states are coupled**: without a
nonce, from equal states, with one query per call and the constant `4 √2 ε`. A query couples the
two query gates; a read couples the two read gates, after which both sides run the same
measurement, reset and reply. The second oracle's handler acts on the first oracle's state, both
being `Unit`. -/
theorem compressedROψ_handlerCoupledWith (ψ ψ' : (x : X) → EuclideanSpace ℂ (Option (S x)))
    (ans : (x : X) → S x → (Fin wa → Bool)) (V : X → Type) [∀ x, Nonempty (V x)]
    (addr : (Fin a → Bool) → Option X) (encS : (x : X) → S x ↪ (Fin w → Bool))
    (enc : (x : X) → V x ↪ (Fin wa → Bool))
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1)
    (h0' : ∀ x, (ψ' x).ofLp none = 0) (h1' : ∀ x, ‖ψ' x‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, ‖ψ x - ψ' x‖ ≤ ε) :
    (CompressedROψ ψ ans V addr encS enc h0 h1).HandlerCoupledWith (N := Unit)
      (CompressedROψ ψ' ans V addr encS enc h0' h1').handle (4 * Real.sqrt 2 * ε)
      (fun a b => a = b) (fun _ => 1) := by
  intro q sA sB _
  cases q with
  | query T =>
    exact .query queryActWiresAns
      (fun _ => typedQueryGateψ ψ ans encS (routedAddr addr T) h0 h1)
      (typedQueryGateψ ψ' ans encS (routedAddr addr T) h0' h1')
      (fun _ _ => pure ((), ())) (fun _ _ => pure ((), ()))
      (sumSqBound_typedQueryGateψ_sub h0 h1 h0' h1' hε0 hε ans encS (routedAddr addr T))
      (.done (fun _ => rfl) (HandlerCoupled.post_refl _))
  | read x =>
    exact .query ((roLayoutAns.map Function.Embedding.inl).readEmb x)
      (fun _ => typedReadGateψ (ψ x) (ans x) (encS x) (h0 x) (h1 x))
      (typedReadGateψ (ψ' x) (ans x) (encS x) (h0' x) (h1' x)) _ _
      (sumSqBound_typedReadGateψ_sub (h0 x) (h1 x) (h0' x) (h1' x) (hε x) (ans x) (encS x))
      (.done (fun _ => rfl) (HandlerCoupled.post_refl _))

/-- **Compressed oracles with nearby cell states are close**: a caller `Z` whose calls cost at
most `Q`, one per query or read, run against `CompressedROψ ψ …` and against
`CompressedROψ ψ' …` from any state `ρ`, puts probabilities within `Q · 4 √2 ε` on every event,
when `‖ψ x - ψ' x‖ ≤ ε` at every address. -/
theorem abs_sub_run_compressedROψ_le (ψ ψ' : (x : X) → EuclideanSpace ℂ (Option (S x)))
    (ans : (x : X) → S x → (Fin wa → Bool)) (V : X → Type) [∀ x, Nonempty (V x)]
    (addr : (Fin a → Bool) → Option X) (encS : (x : X) → S x ↪ (Fin w → Bool))
    (enc : (x : X) → V x ↪ (Fin wa → Bool))
    (h0 : ∀ x, (ψ x).ofLp none = 0) (h1 : ∀ x, ‖ψ x‖ = 1)
    (h0' : ∀ x, (ψ' x).ofLp none = 0) (h1' : ∀ x, ‖ψ' x‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, ‖ψ x - ψ' x‖ ≤ ε) {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a wa) (Port.Reply V)) α) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost fun _ => 1) Z Q)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (E : Set α) :
    |(((CompressedROψ ψ ans V addr encS enc h0 h1).run Z ρ).toOuterMeasure E).toReal -
      (((CompressedROψ ψ' ans V addr encS enc h0' h1').run Z ρ).toOuterMeasure E).toReal| ≤
      Q * (4 * Real.sqrt 2 * ε) :=
  QMachine.abs_sub_run_withHandle_le_unit
    (compressedROψ_handlerCoupledWith ψ ψ' ans V addr encS enc h0 h1 h0' h1' hε0 hε)
    (by positivity) Z hZ ρ E

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
