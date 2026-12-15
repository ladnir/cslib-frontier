/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed

/-!
# Fixed-port execution certificates in computational quantum UC

A fixed-port protocol's existing strict QPT proof of corruption routing supplies the
routed certificate of the growing execution theorem. The actual native machine and its
word lowering are preserved by the conversion.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {In Out NQ NR Q R : Type} {O : ℕ → Type} [∀ k, Wires (O k)]
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → Q → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NQ → ℕ} {ca : ℕ → Q → ℕ}
  {party : WordPort (Fin n × In) (Option Out)} {control : WordPort Q R}
  {lendP : ∀ k x, LP k x ≃ Fin (cp k x)} {lendA : ∀ k x, LA k x ≃ Fin (ca k x)}
  {net : WordPort NQ NR} {lendN : ∀ k x, LN k x ≃ Fin (cn k x)}
  {π : QProtocol n In Out NQ NR O LP LN}

/-- Corruption routing on the original fixed ports certifies the same routed machine in the
dependent framework, including the wire order chosen by the original certificate. -/
theorem Family.isRoutedQPT_const
    (hπ : π.IsQPT party net lendP lendN)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) :
    (Family.const π party control lendP lendA).IsRoutedQPT
      (RoutedPort.const party control lendP lendA net lendN) := by
  obtain ⟨cert⟩ := hπ
  exact ⟨(cert.routeCorrupt hparty).toDep⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational
end
