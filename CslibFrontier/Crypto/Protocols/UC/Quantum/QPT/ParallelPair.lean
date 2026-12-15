/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentParallel

/-!
# Strict quantum PPT for parallel closed machines on fixed ports

`QPTCertificate.parallelPair` specializes the security-dependent pairing certificate to fixed
ports. The two components retain their own wire orders and private state encodings.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open FullParallel QMachine.Parallel

variable {n : ℕ} {OA OB : ℕ → Type} {ιA ιB : Type} {LA : ℕ → ιA → Type} {LB : ℕ → ιB → Type}
  {EA : ιA → Type} {EB : ιB → Type}
  {A : (κ : ℕ) → Finset (Fin n) → Closed (OA κ) (LA κ) EA}
  {B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) EB}
  {iA : WordInterface EA} {iB : WordInterface EB}
  {ca : ℕ → ιA → ℕ} {cb : ℕ → ιB → ℕ}
  {la : ∀ κ q, LA κ q ≃ Fin (ca κ q)} {lb : ∀ κ q, LB κ q ≃ Fin (cb κ q)}

/-- Pair closed strict QPT machines on a sum of fixed ports. -/
def QPTCertificate.parallelPair
    (a : QPTCertificate A WordInterface.empty iA emptyLend la)
    (b : QPTCertificate B WordInterface.empty iB emptyLend lb) :
    QPTCertificate (fun κ C => pair (A κ C) (B κ C))
      WordInterface.empty (iA.sum iB) emptyLend (sumLend la lb) :=
  DepQPTCertificate.parallelPair (iA := DepWordInterface.const iA)
    (iB := DepWordInterface.const iB) a b

/-- The parallel pair of two closed strict QPT families is strict QPT. -/
theorem QMachine.IsQPTFamily.parallelPair
    (ha : QMachine.IsQPTFamily A WordInterface.empty iA emptyLend la)
    (hb : QMachine.IsQPTFamily B WordInterface.empty iB emptyLend lb) :
    QMachine.IsQPTFamily (fun κ C => pair (A κ C) (B κ C))
      WordInterface.empty (iA.sum iB) emptyLend (sumLend la lb) :=
  let ⟨a⟩ := ha
  let ⟨b⟩ := hb
  ⟨QPTCertificate.parallelPair a b⟩

end Cslib.Crypto.Protocols.UC.Quantum
