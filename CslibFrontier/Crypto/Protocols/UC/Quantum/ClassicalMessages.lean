/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Registers
public import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Two quantum controllers with classical message ports

The environment can operate on its register, query one port of a closed machine, or activate
the adversary. The adversary can operate on its own register and query the other port.
The same joint density and the same private machine state persist across all activations.
All activation requests and replies are classical. Both registers query the same fixed oracle.

Inlining the adversary preserves the law of the result and the full joint state. The theorem
covers a stateful adversary and an adaptive environment in this call-and-return model.
An environment running the adversary's code can issue its local device and endpoint requests
through a forwarding machine. The same regrouping works when a stateful machine answers them.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages

open OracleComp (sumHandler)
open Cslib.Quantum

variable {ιP ιN ιE : Type} {P : ιP → Type} {N : ιN → Type} {E : ιE → Type} {α : Type}

/-- The classical controller can operate on its quantum register or query one endpoint port. -/
abbrev LocalPort {ι : Type} (port : ι → Type) : (DeviceOperation × List Bool) ⊕ ι → Type :=
  (fun _ : DeviceOperation × List Bool => List Bool) ⊕ₒ port

private noncomputable def route {i j : Type} {L : i → Type} {R : j → Type} {J : Type}
    (l : (q : i) → StateT J PMF (L q)) (r : (q : j) → StateT J PMF (R q))
    (A : Machine R E) : (q : i ⊕ ιE) → StateT (A.State × J) PMF ((L ⊕ₒ E) q)
  | .inl q => fun s => (l q s.2).map fun x => (x.1, s.1, x.2)
  | .inr q => fun s => (ProbOracleComp.runWith r ((A.handle q).run s.1) s.2).map
      fun ⟨⟨v, t⟩, s⟩ => (v, t, s)

/-- Lifting an actor program to a shared interface preserves execution against its own port. -/
theorem runWith_liftRightProgram {i j J : Type} {L : i → Type} {R : j → Type}
    (l : (q : i) → StateT J PMF (L q)) (r : (q : j) → StateT J PMF (R q))
    (p : ProbOracleComp R α) (s : J) :
    ProbOracleComp.runWith (sumHandler l r) (Machine.liftRightProgram L p) s =
      ProbOracleComp.runWith r p s := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure x => simp
  | sample_bind k cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ih]
  | query_bind q cont ih =>
    simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ih]

private theorem runWith_inlineAux {i j J : Type} {L : i → Type} {R : j → Type}
    (l : (q : i) → StateT J PMF (L q)) (r : (q : j) → StateT J PMF (R q))
    (A : Machine R E) (Z : ProbOracleComp (L ⊕ₒ E) α) (a : A.State) (s : J) :
    ProbOracleComp.runWith (sumHandler l r) ((Machine.liftRight L A).runFrom Z a) s =
      (ProbOracleComp.runWith (route l r A) Z (a, s)).map
        (fun x => ((x.1, x.2.1), x.2.2)) := by
  let both := sumHandler l r
  have step : (fun q (t : A.State × J) =>
      (ProbOracleComp.runWith both (((Machine.liftRight L A).handle q).run t.1) t.2).map
        (fun ⟨⟨v, u⟩, s⟩ => (v, u, s))) = route l r A := by
    funext q t
    cases q with
    | inl q =>
      simp only [Machine.liftRight, StateT.run, StateT.lift, bind_pure_comp,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp, route]
      rfl
    | inr q => exact congrArg (PMF.map _) (runWith_liftRightProgram l r _ _)
  have h := ProbOracleComp.runWith_run_interpret (Machine.liftRight L A).handle both Z a s
  rw [← step]
  refine h.trans (congrArg (fun f => PMF.map f _) ?_)
  funext ⟨v, t, j⟩
  rfl

variable {z a x y : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private noncomputable def endpoint (M : Machine OracleSpec.empty (P ⊕ₒ N)) (q : ιP ⊕ ιN)
    (s : JointRegisters z a Ref M.State) : PMF (((P ⊕ₒ N) q) × JointRegisters z a Ref M.State) :=
  (Machine.closeEval ((M.handle q).run s.serviceState)).map
    fun r => (r.1, { s with serviceState := r.2 })

/-- The environment's device operations act on the first register and its endpoint calls use
the left port. -/
noncomputable def environmentPort (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) :
    (q : _) → StateT (JointRegisters z a Ref M.State) PMF (LocalPort P q) :=
  sumHandler (JointRegisters.firstWord H) (fun q => endpoint M (.inl q))

/-- The adversary's device operations act on the second register and its endpoint calls use
the right port. -/
noncomputable def adversaryPort (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) :
    (q : _) → StateT (JointRegisters z a Ref M.State) PMF (LocalPort N q) :=
  sumHandler (JointRegisters.secondWord H) (fun q => endpoint M (.inr q))

/-- A device request uses only the environment's register. -/
theorem environmentPort_device (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref M.State) :
    environmentPort M H (.inl q) s = JointRegisters.firstWord H q s := by
  rw [environmentPort]

/-- A device request uses only the adversary's register. -/
theorem adversaryPort_device (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (q : DeviceOperation × List Bool)
    (s : JointRegisters z a Ref M.State) :
    adversaryPort M H (.inl q) s = JointRegisters.secondWord H q s := by
  rw [adversaryPort]

/-- Answer an environment request using the endpoint's left port and preserve the joint density. -/
theorem environmentPort_endpoint (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (q : ιP) (s : JointRegisters z a Ref M.State) :
    environmentPort M H (.inr q) s =
      (Machine.closeEval ((M.handle (.inl q)).run s.serviceState)).map
        (fun r => (r.1, { s with serviceState := r.2 })) := by
  rw [environmentPort]
  rfl

/-- Answer an adversary request using the endpoint's right port and preserve the joint density. -/
theorem adversaryPort_endpoint (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (q : ιN) (s : JointRegisters z a Ref M.State) :
    adversaryPort M H (.inr q) s =
      (Machine.closeEval ((M.handle (.inr q)).run s.serviceState)).map
        (fun r => (r.1, { s with serviceState := r.2 })) := by
  rw [adversaryPort]
  rfl

/-- A direct request preserves the adversary's private classical state. An adversary activation
runs its program against its own device and endpoint port, retaining its updated private state. -/
noncomputable def separateHandler (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E) :
    (q : _) → StateT (A.State × JointRegisters z a Ref M.State) PMF ((LocalPort P ⊕ₒ E) q) :=
  route (environmentPort M H) (adversaryPort M H) A

/-- A direct call retains the adversary's private classical state. -/
theorem separateHandler_direct (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (q : (DeviceOperation × List Bool) ⊕ ιP) (t : A.State) (s : JointRegisters z a Ref M.State) :
    separateHandler M H A (.inl q) (t, s) =
      (environmentPort M H q s).map (fun v => (v.1, t, v.2)) := by
  rw [separateHandler]
  rfl

/-- Activating the adversary runs its local program from the current joint state. -/
theorem separateHandler_activate (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (q : ιE) (t : A.State) (s : JointRegisters z a Ref M.State) :
    separateHandler M H A (.inr q) (t, s) =
      (ProbOracleComp.runWith (adversaryPort M H) ((A.handle q).run t) s).map
        (fun ((reply, actor), joint) => (reply, actor, joint)) := by
  rw [separateHandler]
  rfl

/-- An environment with the adversary inlined has the same final result, adversary state,
endpoint state and joint density as the two separately activated controllers. -/
theorem runWith_inline (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α) (t : A.State) (s : JointRegisters z a Ref M.State) :
    ProbOracleComp.runWith (sumHandler (environmentPort M H) (adversaryPort M H))
      ((Machine.liftRight (LocalPort P) A).runFrom Z t) s =
      (ProbOracleComp.runWith (separateHandler M H A) Z (t, s)).map
        (fun (reply, actor, joint) => ((reply, actor), joint)) :=
  runWith_inlineAux _ _ A Z t s

/-- Initialize the closed endpoint, then the adversary, and return the environment's result.
The input density may entangle both controllers and the reference. -/
@[expose] noncomputable def run (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) : PMF α :=
  M.init.eval.bind fun m =>
    A.init.eval.bind fun t =>
      (ProbOracleComp.runWith (separateHandler M H A) Z (t, ⟨ρ, hρ, m⟩)).map Prod.fst

/-- Linking the adversary into the caller also preserves the initialized observable output law. -/
theorem run_eq_inline (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) :
    run M H A Z ρ hρ =
      M.init.eval.bind fun m =>
        (ProbOracleComp.runWith (sumHandler (environmentPort M H) (adversaryPort M H))
          ((Machine.liftRight (LocalPort P) A).link Z)
          (⟨ρ, hρ, m⟩ : JointRegisters z a Ref M.State)).map Prod.fst := by
  unfold run
  apply congrArg (PMF.bind M.init.eval)
  funext m
  simp only [Machine.link, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  apply congrArg (PMF.bind A.init.eval)
  funext t
  erw [runWith_inline M H A Z t (⟨ρ, hρ, m⟩ : JointRegisters z a Ref M.State)]
  erw [PMF.map_comp]
  rfl

/-- Moving the adversary's program into the caller and forwarding its requests to the original
device and network port preserves the initialized output law. -/
theorem run_eq_forwarding (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine (LocalPort N) E)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) :
    run M H A Z ρ hρ = run M H (Machine.id (LocalPort N))
      ((Machine.liftRight (LocalPort P) A).link Z) ρ hρ := by
  simp only [run_eq_inline, Machine.liftRight_id, Machine.link_id]

/-- An adversary that calls a stateful machine through interface `D` can be linked into the
caller. The inner machine retains ownership of its device and endpoint port on both sides. -/
theorem run_comp {ιD : Type} {D : ιD → Type} (M : Machine OracleSpec.empty (P ⊕ₒ N))
    (H : (Fin x → Bool) → Fin y → Bool) (A : Machine D E) (T : Machine (LocalPort N) D)
    (Z : ProbOracleComp (LocalPort P ⊕ₒ E) α)
    (ρ : Matrix ((Fin z → Bool) × (Fin a → Bool) × Ref) ((Fin z → Bool) × (Fin a → Bool) × Ref) ℂ)
    (hρ : IsDensityMatrix ρ) :
    run M H (A.comp T) Z ρ hρ =
      run M H T ((Machine.liftRight (LocalPort P) A).link Z) ρ hρ := by
  simp only [run_eq_inline, Machine.liftRight_comp, Machine.link_comp]

end Cslib.Crypto.Protocols.UC.Quantum.ClassicalMessages
