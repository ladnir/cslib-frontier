/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Dummy

/-!
# Live setup and child routing
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}
  {G U T : Type} {LG B : G → Type}
  {f : U → G} {g : T → G}

/-- The outer machine calls the child party port or its own ambient view. -/
@[expose] def feed {V : Type} (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G) :
    (q : QOp V ⊕ (Σ j, Sum.elim LS (fun u => LG (f u)) j ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
        ((QPorts V (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u)))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inl op)
  | .inr ⟨.inl j, e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inr ⟨.inl (.inl j), e⟩)
  | .inr ⟨.inr u, e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inr ⟨.inr (f u), e⟩)

/-- Preserve the child origin and every loan when lifting simulator imports. -/
@[expose] def raiseChild {V : Type} (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) (LG B : G → Type) (g : T → G) :
    (q : QOp V ⊕ (Σ j, Sum.elim L₂ (fun u => LG (g u)) j ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        ((QPorts V (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
      (.inl op)
  | .inr ⟨.inl j, e⟩ => subReply <$> ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
      (.inr ⟨.inl (.inr (.inr j)), e⟩)
  | .inr ⟨.inr u, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
      (.inr ⟨.inr (g u), e⟩)

/-- Forward child network calls. Only ordinary outer activations can use the outer view. -/
@[expose] def wrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G) (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    QMachine O (Sum.elim (Sum.elim LS L₂) LG)
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B)
      (Sum.elim LP (Sum.elim LN L₂))
      (protocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
        (NetR ⊕ RoutedNetR SubOut NR₂)) where
  State := M.State
  init := M.init
  handle
    | .inl x => fun s => ProbOracleComp.simulate (feed L₂ NR₂ LG B f)
        ((M.handle (.inl x)).run s)
    | .inr (.inl j) => fun s => (fun v => (Sum.inl v.1, v.2)) <$>
        ProbOracleComp.simulate (feed L₂ NR₂ LG B f) ((M.handle (.inr j)).run s)
    | .inr (.inr j) => StateT.lift (Sum.inr <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ L₂ j) (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
        (.inr ⟨.inl (.inr j), Function.Embedding.inr⟩))

/-- Only child traffic enters the simulator. -/
@[expose] def controller (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) (LG B : G → Type) (g : T → G)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    QMachine D (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B) (Sum.elim LP (Sum.elim LN L₁))
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := S.State
  init := S.init
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩))
    | .inr (.inl q) => StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inr (.inl q)), Function.Embedding.inr⟩))
    | .inr (.inr j) => fun s => (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (raiseChild LP LN Out NetR LG B g) ((S.handle j).run s)

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
