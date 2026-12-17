/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Wrap

/-!
# Activation equations for the controller and wrapper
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

theorem sim_party (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : Fin n × In) (b : S.State) :
    ((controller LP LN Out NetR LG B g S).handle (.inl p)).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩) := rfl

theorem sim_net (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : NetQ) (b : S.State) :
    ((controller LP LN Out NetR LG B g S).handle (.inr (.inl q))).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inr (.inl q)), Function.Embedding.inr⟩) := rfl

theorem sim_child (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (j : RoutedNetQ n SubIn NQ₁) (b : S.State) :
    ((controller LP LN Out NetR LG B g S).handle (.inr (.inr j))).run b =
      (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (raiseChild LP LN Out NetR LG B g) ((S.handle j).run b) := rfl

theorem outer_net (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (a : M.State) :
    ((wrap L₂ NR₂ LG B f M).handle (.inr (.inl q))).run a =
    (fun v => (Sum.inl v.1, v.2)) <$> ProbOracleComp.simulate
      (feed L₂ NR₂ LG B f) ((M.handle (.inr q)).run a) := rfl

theorem pass_left {K J : Type} {LK A : K → Type} {LJ E : J → Type}
    (M : QMachine O (Sum.elim LK LG) (A ⊕ₒ B) LJ E) (i : J) (s : M.State) :
    (M.passRight.handle (.inl i)).run s = (M.handle i).run s := rfl

theorem bound_run (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (j : RoutedNetQ n SubIn NQ₁) (s : S.State) :
    ((Ambient.bind B LG g S).handle j).run s =
    ProbOracleComp.simulate (Ambient.onRight (L := LG) (B := B) L₂
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) g) ((S.handle j).run s) := rfl

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
