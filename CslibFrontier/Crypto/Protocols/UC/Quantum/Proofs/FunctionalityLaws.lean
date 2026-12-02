/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Functionality

/-!
# Laws of corruption routing and relabelling

Proofs of the obligations stated in `CslibFrontier.Crypto.Protocols.UC.Quantum.Functionality`.

## Main results

* `corruptRouter_comp`: static-corruption routing commutes with composing a protocol with the
  machine answering its imports.
* `relabel_comp`: relabelling along `f`, then `g`, intertwines with relabelling along
  `f.trans g`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-- Static-corruption routing commutes with composing a protocol with its hybrids. -/
theorem corruptRouter_comp : CorruptRouterComp := by
  intro n In Out NetQ NetR ιI ιJ I J C M P
  change Machine.mk (M.State × P.State) _ _ = Machine.mk (M.State × P.State) _ _
  congr 1
  funext q s
  change ((corruptRouter C (M.comp P)).handle q).run s =
    (((corruptRouter C M).comp P).handle q).run s
  rcases s with ⟨sM, sP⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter, hi, ↓reduceIte, Machine.comp]
      change _ = Equiv.prodAssoc _ _ _ <$> P.runFrom (pure (none, sM)) sP
      rw [Machine.runFrom_pure, map_pure]
      rfl
    · simp only [corruptRouter, hi, ↓reduceIte, Machine.comp]
  · by_cases hi : i ∈ C
    · simp only [corruptRouter, routeNet, hi, ↓reduceIte, Machine.comp]
      rw [StateT.run_map]
      change (fun p => (Sum.inl p.1, p.2)) <$>
          (Equiv.prodAssoc _ _ _ <$> P.runFrom ((M.handle (.inl (i, x))).run sM) sP) =
        Equiv.prodAssoc _ _ _ <$>
          P.runFrom ((Sum.inl (β := NetR) <$> M.handle (.inl (i, x))).run sM) sP
      rw [StateT.run_map, Machine.runFrom_map, Functor.map_map, Functor.map_map]
      rfl
    · simp only [corruptRouter, routeNet, hi, ↓reduceIte, Machine.comp]
      change _ = Equiv.prodAssoc _ _ _ <$> P.runFrom (pure (Sum.inl none, sM)) sP
      rw [Machine.runFrom_pure, map_pure]
      rfl
  · simp only [corruptRouter, routeNet, Machine.comp]
    rw [StateT.run_map]
    change (fun p => (Sum.inr p.1, p.2)) <$>
        (Equiv.prodAssoc _ _ _ <$> P.runFrom ((M.handle (.inr q)).run sM) sP) =
      Equiv.prodAssoc _ _ _ <$>
        P.runFrom ((Sum.inr (α := Option Out) <$> M.handle (.inr q)).run sM) sP
    rw [StateT.run_map, Machine.runFrom_map, Functor.map_map, Functor.map_map]
    rfl

/-- Relabelling along `f`, then `g`, intertwines with relabelling along `f.trans g`. -/
theorem relabel_comp : RelabelComp := by
  intro W W' W'' ιQ ιJ L Q J f g q s
  rcases s with ⟨⟨⟩, ⟨⟩⟩
  rcases q with (op | ⟨i, e⟩) | j
  · rfl
  · rfl
  · rfl

end Cslib.Crypto.Protocols.UC.Quantum
