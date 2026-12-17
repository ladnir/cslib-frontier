/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Handler
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Uniform controller certificate with authenticated setup access
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open ReplacementQPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L₁ : ℕ → RoutedNetQ n SubIn NQ₁ → Type} {L₂ : ℕ → RoutedNetQ n SubIn NQ₂ → Type}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}
  {D : ℕ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ}
  {c₁ : ℕ → RoutedNetQ n SubIn NQ₁ → ℕ} {c₂ : ℕ → RoutedNetQ n SubIn NQ₂ → ℕ}
  {l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)} {l₂ : ∀ k x, L₂ k x ≃ Fin (c₂ k x)}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {S : ∀ k, Finset (Fin n) →
    QMachine (D k) (Sum.elim (L₂ k) (LG k))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ GS k)
      (L₁ k) (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (lp : ∀ k x, LP k x ≃ Fin (cp k x)) (ln : ∀ k x, LN k x ≃ Fin (cn k x))
  (cert : DepQPTCertificate S ((DepWordInterface.const (WordInterface.net b)).sum iG)
    (.const (WordInterface.net a)) (lendSum l₂ lG) l₁)

theorem child_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => original cert x.1 x.2.1.2 x.2.2) := by
  have hprep : ComputableInPolyTime (fun x : Call n => (x.1, ((), x.2.1.2.tail.tail), x.2.2))
      (enc n) (enc n) := by
    unfold enc inputEnc encHandlerCall
    realize_ppt
  exact cert.handle.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ (Unit ⊕ iG.Channel)))
    (handler := fun x : Call n => dispatch (CG := iG.Channel) x.1.replyBound) hprep
    (dispatch_ppt cap_ppt)

variable (hc : HasLendCard n (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))))

include hc in
theorem forward_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => forwarded party net (cp := cp) (cn := cn) cert x.1 x.2.1.2 x.2.2) := by
  have hreq := passWord_ppt Unit (.const _) hc ()
  have hquery := IsOraclePPTOn.query_take
    (Sum.inr (.inl ()) : DeviceOperation ⊕ (Unit ⊕ iG.Channel)) hreq cap_ppt
  have hn : ComputableInPolyTime (outerNorm party net a) encBits encBits :=
    ComputableInPolyTime.ite isChild_ppt (.const _)
      ((WordInterface.net (party.sum (net.sum a))).computable_replyNormalize.comp
        ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id'))
  have hpost : ComputableInPolyTime
      (fun x : Call n × List Bool => (outerNorm party net a x.2,
        (cert.codec x.1.1.secParam x.1.1.corrupted).enc
          ((cert.codec x.1.1.secParam x.1.1.corrupted).decode x.1.2.2)))
      (encProd (enc n) encBits) (encProd encBits encBits) := by
    have hs := cert.normalize
    unfold enc inputEnc encHandlerCall
    realize_ppt
  exact hquery.map_with hpost

include hc in
theorem handle_ppt (hz : b.replyDecoder.decode [] = .inl none) :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => step party net lp ln cert x.1 x.2.1.2 x.2.2) := by
  have htag : ComputableInPolyTime (fun x : List Bool × List Bool => (true :: true :: x.1, x.2))
      (encProd encBits encBits) (encProd encBits encBits) := by realize_ppt
  have hb : ComputableInPolyTime (fun x : Call n => isChild x.2.1.2) (enc n) encBool :=
    isChild_ppt.comp (g := fun x : Call n => x.2.1.2)
      (by unfold enc inputEnc encHandlerCall; realize_ppt)
  refine (IsOraclePPTOn.cond hb ((child_ppt cert).map htag)
    (forward_ppt party net cert hc)).of_eq ?_
  intro x
  cases h : isChild x.2.1.2
  · exact (forward_eq party net lp ln cert _ _ _ h).symm
  · exact (child_eq party net lp ln cert hz _ _ _ h).symm

theorem lift_elementary {k : ℕ} {V α : Type}
    {program : ProbOracleComp (QPorts V (Sum.elim (L₂ k) (LG k))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ GS k)) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (Live.raiseChild (LP k) (LN k) Out NetR (LG k) (GS k) id)
        program) := by
  refine ProbOracleComp.QueriesSatisfy.simulate (handler := Live.raiseChild _ _ _ _ _ _ id) h ?_
  rintro (op | ⟨g | j, e⟩) hq
  · rw [Live.raiseChild]
    rcases op with ⟨_, _, _ | _⟩ <;> exact ProbOracleComp.QueriesSatisfy.query hq
  · rw [Live.raiseChild]
    unfold ProbOracleComp.QueriesSatisfy
    erw [OracleComp.queriesSatisfy_map_iff]
    exact OracleComp.QueriesSatisfy.query trivial
  · rw [Live.raiseChild]
    exact ProbOracleComp.QueriesSatisfy.query trivial

/-- No extra state, wires or elementary gates are needed for the two forwarders. -/
@[expose] def liftCert (hz : b.replyDecoder.decode [] = .inl none) (width : HasLendCard n
    (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k)))) :
    DepQPTCertificate
      (LI := fun k => Sum.elim (Sum.elim (LP k) (Sum.elim (LN k) (L₂ k))) (LG k))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
      (fun k C => Live.controller (LP k) (LN k) Out NetR (LG k) (GS k) id (S k C))
      ((DepWordInterface.const (WordInterface.net (party.sum (net.sum b)))).sum iG)
      (.const (WordInterface.net (party.sum (net.sum a))))
      (lendSum (lendSum lp (lendSum ln l₂)) lG) (lendSum lp (lendSum ln l₁)) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := handle_ppt party net lp ln cert width hz
  normalize := cert.normalize
  lendCard := width
  growth p w := if isChild w then cert.growth p w.tail.tail else 0
  growth_poly := by
    have ht : PolyBounded
        (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
        (fun x => cert.growth x.1 x.2.tail.tail) := by
      growth_poly [cert.growth_poly, List.length_tail]
    exact ht.mono (fun x => by split <;> simp)
  preserve := by
    rintro p ⟨⟨⟩, w⟩ s result hresult
    change (S p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (step party net lp ln cert p w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    cases hb : isChild w
    · erw [forward_eq party net lp ln cert p w _ hb, forwarded, WordCodec.decode_enc,
        OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨_, _, rfl⟩ := hresult
      exact Nat.le_add_right _ _
    · erw [child_eq party net lp ln cert hz p w _ hb,
        OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨r, hr, rfl⟩ := hresult
      exact cert.preserve p ((), w.tail.tail) s r
        (support_dispatch _ _ hr)
  elementary := by
    rintro k C (x | q | j) s
    · erw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff,
        OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial
    · erw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff,
        OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial
    · erw [OracleComp.queriesSatisfy_map_iff]
      exact lift_elementary (cert.elementary k C j s)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
