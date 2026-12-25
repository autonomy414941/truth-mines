/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.NormPatches
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.WeylFiber

@[expose] public section
noncomputable section

open Set Matrix
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open scoped Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [NontriviallyNormedField F] [NontriviallyNormedField E]
variable [NormedAlgebra F E] [FiniteDimensional F E] [CompleteSpace F] [CharZero F]
variable {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

set_option maxHeartbeats 800000 in
/-- A different exact norm section changes neither the regular orbit
image nor its Weyl multiplicity. -/
theorem orbitFibersOfExactSection (σ : Gal(E/F)) (u : B)
    (l : rationalTorus u→G) (hl : ∀ t∈torusNormSet σ u, cyclicNorm σ n (l t)=φ t.val)
    (hC : ∀ t : NormTorus σ u, ∀ δ : G, cyclicNorm σ n δ=φ t.val.val →
      twistedCentralizer σ n δ=(rationalTorus u).map φ)
    (f : rationalTorus u × (G⧸(rationalTorus u).map φ) → G)
    (hf : ∀ x, x.1∈torusNormSet σ u →
      f x=twistedOrbitValue σ (l x.1) x.2.out) :
    f '' (torusNormSet σ u ×ˢ (univ : Set (G⧸(rationalTorus u).map φ))) =
      Set.range (normOrbitMap σ u) ∧
    ∀ y : G, Nonempty ({x : rationalTorus u × (G⧸(rationalTorus u).map φ) //
      x∈torusNormSet σ u ×ˢ univ ∧ f x=y} ≃ {x : normOrbitDomain σ u // normOrbitMap σ u x=y}) := by
  let H := (rationalTorus u).map φ
  let e := normTorusEquiv σ u
  have hi (t : NormTorus σ u) : Function.Injective fun q : G⧸H => f (t.val,q) := by
    intro q r he
    change f (t.val,q)=f (t.val,r) at he
    rw [hf (t.val,q) t.prop,hf (t.val,r) t.prop] at he
    have h := (twistedOrbitValue_eq_iff σ _ _ _).mp he
    rw [hC t _ (hl t.val t.prop),← QuotientGroup.eq] at h
    exact (Quotient.out_eq' q).symm.trans (h.trans (Quotient.out_eq' r))
  have ho (t : NormTorus σ u) : Function.Injective
      (fun q : G⧸H => normOrbitMap σ u (e t,q)) :=
    normOrbitMap_injective_fiber σ u (e t) (hC t _ (normLift_spec (e t)))
  have hc (t : NormTorus σ u) :
      ∃ g : G, twistedOrbitValue σ (normLift (e t)) g = l t.val := by
    have hn : IsConj (cyclicNorm σ n (normLift (e t))) (cyclicNorm σ n (l t.val)) := by
      rw [normLift_spec,hl _ t.prop]; exact IsConj.refl _
    obtain ⟨g,hg⟩ := (cyclicNorm_isConj_iff_twistedConj σ n _ _).mp hn
    exact ⟨g⁻¹,by simpa [twistedOrbitValue] using hg⟩
  have hnew (t : NormTorus σ u) (q : G⧸H) : ∃ q' : G⧸H,
      normOrbitMap σ u (e t,q')=f (t.val,q) := by
    obtain ⟨g,hg⟩ := hc t
    refine ⟨(q.out*g:G),?_⟩
    rw [normOrbitMap_mk σ u (e t) (hC t _ (normLift_spec (e t))),twistedOrbitValue_mul,hg,hf (t.val,q) t.prop]
  have hold (t : NormTorus σ u) (q' : G⧸H) : ∃ q : G⧸H,
      f (t.val,q)=normOrbitMap σ u (e t,q') := by
    obtain ⟨g,hg⟩ := hc t
    refine ⟨(q'.out*g⁻¹:G),?_⟩
    let q : G⧸H := (q'.out*g⁻¹:G)
    change f (t.val,q)=normOrbitMap σ u (e t,q')
    rw [hf (t.val,q) t.prop]
    change twistedOrbitValue σ (l t.val) q.out=twistedOrbitValue σ (normLift (e t)) q'.out
    have hrep : twistedOrbitValue σ (l t.val) (Quotient.out ((q'.out*g⁻¹:G):G⧸H))=
        twistedOrbitValue σ (l t.val) (q'.out*g⁻¹) := by
      apply (twistedOrbitValue_eq_iff σ _ _ _).mpr
      rw [hC t _ (hl _ t.prop),← QuotientGroup.eq]
      exact Quotient.out_eq' _
    -- use the actual quotient orbit, then cancel the chosen intertwiner
    rw [show twistedOrbitValue σ (l t.val) q.out=twistedOrbitValue σ (l t.val) (q'.out*g⁻¹) from hrep,← hg,← twistedOrbitValue_mul,mul_assoc,inv_mul_cancel,mul_one]
  constructor
  · ext y
    constructor
    · rintro ⟨⟨t,q⟩,ht,rfl⟩
      obtain ⟨q',he⟩ := hnew ⟨t,ht.1⟩ q
      exact ⟨(e ⟨t,ht.1⟩,q'),he⟩
    · rintro ⟨⟨t,q'⟩,rfl⟩
      obtain ⟨q,he⟩ := hold (e.symm t) q'
      exact ⟨((e.symm t).val,q),⟨(e.symm t).prop,mem_univ _⟩,by simpa [e] using he⟩
  · intro y
    let g (x : {x : rationalTorus u × (G⧸H) // x∈torusNormSet σ u ×ˢ univ ∧ f x=y}) :
        {x : normOrbitDomain σ u // normOrbitMap σ u x=y} :=
      ⟨(e ⟨x.val.1,x.prop.1.1⟩,(hnew ⟨x.val.1,x.prop.1.1⟩ x.val.2).choose),
        (hnew ⟨x.val.1,x.prop.1.1⟩ x.val.2).choose_spec.trans x.prop.2⟩
    refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
    · intro x z he
      have htz := e.injective (congrArg (fun a=>a.val.1) he)
      have ht := congrArg Subtype.val htz
      apply Subtype.ext
      apply Prod.ext ht
      apply hi ⟨x.val.1,x.prop.1.1⟩
      change f (x.val.1,x.val.2)=f (x.val.1,z.val.2)
      have hz : f (x.val.1,z.val.2)=y := (congrArg (fun a=>f (a,z.val.2)) ht).trans z.prop.2
      exact x.prop.2.trans hz.symm
    · intro x
      let t := e.symm x.val.1
      obtain ⟨q,hq⟩ := hold t x.val.2
      have hx : f (t.val,q)=y := hq.trans (by simpa [t,e] using x.prop)
      let z := (⟨(t.val,q),⟨t.prop,mem_univ _⟩,hx⟩ :
        {x : rationalTorus u × (G⧸H) // x∈torusNormSet σ u ×ˢ univ ∧ f x=y})
      refine ⟨z,Subtype.ext (Prod.ext (e.apply_symm_apply _) ?_)⟩
      have hq' : normOrbitMap σ u (e t,(g z).val.2)=y := (g z).prop
      exact ho t (hq'.trans (by simpa [t,e] using x.prop.symm))

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
