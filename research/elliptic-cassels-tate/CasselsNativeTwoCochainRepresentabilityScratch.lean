import CasselsUnramifiedPrereq
import Mathlib.Tactic.FinCases

open CategoryTheory TopRep NativeBarScratch CasselsNativeResidualScratch
open scoped Topology BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsNativeTwoCochainRepresentabilityScratch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]

private def triple (s t : G) : Fin 3 → G := ![1,s,s*t]

/-- Every actual Mathlib continuous H² class of discrete coefficients
is represented by an explicit locally constant inhomogeneous cocycle
under the existing homogeneous resolution. -/
theorem nativeTwoClass_surjective
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (x : continuousCohomology 2 X) :
    ∃ (r : G → G → X) (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
      (hd : ∀ s t u : G, X.ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0),
      nativeTwoClass X r hr ho hd = x := by
  let D := homogeneousCochains X
  let π := ContinuousCohomology.π X 2
  let forgetT : TopModuleCat ℤ ⥤ ModuleCat ℤ := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hπ : Function.Surjective (fun z : D.cycles 2 => π.hom z) :=
    (ModuleCat.epi_iff_surjective (forgetT.map π)).1 inferInstance
  obtain ⟨cycle,rfl⟩ := hπ x
  let J := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let z := J.hom.hom cycle
  let c : D.X 2 := z.val
  let F : (Fin 3 → G) → X := resolutionEval X 3 c.val
  let r (s t : G) : X := F (triple s t)
  have hF : Continuous F := by
    have hh : ⇑(resolutionHomeomorph X 3 c.val) = F :=
      funext (resolutionHomeomorph_apply X 3 c.val)
    rw [← hh]
    exact (resolutionHomeomorph X 3 c.val).continuous
  have hTuple : Continuous (fun p : G × G => triple p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_fst.mul continuous_snd
  have hr : IsLocallyConstant (fun p : G × G => r p.1 p.2) :=
    (IsLocallyConstant.iff_continuous _).2 (hF.comp hTuple)
  have hAct (a : G) (q : Fin 3 → G) : F (fun i => a * q i) = X.ρ a (F q) := by
    let q' (i : Fin 3) := a * q i
    have hFix : (resolutionX X 3).ρ a c.val = c.val := c.prop a
    have hInv : (fun i => a⁻¹ * q' i) = q := by funext i; simp [q']
    have h := resolutionEval_action X 3 a c.val q'
    rw [hFix,hInv] at h
    exact h
  have hBar (q : Fin 3 → G) : F q = barTwo X r q := by
    let a := (q 0)⁻¹ * q 1
    let b := (q 1)⁻¹ * q 2
    have hTuple : (fun i => q 0 * triple a b i) = q := by
      funext i
      fin_cases i
      · change q 0 * 1 = q 0
        simp
      · change q 0 * ((q 0)⁻¹*q 1) = q 1
        group
      · change q 0 * (((q 0)⁻¹*q 1)*((q 1)⁻¹*q 2)) = q 2
        group
    exact (congrArg F hTuple.symm).trans (hAct (q 0) (triple a b))
  have hSum (q : Fin 4 → G) :
      ∑ i : Fin 4, (-1 : ℤ)^i.val • F (fun j => q (i.succAbove j)) = 0 := by
    have hzero : (D.d 2 3).hom c = 0 := z.prop
    have hh := congrArg (fun y : D.X 3 => resolutionEval X 4 y.val q) hzero
    change resolutionEval X 4 ((D.d 2 3).hom c).val q = 0 at hh
    change resolutionEval X 4 ((homogeneousCochains X).d 2 3 c).val q = 0 at hh
    rw [homogeneousCochains.d_apply,resolutionEval_d] at hh
    exact hh
  have hd (s t u : G) : X.ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0 := by
    let q : Fin 4 → G := ![1,s,s*t,(s*t)*u]
    have h0 : (fun j => q ((0 : Fin 4).succAbove j)) = fun j => s * triple t u j := by
      funext j
      fin_cases j
      · change s = s*1
        rw [mul_one]
      · rfl
      · change (s*t)*u = s*(t*u)
        exact mul_assoc _ _ _
    have h1 : (fun j => q ((1 : Fin 4).succAbove j)) = triple (s*t) u := by
      funext j
      fin_cases j <;> rfl
    have h2 : (fun j => q ((2 : Fin 4).succAbove j)) = triple s (t*u) := by
      funext j
      fin_cases j
      · rfl
      · rfl
      · change (s*t)*u = s*(t*u)
        exact mul_assoc _ _ _
    have h3 : (fun j => q ((3 : Fin 4).succAbove j)) = triple s t := by
      funext j
      fin_cases j <;> rfl
    have h := hSum q
    rw [Fin.sum_univ_four,h0,h1,h2,h3,hAct] at h
    simpa only [r,sub_eq_add_neg,Fin.val_zero,show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl,pow_zero,pow_one,
      show (-1 : ℤ)^2 = 1 from by decide,show (-1 : ℤ)^3 = -1 from by decide,
      one_smul,neg_one_smul] using h
  refine ⟨r,hr,hd,?_⟩
  let P := native_homogeneous_two_cycle_exists X r hr ho hd
  have hc : P.choose = c := by
    apply Subtype.ext
    apply resolutionEval_injective X 3
    funext q
    exact (P.choose_spec.2 q).trans (hBar q).symm
  have heq : (⟨P.choose,P.choose_spec.1⟩ :
      (LinearMap.ker ((D.d 2 3).hom.toLinearMap))) = z := Subtype.ext hc
  change π.hom (J.inv.hom ⟨P.choose,P.choose_spec.1⟩) = π.hom cycle
  have hη : J.inv.hom z = cycle := by
    change J.inv.hom (J.hom.hom cycle) = cycle
    have e := congrArg (fun a : D.cycles 2 ⟶ D.cycles 2 => a.hom cycle) J.hom_inv_id
    exact e
  exact congrArg (fun u => π.hom (J.inv.hom u)) heq |>.trans (congrArg (fun u => π.hom u) hη)

#print axioms nativeTwoClass_surjective

end CasselsNativeTwoCochainRepresentabilityScratch
