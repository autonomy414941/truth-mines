import CasselsNativeTwoCochainRepresentabilityScratch
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

open CategoryTheory CategoryTheory.Limits TopRep NativeBarScratch CasselsNativeResidualScratch
open scoped Topology BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsNativeTwoCoboundaryConverseScratch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]

/-- A zero class in the native continuous H² has an actual continuous
inhomogeneous primitive for the original cocycle. -/
theorem exists_primitive_of_nativeTwoClass_eq_zero
    (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (hzero : nativeTwoClass X r hr ho hd = 0) :
    ∃ (u : G → X), IsLocallyConstant u ∧
      ∀ s t, X.ρ s (u t) - u (s*t) + u s = r s t := by
  let D := homogeneousCochains X
  let P := native_homogeneous_two_cycle_exists X r hr ho hd
  let J := KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let z₀ : TopModuleCat.ker (D.d 2 3) := ⟨P.choose,P.choose_spec.1⟩
  let z : D.cycles 2 := J.inv z₀
  let forgetT : TopModuleCat ℤ ⥤ ModuleCat ℤ := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hz : (D.homologyπ 2).hom z = 0 := hzero
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk (forgetT.map (D.toCycles 1 2)) (forgetT.map (D.homologyπ 2))
      (by simp only [← forgetT.map_comp, D.toCycles_comp_homologyπ, Functor.map_zero])
  have hC : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    isColimitCoforkMapOfIsColimit' forgetT _ (D.homologyIsCokernel (i := 1) (j := 2) (by simp))
  obtain ⟨c,hc⟩ := (S.moduleCat_exact_iff.1 (S.exact_of_g_is_cokernel hC)) z hz
  have hxι : J.inv ≫ D.iCycles 2 = TopModuleCat.kerι (D.d 2 3) := by
    have hι := KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι (TopModuleCat.kerι (D.d 2 3)) (TopModuleCat.kerι_comp _))
      (D.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 2 3)))
    simpa [J] using hι
  have hcD : (D.d 1 2).hom c = P.choose := by
    have hc' : (D.toCycles 1 2).hom c = z := hc
    calc
      _ = (D.iCycles 2).hom ((D.toCycles 1 2).hom c) :=
        (congrArg (fun u : D.X 1 ⟶ D.X 2 => u.hom c) (D.toCycles_i 1 2)).symm
      _ = (D.iCycles 2).hom z := congrArg (D.iCycles 2).hom hc'
      _ = _ := congrArg (fun u : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => u.hom z₀) hxι
  let F := resolutionEval X 2 c.val
  let pair (s : G) : Fin 2 → G := ![1,s]
  let u (s : G) := F (pair s)
  have hF : Continuous F := by
    have h : ⇑(resolutionHomeomorph X 2 c.val) = F :=
      funext (resolutionHomeomorph_apply X 2 c.val)
    rw [← h]
    exact (resolutionHomeomorph X 2 c.val).continuous
  have hPair : Continuous pair := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hu : IsLocallyConstant u := (IsLocallyConstant.iff_continuous _).2 (hF.comp hPair)
  have hAct (a : G) (q : Fin 2 → G) : F (fun i => a * q i) = X.ρ a (F q) := by
    let q' (i : Fin 2) := a * q i
    have hFix : (resolutionX X 2).ρ a c.val = c.val := c.prop a
    have hInv : (fun i => a⁻¹ * q' i) = q := by funext i; simp [q']
    have h := resolutionEval_action X 2 a c.val q'
    rw [hFix,hInv] at h
    exact h
  refine ⟨u,hu,fun s t => ?_⟩
  let q : Fin 3 → G := ![1,s,s*t]
  have h0 : (fun j => q ((0 : Fin 3).succAbove j)) = fun j => s * pair t j := by
    funext j
    fin_cases j
    · change s = s*1
      rw [mul_one]
    · rfl
  have h1 : (fun j => q ((1 : Fin 3).succAbove j)) = pair (s*t) := by
    funext j
    fin_cases j <;> rfl
  have h2 : (fun j => q ((2 : Fin 3).succAbove j)) = pair s := by
    funext j
    fin_cases j <;> rfl
  have he := congrArg (fun z : D.X 2 => resolutionEval X 3 z.val q) hcD
  change resolutionEval X 3 ((homogeneousCochains X).d 1 2 c).val q =
    resolutionEval X 3 P.choose.val q at he
  rw [homogeneousCochains.d_apply,resolutionEval_d,P.choose_spec.2] at he
  change (∑ i : Fin 3, (-1 : ℤ)^i.val • F (fun j => q (i.succAbove j))) = barTwo X r q at he
  rw [Fin.sum_univ_three,h0,h1,h2,hAct] at he
  have hBar : barTwo X r q = r s t := by
    change X.ρ 1 (r (1⁻¹*s) (s⁻¹*(s*t))) = r s t
    rw [map_one, inv_one, one_mul, inv_mul_cancel_left]
    rfl
  simpa only [hBar,u,sub_eq_add_neg,Fin.val_zero,show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl,pow_zero,pow_one,
      show (-1 : ℤ)^2 = 1 from by decide,one_smul,neg_one_smul] using he

#print axioms exists_primitive_of_nativeTwoClass_eq_zero

end CasselsNativeTwoCoboundaryConverseScratch
