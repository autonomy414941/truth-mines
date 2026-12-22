import CasselsNativeThreeRepresentationScratch
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

open CategoryTheory CategoryTheory.Limits TopRep NativeBarScratch
open CasselsNativeGlobalObstructionScratch
open scoped Topology BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsNativeThreeCoboundaryConverseScratch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]

/-- Vanishing in genuine continuous degree-three cohomology provides
a locally constant two-cochain with the actual inhomogeneous differential.
This supplies the representative needed for the Cassels–Tate correction. -/
theorem exists_primitive_of_nativeThreeClass_eq_zero
    (r : G → G → G → X)
    (hr : IsLocallyConstant (fun p : G × G × G => r p.1 p.2.1 p.2.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k l, X.ρ g (r h k l) - r (g*h) k l + r g (h*k) l -
      r g h (k*l) + r g h k = 0)
    (hzero : nativeThreeClass X r hr ho hd = 0) :
    ∃ e : G → G → X, IsLocallyConstant (fun p : G × G => e p.1 p.2) ∧
      ∀ g h k, X.ρ g (e h k) - e (g*h) k + e g (h*k) - e g h = r g h k := by
  let D := homogeneousCochains X
  let P := native_homogeneous_three_cycle_exists X r hr ho hd
  let J := KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 3 4 (by simp))
    (TopModuleCat.isLimitKer (D.d 3 4)) (Iso.refl _)
  let z₀ : TopModuleCat.ker (D.d 3 4) := ⟨P.choose,P.choose_spec.1⟩
  let z : D.cycles 3 := J.inv z₀
  let forgetT : TopModuleCat ℤ ⥤ ModuleCat ℤ := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hz : (D.homologyπ 3).hom z = 0 := hzero
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk (forgetT.map (D.toCycles 2 3)) (forgetT.map (D.homologyπ 3))
      (by simp only [← forgetT.map_comp, D.toCycles_comp_homologyπ, Functor.map_zero])
  have hC : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    isColimitCoforkMapOfIsColimit' forgetT _ (D.homologyIsCokernel (i := 2) (j := 3) (by simp))
  obtain ⟨c,hc⟩ := (S.moduleCat_exact_iff.1 (S.exact_of_g_is_cokernel hC)) z hz
  have hxι : J.inv ≫ D.iCycles 3 = TopModuleCat.kerι (D.d 3 4) := by
    have hι := KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι (TopModuleCat.kerι (D.d 3 4)) (TopModuleCat.kerι_comp _))
      (D.cyclesIsKernel 3 4 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 3 4)))
    exact hι
  have hcD : (D.d 2 3).hom c = P.choose := by
    have hc' : (D.toCycles 2 3).hom c = z := hc
    calc
      _ = (D.iCycles 3).hom ((D.toCycles 2 3).hom c) :=
        (congrArg (fun u : D.X 2 ⟶ D.X 3 => u.hom c) (D.toCycles_i 2 3)).symm
      _ = (D.iCycles 3).hom z := congrArg (D.iCycles 3).hom hc'
      _ = _ := congrArg (fun u : TopModuleCat.ker (D.d 3 4) ⟶ D.X 3 => u.hom z₀) hxι
  let F := resolutionEval X 3 c.val
  let triple (s t : G) : Fin 3 → G := ![1,s,s*t]
  let u (s t : G) := F (triple s t)
  have hF : Continuous F := by
    have h : ⇑(resolutionHomeomorph X 3 c.val) = F :=
      funext (resolutionHomeomorph_apply X 3 c.val)
    rw [← h]
    exact (resolutionHomeomorph X 3 c.val).continuous
  have hTriple : Continuous (fun p : G × G => triple p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_fst.mul continuous_snd
  have hu : IsLocallyConstant (fun p : G × G => u p.1 p.2) :=
    (IsLocallyConstant.iff_continuous _).2 (hF.comp hTriple)
  have hAct (a : G) (q : Fin 3 → G) : F (fun i => a * q i) = X.ρ a (F q) := by
    let q' (i : Fin 3) := a * q i
    have hFix : (resolutionX X 3).ρ a c.val = c.val := c.prop a
    have hInv : (fun i => a⁻¹ * q' i) = q := by funext i; simp [q']
    have h := resolutionEval_action X 3 a c.val q'
    rw [hFix,hInv] at h
    exact h
  refine ⟨u,hu,fun s t v => ?_⟩
  let q : Fin 4 → G := ![1,s,s*t,s*t*v]
  have h0 : (fun j => q ((0 : Fin 4).succAbove j)) = fun j => s * triple t v j := by
    funext j
    fin_cases j
    · exact (mul_one s).symm
    · rfl
    · exact mul_assoc s t v
  have h1 : (fun j => q ((1 : Fin 4).succAbove j)) = triple (s*t) v := by
    funext j
    fin_cases j <;> rfl
  have h2 : (fun j => q ((2 : Fin 4).succAbove j)) = triple s (t*v) := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact mul_assoc s t v
  have h3 : (fun j => q ((3 : Fin 4).succAbove j)) = triple s t := by
    funext j
    fin_cases j <;> rfl
  have he := congrArg (fun z : D.X 3 => resolutionEval X 4 z.val q) hcD
  change resolutionEval X 4 ((homogeneousCochains X).d 2 3 c).val q =
    resolutionEval X 4 P.choose.val q at he
  rw [homogeneousCochains.d_apply,resolutionEval_d,P.choose_spec.2] at he
  change (∑ i : Fin 4, (-1 : ℤ)^i.val • F (fun j => q (i.succAbove j))) = barThree X r q at he
  rw [Fin.sum_univ_four,h0,h1,h2,h3,hAct] at he
  have hBar : barThree X r q = r s t v := by
    change X.ρ 1 (r (1⁻¹*s) (s⁻¹*(s*t)) ((s*t)⁻¹*(s*t*v))) = r s t v
    rw [map_one,inv_one,one_mul,inv_mul_cancel_left,inv_mul_cancel_left]
    rfl
  simpa only [hBar,u,sub_eq_add_neg,Fin.val_zero,show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl,pow_zero,pow_one,
      show (-1 : ℤ)^2 = 1 from by decide,show (-1 : ℤ)^3 = -1 from by decide,
      one_smul,neg_one_smul,add_assoc] using he

#print axioms exists_primitive_of_nativeThreeClass_eq_zero

end CasselsNativeThreeCoboundaryConverseScratch
