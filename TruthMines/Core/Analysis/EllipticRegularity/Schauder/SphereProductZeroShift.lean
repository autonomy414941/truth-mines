/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZeroShiftFinite
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductSolvability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The full zero-shift Fredholm alternative

Correct the bounded polynomial approximants by their actual surface
means. A native Fredholm package supplies uniformly bounded exact
solutions in its complementary domain. Compact jets then solve every
mean-zero datum. Index zero and the nonzero constant kernel imply that
the range is exactly the mean-zero space and the kernel consists
precisely of constants.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open Set Filter Function Submodule MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "PS" => spherePowerSpace (i:=i) (j:=j) (k:=k)

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

/-- Actual uniform surface mean, as a bounded linear functional on
the full Hölder space. -/
def surfaceMeanCLM (hk : 0<k) (χ : SphereProductCutoff i j k) (m : ℕ) (α : ℝ≥0) :
    SphereProductHolder χ m α→L[ℝ] ℝ := by
  let F := (sphereMean hk).comp (restrictLinear χ m α)
  refine F.mkContinuous 1 ?_
  intro u
  let : IsProbabilityMeasure (sphereProductProbability (i:=i) (j:=j) hk) :=
    sphereProductProbability_isProbability hk
  have h := norm_integral_le_of_norm_le_const (μ:=sphereProductProbability (i:=i) (j:=j) hk)
    (C:=‖u‖) (Eventually.of_forall fun z : S=>u.val.norm_apply_le z.val)
  change ‖∫ z : S,u.val z.val ∂sphereProductProbability hk‖≤1*‖u‖
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one,one_mul] using h

theorem surfaceMeanCLM_apply (hk : 0<k) (χ : SphereProductCutoff i j k)
    (u : SphereProductHolder χ m α) :
    surfaceMeanCLM hk χ m α u=sphereMean hk (restrictLinear χ m α u) := rfl

theorem surfaceMeanCLM_constant (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m : ℕ) : surfaceMeanCLM hk χ m α (sphereConstant hk hα χ m)=1 := by
  rw [surfaceMeanCLM_apply,restrictLinear_constant,sphereMean_one]

theorem sphereConstant_ne_zero (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m : ℕ) : sphereConstant hk hα χ m≠(0:SphereProductHolder χ m α) := by
  intro h
  have hh := congrArg (surfaceMeanCLM hk χ m α) h
  rw [surfaceMeanCLM_constant,map_zero] at hh
  exact one_ne_zero hh

/-- Polynomial approximation with the exact mean-zero constraint. -/
theorem exists_meanZeroPowerApproximation (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (χ : SphereProductCutoff i j k) (f : SphereProductHolder χ m α)
    (hf : surfaceMeanCLM hk χ m α f=0) :
    ∃ (v : ℕ→SphereProductHolder χ m α) (D : ℝ),0≤D ∧
      (∀ n,restrictLinear χ m α (v n)∈PS (n+1)) ∧
      (∀ n,surfaceMeanCLM hk χ m α (v n)=0) ∧
      (∀ n,‖v n‖≤D) ∧
      (∀ z : S,Tendsto (fun n=>(v n).val z.val) atTop (𝓝 (f.val z.val))) := by
  obtain ⟨u,D,hD,hu,hbound,hlim⟩ := exists_boundedPowerApproximation hk hα hα₁ χ f
  let M := surfaceMeanCLM hk χ m α
  let c := sphereConstant hk hα₁ χ m
  let v n := u n-(M (u n)) • c
  have hmean : Tendsto (fun n=>M (u n)) atTop (𝓝 0) := by
    let : IsProbabilityMeasure (sphereProductProbability (i:=i) (j:=j) hk) :=
      sphereProductProbability_isProbability hk
    have ht := tendsto_integral_of_dominated_convergence (μ:=sphereProductProbability (i:=i) (j:=j) hk)
      (F:=fun n (z : S)=>(u n).val z.val) (f:=fun z=>f.val z.val) (fun _=>D)
      (fun n=>((u n).val.contDiff.continuous.comp continuous_subtype_val).aestronglyMeasurable)
      (integrable_const D)
      (fun n=>Eventually.of_forall fun z=>(u n).val.norm_apply_le z.val |>.trans (hbound n))
      (Eventually.of_forall hlim)
    change Tendsto (fun n=>M (u n)) atTop (𝓝 (M f)) at ht
    rw [show M f=0 from hf] at ht
    exact ht
  refine ⟨v,D+‖M‖*D*‖c‖,by positivity,?_,?_,?_,?_⟩
  · intro n
    change restrictLinear χ m α (u n-M (u n) • c)∈_
    rw [map_sub,map_smul,show restrictLinear χ m α c=1 from restrictLinear_constant hk hα₁ χ m]
    exact sub_mem (hu n) (smul_mem _ _ (one_mem_powerSpace (n+1)))
  · intro n
    change M (u n-M (u n) • c)=0
    rw [map_sub,map_smul,show M c=1 from surfaceMeanCLM_constant hk hα₁ χ m,smul_eq_mul,mul_one,sub_self]
  · intro n
    have hm : ‖M (u n)‖≤‖M‖*D :=
      (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg M))
    calc
      ‖v n‖ ≤ ‖u n‖+‖M (u n) • c‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_smul]; exact add_le_add (hbound n) (mul_le_mul_of_nonneg_right hm (norm_nonneg c))
  · intro z
    have h := (hlim z).sub (hmean.mul_const (c.val z.val))
    have he (n : ℕ) : (v n).val z.val=(u n).val z.val-M (u n)*c.val z.val := rfl
    simpa only [he,zero_mul,sub_zero] using h

/-- The Fredholm package supplies a genuine uniform bound for solutions
of data in the range. The argument takes place in the complementary
domain and therefore requires no injectivity assumption on the operator. -/
private theorem exists_bounded_range_solutions {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E→L[ℝ] F) (hL : L.IsFredholm) (f : ℕ→F) (hf : ∀ n,f n∈L.range)
    (C : ℝ) (hC : 0≤C) (hbound : ∀ n,‖f n‖≤C) :
    ∃ (u : ℕ→E) (D : ℝ≥0),(∀ n,L (u n)=f n) ∧ (∀ n,‖u n‖≤(D:ℝ)) := by
  obtain ⟨pkg⟩ := hL.nonempty_fredholmPackage
  let v (n : ℕ) : pkg.decCodom.X₁ := ⟨f n,pkg.range_eq ▸ hf n⟩
  let u (n : ℕ) : pkg.decDom.X₁ := pkg.equiv.symm (v n)
  let A : ℝ := ‖pkg.equiv.symm.toContinuousLinearMap‖
  have hA : 0≤A := norm_nonneg pkg.equiv.symm.toContinuousLinearMap
  let D : ℝ≥0 := (A*C).toNNReal
  have hD : (D:ℝ)=A*C := Real.coe_toNNReal _ (mul_nonneg hA hC)
  refine ⟨fun n=>(u n).val,D,?_,?_⟩
  · intro n
    have h := pkg.equiv.apply_symm_apply (v n)
    have hEq : (pkg.equiv : pkg.decDom.X₁→L[ℝ] pkg.decCodom.X₁) =
        L.restrict pkg.mapsTo := pkg.equiv_eq_restrict
    have hh : pkg.equiv (u n)=L.restrict pkg.mapsTo (u n) :=
      congrArg (fun A : pkg.decDom.X₁→L[ℝ] pkg.decCodom.X₁=>A (u n)) hEq
    exact congrArg Subtype.val (hh.symm.trans h)
  · intro n
    change ‖pkg.equiv.symm (v n)‖≤(D:ℝ)
    rw [hD]
    have h1 : ‖pkg.equiv.symm (v n)‖≤A*‖v n‖ :=
      pkg.equiv.symm.toContinuousLinearMap.le_opNorm _
    exact h1.trans (mul_le_mul_of_nonneg_left (hbound n) hA)

private theorem exists_range_solutions_with_bound (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k)
    (f : ℕ→SphereProductHolder χ m α) (hf : ∀ n,f n∈(laplaceCLM hk hα₁.le χ 0).range)
    (C : ℝ) (hC : 0≤C) (hbound : ∀ n,‖f n‖≤C) :
    ∃ (u : ℕ→SphereProductHolder χ (m+2) α) (D : ℝ≥0),
      (∀ n,laplaceCLM hk hα₁.le χ 0 (u n)=f n) ∧ (∀ n,‖u n‖≤(D:ℝ)) :=
  exists_bounded_range_solutions (laplaceCLM hk hα₁.le χ 0)
    (sphereProduct_fredholm_index_zero (m:=m) hk hα hα₁ χ 0).1 f hf C hC hbound

/-- Every datum of true surface mean zero is in the range of the
unshifted sphere Laplacian. -/
theorem zeroShift_solve_meanZero (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) (f : SphereProductHolder χ m α)
    (hf : surfaceMeanCLM hk χ m α f=0) :
    ∃ u : SphereProductHolder χ (m+2) α,laplaceCLM hk hα₁.le χ 0 u=f := by
  obtain ⟨v,D,hD,hv,hm,hbound,hlim⟩ :=
    exists_meanZeroPowerApproximation hk hα hα₁.le χ f hf
  have hr (n : ℕ) : v n∈(laplaceCLM hk hα₁.le χ 0).range :=
    zeroShift_solve_powerSpace hk hα₁.le χ (n+1) (v n) (hv n) (hm n)
  obtain ⟨u,C,hu,hC⟩ := exists_range_solutions_with_bound hk hα hα₁ χ v hr D hD hbound
  exact exists_solution_of_bounded_approximation hk hα hα₁.le 0 f u C hC
    (fun z=>by simpa only [hu] using hlim z)

/-- Exact zero-shift range: the kernel of the actual surface mean. -/
theorem zeroShift_range_eq_mean_ker (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) :
    (laplaceCLM (m:=m) hk hα₁.le χ 0).range=(surfaceMeanCLM hk χ m α).ker := by
  let L := laplaceCLM (m:=m) hk hα₁.le χ 0
  let M := surfaceMeanCLM hk χ m α
  have hsub : M.ker≤L.range := fun f hf=>zeroShift_solve_meanZero hk hα hα₁ χ f hf
  have hFred := sphereProduct_fredholm_index_zero (m:=m) hk hα hα₁ χ 0
  let : FiniteDimensional ℝ L.ker := hFred.1.finite_ker
  have hker : 0<Module.finrank ℝ L.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨sphereConstant hk hα₁.le χ (m+2),laplace_zero_constant hk hα₁.le χ⟩,
        fun he=>sphereConstant_ne_zero hk hα₁.le χ _ (congrArg Subtype.val he)⟩
  apply le_antisymm _ hsub
  intro y hy
  change M y=0
  by_contra hne
  have hsurj : Surjective L := by
    intro f
    let t := (M f/M y)
    have hm : f-t • y∈M.ker := by
      change M (f-t • y)=0
      rw [map_sub,map_smul,smul_eq_mul]
      dsimp [t]
      field_simp [hne]
      ring
    have hr : f-t • y∈L.range := hsub hm
    have hh := add_mem hr (smul_mem L.range t hy)
    rw [sub_add_cancel] at hh
    exact hh
  have hi : L.index=0 := hFred.2
  rw [LinearMap.index_of_surjective hsurj] at hi
  exact (ne_of_gt hker) (by exact_mod_cast hi)

theorem zeroShift_kernel_constants (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) :
    (laplaceCLM (m:=m) hk hα₁.le χ 0).ker=ℝ ∙ sphereConstant hk hα₁.le χ (m+2) := by
  let L := laplaceCLM (m:=m) hk hα₁.le χ 0
  let M := surfaceMeanCLM hk χ m α
  have hFred := sphereProduct_fredholm_index_zero (m:=m) hk hα hα₁ χ 0
  let : FiniteDimensional ℝ L.ker := hFred.1.finite_ker
  have hM : Surjective M := fun r=>⟨r • sphereConstant hk hα₁.le χ m,by
    rw [map_smul,show M (sphereConstant hk hα₁.le χ m)=1 from surfaceMeanCLM_constant hk hα₁.le χ m,smul_eq_mul,mul_one]⟩
  have hr : L.range=M.ker := zeroShift_range_eq_mean_ker hk hα hα₁ χ
  have hdim : Module.finrank ℝ (SphereProductHolder χ m α ⧸ L.range)=1 := by
    rw [hr]
    exact (M.toLinearMap.quotKerEquivOfSurjective hM).finrank_eq.trans (Module.finrank_self ℝ)
  have hi : L.index=0 := hFred.2
  rw [LinearMap.index_eq_finrank_sub,hdim] at hi
  have hd : Module.finrank ℝ L.ker=1 := by omega
  exact eq_span_singleton_of_mem_of_finrank_eq_one hd
    (show sphereConstant hk hα₁.le χ (m+2)∈L.ker from laplace_zero_constant hk hα₁.le χ)
    (sphereConstant_ne_zero hk hα₁.le χ _)

/-- The genuine closed hyperplane of mean-zero sphere functions. -/
abbrev SurfaceMeanZero (hk : 0<k) (χ : SphereProductCutoff i j k) (m : ℕ) (α : ℝ≥0) :=
  (surfaceMeanCLM hk χ m α).ker

instance (hk : 0<k) (χ : SphereProductCutoff i j k) :
    CompleteSpace (SurfaceMeanZero hk χ m α) :=
  (surfaceMeanCLM hk χ m α).isClosed_ker.completeSpace_coe

private def equivOnMeanZero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E→L[ℝ] F) (M : E→L[ℝ] ℝ) (N : F→L[ℝ] ℝ)
    (c : E) (hM : M c=1) (hker : L.ker=ℝ ∙ c) (hrange : L.range=N.ker) :
    M.ker ≃L[ℝ] N.ker := by
  let : CompleteSpace M.ker := M.isClosed_ker.completeSpace_coe
  let : CompleteSpace N.ker := N.isClosed_ker.completeSpace_coe
  let A : M.ker→L[ℝ] N.ker :=
    (L.comp M.ker.subtypeL).codRestrict N.ker (fun u=>by
      change L u.val∈N.ker
      rw [← hrange]
      exact ⟨u.val,rfl⟩)
  apply ContinuousLinearEquiv.ofBijective A
  · apply LinearMap.ker_eq_bot.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have hL : L u.val=0 := congrArg Subtype.val hu
    have h : u.val∈ℝ ∙ c := hker ▸ (show u.val∈L.ker from hL)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp h
    have hm : M u.val=0 := u.property
    have hr0 := congrArg M hr
    rw [map_smul,hM,smul_eq_mul,mul_one,hm] at hr0
    apply Subtype.ext
    change u.val=0
    rw [← hr,hr0,zero_smul]
  · apply LinearMap.range_eq_top.mpr
    intro f
    have hf : f.val∈L.range := hrange.symm ▸ f.property
    obtain ⟨u,hu⟩ := hf
    let v := u-(M u) • c
    have hv : v∈M.ker := by
      change M (u-(M u) • c)=0
      rw [map_sub,map_smul,hM,smul_eq_mul,mul_one,sub_self]
    have hc : L c=0 := by
      change c∈L.ker
      rw [hker]
      exact mem_span_singleton_self c
    refine ⟨⟨v,hv⟩,Subtype.ext ?_⟩
    change L v=f.val
    rw [show L v=L u-(M u) • L c by simp [v],hc,smul_zero,sub_zero]
    exact hu

/-- At shift zero the Laplacian is an actual bounded isomorphism
between the mean-zero source and target, with no spectral condition. -/
@[no_expose] def zeroShiftMeanZeroEquiv (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) :
    SurfaceMeanZero hk χ (m+2) α ≃L[ℝ] SurfaceMeanZero hk χ m α :=
  equivOnMeanZero (laplaceCLM hk hα₁.le χ 0) (surfaceMeanCLM hk χ (m+2) α)
    (surfaceMeanCLM hk χ m α) (sphereConstant hk hα₁.le χ (m+2))
    (surfaceMeanCLM_constant hk hα₁.le χ _)
    (zeroShift_kernel_constants hk hα hα₁ χ)
    (zeroShift_range_eq_mean_ker hk hα hα₁ χ)

/-- The normalized isomorphism acts by the literal unshifted Laplacian. -/
theorem zeroShiftMeanZeroEquiv_apply (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) (u : SurfaceMeanZero hk χ (m+2) α) :
    (zeroShiftMeanZeroEquiv hk hα hα₁ χ u).val=laplaceCLM hk hα₁.le χ 0 u.val := by
  unfold zeroShiftMeanZeroEquiv equivOnMeanZero
  rfl

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
