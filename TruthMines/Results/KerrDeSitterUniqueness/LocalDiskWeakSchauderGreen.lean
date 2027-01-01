/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedDerivatives
public import TruthMines.Core.Analysis.CompactTests
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev

/-! # Weak product identities on the actual Euclidean plane

Directional integration by parts against compact tests identifies
the distributional Laplacian with the literal native Laplacian and
gives the smooth-cutoff product formula for a genuine C¹ solution.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem weakSchauder_laplacian_eq_sum {u : Plane→ℝ} (hu : ContDiff ℝ 2 u) (x : Plane) :
    Laplacian.laplacian u x=∑ i : Fin 2,partialDeriv i (partialDeriv i u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hfd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  unfold partialDeriv
  rw [fderiv_clm_apply (hfd.differentiable (by norm_num) x) (differentiableAt_const (stdBasis i))]
  simpa [bilinearIteratedFDerivTwo,stdBasis,EuclideanSpace.basisFun_apply] using
    (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜:=ℝ) u x (stdBasis i) (stdBasis i)).symm

theorem weakSchauder_partial_C1 {u:Plane→ℝ} (hu : ContDiff ℝ 2 u) (i:Fin 2) :
    ContDiff ℝ 1 (partialDeriv i u) := by
  have hb : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp hb

theorem weakSchauder_partial_continuous {u:Plane→ℝ} (hu : ContDiff ℝ 1 u) (i:Fin 2) :
    Continuous (partialDeriv i u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem weakSchauder_laplacian_continuous {u:Plane→ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Laplacian.laplacian u) := by
  simp_rw [show Laplacian.laplacian u=(fun x=>∑i : Fin 2,partialDeriv i (partialDeriv i u) x)
    from funext (weakSchauder_laplacian_eq_sum hu)]
  exact continuous_finsetSum _ (fun i _=>weakSchauder_partial_continuous (weakSchauder_partial_C1 hu i) i)

theorem weakSchauder_laplacian_tsupport_subset (u:Plane→ℝ) :
    tsupport (Laplacian.laplacian u)⊆tsupport u := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have e : u=ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds]; simp)

theorem weakSchauder_laplacian_compact {u:Plane→ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (Laplacian.laplacian u) :=
  hu.of_isClosed_subset isClosed_closure (weakSchauder_laplacian_tsupport_subset u)

private theorem int_mul {a b:Plane→ℝ} (ha:Continuous a) (hb:Continuous b)
    (hc:HasCompactSupport b) : Integrable (fun x=>a x*b x) :=
  (ha.mul hb).integrable_of_hasCompactSupport hc.mul_left

/-- Green's first identity with C¹ first factor and C² compactly supported
second factor. The coordinate derivatives are the actual Frechet derivatives. -/
theorem weakSchauder_integral_green_first {a φ : Plane→ℝ}
    (ha : ContDiff ℝ 1 a) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x,a x*Laplacian.laplacian φ x)=
      -(∑ i:Fin 2,∫ x,partialDeriv i a x*partialDeriv i φ x) := by
  simp_rw [weakSchauder_laplacian_eq_sum hφ,Finset.mul_sum]
  rw [integral_finsetSum,←Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    have ht : IsC1TestOn (univ:Set Plane) (partialDeriv i φ) :=
      ⟨weakSchauder_partial_C1 hφ i,hc.fderiv_apply ℝ (stdBasis i),subset_univ _⟩
    exact ht.integral_mul_fderiv (μ:=volume) ha (stdBasis i)
  · intro i _
    exact int_mul ha.continuous (weakSchauder_partial_continuous (weakSchauder_partial_C1 hφ i) i)
      ((hc.fderiv_apply ℝ (stdBasis i)).fderiv_apply ℝ (stdBasis i))

/-- Symmetry of the real Laplacian in the true weak pairing. -/
theorem weakSchauder_integral_green_second {a φ : Plane→ℝ}
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x,a x*Laplacian.laplacian φ x)=∫ x,Laplacian.laplacian a x*φ x := by
  rw [weakSchauder_integral_green_first (ha.of_le (by norm_num)) hφ hc]
  have ht : IsC1TestOn (univ:Set Plane) φ := ⟨hφ.of_le (by norm_num),hc,subset_univ _⟩
  have hi (i:Fin 2) : (∫ x,partialDeriv i a x*partialDeriv i φ x)=
      -(∫ x,partialDeriv i (partialDeriv i a) x*φ x) :=
    ht.integral_mul_fderiv (μ:=volume) (weakSchauder_partial_C1 ha i) (stdBasis i)
  simp_rw [hi,Finset.sum_neg_distrib,neg_neg,weakSchauder_laplacian_eq_sum ha,Finset.sum_mul]
  rw [integral_finsetSum]
  intro i _
  exact int_mul (weakSchauder_partial_continuous (weakSchauder_partial_C1 ha i) i) hφ.continuous hc

/-- Literal right hand side of the shifted equation for a smooth cutoff
of a C¹ function satisfying the weak Poisson equation. -/
def weakSchauderCutoffRhs (χ a f:Plane→ℝ) (x:Plane) : ℝ :=
  χ x*a x-χ x*f x-2*(∑ i:Fin 2,partialDeriv i χ x*partialDeriv i a x)-
    a x*Laplacian.laplacian χ x

/-- Cutoff identity for the actual shifted weak Laplacian. The extension a
is C¹ and the original weak equation is tested only against χφ. -/
theorem weakSchauder_cutoff_identity {a χ f:Plane→ℝ}
    (ha:ContDiff ℝ 1 a) (hχ:ContDiff ℝ ∞ χ) (hfχ:Continuous (fun x=>χ x*f x))
    (hweak : ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,a x*Laplacian.laplacian (fun y=>χ y*φ y) x)=∫ x,(χ x*f x)*φ x) :
    ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,(χ x*a x)*(φ x-Laplacian.laplacian φ x))=
        ∫ x,weakSchauderCutoffRhs χ a f x*φ x := by
  intro φ hφ
  have χ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have χ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have φ1 := hφ.contDiff_one
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  let I (i:Fin 2) := ∫ x,(χ x*partialDeriv i a x)*partialDeriv i φ x
  let J (i:Fin 2) := ∫ x,(a x*partialDeriv i χ x)*partialDeriv i φ x
  let K (i:Fin 2) := ∫ x,(partialDeriv i χ x*partialDeriv i a x)*φ x
  let L (i:Fin 2) := ∫ x,(a x*partialDeriv i (partialDeriv i χ) x)*φ x
  have hI (i:Fin 2) : Integrable (fun x=>(χ x*partialDeriv i a x)*partialDeriv i φ x) :=
    int_mul (hχ.continuous.mul (weakSchauder_partial_continuous ha i))
      (hφ.continuous_partialDeriv i) (hφ.hasCompactSupport_partialDeriv i)
  have hJ (i:Fin 2) : Integrable (fun x=>(a x*partialDeriv i χ x)*partialDeriv i φ x) :=
    int_mul (ha.continuous.mul (weakSchauder_partial_continuous χ1 i))
      (hφ.continuous_partialDeriv i) (hφ.hasCompactSupport_partialDeriv i)
  have hK (i:Fin 2) : Integrable (fun x=>(partialDeriv i χ x*partialDeriv i a x)*φ x) :=
    int_mul ((weakSchauder_partial_continuous χ1 i).mul (weakSchauder_partial_continuous ha i))
      hφ.continuous hφ.2.1
  have hL (i:Fin 2) : Integrable (fun x=>(a x*partialDeriv i (partialDeriv i χ) x)*φ x) :=
    int_mul (ha.continuous.mul (weakSchauder_partial_continuous (weakSchauder_partial_C1 χ2 i) i))
      hφ.continuous hφ.2.1
  have w1 : (∫ x,(χ x*a x)*Laplacian.laplacian φ x)=-(∑ i:Fin 2,(J i+I i)) := by
    rw [weakSchauder_integral_green_first (χ1.mul ha) φ2 hφ.2.1]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [partialDeriv_mul (χ1.differentiable one_ne_zero _) (ha.differentiable one_ne_zero _)]
    change (∫ x,(partialDeriv i χ x*a x+χ x*partialDeriv i a x)*partialDeriv i φ x)=J i+I i
    have eq : (fun x=>(partialDeriv i χ x*a x+χ x*partialDeriv i a x)*partialDeriv i φ x)=
      fun x=>(a x*partialDeriv i χ x)*partialDeriv i φ x+(χ x*partialDeriv i a x)*partialDeriv i φ x := by
      funext x; ring
    rw [eq,integral_add (hJ i) (hI i)]
  have w2 : -(∑ i:Fin 2,(K i+I i))=∫ x,(χ x*f x)*φ x := by
    have hχφ := hφ.mul_left_of_contDiff hχ
    have hh := hweak φ hφ
    rw [weakSchauder_integral_green_first ha (hχφ.1.of_le (by simp)) hχφ.2.1] at hh
    rw [←hh]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have eq : (fun x=>partialDeriv i a x*partialDeriv i (fun y=>χ y*φ y) x)=
      fun x=>(partialDeriv i χ x*partialDeriv i a x)*φ x+(χ x*partialDeriv i a x)*partialDeriv i φ x := by
      funext x
      rw [partialDeriv_mul (χ1.differentiable one_ne_zero x) (φ1.differentiable one_ne_zero x)]
      ring
    rw [eq,integral_add (hK i) (hI i)]
  have w3 (i:Fin 2) : J i=-(K i+L i) := by
    have ht : IsC1TestOn (univ:Set Plane) φ := ⟨φ1,hφ.2.1,subset_univ _⟩
    have H := ht.integral_mul_fderiv (μ:=volume) (ha.mul (weakSchauder_partial_C1 χ2 i)) (stdBasis i)
    change J i=-(∫ x,partialDeriv i (fun y=>a y*partialDeriv i χ y) x*φ x) at H
    have eq : (fun x=>partialDeriv i (fun y=>a y*partialDeriv i χ y) x*φ x)=
      fun x=>(partialDeriv i χ x*partialDeriv i a x)*φ x+(a x*partialDeriv i (partialDeriv i χ) x)*φ x := by
      funext x
      rw [partialDeriv_mul (ha.differentiable one_ne_zero x)
        ((weakSchauder_partial_C1 χ2 i).differentiable one_ne_zero x)]
      ring
    rw [eq,integral_add (hK i) (hL i)] at H
    exact H
  have w4 : (∫ x,(χ x*a x)*Laplacian.laplacian φ x)=
      (∫ x,(χ x*f x)*φ x)+2*(∑ i:Fin 2,K i)+∑ i:Fin 2,L i := by
    simp_rw [w3,Finset.sum_add_distrib,Finset.sum_neg_distrib] at w1
    rw [Finset.sum_add_distrib] at w1 w2
    linarith
  have hφa : Integrable (fun x=>(χ x*a x)*φ x) := int_mul (χ1.continuous.mul ha.continuous) hφ.continuous hφ.2.1
  have hfa := int_mul hfχ hφ.continuous hφ.2.1
  have hΔ : Integrable (fun x=>(χ x*a x)*Laplacian.laplacian φ x) := int_mul (χ1.continuous.mul ha.continuous) (weakSchauder_laplacian_continuous φ2)
    (weakSchauder_laplacian_compact hφ.2.1)
  have hk : Integrable (fun x=>∑ i:Fin 2,(partialDeriv i χ x*partialDeriv i a x)*φ x) :=
    integrable_finsetSum _ (fun i _=>hK i)
  have hl : Integrable (fun x=>∑ i:Fin 2,(a x*partialDeriv i (partialDeriv i χ) x)*φ x) :=
    integrable_finsetSum _ (fun i _=>hL i)
  have e₁ : (fun x=>(χ x*a x)*(φ x-Laplacian.laplacian φ x))=
    fun x=>(χ x*a x)*φ x-(χ x*a x)*Laplacian.laplacian φ x := by funext x; ring
  have e₂ : (fun x=>weakSchauderCutoffRhs χ a f x*φ x)=
    fun x=>(χ x*a x)*φ x-(χ x*f x)*φ x-
      2*(∑ i:Fin 2,(partialDeriv i χ x*partialDeriv i a x)*φ x)-
      ∑ i:Fin 2,(a x*partialDeriv i (partialDeriv i χ) x)*φ x := by
    funext x
    unfold weakSchauderCutoffRhs
    have eA : (∑i:Fin 2,(partialDeriv i χ x*partialDeriv i a x)*φ x)=
        (∑i:Fin 2,partialDeriv i χ x*partialDeriv i a x)*φ x := by rw [Finset.sum_mul]
    have eB : (∑i:Fin 2,(a x*partialDeriv i (partialDeriv i χ) x)*φ x)=
        a x*(∑i:Fin 2,partialDeriv i (partialDeriv i χ) x)*φ x := by
      rw [Finset.mul_sum,Finset.sum_mul]
    rw [eA,eB,weakSchauder_laplacian_eq_sum χ2]
    ring
  have hsub₁ : Integrable (fun x=>(χ x*a x)*φ x-(χ x*f x)*φ x) := hφa.sub hfa
  have hk₂ : Integrable (fun x=>2*(∑ i:Fin 2,(partialDeriv i χ x*partialDeriv i a x)*φ x)) := hk.const_mul 2
  have hsub₂ : Integrable (fun x=>(χ x*a x)*φ x-(χ x*f x)*φ x-
      2*(∑ i:Fin 2,(partialDeriv i χ x*partialDeriv i a x)*φ x)) := hsub₁.sub hk₂
  rw [e₁,e₂,integral_sub hφa hΔ,integral_sub hsub₂ hl,
    integral_sub hsub₁ hk₂,integral_sub hφa hfa,
    integral_const_mul,integral_finsetSum _ (fun i _=>hK i),integral_finsetSum _ (fun i _=>hL i)]
  rw [w4]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
