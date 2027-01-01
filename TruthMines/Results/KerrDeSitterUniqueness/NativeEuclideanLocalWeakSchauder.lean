/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.EuclideanResolvent
public import TruthMines.Core.Analysis.EllipticPDE.Operator
public import TruthMines.Core.Analysis.CompactTests
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHarmonicMean
import Mathlib.Tactic

/-! # Actual finite-dimensional local weak Schauder regularity

Generalizes the planar cutoff and weak Green proof to arbitrary finite
positive Euclidean dimension. The existing whole-space heat-resolvent
isomorphism supplies the actual bounded C² Hölder solution. The bounded
continuous weak shifted remainder is zero by genuine radial smoothing
and the classical interior maximum test. Thus local C¹ with Hölder first
derivative and Hölder source upgrades to a local C²,α representative,
without a priori second derivatives of the weak solution.

This is the interior Schauder theorem (Gilbarg--Trudinger, Chapter 4;
Viaclovsky, MIT 18.156, Lectures 9--10), here using the adopted Euclidean
heat resolvent. No odd-source or boundary Schauder assertion is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian RealInnerProductSpace
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Core.Analysis.EllipticPDE
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

private theorem euclideanWeakSchauder_laplacian_eq_sum {u : (Euclidean n)→ℝ} (hu : ContDiff ℝ 2 u) (x : (Euclidean n)) :
    Laplacian.laplacian u x=∑ i : Fin n,partialDeriv i (partialDeriv i u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hfd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  unfold partialDeriv
  rw [fderiv_clm_apply (hfd.differentiable (by norm_num) x) (differentiableAt_const (stdBasis i))]
  simpa [bilinearIteratedFDerivTwo,stdBasis,EuclideanSpace.basisFun_apply] using
    (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜:=ℝ) u x (stdBasis i) (stdBasis i)).symm

private theorem euclideanWeakSchauder_partial_C1 {u:(Euclidean n)→ℝ} (hu : ContDiff ℝ 2 u) (i:Fin n) :
    ContDiff ℝ 1 (partialDeriv i u) := by
  have hb : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp hb

private theorem euclideanWeakSchauder_partial_continuous {u:(Euclidean n)→ℝ} (hu : ContDiff ℝ 1 u) (i:Fin n) :
    Continuous (partialDeriv i u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem euclideanWeakSchauder_laplacian_continuous {u:(Euclidean n)→ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Laplacian.laplacian u) := by
  simp_rw [show Laplacian.laplacian u=(fun x=>∑i : Fin n,partialDeriv i (partialDeriv i u) x)
    from funext (euclideanWeakSchauder_laplacian_eq_sum hu)]
  exact continuous_finsetSum _ (fun i _=>euclideanWeakSchauder_partial_continuous (euclideanWeakSchauder_partial_C1 hu i) i)

private theorem euclideanWeakSchauder_laplacian_tsupport_subset (u:(Euclidean n)→ℝ) :
    tsupport (Laplacian.laplacian u)⊆tsupport u := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have e : u=ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds]; simp)

private theorem euclideanWeakSchauder_laplacian_compact {u:(Euclidean n)→ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (Laplacian.laplacian u) :=
  hu.of_isClosed_subset isClosed_closure (euclideanWeakSchauder_laplacian_tsupport_subset u)

private theorem int_mul {a b:(Euclidean n)→ℝ} (ha:Continuous a) (hb:Continuous b)
    (hc:HasCompactSupport b) : Integrable (fun x=>a x*b x) :=
  (ha.mul hb).integrable_of_hasCompactSupport hc.mul_left

/-- Green's first identity with C¹ first factor and C² compactly supported
second factor. The coordinate derivatives are the actual Frechet derivatives. -/
private theorem euclideanWeakSchauder_integral_green_first {a φ : (Euclidean n)→ℝ}
    (ha : ContDiff ℝ 1 a) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x,a x*Laplacian.laplacian φ x)=
      -(∑ i:Fin n,∫ x,partialDeriv i a x*partialDeriv i φ x) := by
  simp_rw [euclideanWeakSchauder_laplacian_eq_sum hφ,Finset.mul_sum]
  rw [integral_finsetSum,←Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    have ht : IsC1TestOn (univ:Set (Euclidean n)) (partialDeriv i φ) :=
      ⟨euclideanWeakSchauder_partial_C1 hφ i,hc.fderiv_apply ℝ (stdBasis i),subset_univ _⟩
    exact ht.integral_mul_fderiv (μ:=volume) ha (stdBasis i)
  · intro i _
    exact int_mul ha.continuous (euclideanWeakSchauder_partial_continuous (euclideanWeakSchauder_partial_C1 hφ i) i)
      ((hc.fderiv_apply ℝ (stdBasis i)).fderiv_apply ℝ (stdBasis i))

/-- Symmetry of the real Laplacian in the true weak pairing. -/
private theorem euclideanWeakSchauder_integral_green_second {a φ : (Euclidean n)→ℝ}
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x,a x*Laplacian.laplacian φ x)=∫ x,Laplacian.laplacian a x*φ x := by
  rw [euclideanWeakSchauder_integral_green_first (ha.of_le (by norm_num)) hφ hc]
  have ht : IsC1TestOn (univ:Set (Euclidean n)) φ := ⟨hφ.of_le (by norm_num),hc,subset_univ _⟩
  have hi (i:Fin n) : (∫ x,partialDeriv i a x*partialDeriv i φ x)=
      -(∫ x,partialDeriv i (partialDeriv i a) x*φ x) :=
    ht.integral_mul_fderiv (μ:=volume) (euclideanWeakSchauder_partial_C1 ha i) (stdBasis i)
  simp_rw [hi,Finset.sum_neg_distrib,neg_neg,euclideanWeakSchauder_laplacian_eq_sum ha,Finset.sum_mul]
  rw [integral_finsetSum]
  intro i _
  exact int_mul (euclideanWeakSchauder_partial_continuous (euclideanWeakSchauder_partial_C1 ha i) i) hφ.continuous hc

/-- Literal right hand side of the shifted equation for a smooth cutoff
of a C¹ function satisfying the weak Poisson equation. -/
def euclideanWeakSchauderCutoffRhs (χ a f:(Euclidean n)→ℝ) (x:(Euclidean n)) : ℝ :=
  χ x*a x-χ x*f x-2*(∑ i:Fin n,partialDeriv i χ x*partialDeriv i a x)-
    a x*Laplacian.laplacian χ x

/-- Cutoff identity for the actual shifted weak Laplacian. The extension a
is C¹ and the original weak equation is tested only against χφ. -/
private theorem euclideanWeakSchauder_cutoff_identity {a χ f:(Euclidean n)→ℝ}
    (ha:ContDiff ℝ 1 a) (hχ:ContDiff ℝ ∞ χ) (hfχ:Continuous (fun x=>χ x*f x))
    (hweak : ∀ φ,IsSmoothTestOn (univ:Set (Euclidean n)) φ→
      (∫ x,a x*Laplacian.laplacian (fun y=>χ y*φ y) x)=∫ x,(χ x*f x)*φ x) :
    ∀ φ,IsSmoothTestOn (univ:Set (Euclidean n)) φ→
      (∫ x,(χ x*a x)*(φ x-Laplacian.laplacian φ x))=
        ∫ x,euclideanWeakSchauderCutoffRhs χ a f x*φ x := by
  intro φ hφ
  have χ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have χ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have φ1 := hφ.contDiff_one
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  let I (i:Fin n) := ∫ x,(χ x*partialDeriv i a x)*partialDeriv i φ x
  let J (i:Fin n) := ∫ x,(a x*partialDeriv i χ x)*partialDeriv i φ x
  let K (i:Fin n) := ∫ x,(partialDeriv i χ x*partialDeriv i a x)*φ x
  let L (i:Fin n) := ∫ x,(a x*partialDeriv i (partialDeriv i χ) x)*φ x
  have hI (i:Fin n) : Integrable (fun x=>(χ x*partialDeriv i a x)*partialDeriv i φ x) :=
    int_mul (hχ.continuous.mul (euclideanWeakSchauder_partial_continuous ha i))
      (hφ.continuous_partialDeriv i) (hφ.hasCompactSupport_partialDeriv i)
  have hJ (i:Fin n) : Integrable (fun x=>(a x*partialDeriv i χ x)*partialDeriv i φ x) :=
    int_mul (ha.continuous.mul (euclideanWeakSchauder_partial_continuous χ1 i))
      (hφ.continuous_partialDeriv i) (hφ.hasCompactSupport_partialDeriv i)
  have hK (i:Fin n) : Integrable (fun x=>(partialDeriv i χ x*partialDeriv i a x)*φ x) :=
    int_mul ((euclideanWeakSchauder_partial_continuous χ1 i).mul (euclideanWeakSchauder_partial_continuous ha i))
      hφ.continuous hφ.2.1
  have hL (i:Fin n) : Integrable (fun x=>(a x*partialDeriv i (partialDeriv i χ) x)*φ x) :=
    int_mul (ha.continuous.mul (euclideanWeakSchauder_partial_continuous (euclideanWeakSchauder_partial_C1 χ2 i) i))
      hφ.continuous hφ.2.1
  have w1 : (∫ x,(χ x*a x)*Laplacian.laplacian φ x)=-(∑ i:Fin n,(J i+I i)) := by
    rw [euclideanWeakSchauder_integral_green_first (χ1.mul ha) φ2 hφ.2.1]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [partialDeriv_mul (χ1.differentiable one_ne_zero _) (ha.differentiable one_ne_zero _)]
    have eq : (fun x=>(partialDeriv i χ x*a x+χ x*partialDeriv i a x)*partialDeriv i φ x)=
      fun x=>(a x*partialDeriv i χ x)*partialDeriv i φ x+(χ x*partialDeriv i a x)*partialDeriv i φ x := by
      funext x; ring
    rw [eq,integral_add (hJ i) (hI i)]
  have w2 : -(∑ i:Fin n,(K i+I i))=∫ x,(χ x*f x)*φ x := by
    have hχφ := hφ.mul_left_of_contDiff hχ
    have hh := hweak φ hφ
    rw [euclideanWeakSchauder_integral_green_first ha (hχφ.1.of_le (by simp)) hχφ.2.1] at hh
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
  have w3 (i:Fin n) : J i=-(K i+L i) := by
    have ht : IsC1TestOn (univ:Set (Euclidean n)) φ := ⟨φ1,hφ.2.1,subset_univ _⟩
    have H := ht.integral_mul_fderiv (μ:=volume) (ha.mul (euclideanWeakSchauder_partial_C1 χ2 i)) (stdBasis i)
    change J i=-(∫ x,partialDeriv i (fun y=>a y*partialDeriv i χ y) x*φ x) at H
    have eq : (fun x=>partialDeriv i (fun y=>a y*partialDeriv i χ y) x*φ x)=
      fun x=>(partialDeriv i χ x*partialDeriv i a x)*φ x+(a x*partialDeriv i (partialDeriv i χ) x)*φ x := by
      funext x
      rw [partialDeriv_mul (ha.differentiable one_ne_zero x)
        ((euclideanWeakSchauder_partial_C1 χ2 i).differentiable one_ne_zero x)]
      ring
    rw [eq,integral_add (hK i) (hL i)] at H
    exact H
  have w4 : (∫ x,(χ x*a x)*Laplacian.laplacian φ x)=
      (∫ x,(χ x*f x)*φ x)+2*(∑ i:Fin n,K i)+∑ i:Fin n,L i := by
    simp_rw [w3,Finset.sum_add_distrib,Finset.sum_neg_distrib] at w1
    rw [Finset.sum_add_distrib] at w1 w2
    linarith
  have hφa : Integrable (fun x=>(χ x*a x)*φ x) := int_mul (χ1.continuous.mul ha.continuous) hφ.continuous hφ.2.1
  have hfa := int_mul hfχ hφ.continuous hφ.2.1
  have hΔ : Integrable (fun x=>(χ x*a x)*Laplacian.laplacian φ x) := int_mul (χ1.continuous.mul ha.continuous) (euclideanWeakSchauder_laplacian_continuous φ2)
    (euclideanWeakSchauder_laplacian_compact hφ.2.1)
  have hk : Integrable (fun x=>∑ i:Fin n,(partialDeriv i χ x*partialDeriv i a x)*φ x) :=
    integrable_finsetSum _ (fun i _=>hK i)
  have hl : Integrable (fun x=>∑ i:Fin n,(a x*partialDeriv i (partialDeriv i χ) x)*φ x) :=
    integrable_finsetSum _ (fun i _=>hL i)
  have e₁ : (fun x=>(χ x*a x)*(φ x-Laplacian.laplacian φ x))=
    fun x=>(χ x*a x)*φ x-(χ x*a x)*Laplacian.laplacian φ x := by funext x; ring
  have e₂ : (fun x=>euclideanWeakSchauderCutoffRhs χ a f x*φ x)=
    fun x=>(χ x*a x)*φ x-(χ x*f x)*φ x-
      2*(∑ i:Fin n,(partialDeriv i χ x*partialDeriv i a x)*φ x)-
      ∑ i:Fin n,(a x*partialDeriv i (partialDeriv i χ) x)*φ x := by
    funext x
    unfold euclideanWeakSchauderCutoffRhs
    have eA : (∑i:Fin n,(partialDeriv i χ x*partialDeriv i a x)*φ x)=
        (∑i:Fin n,partialDeriv i χ x*partialDeriv i a x)*φ x := by rw [Finset.sum_mul]
    have eB : (∑i:Fin n,(a x*partialDeriv i (partialDeriv i χ) x)*φ x)=
        a x*(∑i:Fin n,partialDeriv i (partialDeriv i χ) x)*φ x := by
      rw [Finset.mul_sum,Finset.sum_mul]
    rw [eA,eB,euclideanWeakSchauder_laplacian_eq_sum χ2]
    ring
  have hsub₁ : Integrable (fun x=>(χ x*a x)*φ x-(χ x*f x)*φ x) := hφa.sub hfa
  have hk₂ : Integrable (fun x=>2*(∑ i:Fin n,(partialDeriv i χ x*partialDeriv i a x)*φ x)) := hk.const_mul 2
  have hsub₂ : Integrable (fun x=>(χ x*a x)*φ x-(χ x*f x)*φ x-
      2*(∑ i:Fin n,(partialDeriv i χ x*partialDeriv i a x)*φ x)) := hsub₁.sub hk₂
  rw [e₁,e₂,integral_sub hφa hΔ,integral_sub hsub₂ hl,
    integral_sub hsub₁ hk₂,integral_sub hφa hfa,
    integral_const_mul,integral_finsetSum _ (fun i _=>hK i),integral_finsetSum _ (fun i _=>hL i)]
  rw [w4]
  ring

private def LocalControl (α:ℝ≥0) (K:Set (Euclidean n)) (u:(Euclidean n)→ℝ) : Prop :=
  ∃ C:ℝ,0≤C∧(∀x∈K,|u x|≤C)∧
    ∀x∈K,∀y∈K,|u x-u y|≤C*(dist x y)^(α:ℝ)

private theorem control_holder {α C:ℝ≥0} {K:Set (Euclidean n)} {u:(Euclidean n)→ℝ}
    (hα:0<α) (hK:IsCompact K) (hu:HolderOnWith C α u K) : LocalControl α K u := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn hα)
  refine ⟨max B C,(C.coe_nonneg.trans (le_max_right _ _)),?_,?_⟩
  · intro x hx
    exact (by simpa [Real.norm_eq_abs] using hB x hx : |u x|≤B).trans (le_max_left _ _)
  · intro x hx y hy
    have H := hu.dist_le hx hy
    rw [Real.dist_eq] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

private theorem control_const (α:ℝ≥0) (K:Set (Euclidean n)) (a:ℝ) : LocalControl α K (fun _=>a) :=
  ⟨|a|,abs_nonneg _,fun _ _=>le_rfl,fun _ _ _ _=>by simp; positivity⟩

private theorem control_add {α:ℝ≥0} {K:Set (Euclidean n)} {u v:(Euclidean n)→ℝ}
    (hu:LocalControl α K u) (hv:LocalControl α K v) : LocalControl α K (fun x=>u x+v x) := by
  obtain ⟨C,hC,hCv,hCh⟩ := hu
  obtain ⟨D,hD,hDv,hDh⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,fun x hx=>(abs_add_le _ _).trans (add_le_add (hCv x hx) (hDv x hx)),?_⟩
  intro x hx y hy
  rw [show u x+v x-(u y+v y)=(u x-u y)+(v x-v y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hCh x hx y hy) (hDh x hx y hy)).trans_eq (by ring))

private theorem control_neg {α:ℝ≥0} {K:Set (Euclidean n)} {u:(Euclidean n)→ℝ}
    (hu:LocalControl α K u) : LocalControl α K (fun x=>-u x) := by
  obtain ⟨C,hC,hCv,hCh⟩ := hu
  exact ⟨C,hC,fun x hx=>by simpa using hCv x hx,
    fun x hx y hy=>by rw [show -u x- -u y=-(u x-u y) by ring,abs_neg]; exact hCh x hx y hy⟩

private theorem control_sub {α:ℝ≥0} {K:Set (Euclidean n)} {u v:(Euclidean n)→ℝ}
    (hu:LocalControl α K u) (hv:LocalControl α K v) : LocalControl α K (fun x=>u x-v x) := by
  simpa [sub_eq_add_neg] using control_add hu (control_neg hv)

private theorem control_mul {α:ℝ≥0} {K:Set (Euclidean n)} {u v:(Euclidean n)→ℝ}
    (hu:LocalControl α K u) (hv:LocalControl α K v) : LocalControl α K (fun x=>u x*v x) := by
  obtain ⟨C,hC,hCv,hCh⟩ := hu
  obtain ⟨D,hD,hDv,hDh⟩ := hv
  refine ⟨2*C*D,by positivity,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact (mul_le_mul (hCv x hx) (hDv x hx) (abs_nonneg _) hC).trans
      (by nlinarith [mul_nonneg hC hD])
  · intro x hx y hy
    rw [show u x*v x-u y*v y=u x*(v x-v y)+(u x-u y)*v y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (hCv x hx) (hDh x hx y hy) (abs_nonneg _) hC)
      (mul_le_mul (hCh x hx y hy) (hDv y hy) (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem control_C1 {α:ℝ≥0} (hα:α≤1) (c:(Euclidean n)) (R:ℝ)
    {u:(Euclidean n)→ℝ} (hu:ContDiff ℝ 1 u) : LocalControl α (closedBall c R) u := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hu.continuous.continuousOn
  have hOp:Continuous (fun L:(Euclidean n)→L[ℝ]ℝ=>‖L‖):=
    @continuous_norm ((Euclidean n)→L[ℝ]ℝ) inferInstance
  have hdn:Continuous (fun z=>(‖fderiv ℝ u z‖)):=hOp.comp (hu.continuous_fderiv one_ne_zero)
  obtain ⟨D,hD0⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hdn.continuousOn
  have hD(z:Euclidean n)(hz:z∈closedBall c R):‖fderiv ℝ u z‖≤D:=by
    simpa only [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ u z))] using hD0 z hz
  let C:=2*(max B 0+max D 0)
  have hC : 0≤C := by dsimp [C]; positivity
  have hBC : B≤C := by dsimp [C]; linarith [le_max_left B 0,le_max_right B 0,le_max_right D 0]
  have hDC : D≤C := by dsimp [C]; linarith [le_max_left D 0,le_max_right B 0,le_max_right D 0]
  have hB2 : 2*B≤C := by dsimp [C]; linarith [le_max_left B 0,le_max_right D 0]
  refine ⟨C,hC,fun x hx=>(by simpa [Real.norm_eq_abs] using hB x hx : |u x|≤B).trans hBC,?_⟩
  intro x hx y hy
  by_cases hxy : x=y
  · subst y; simp; positivity
  have hp := dist_pos.mpr hxy
  have hα' : (α:ℝ)≤1 := by exact_mod_cast hα
  by_cases hd : dist x y≤1
  · have H := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _=>hu.differentiable one_ne_zero z) hD hy hx
    rw [Real.norm_eq_abs,←dist_eq_norm] at H
    have hh : dist x y≤(dist x y)^(α:ℝ) := by
      calc
        dist x y = (dist x y)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hp hd hα'
    exact H.trans ((mul_le_mul_of_nonneg_right hDC dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hh hC))
  · have hh : 1≤(dist x y)^(α:ℝ) := Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
    have hxy' : |u x-u y|≤|u x|+|u y| := by
      rw [sub_eq_add_neg]
      simpa using abs_add_le (u x) (-u y)
    have hsx : |u x|≤B := by simpa [Real.norm_eq_abs] using hB x hx
    have hsy : |u y|≤B := by simpa [Real.norm_eq_abs] using hB y hy
    have hbound : |u x|+|u y|≤2*B := by linarith
    exact (hxy'.trans hbound).trans (hB2.trans (by simpa using mul_le_mul_of_nonneg_left hh hC))

private theorem control_partial {α D:ℝ≥0} {K:Set (Euclidean n)} {a:(Euclidean n)→ℝ}
    (hK:IsCompact K) (ha:ContDiff ℝ 1 a) (hda:HolderOnWith D α (fderiv ℝ a) K) (i:Fin n) :
    LocalControl α K (partialDeriv i a) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (euclideanWeakSchauder_partial_continuous ha i).continuousOn
  refine ⟨max B D,D.coe_nonneg.trans (le_max_right _ _),?_,?_⟩
  · intro x hx
    exact (by simpa [Real.norm_eq_abs] using hB x hx : |partialDeriv i a x|≤B).trans (le_max_left _ _)
  · intro x hx y hy
    have H := hda.dist_le hx hy
    rw [dist_eq_norm] at H
    have HH := ContinuousLinearMap.le_opNorm (fderiv ℝ a x-fderiv ℝ a y) (stdBasis i)
    rw [norm_stdBasis,mul_one] at HH
    change ‖(fderiv ℝ a x-fderiv ℝ a y) (stdBasis i)‖≤_ at HH
    rw [sub_apply,Real.norm_eq_abs] at HH
    exact HH.trans (H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)))

private theorem extend_control {α:ℝ≥0} (hα:0<α) {c:(Euclidean n)} {s R:ℝ}
    (hsR:s<R) {g:(Euclidean n)→ℝ} (hg:LocalControl α (closedBall c R) g)
    (hz:∀x,x∉closedBall c s→g x=0) : HasBoundedHolder 0 α g := by
  obtain ⟨B,hB,hbv,hbh⟩ := hg
  let m:=R-s
  have hm : 0<m := sub_pos.mpr hsR
  have hpow : 0<m^(α:ℝ) := Real.rpow_pos_of_pos hm _
  let C:ℝ≥0 := ⟨max B (B/(m^(α:ℝ))), le_trans hB (le_max_left _ _)⟩
  have hCB : B≤(C:ℝ) := le_max_left _ _
  have hCm : B/(m^(α:ℝ))≤(C:ℝ) := le_max_right _ _
  have hb (x:(Euclidean n)) : |g x|≤C := by
    by_cases hx:x∈closedBall c R
    · exact (hbv x hx).trans hCB
    · rw [hz x (fun h=>hx (closedBall_subset_closedBall hsR.le h)),abs_zero]
      exact C.coe_nonneg
  have hfar (x y:(Euclidean n)) (hx:x∈closedBall c R) (hy:y∉closedBall c R) :
      |g x-g y|≤(C:ℝ)*(dist x y)^(α:ℝ) := by
    have hys : y∉closedBall c s := fun h=>hy (closedBall_subset_closedBall hsR.le h)
    rw [hz y hys,sub_zero]
    by_cases hxs:x∈closedBall c s
    · have hd : m≤dist x y := by
        have hy' : R<dist y c := lt_of_not_ge (by simpa [mem_closedBall] using hy)
        have hxs' := mem_closedBall.mp hxs
        dsimp [m]; linarith [dist_triangle y x c,dist_comm y x]
      calc
        _ ≤ B := hbv x hx
        _ ≤ (C:ℝ)*m^(α:ℝ) := (div_le_iff₀ hpow).mp hCm
        _ ≤ (C:ℝ)*(dist x y)^(α:ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hd α.coe_nonneg) C.coe_nonneg
    · rw [hz x hxs,abs_zero]
      positivity
  have hall (x y:(Euclidean n)) : |g x-g y|≤(C:ℝ)*(dist x y)^(α:ℝ) := by
    by_cases hx:x∈closedBall c R <;> by_cases hy:y∈closedBall c R
    · exact (hbh x hx y hy).trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg dist_nonneg _))
    · exact hfar x y hx hy
    · rw [abs_sub_comm,dist_comm]; exact hfar y x hy hx
    · rw [hz x (fun h=>hx (closedBall_subset_closedBall hsR.le h)),
        hz y (fun h=>hy (closedBall_subset_closedBall hsR.le h)),sub_self,abs_zero]
      positivity
  have hH : HolderWith C α g := by
    apply (holderWith_iff_differenceQuotient_le C α g).2
    intro z
    have hp : 0<(dist z.val.1 z.val.2)^(α:ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
    change ‖((dist z.val.1 z.val.2)^(α:ℝ))⁻¹ • (g z.val.1-g z.val.2)‖≤(C:ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),Real.norm_eq_abs,mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (hall _ _)
  refine ⟨contDiff_zero.mpr (hH.continuous hα),C,?_,?_⟩
  · intro n hn x
    have he : n=0 := by omega
    subst n
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hb x
  · rw [iteratedFDeriv_zero_eq_comp]
    have hk : HolderWith 1 1 ((continuousMultilinearCurryFin0 ℝ (Euclidean n) ℝ).symm :
      ℝ→ContinuousMultilinearMap ℝ (fun _ : Fin 0=>(Euclidean n)) ℝ) :=
        (continuousMultilinearCurryFin0 ℝ (Euclidean n) ℝ).symm.isometry.lipschitzWith.holderWith
    simpa using hk.comp hH

/-- The compactly supported weak cutoff data really belong to the global
zeroth-order bounded Hölder space. No regularity of f outside the larger
disk is needed. -/
private theorem euclideanWeakSchauder_cutoff_rhs_holder {α Cf Cd:ℝ≥0}
    (hα:0<α) (hα₁:α≤1) {c:(Euclidean n)} {s R:ℝ} (hsR:s<R)
    {χ a f:(Euclidean n)→ℝ} (hχ:ContDiff ℝ ∞ χ) (ha:ContDiff ℝ 1 a)
    (hs:tsupport χ⊆closedBall c s)
    (hf:HolderOnWith Cf α f (closedBall c R))
    (hda:HolderOnWith Cd α (fderiv ℝ a) (closedBall c R)) :
    Continuous (fun x=>χ x*f x)∧HasBoundedHolder 0 α (euclideanWeakSchauderCutoffRhs χ a f) := by
  let K:=closedBall c R
  have hcK : IsCompact K := isCompact_closedBall _ _
  have hχc := control_C1 hα₁ c R (hχ.of_le (by simp))
  have hac := control_C1 hα₁ c R ha
  have hfc := control_holder hα hcK hf
  have hdχc (i:Fin n) := control_C1 hα₁ c R ((partialDeriv_smooth hχ i).of_le (by simp))
  have hdac (i:Fin n) := control_partial hcK ha hda i
  have hlap : ContDiff ℝ 1 (Laplacian.laplacian χ) := by
    have he : Laplacian.laplacian χ=(fun x=>∑i:Fin n,partialDeriv i (partialDeriv i χ) x) :=
      funext (euclideanWeakSchauder_laplacian_eq_sum (hχ.of_le (by simp)))
    rw [he]
    exact ContDiff.sum (fun i _=>(partialDeriv_smooth (partialDeriv_smooth hχ i) i).of_le (by simp))
  have hgc : LocalControl α K (euclideanWeakSchauderCutoffRhs χ a f) := by
    have H : LocalControl α K (fun x=>∑i:Fin n,partialDeriv i χ x*partialDeriv i a x) := by
      have Hs (s:Finset (Fin n)):LocalControl α K (fun x=>∑i∈s,partialDeriv i χ x*partialDeriv i a x):=by
        induction s using Finset.induction_on with
        | empty => simpa using control_const α K 0
        | @insert i s hi ih =>
          simpa only [Finset.sum_insert hi] using control_add (control_mul (hdχc i) (hdac i)) ih
      exact Hs Finset.univ
    exact control_sub (control_sub (control_sub (control_mul hχc hac) (control_mul hχc hfc))
      (control_mul (control_const α K 2) H)) (control_mul hac (control_C1 hα₁ c R hlap))
  have zχ (x:(Euclidean n)) (hx:x∉closedBall c s) : χ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h))
  have zg (x:(Euclidean n)) (hx:x∉closedBall c s) : euclideanWeakSchauderCutoffRhs χ a f x=0 := by
    have zd (i:Fin n) : partialDeriv i χ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h=>hx (hs (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport χ i h)))
    have zl : Laplacian.laplacian χ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h=>hx (hs (euclideanWeakSchauder_laplacian_tsupport_subset χ h)))
    simp [euclideanWeakSchauderCutoffRhs,zχ x hx,zd,zl]
  refine ⟨(contDiff_zero.mp (extend_control hα hsR (control_mul hχc hfc)
    (fun x hx=>by rw [zχ x hx,zero_mul])).1),extend_control hα hsR hgc zg⟩


private theorem partial_normSq_center (c x:Euclidean n)(i:Fin n):
    partialDeriv i (fun z=>‖z-c‖^2) x=2*(x i-c i):=by
  have H:=((hasStrictFDerivAt_norm_sq (x-c)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const c)
  have E:fderiv ℝ (fun z:Euclidean n=>‖z-c‖^2) x=
      (2:ℝ) • innerSL ℝ (x-c):=by
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id,two_nsmul,two_smul] using H.fderiv
  unfold partialDeriv
  rw [E,smul_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right]
  simp [smul_eq_mul]

private theorem laplacian_normSq_center (c x:Euclidean n):
    Δ (fun z=>‖z-c‖^2) x=2*(n:ℝ):=by
  have hs:ContDiff ℝ ∞ (fun z:Euclidean n=>‖z-c‖^2):=(contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  rw [euclidean_laplacian_eq_sum hs]
  have E(i:Fin n):partialDeriv i (partialDeriv i (fun z=>‖z-c‖^2)) x=2:=by
    rw [show partialDeriv i (fun z=>‖z-c‖^2)=
      (fun z=>2*(z i-c i)) from funext fun z=>partial_normSq_center c z i]
    have hd:DifferentiableAt ℝ (fun z:Euclidean n=>z i-c i) x:=
      (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt.sub (differentiableAt_const (c i))
    rw [partialDeriv_smul hd]
    have H:partialDeriv i (fun z:Euclidean n=>z i-c i) x=
        partialDeriv i (fun z:Euclidean n=>z i) x-partialDeriv i (fun _=>c i) x:=
      partialDeriv_sub (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt (differentiableAt_const (c i))
    rw [H,partialDeriv_coord,partialDeriv_const]
    simp
  simp_rw [E]
  simp [mul_comm]

/-- Positive shifted homogeneous smooth solutions cannot remain bounded:
a quadratic barrier causes the maximum to be reached in the interior,
and the actual local-maximum Laplacian inequality excludes positivity. -/
private theorem bounded_shifted_smooth_nonpos {v:Euclidean n→ℝ}(hv:ContDiff ℝ ∞ v)
    {B:ℝ}(hB:0≤B)(hb:∀z,|v z|≤B)(hEq:∀z,Δ v z=v z)(c:Euclidean n):v c≤0:=by
  by_contra! hpos
  let ε:=v c/(2*((n:ℝ)+1))
  have hε:0<ε:=by positivity
  have hsmall:2*(n:ℝ)*ε<v c:=by
    dsimp [ε]
    have H:(0:ℝ)<2*((n:ℝ)+1):=by positivity
    rw [mul_div_assoc']
    exact (div_lt_iff₀ H).2 (by nlinarith)
  let r:=1+(B+1)/ε
  have hr:0<r:=by positivity
  have hr1:1≤r:=by dsimp [r];linarith [div_nonneg (show 0≤B+1 by linarith) hε.le]
  have hr2:ε*r^2>B:=by
    have H:ε*r=ε+B+1:=by dsimp [r];field_simp [hε.ne'];ring
    have H2:ε*r≤ε*r^2:=by
      have hh:r≤r^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hr.le]
      exact mul_le_mul_of_nonneg_left hh hε.le
    linarith
  let a:=v-ε • (fun z:Euclidean n=>‖z-c‖^2)
  have hq:ContDiff ℝ ∞ (fun z:Euclidean n=>‖z-c‖^2):=(contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have ha:ContDiff ℝ ∞ a:=hv.sub (hq.const_smul ε)
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall c r).exists_isMaxOn
    (⟨c,mem_closedBall_self hr.le⟩) ha.continuous.continuousOn
  have hac:a c=v c:=by simp [a]
  have hval:v c≤a z:=hac ▸ hmax (mem_closedBall_self hr.le)
  have hzin:z∈ball c r:=by
    by_contra H
    have Hdist:‖z-c‖=r:=le_antisymm (by simpa only [mem_closedBall,dist_eq_norm] using hz)
      (le_of_not_gt (fun H'=>H (mem_ball.mpr H')))
    have Hv:v z≤B:=(le_abs_self _).trans (hb z)
    simp only [a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hval
    rw [Hdist] at hval
    linarith
  have hlocal:IsLocalMax a z:=hmax.isLocalMax
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hzin) ball_subset_closedBall)
  have hLap0:Δ a z≤0:=by
    have H:=(laplacianOperator (Euclidean n)).apply_le_zeroOrder_of_isLocalMax
      ((ha.of_le (by simp)).contDiffAt) hlocal (by simp [laplacianOperator])
      (fun ξ=>by simp [laplacianOperator])
    rw [SecondOrderLinearOperator.laplacianOperator_apply] at H
    change Δ a z≤0*a z at H
    simpa only [zero_mul] using H
  have hLap:Δ a z=v z-ε*(2*(n:ℝ)):=by
    unfold a
    have Hd:ContDiffAt ℝ 2 v z:=(hv.of_le (by simp)).contDiffAt
    have Hq:ContDiffAt ℝ 2 (fun z:Euclidean n=>‖z-c‖^2) z:=(hq.of_le (by simp)).contDiffAt
    have Hq' : ContDiffAt ℝ 2 (ε • fun y:Euclidean n=>‖y-c‖^2) z :=
      Hq.const_smul ε
    rw [Hd.laplacian_sub Hq',InnerProductSpace.laplacian_smul ε Hq,hEq,
      laplacian_normSq_center,smul_eq_mul]
  rw [hLap] at hLap0
  simp only [a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hval
  nlinarith [mul_nonneg hε.le (sq_nonneg ‖z-c‖)]

private theorem bounded_shifted_smooth_zero {v:Euclidean n→ℝ}(hv:ContDiff ℝ ∞ v)
    {B:ℝ}(hB:0≤B)(hb:∀z,|v z|≤B)(hEq:∀z,Δ v z=v z)(c:Euclidean n):v c=0:=by
  have H:=bounded_shifted_smooth_nonpos hv hB hb hEq c
  have Hneg: -v c≤0:=bounded_shifted_smooth_nonpos hv.neg hB
    (fun z=>by simpa using hb z)
    (fun z=>by change Δ (-v) z= -v z;rw [InnerProductSpace.laplacian_neg]; change -(Δ v z)= -v z; rw [hEq]) c
  linarith

private theorem radial_kernel_mean_bound {r:ℝ}(hr:0<r){F:Euclidean n→ℝ}(hF:Continuous F)
    {B:ℝ}(hB:∀y∈closedBall (0:Euclidean n) r,|F y|≤B):
    |∫y,F y*euclideanRadialKernel r y|≤B:=by
  let κ:=euclideanRadialKernel (n:=n) r
  have hκ0(y:Euclidean n):0≤κ y:=
    div_nonneg (Real.smoothTransition.nonneg _) (euclideanRadialMass_pos n hr).le
  have hκ:=euclideanRadialKernel_integrable (n:=n) hr
  have hI:Integrable (fun y=>|F y| * κ y):=
    (hF.abs.mul (euclideanRadialKernel_smooth r).continuous).integrable_of_hasCompactSupport
      (euclideanRadialKernel_compact hr).mul_left
  change |∫y,F y*κ y|≤B
  calc
    _≤∫y,|F y| * κ y:=by
      have H:=norm_integral_le_integral_norm (μ:=volume) (fun y=>F y*κ y)
      refine (by simpa only [Real.norm_eq_abs] using H :
        |∫y,F y*κ y|≤∫y,|F y*κ y|).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with y
      rw [abs_mul,abs_of_nonneg (hκ0 y)]
    _≤∫y,B*κ y:=by
      apply integral_mono hI (hκ.const_mul B)
      intro y
      change |F y| * κ y≤B*κ y
      by_cases hy:y∈closedBall (0:Euclidean n) r
      · exact mul_le_mul_of_nonneg_right (hB y hy) (hκ0 y)
      · rw [show κ y=0 from image_eq_zero_of_notMem_tsupport
          (fun h=>hy (euclideanRadialKernel_support hr h)),mul_zero,mul_zero]
    _=B:=by rw [integral_const_mul,euclideanRadialKernel_integral hr,mul_one]

/-- Actual bounded weak shifted uniqueness in Euclidean dimension n.
Mollification preserves the genuine homogeneous weak equation, the
smooth barrier proves zero, and actual radial averages converge to the
given continuous representative. -/
private theorem euclidean_bounded_weak_shifted_poisson_zero (_hn:0<n)
    {W:Euclidean n→ℝ}(hW:Continuous W){B:ℝ}(hB:0≤B)(hb:∀z,|W z|≤B)
    (hw:∀φ,IsSmoothTestOn (univ:Set (Euclidean n)) φ→
      (∫y,W y*(φ y-Δ φ y))=0)(x:Euclidean n):W x=0:=by
  have hmean_zero(r:ℝ)(hr:0<r):
      (∫y,W (x-y)*euclideanRadialKernel r y)=0:=by
    let κ:=euclideanRadialKernel (n:=n) r
    let v:=euclideanConvolution W κ
    have hk:=euclideanRadialKernel_smooth (n:=n) r
    have hc:=euclideanRadialKernel_compact (n:=n) hr
    have hv:ContDiff ℝ ∞ v:=euclideanConvolution_smooth hW.locallyIntegrable hk hc
    have hve(z:Euclidean n):v z=∫y,W (z-y)*κ y:=by
      unfold v
      rw [euclideanConvolution_scalar_swap]
      simp only [euclideanConvolution,smul_eq_mul,mul_comm]
    have hvB(z:Euclidean n):|v z|≤B:=by
      rw [hve]
      exact radial_kernel_mean_bound hr (hW.comp (continuous_const.sub continuous_id)) (fun y _=>hb _)
    have hvEq(z:Euclidean n):Δ v z=v z:=by
      let φ:=fun y=>κ (z-y)
      have hφ:ContDiff ℝ ∞ φ:=hk.comp (contDiff_const.sub contDiff_id)
      have hφs:tsupport φ⊆closedBall z r:=by
        apply closure_minimal _ isClosed_closedBall
        intro y hy
        have H:=euclideanRadialKernel_support hr (subset_tsupport κ hy)
        simpa only [mem_closedBall,dist_eq_norm,sub_zero,norm_sub_rev] using H
      have hφc:HasCompactSupport φ:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hφs
      have H:=hw φ ⟨hφ,hφc,subset_univ _⟩
      have hi:=int_mul hW hφ.continuous hφc
      have hj:=int_mul hW (euclidean_laplacian_smooth hφ).continuous
        (euclideanWeakSchauder_laplacian_compact hφc)
      simp only [mul_sub] at H
      rw [integral_sub hi hj,sub_eq_zero] at H
      have E:(Δ φ)=(fun y=>Δ κ (z-y)):=funext (euclidean_laplacian_reflect_translate hk z)
      rw [E] at H
      unfold v
      rw [euclideanConvolution_laplacian hW.locallyIntegrable hk hc]
      unfold euclideanConvolution
      simpa only [φ,smul_eq_mul] using H.symm
    have H:=bounded_shifted_smooth_zero hv hB hvB hvEq x
    rwa [hve] at H
  by_contra hne
  let ε:=|W x|/2
  have hε:0<ε:=half_pos (abs_pos.mpr hne)
  obtain ⟨r,hr,hclose⟩:=Metric.continuousAt_iff.mp (hW.continuousAt (x:=x)) ε hε
  let κ:=euclideanRadialKernel (n:=n) (r/2)
  have H:=radial_kernel_mean_bound (half_pos hr)
    ((hW.comp (continuous_const.sub continuous_id)).sub continuous_const)
    (B:=ε) (fun y hy=>by
      have Hdist:dist (x-y) x<r:=by
        rw [dist_eq_norm,show x-y-x= -y by abel,norm_neg]
        have H:‖y‖≤r/2:=mem_closedBall_zero_iff.mp hy
        linarith
      change |W (x-y)-W x|≤ε
      simpa only [Real.dist_eq] using (hclose Hdist).le)
  have hI:Integrable (fun y=>W (x-y)*κ y):=
    int_mul (hW.comp (continuous_const.sub continuous_id)) (euclideanRadialKernel_smooth _).continuous
      (euclideanRadialKernel_compact (half_pos hr))
  have hJ:Integrable (fun y=>W x*κ y):=(euclideanRadialKernel_integrable (half_pos hr)).const_mul _
  change |∫y,(W (x-y)-W x)*κ y|≤ε at H
  simp only [sub_mul] at H
  rw [integral_sub hI hJ,integral_const_mul,euclideanRadialKernel_integral (half_pos hr),mul_one,
    hmean_zero (r/2) (half_pos hr),zero_sub,abs_neg] at H
  dsimp [ε] at H
  linarith [abs_pos.mpr hne]


private theorem exists_C1_disk_extension {u:(Euclidean n)→ℝ} {c:(Euclidean n)} {r R:ℝ}
    (hr:0<r) (hrR:r<R) (hu:ContDiffOn ℝ 1 u (ball c R)) :
    ∃ a:(Euclidean n)→ℝ,ContDiff ℝ 1 a∧EqOn a u (closedBall c r) := by
  let η : ContDiffBump c := ⟨r,(r+R)/2,hr,by linarith⟩
  let a (x:(Euclidean n)) := η x*u x
  have he : EqOn a u (closedBall c r) := by
    intro x hx
    simp [a,η.one_of_mem_closedBall (show x∈closedBall c η.rIn from hx)]
  refine ⟨a,?_,he⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ball c R
  · exact η.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
  · have hn : x∉tsupport η := by
      rw [η.tsupport_eq]
      exact fun h=>hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [η]; linarith)))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    simp [a,image_eq_zero_of_notMem_tsupport hy]

private theorem integral_shifted_strong {U g:(Euclidean n)→ℝ}
    (hU:ContDiff ℝ 2 U) (hg:∀ x,U x-Laplacian.laplacian U x=g x)
    (φ:(Euclidean n)→ℝ) (hφ:IsSmoothTestOn (univ:Set (Euclidean n)) φ) :
    (∫ x,U x*(φ x-Laplacian.laplacian φ x))=∫ x,g x*φ x := by
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have h₁ : Integrable (fun x=>U x*φ x) :=
    (hU.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have h₂ : Integrable (fun x=>U x*Laplacian.laplacian φ x) :=
    (hU.continuous.mul (euclideanWeakSchauder_laplacian_continuous φ2)).integrable_of_hasCompactSupport
      (euclideanWeakSchauder_laplacian_compact hφ.2.1).mul_left
  have h₃ : Integrable (fun x=>Laplacian.laplacian U x*φ x) :=
    ((euclideanWeakSchauder_laplacian_continuous hU).mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂,euclideanWeakSchauder_integral_green_second hU φ2 hφ.2.1,←integral_sub h₁ h₃]
  apply integral_congr_ae
  filter_upwards with x
  rw [←sub_mul,hg x]

/-- The actual local weak-to-classical Schauder theorem. A C¹ function
with a local Hölder first derivative and local Hölder source, solving
Poisson's equation against genuine smooth compact tests on the outer
disk, agrees on the inner disk with a native bounded Holder C² member
whose actual Laplacian is the source there. -/
theorem euclidean_local_weak_poisson_schauder (hn:0<n) {α Cf Cd:ℝ≥0} (hα:0<α) (hα₁:α<1)
    {R:ℝ} (hR:0<R) (c:(Euclidean n)) (u f:(Euclidean n)→ℝ)
    (hu:ContDiffOn ℝ 1 u (ball c (2*R)))
    (hf:HolderOnWith Cf α f (closedBall c (3*R/2)))
    (hdu:HolderOnWith Cd α (fderiv ℝ u) (closedBall c (3*R/2)))
    (hweak:∀ φ,IsSmoothTestOn (ball c (2*R)) φ→
      (∫ x,u x*Laplacian.laplacian φ x)=∫ x,f x*φ x) :
    ∃ U:BoundedHolder (Euclidean n) ℝ 2 α, EqOn (U:(Euclidean n)→ℝ) u (ball c R)∧
      ∀ x∈ball c R,Laplacian.laplacian (U:(Euclidean n)→ℝ) x=f x := by
  obtain ⟨a,ha,hea⟩ := exists_C1_disk_extension
    (by positivity : 0<7*R/4) (by linarith : 7*R/4<2*R) hu
  let b : ContDiffBump c := ⟨R,5*R/4,hR,by linarith⟩
  let χ : (Euclidean n)→ℝ := b
  have hχ : ContDiff ℝ ∞ χ := b.contDiff
  have hs : tsupport χ⊆closedBall c (5*R/4) := by
    change tsupport b⊆_
    rw [b.tsupport_eq]
  have hdea (x:(Euclidean n)) (hx:x∈closedBall c (3*R/2)) : fderiv ℝ a x=fderiv ℝ u x := by
    have hxin : x∈ball c (7*R/4) := closedBall_subset_ball (by linarith) hx
    have e : a=ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hxin] with y hy
      exact hea (ball_subset_closedBall hy)
    exact e.fderiv_eq
  have hda : HolderOnWith Cd α (fderiv ℝ a) (closedBall c (3*R/2)) := by
    intro x hx y hy
    rw [hdea x hx,hdea y hy]
    exact hdu x hx y hy
  obtain ⟨hfχ,hg⟩ := euclideanWeakSchauder_cutoff_rhs_holder hα hα₁.le
    (by linarith : 5*R/4<3*R/2) hχ ha hs hf hda
  have hwext (φ:(Euclidean n)→ℝ) (hφ:IsSmoothTestOn (univ:Set (Euclidean n)) φ) :
      (∫ x,a x*Laplacian.laplacian (fun y=>χ y*φ y) x)=∫ x,(χ x*f x)*φ x := by
    let ψ (y:(Euclidean n)) := χ y*φ y
    have hsup : tsupport ψ⊆closedBall c (5*R/4) :=
      (tsupport_mul_subset_left (f:=χ) (g:=φ)).trans hs
    have ht : IsSmoothTestOn (ball c (2*R)) ψ :=
      ⟨hχ.mul hφ.1,hφ.2.1.mul_left,hsup.trans (closedBall_subset_ball (by linarith))⟩
    have h := hweak ψ ht
    have e : (∫ x,a x*Laplacian.laplacian ψ x)=∫ x,u x*Laplacian.laplacian ψ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈closedBall c (7*R/4)
      · rw [hea hx]
      · have hzero : Laplacian.laplacian ψ x=0 :=
          image_eq_zero_of_notMem_tsupport (fun hm=>hx (closedBall_subset_closedBall (by linarith)
            (hsup (euclideanWeakSchauder_laplacian_tsupport_subset ψ hm))))
        rw [hzero,mul_zero,mul_zero]
    rw [←e] at h
    simpa [ψ,mul_left_comm,mul_comm,mul_assoc] using h
  let g := euclideanWeakSchauderCutoffRhs χ a f
  let G : BoundedHolder (Euclidean n) ℝ 0 α := BoundedHolder.ofFun g hg
  let e := euclideanSchauderEquiv (E:=(Euclidean n)) (F:=ℝ) (m:=0) (lam:=1) one_pos hα hα₁
  let U : BoundedHolder (Euclidean n) ℝ 2 α := e.symm G
  have hU : ContDiff ℝ 2 (U:(Euclidean n)→ℝ) := U.contDiff
  have hEq (x:(Euclidean n)) : U x-Laplacian.laplacian (U:(Euclidean n)→ℝ) x=g x := by
    have H := congrArg (fun A:BoundedHolder (Euclidean n) ℝ 0 α=>A x) (e.apply_symm_apply G)
    change e U x=G x at H
    rw [show e U x=(1:ℝ) • U x-Laplacian.laplacian (U:(Euclidean n)→ℝ) x from
      euclideanSchauderEquiv_apply one_pos hα hα₁ U x,one_smul] at H
    simpa [G] using H
  let W (x:(Euclidean n)) := χ x*a x-U x
  have hW : Continuous W := (hχ.continuous.mul ha.continuous).sub hU.continuous
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall c (5*R/4)).of_isClosed_subset isClosed_closure hs
  obtain ⟨B,hB⟩ := (hcχ.mul_right (f':=a)).exists_bound_of_continuous (hχ.continuous.mul ha.continuous)
  have hBw (x:(Euclidean n)) : |W x|≤max B 0+‖U‖ := by
    have H := hB x
    change ‖χ x*a x‖≤B at H
    rw [Real.norm_eq_abs] at H
    change |χ x*a x-U x|≤max B 0+‖U‖
    have hU' := U.norm_apply_le x
    rw [Real.norm_eq_abs] at hU'
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (H.trans (le_max_left B 0)) hU'
  have hWweak (φ:(Euclidean n)→ℝ) (hφ:IsSmoothTestOn (univ:Set (Euclidean n)) φ) :
      (∫ x,W x*(φ x-Laplacian.laplacian φ x))=0 := by
    have H := euclideanWeakSchauder_cutoff_identity ha hχ hfχ hwext φ hφ
    have H' := integral_shifted_strong hU hEq φ hφ
    have hc : Continuous (fun x=>φ x-Laplacian.laplacian φ x) :=
      hφ.continuous.sub (euclideanWeakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    have hcs : HasCompactSupport (fun x=>φ x-Laplacian.laplacian φ x) :=
      hφ.2.1.sub (euclideanWeakSchauder_laplacian_compact hφ.2.1)
    have hi : Integrable (fun x=>(χ x*a x)*(φ x-Laplacian.laplacian φ x)) :=
      ((hχ.continuous.mul ha.continuous).mul hc).integrable_of_hasCompactSupport hcs.mul_left
    have hj : Integrable (fun x=>U x*(φ x-Laplacian.laplacian φ x)) :=
      (hU.continuous.mul hc).integrable_of_hasCompactSupport hcs.mul_left
    simp_rw [W,sub_mul]
    rw [integral_sub hi hj,H,H',sub_self]
  have hzero (x:(Euclidean n)) : W x=0 := euclidean_bounded_weak_shifted_poisson_zero hn hW
    (by positivity) hBw hWweak x
  have heU (x:(Euclidean n)) (hx:x∈ball c R) : U x=u x := by
    have hχ1 : χ x=1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
    have ha' := hea (closedBall_subset_closedBall (by linarith : R≤7*R/4) (ball_subset_closedBall hx))
    have H := hzero x
    dsimp [W] at H
    rw [hχ1,one_mul,ha'] at H
    linarith
  refine ⟨U,heU,?_⟩
  intro x hx
  have hχn : χ=ᶠ[𝓝 x](fun _=>1) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact b.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hχ1 := hχn.eq_of_nhds
  have hdχ (i:Fin n) : partialDeriv i χ x=0 := by
    unfold partialDeriv
    rw [hχn.fderiv_eq]; simp
  have hΔχ : Laplacian.laplacian χ x=0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hχn).eq_of_nhds]; simp
  have H := hEq x
  have ha' := hea (closedBall_subset_closedBall (by linarith : R≤7*R/4) (ball_subset_closedBall hx))
  simp [g,euclideanWeakSchauderCutoffRhs,hχ1,hdχ,hΔχ,ha',heU x hx] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
