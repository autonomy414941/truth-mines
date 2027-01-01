/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0InteriorHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDiskCover
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Actual signed D0-normalized local first jets on the expanded strip

The previously verified principal interior and signed edge estimates
are local at every principal center. The actual odd reflection across
each edge transports these same estimates to the outer wings. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem polarAffineLinear_reflection_norm (z:E₂):‖polarAffineLinear true z‖=‖z‖:=by
  have h:=polarAffine_coords 0 0 true z
  have h0:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i <;> rfl
  rw [show polarAffine 0 0 true z=polarAffineLinear true z by unfold polarAffine;rw [h0,zero_add]] at h
  simp only [ite_true,zero_add] at h
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,h.1,h.2,abs_neg]

private theorem polarAffine_reflection_dist (b:ℝ)(x y:E₂):
    dist (polarAffine 0 b true x) (polarAffine 0 b true y)=dist x y:=by
  rw [dist_eq_norm,dist_eq_norm]
  unfold polarAffine
  rw [show microscopicEuclidean (0,b)+polarAffineLinear true x-
    (microscopicEuclidean (0,b)+polarAffineLinear true y)=polarAffineLinear true x-polarAffineLinear true y by abel,
    ←map_sub,polarAffineLinear_reflection_norm]

/-- Exact local C¹ Holder transport under an actual odd affine
normal reflection, using the native polar affine linear map. -/
private theorem signed_reflection_local_bounds {q:E₂ → ℝ}(hs:ContDiff ℝ ∞ q)
    (b:ℝ)(hodd:∀z,q z= -q (polarAffine 0 b true z)) (c:E₂)(r M:ℝ)(H:ℝ≥0)
    (hval:∀z∈closedBall (polarAffine 0 b true c) r,|q z|≤M∧‖fderiv ℝ q z‖≤M)
    (hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ q) (closedBall (polarAffine 0 b true c) r)):
    (∀z∈closedBall c r,|q z|≤M∧‖fderiv ℝ q z‖≤M)∧
      HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ q) (closedBall c r):=by
  let φ:=polarAffine 0 b true
  let P:=polarAffineLinear true
  have hPN:‖P‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul,polarAffineLinear_reflection_norm]
  have hφ(z:E₂)(hz:z∈closedBall c r):φ z∈closedBall (φ c) r:=by
    rw [mem_closedBall,polarAffine_reflection_dist]
    exact mem_closedBall.mp hz
  have hEq:q=fun z=> -q (φ z):=funext hodd
  have hf(z:E₂):fderiv ℝ q z= -((fderiv ℝ q (φ z)).comp P):=by
    conv_lhs => rw [hEq]
    exact (((hs.differentiable (by simp) (φ z)).hasFDerivAt.comp z
      (polarAffine_deriv 0 b true z)).neg).fderiv
  refine ⟨?_,?_⟩
  · intro z hz
    have J:=hval (φ z) (hφ z hz)
    constructor
    · rw [hodd z,abs_neg]
      exact J.1
    · rw [hf,norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hPN).trans J.2)
  · apply holderOnWith_of_real_bound
    intro z hz y hy
    have J:=hH.dist_le (hφ z hz) (hφ y hy)
    change dist (fderiv ℝ q (φ z)) (fderiv ℝ q (φ y))≤(H:ℝ)*(dist (φ z) (φ y))^(1/3:ℝ) at J
    rw [polarAffine_reflection_dist,dist_eq_norm] at J
    change dist (fderiv ℝ q z) (fderiv ℝ q y)≤(H:ℝ)*(dist z y)^(1/3:ℝ)
    rw [dist_eq_norm,hf z,hf y]
    have E:((fderiv ℝ q (φ z)).comp P)-((fderiv ℝ q (φ y)).comp P)=
        (fderiv ℝ q (φ z)-fderiv ℝ q (φ y)).comp P:=by ext w;rfl
    rw [show -((fderiv ℝ q (φ z)).comp P)- -((fderiv ℝ q (φ y)).comp P)=
      -((fderiv ℝ q (φ z)).comp P-(fderiv ℝ q (φ y)).comp P) by abel,norm_neg,E]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hPN).trans J)

private theorem nativeD0_axis_reflection (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ)(z:E₂):nativeCornerD0NormalizedDensity S T left north r0 t z=
      -nativeCornerD0NormalizedDensity S T left north r0 t (polarAffine 0 0 true z):=by
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  have hz:microscopicEuclidean (z 0,z 1)=z:=by rw [←euclideanPlane_apply z,microscopicEuclidean_leftInv]
  have hφ:microscopicEuclidean (z 0,-z 1)=polarAffine 0 0 true z:=by
    have h:=polarAffine_coords 0 0 true z
    ext i
    fin_cases i <;> simp [microscopicEuclidean,h.1,h.2]
  have H:=nativeCornerD0NormalizedDensity_odd_axis S T left north r0 t (z 0) (z 1)
  rw [hz,hφ] at H
  change q z= -q (polarAffine 0 0 true z)
  change q (polarAffine 0 0 true z)= -q z at H
  linarith

private theorem nativeD0_horizon_reflection (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ)(z:E₂):nativeCornerD0NormalizedDensity S T left north r0 t z=
      -nativeCornerD0NormalizedDensity S T left north r0 t (polarAffine 0 Real.pi true z):=by
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  have hz:microscopicEuclidean (z 0,z 1)=z:=by rw [←euclideanPlane_apply z,microscopicEuclidean_leftInv]
  have hφ:microscopicEuclidean (z 0,Real.pi-z 1)=polarAffine 0 Real.pi true z:=by
    have h:=polarAffine_coords 0 Real.pi true z
    ext i
    fin_cases i <;> simp [microscopicEuclidean,h.1,h.2,sub_eq_add_neg]
  have H:=nativeCornerD0NormalizedDensity_odd_horizon S T left north r0 t (z 0) (z 1)
  rw [hz,hφ] at H
  change q z= -q (polarAffine 0 Real.pi true z)
  change q (polarAffine 0 Real.pi true z)= -q z at H
  linarith

private theorem nativeCornerD0Normalized_principal_local_C1_Holder_uniform {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (c:E₂)(hc:c 1∈Icc 0 (Real.pi/2)):
    ∃tmin≥2,∃r>0,∃M≥0,∃H:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
        tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 → 
        (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) → 
        nativePolarNormalization S T r0 δ B d≤Mmax → 
        let q:=nativeCornerD0NormalizedDensity S T left north r0 t
        (∀z∈closedBall c r,|q z|≤M∧‖fderiv ℝ q z‖≤M)∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ q) (closedBall c r):=by
  let L:=|c 0|
  have hL:0≤L:=abs_nonneg _
  have hs:c 0∈Icc (-L) L:=abs_le.mp (le_refl _)
  have hcpack:microscopicEuclidean (c 0,c 1)=c:=by rw [←euclideanPlane_apply c,microscopicEuclidean_leftInv]
  by_cases h0:c 1=0
  · obtain ⟨tmin,htmin,r,hr',M,hM,H,J⟩:=nativeCornerD0Normalized_edge_C1_Holder_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north false
    refine ⟨tmin,htmin,r,hr',M,hM,H,?_⟩
    intro S T t ht hS hrx hb hnorm
    have H0:=J S T t ht hS hrx hb hnorm (c 0) hs
    have E:microscopicEuclidean (c 0,cornerNormalOffset false)=c:=by
      change microscopicEuclidean (c 0,0)=c
      rw [←h0,hcpack]
    simpa only [E] using H0
  by_cases h1:c 1=Real.pi/2
  · obtain ⟨tmin,htmin,r,hr',M,hM,H,J⟩:=nativeCornerD0Normalized_edge_C1_Holder_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north true
    refine ⟨tmin,htmin,r,hr',M,hM,H,?_⟩
    intro S T t ht hS hrx hb hnorm
    have H0:=J S T t ht hS hrx hb hnorm (c 0) hs
    have E:microscopicEuclidean (c 0,cornerNormalOffset true)=c:=by
      change microscopicEuclidean (c 0,Real.pi/2)=c
      rw [←h1,hcpack]
    simpa only [E] using H0
  have hc0:0<c 1:=lt_of_le_of_ne hc.1 (Ne.symm h0)
  have hcL:c 1<Real.pi/2:=lt_of_le_of_ne hc.2 h1
  let η:=min (c 1) (Real.pi/2-c 1)/2
  have hη:0<η:=half_pos (lt_min hc0 (sub_pos.mpr hcL))
  have Hη:η≤c 1/2:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have Hη':η≤(Real.pi/2-c 1)/2:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hη':η<Real.pi/4:=by linarith
  obtain ⟨tmin,htmin,r,hr',M,hM,H,J⟩:=nativeCornerD0Normalized_interior_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL hη hη' left north
  refine ⟨tmin,htmin,r,hr',M,hM,H,?_⟩
  intro S T t ht hS hrx hb hnorm
  exact J S T t ht hS hrx hb hnorm c ⟨hs,by constructor <;> linarith⟩

/-- Actual uniform signed local data about any fixed center of the
expanded strip, including both edges and reflected outer wings.
No subsequence or compactness conclusion is included. -/
theorem nativeCornerD0Normalized_signed_local_C1_Holder_uniform {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (c:E₂)(hc:c∈nativeCornerStrip (-(Real.pi/2)) Real.pi):
    ∃tmin≥2,∃r>0,∃M≥0,∃H:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
        tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 → 
        (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) → 
        nativePolarNormalization S T r0 δ B d≤Mmax → 
        let q:=nativeCornerD0NormalizedDensity S T left north r0 t
        (∀z∈closedBall c r,|q z|≤M∧‖fderiv ℝ q z‖≤M)∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ q) (closedBall c r):=by
  by_cases h0:c 1<0
  · let c':=polarAffine 0 0 true c
    have hc':c' 1∈Icc 0 (Real.pi/2):=by
      change (polarAffine 0 0 true c) 1∈Icc 0 (Real.pi/2)
      rw [(polarAffine_coords 0 0 true c).2]
      simp only [ite_true,zero_add]
      exact ⟨by linarith,by linarith [hc.1]⟩
    obtain ⟨tmin,htmin,r,hr',M,hM,H,J⟩:=nativeCornerD0Normalized_principal_local_C1_Holder_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax left north c' hc'
    refine ⟨tmin,htmin,r,hr',M,hM,H,?_⟩
    intro S T t ht hS hrx hb hnorm
    have H0:=J S T t ht hS hrx hb hnorm
    exact signed_reflection_local_bounds (nativeCornerD0NormalizedDensity_smooth S T left north r0 t)
      0 (nativeD0_axis_reflection S T left north r0 t) c r M H H0.1 H0.2
  by_cases hL:Real.pi/2<c 1
  · let c':=polarAffine 0 Real.pi true c
    have hc':c' 1∈Icc 0 (Real.pi/2):=by
      change (polarAffine 0 Real.pi true c) 1∈Icc 0 (Real.pi/2)
      rw [(polarAffine_coords 0 Real.pi true c).2]
      simp only [ite_true]
      exact ⟨by linarith [hc.2],by linarith⟩
    obtain ⟨tmin,htmin,r,hr',M,hM,H,J⟩:=nativeCornerD0Normalized_principal_local_C1_Holder_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax left north c' hc'
    refine ⟨tmin,htmin,r,hr',M,hM,H,?_⟩
    intro S T t ht hS hrx hb hnorm
    have H0:=J S T t ht hS hrx hb hnorm
    exact signed_reflection_local_bounds (nativeCornerD0NormalizedDensity_smooth S T left north r0 t)
      Real.pi (nativeD0_horizon_reflection S T left north r0 t) c r M H H0.1 H0.2
  exact nativeCornerD0Normalized_principal_local_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north c ⟨not_lt.mp h0,not_lt.mp hL⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
