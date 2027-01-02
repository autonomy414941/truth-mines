/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialHolder
import Mathlib.Tactic

/-! Actual signed meridians for Theorem E. The folded points
are genuine points of the physical half/quarter windows. Combining
the axial Holder estimate with A retains the same exact log density
and hence its complementary lapse logarithm. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def physicalMeridianFold (both:Bool)(z:E₂):E₂:=
  microscopicEuclidean (|z 0|,if both then |z 1| else z 1)

theorem physicalMeridianFold_norm (both:Bool)(z:E₂):‖physicalMeridianFold both z‖=‖z‖:=by
  have E:‖physicalMeridianFold both z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    cases both <;> simp [physicalMeridianFold,microscopicEuclidean,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (physicalMeridianFold both z),norm_nonneg z]

theorem physicalMeridianFold_dist_le (both:Bool)(x y:E₂):
    dist (physicalMeridianFold both x) (physicalMeridianFold both y)≤dist x y:=by
  have H(i:Fin 2):(|x i|-|y i|)^2≤(x i-y i)^2:=by
    have A:abs (abs (x i)-abs (y i))≤|x i-y i|:=by
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (x i) (y i)
    nlinarith [sq_abs (|x i|-|y i|),sq_abs (x i-y i),
      mul_nonneg (sub_nonneg.mpr A) (add_nonneg (abs_nonneg (x i-y i)) (abs_nonneg (|x i|-|y i|)))]
  rw [dist_eq_norm,dist_eq_norm]
  have E:‖physicalMeridianFold both x-physicalMeridianFold both y‖^2≤‖x-y‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    cases both
    · simp [physicalMeridianFold,microscopicEuclidean,Real.norm_eq_abs,sq_abs]
      linarith [H 0]
    · simp [physicalMeridianFold,microscopicEuclidean,Real.norm_eq_abs,sq_abs]
      linarith [H 0,H 1]
  nlinarith [norm_nonneg (physicalMeridianFold both x-physicalMeridianFold both y),norm_nonneg (x-y)]

private theorem physical_holder_from_fold {f:E₂→ℝ}{R:ℝ}{H:ℝ≥0}(both:Bool)
    {D:Set E₂}(hmap:MapsTo (physicalMeridianFold both) (closedBall (0:E₂) R) D)
    (he:∀z,f (physicalMeridianFold both z)=f z)
    (h:HolderOnWith H (3/5:ℝ≥0) f D):
    HolderOnWith H (3/5:ℝ≥0) f (closedBall 0 R):=by
  intro x hx y hy
  have K:=h (physicalMeridianFold both x) (hmap hx) (physicalMeridianFold both y) (hmap hy)
  rw [he,he] at K
  have hD:edist (physicalMeridianFold both x) (physicalMeridianFold both y)≤edist x y:=by
    rw [edist_dist,edist_dist]
    exact ENNReal.ofReal_le_ofReal (physicalMeridianFold_dist_le both x y)
  exact K.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hD (NNReal.coe_nonneg _)) zero_le)

private theorem physical_corner_holder_signed {f:OrbitPlane→ℝ}{R:ℝ}{H:ℝ≥0}
    (he:DoublyEven f)
    (h:HolderOnWith H (3/5:ℝ≥0) (fun z:E₂=>f (z 0,z 1)) (physicalDensityQuarterWindow R)):
    HolderOnWith H (3/5:ℝ≥0) (fun z:E₂=>f (z 0,z 1)) (closedBall 0 R):=by
  apply physical_holder_from_fold true (D:=physicalDensityQuarterWindow R)
  · intro z hz
    refine ⟨?_,abs_nonneg _,abs_nonneg _⟩
    rw [mem_closedBall,dist_zero_right,physicalMeridianFold_norm]
    simpa only [mem_closedBall,dist_zero_right] using hz
  · intro z
    change f (|z 0|,|z 1|)=f (z 0,z 1)
    have hX(x y:ℝ):f (|x|,y)=f (x,y):=by
      by_cases hx:0≤x
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg (lt_of_not_ge hx),he.1]
    have hY(x y:ℝ):f (x,|y|)=f (x,y):=by
      by_cases hy:0≤y
      · rw [abs_of_nonneg hy]
      · rw [abs_of_neg (lt_of_not_ge hy),he.2]
    rw [hX,hY]
  · exact h

private theorem physical_axis_holder_signed {f:OrbitPlane→ℝ}{R:ℝ}{H:ℝ≥0}
    (he:∀x y,f (-x,y)=f (x,y))
    (h:HolderOnWith H (3/5:ℝ≥0) (fun z:E₂=>f (z 0,z 1)) (physicalDensityHalfWindow 0 R)):
    HolderOnWith H (3/5:ℝ≥0) (fun z:E₂=>f (z 0,z 1)) (closedBall 0 R):=by
  apply physical_holder_from_fold false (D:=physicalDensityHalfWindow 0 R)
  · intro z hz
    refine ⟨?_,?_⟩
    · have hzero:microscopicEuclidean (0,0)=0:=by ext i;fin_cases i <;> rfl
      rw [hzero,mem_closedBall,dist_zero_right,physicalMeridianFold_norm]
      simpa only [mem_closedBall,dist_zero_right] using hz
    · change 0≤|z 0|
      exact abs_nonneg _
  · intro z
    change f (|z 0|,z 1)=f (z 0,z 1)
    by_cases hx:0≤z 0
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),he]
  · exact h

private theorem physical_holder_sub {f g:E₂→ℝ}{D:Set E₂}{K H:ℝ≥0}
    (hf:HolderOnWith K (3/5:ℝ≥0) f D)(hg:HolderOnWith H (3/5:ℝ≥0) g D):
    HolderOnWith (K+H) (3/5:ℝ≥0) (fun z=>f z-g z) D:=by
  intro x hx y hy
  have hα:((3/5:ℝ≥0):ℝ)=3/5:=by norm_num
  rw [edist_dist,edist_dist,hα,ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0:ℝ)≤3/5),
    ←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq,NNReal.coe_add]
  have hf' :=hf.dist_le hx hy
  have hg' :=hg.dist_le hx hy
  rw [Real.dist_eq,hα] at hf' hg'
  calc
    _=|(f x-f y)-(g x-g y)|:=by congr 1;ring
    _≤|f x-f y|+|g x-g y|:=abs_sub _ _
    _≤(K:ℝ)*dist x y^(3/5:ℝ)+(H:ℝ)*dist x y^(3/5:ℝ):=add_le_add hf' hg'
    _=_:=by ring

theorem fixedSpin_corner_physical_signed_log_holder_of_twist_cap {Λ J A δ Tcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hTcap:0≤Tcap)
    (hTwist:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,twistEnergy S T p≤Tcap):
    ∃R>0,∃HQ HV:ℝ≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let v:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
      let ell:=fun z=>Real.log (q z)-v z
      HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R)∧
      HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R)∧
      HolderOnWith (HQ+HV) (3/5:ℝ≥0) ell (closedBall 0 R):=by
  obtain ⟨Rq,hRq,N,hN,HQ,Hq⟩:=fixedSpin_corner_physical_logDensity_Morrey (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rv,hRv,HV,Hv⟩:=fixedSpin_corner_physical_axial_holder_of_twist_cap (A:=A) hΛ hJ hδ hδπ hTcap hTwist
  let R:=min (Rq/16) Rv
  have hR:0<R:=by dsimp[R];positivity
  refine ⟨R,hR,HQ,HV,?_⟩
  intro S T hS hT hAl hAr right north q v ell
  have Q:HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R):=((Hq S T hS hT hAl hAr right north).2.2.2.2).mono
    (closedBall_subset_closedBall (min_le_left _ _))
  have V:HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R):=
    (physical_corner_holder_signed (cornerPhysicalVLog_even S right north)
      (Hv S T hS hT hAl hAr right north)).mono (closedBall_subset_closedBall (min_le_right _ _))
  exact ⟨Q,V,physical_holder_sub Q V⟩

theorem fixedSpin_axis_physical_signed_log_holder_of_twist_cap {Λ J A δ Tcap Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hTcap:0≤Tcap)(hcap:0<Rcap)
    (hTwist:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,twistEnergy S T p≤Tcap):
    ∃margin>0,margin≤Rcap∧∃R>0,∃HQ HV:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀(north:Bool)(c:ℝ),
      4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let v:=fun z:E₂=>axisPhysicalVLog S north c (z 0,z 1)
      let ell:=fun z=>Real.log (q z)-v z
      HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R)∧
      HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R)∧
      HolderOnWith (HQ+HV) (3/5:ℝ≥0) ell (closedBall 0 R):=by
  obtain ⟨Rq,hRq,hRqcap,N,hN,HQ,Hq⟩:=fixedSpin_axis_physical_logDensity_Morrey_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨m,hm,hmcap,Rv,hRv,HV,Hv⟩:=fixedSpin_axis_physical_axial_holder_of_twist_cap (A:=A) hΛ hJ hδ hδπ hTcap hcap hTwist
  let margin:=max Rq m
  let R:=min (Rq/16) Rv
  have hR:0<R:=by dsimp[R];positivity
  refine ⟨margin,hRq.trans_le (le_max_left _ _),max_le hRqcap hmcap,R,hR,HQ,HV,?_⟩
  intro S T hS hT hAl hAr north c hc hc' q v ell
  have h1:Rq≤margin:=le_max_left _ _
  have h2:m≤margin:=le_max_right _ _
  have Q:HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R):=((Hq S T hS hT hAl hAr north c (by linarith) (by linarith)).2.2.2.2).mono
    (closedBall_subset_closedBall (min_le_left _ _))
  have V:HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R):=
    (physical_axis_holder_signed (axisPhysicalVLog_even S north c)
      (Hv S T hS hT hAl hAr north c (by linarith) (by linarith))).mono
        (closedBall_subset_closedBall (min_le_right _ _))
  exact ⟨Q,V,physical_holder_sub Q V⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
