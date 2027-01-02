/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitEvenConformalC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticDensityRadialC2
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedDensityC1
import Mathlib.Tactic

/-! # Actual global C² edge density and its radial profiles

The actual translated integral quotient forms a single global
signed density. The genuine local four-dimensional C² profiles
agree with its radial lifts, including the axis. The signed
meridian section transfers the C² Hölder bounds; no uniform
Hessian constant or higher regularity is imposed. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def staticCornerGlobalDensityRadial4 (v:E₂→ℝ)(upper:Bool)(t:ℝ)(z:E₄):ℝ:=
  staticEdgeGlobalCoefficient v upper (staticCornerRadialInput4 t z)

def staticCornerGlobalDensityRadial3 (v:E₂→ℝ)(upper:Bool)(t:ℝ)(z:E₃):ℝ:=
  staticEdgeGlobalCoefficient v upper (staticCornerRadialInput3 t z)

theorem staticCornerGlobalDensityRadial4_eq (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (upper:Bool)(t:ℝ){a:ℝ}(ha:a≤Real.pi/4):
    EqOn (staticCornerGlobalDensityRadial4 v upper t) (lift4 (staticEdgeCoefficient v t upper))
      (ball (0:E₄) a):=by
  intro z hz
  have hn:=mem_ball_zero_iff.mp hz
  have hN:‖radialProj4 z‖≤‖z‖:=by
    nlinarith [radialSplit4_norm_sq z,norm_nonneg (radialProj4 z),norm_nonneg z,sq_nonneg (z 3)]
  change staticEdgeCoefficient v 0 upper (‖radialProj4 z‖,t+z 3)=
    staticEdgeCoefficient v t upper (‖radialProj4 z‖,z 3)
  exact (staticEdgeCoefficient_time_shift v hv t (z 3) ‖radialProj4 z‖ upper
    (by rw [abs_of_nonneg (norm_nonneg _)];linarith)).symm

theorem staticCornerGlobalDensityRadial3_eq (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (upper:Bool)(t:ℝ){a:ℝ}(ha:a≤Real.pi/4):
    EqOn (staticCornerGlobalDensityRadial3 v upper t) (lift3 (staticEdgeCoefficient v t upper))
      (ball (0:E₃) a):=by
  intro z hz
  have hn:=mem_ball_zero_iff.mp hz
  have hN:‖radialProj z‖≤‖z‖:=by
    nlinarith [radialSplit3_norm_sq z,norm_nonneg (radialProj z),norm_nonneg z,sq_nonneg (z 2)]
  change staticEdgeCoefficient v 0 upper (‖radialProj z‖,t+z 2)=
    staticEdgeCoefficient v t upper (‖radialProj z‖,z 2)
  exact (staticEdgeCoefficient_time_shift v hv t (z 2) ‖radialProj z‖ upper
    (by rw [abs_of_nonneg (norm_nonneg _)];linarith)).symm

/-- The literal signed density coefficient is the meridian restriction
of its radial profile, including at the genuine radial axis. -/
theorem staticEdgeGlobalCoefficient_C2_of_local
    (v:E₂→ℝ)(hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (upper:Bool){a:ℝ}(ha:0<a)(haπ:a≤Real.pi/4)
    (hEven:∀t:ℝ,∀s∈Icc (-a) a,∀d∈Icc (-a) a,
      staticEdgeCoefficient v t upper (-d,s)=staticEdgeCoefficient v t upper (d,s))
    (hRep:∀t:ℝ,∃U:BoundedHolder E₄ ℝ 2 (1/4:ℝ≥0),
      EqOn U (lift4 (staticEdgeCoefficient v t upper)) (ball (0:E₄) a)):
    let g:=staticEdgeGlobalCoefficient v upper
    ContDiffOn ℝ 2 g (nativeCornerStrip (-a/2) (a/2))∧
    (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 g)
      (closedBall (microscopicEuclidean (t,0)) (a/2)))∧
    (∀z∈nativeCornerStrip (-a/2) (a/2),
      g (microscopicEuclidean (z 0,-z 1))=g z):=by
  intro g
  let L:=staticDensitySection4.comp densityRecenterLinear
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    change ‖staticDensitySection4 (densityRecenterLinear z)‖≤1*‖z‖
    rw [staticDensitySection4_norm,densityRecenterLinear_norm,one_mul]
  have hα:(1/4:ℝ≥0)≤1:=by exact_mod_cast (show (1:ℝ)/4≤1 by norm_num)
  have hloc(t:ℝ):∃V:BoundedHolder E₂ ℝ 2 (1/4:ℝ≥0),
      EqOn g V (ball (microscopicEuclidean (t,0)) a):=by
    obtain ⟨U,hU⟩:=hRep t
    let V:=BoundedHolder.affineHolder L (staticDensitySection4 (microscopicEuclidean (0,-t))) hL hα U
    refine ⟨V,?_⟩
    intro z hz
    have hm:‖densityRecenter t z‖<a:=by
      rw [←dist_zero_right,←densityRecenter_zero t,densityRecenter_dist]
      exact hz
    have hJ:staticDensitySection4 (densityRecenter t z)∈ball (0:E₄) a:=by
      rw [mem_ball_zero_iff,staticDensitySection4_norm]
      exact hm
    have hcoord(i:Fin 2):|(densityRecenter t z) i|≤a:=
      (microscopic_coordinate_abs_le _ i).trans hm.le
    have hV:V z=U (staticDensitySection4 (densityRecenter t z)):=by
      rw [BoundedHolder.affineHolder_apply]
      change U (staticDensitySection4 (densityRecenterLinear z)+
        staticDensitySection4 (microscopicEuclidean (0,-t)))=_
      rw [←map_add]
      rfl
    rw [hV,hU hJ]
    have hz1:|z 1|≤Real.pi/4:=by
      have H:=hcoord 0
      rw [(densityRecenter_coords t z).1] at H
      exact H.trans haπ
    rw [show g z=signedRadialDensity (staticEdgeCoefficient v t upper) (densityRecenter t z) from
      densityRecenter_eq v hv t upper hz1]
    unfold signedRadialDensity lift4
    rw [staticDensitySection4_radialPoint]
    by_cases hd:0≤(densityRecenter t z) 0
    · rw [abs_of_nonneg hd]
    · rw [abs_of_neg (lt_of_not_ge hd)]
      exact (hEven t _ (abs_le.mp (hcoord 1)) _ (abs_le.mp (hcoord 0))).symm
  have hDist(z:E₂):dist z (microscopicEuclidean (z 0,0))≤|z 1|:=by
    rw [dist_eq_norm]
    have E:z-microscopicEuclidean (z 0,0)=microscopicEuclidean (0,z 1):=by
      ext i;fin_cases i <;> simp [microscopicEuclidean]
    rw [E]
    exact (microscopicEuclidean_norm_le _).trans_eq (by simp)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hb:z∈ball (microscopicEuclidean (z 0,0)) a:=
      (hDist z).trans_lt ((abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩).trans (by linarith))
    obtain ⟨V,hV⟩:=hloc (z 0)
    exact (V.contDiff.contDiffAt.congr_of_eventuallyEq
      (hV.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb))).contDiffWithinAt
  · intro t
    obtain ⟨V,hV⟩:=hloc t
    refine ⟨‖V‖₊,?_⟩
    have hsub:closedBall (microscopicEuclidean (t,0)) (a/2)⊆ball (microscopicEuclidean (t,0)) a:=
      closedBall_subset_ball (by linarith)
    intro x hx y hy
    rw [(hV.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hx))).iteratedFDeriv (𝕜:=ℝ) 2 |>.eq_of_nhds,
      (hV.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hy))).iteratedFDeriv (𝕜:=ℝ) 2 |>.eq_of_nhds]
    exact ((V.norm_le_iff ‖V‖₊).1 le_rfl).2 x y
  · intro z hz
    have hz1:|z 1|≤a:=by
      have J:=abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩
      linarith
    change staticEdgeCoefficient v 0 upper (-z 1,z 0)=staticEdgeCoefficient v 0 upper (z 1,z 0)
    have hL':staticEdgeCoefficient v (z 0) upper (-z 1,0)=staticEdgeCoefficient v 0 upper (-z 1,z 0):=by
      simpa only [add_zero] using staticEdgeCoefficient_time_shift v hv (z 0) 0 (-z 1) upper
        (by rw [abs_neg];exact hz1.trans haπ)
    have hR':staticEdgeCoefficient v (z 0) upper (z 1,0)=staticEdgeCoefficient v 0 upper (z 1,z 0):=by
      simpa only [add_zero] using staticEdgeCoefficient_time_shift v hv (z 0) 0 (z 1) upper (hz1.trans haπ)
    rw [←hL',←hR']
    exact hEven (z 0) 0 ⟨by linarith,ha.le⟩ _ (abs_le.mp hz1)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
