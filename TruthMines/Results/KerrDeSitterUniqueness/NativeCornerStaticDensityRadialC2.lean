/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenPotential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticDensityC1Holder
import Mathlib.Tactic

/-! # True density regularity across the radial axis

Replace the old source only almost everywhere by the actual
continuous even potential times the actual density. The local
constant-coefficient weak equation with true C¹ Hölder data
then admits the genuine interior C² Hölder representative.
Its actual pointwise equality transfers to the original lift
and to its signed normal section. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem radial4_holder_from_dist {C α:ℝ≥0} {K:Set E₄} {A:Type*} [PseudoMetricSpace A]
    {g:E₄→A}(h:∀x∈K,∀y∈K,dist (g x) (g y)≤(C:ℝ)*(dist x y)^(α:ℝ)):
    HolderOnWith C α g K:=by
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  exact_mod_cast h x hx y hy

/-- Actual original four-dimensional lift, not an arbitrary
representative, has C² regularity and its true equation. -/
theorem staticCorner_density_radial_C2_at_radius
    {Λ Dstar R r a M W:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(hR:0<R)(hr:0<r)
    (ha:0<a)(haR:8*a≤R/4)(har:2*a≤r/2)(ha1:4*a≤1)
    (hM:0≤M)(hW:0≤W)
    (v σ Sconf:E₂→ℝ)(t:ℝ)(upper:Bool)(K:ℝ≥0)
    (hS:ContDiffOn ℝ 1 Sconf (nativeCornerStrip (-R/2) (R/2)))
    (hB:∀z:E₂,|z 1|≤R/4→|Sconf z|≤M∧‖fderiv ℝ Sconf z‖≤W)
    (he:∀z∈nativeCornerStrip 0 (R/2),Sconf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hu:ContDiffOn ℝ 1 (lift4 (staticEdgeCoefficient v t upper)) (ball (0:E₄) (2*a)))
    (hBu:∀z∈closedBall (0:E₄) (3*a/2),|lift4 (staticEdgeCoefficient v t upper) z|≤K∧
      ‖fderiv ℝ (lift4 (staticEdgeCoefficient v t upper)) z‖≤K)
    (hHu:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ (lift4 (staticEdgeCoefficient v t upper)))
      (closedBall (0:E₄) (3*a/2)))
    (hweak:(scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn
      (radialOpenCylinder4 r (-r) r)
      (lift4 (fun q=>(cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t upper) q*staticEdgeCoefficient v t upper q))
      (lift4 (staticEdgeCoefficient v t upper)) (fun i=>partialDeriv i (lift4 (staticEdgeCoefficient v t upper)))):
    let u:=lift4 (staticEdgeCoefficient v t upper)
    let Q:=staticCornerEvenPotential4 Λ Dstar t Sconf
    ContDiffOn ℝ 2 u (ball (0:E₄) a)∧
    (∃U:BoundedHolder E₄ ℝ 2 (1/4:ℝ≥0),EqOn U u (ball (0:E₄) a))∧
    (∀z∈ball (0:E₄) a,Δ u z= -Q z*u z):=by
  intro u Q
  let A:=ball (0:E₄) (2*a)
  let B:=closedBall (0:E₄) (3*a/2)
  let f:=fun z=> -Q z*u z
  let Mq:=2*Λ*Dstar*Real.exp (2*M)
  let Lq:=16*Λ*Dstar*Real.exp (2*M)*W
  let Cf:=Real.toNNReal (Mq*(K:ℝ)+(K:ℝ)*Lq)
  have hMq:0≤Mq:=by dsimp [Mq];positivity
  have hLq:0≤Lq:=by dsimp [Lq];positivity
  have hCf:(Cf:ℝ)=Mq*(K:ℝ)+(K:ℝ)*Lq:=Real.coe_toNNReal _ (by positivity)
  have HQ:=staticCornerEvenPotential_radial_bounds hΛ hD hR (by positivity:0<2*a)
    (by linarith:4*(2*a)≤R/4) hM hW Sconf hS hB t
  have hsub:B⊆closedBall (0:E₄) (2*a):=closedBall_subset_closedBall (by linarith)
  have hBA:B⊆A:=closedBall_subset_ball (by linarith)
  have hQ(z:E₄)(hz:z∈B):0<Q z∧Q z≤Mq:=HQ.2.2.1 _ (hsub hz)
  have hQL(x:E₄)(hx:x∈B)(y:E₄)(hy:y∈B):|Q x-Q y|≤Lq*dist x y:=
    HQ.2.2.2 _ (hsub hx) _ (hsub hy)
  have hdist(x:E₄)(hx:x∈B)(y:E₄)(hy:y∈B):dist x y≤1:=by
    have J:=dist_triangle x 0 y
    rw [dist_comm (0:E₄) y] at J
    linarith [show dist x 0≤3*a/2 from hx,show dist y 0≤3*a/2 from hy]
  have hUL(x:E₄)(hx:x∈B)(y:E₄)(hy:y∈B):|u x-u y|≤(K:ℝ)*dist x y:=by
    have H:=(convex_closedBall (0:E₄) (3*a/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hu.contDiffAt (isOpen_ball.mem_nhds (hBA hz))).differentiableAt (by simp))
      (fun z hz=>(hBu z hz).2) hy hx
    simpa only [Real.norm_eq_abs,dist_eq_norm] using H
  have hf:HolderOnWith Cf (1/4:ℝ≥0) f B:=by
    apply radial4_holder_from_dist
    intro x hx y hy
    by_cases hxy:x=y
    · subst y;simp
    have J1:|Q x*(u x-u y)|≤Mq*((K:ℝ)*dist x y):=by
      rw [abs_mul,abs_of_pos (hQ x hx).1]
      exact mul_le_mul (hQ x hx).2 (hUL x hx y hy) (abs_nonneg _) hMq
    have J2:|(Q x-Q y)*u y|≤(Lq*dist x y)*(K:ℝ):=by
      rw [abs_mul]
      exact mul_le_mul (hQL x hx y hy) (hBu y hy).1 (abs_nonneg _) (by positivity)
    have J3:dist (f x) (f y)≤(Cf:ℝ)*dist x y:=by
      rw [dist_eq_norm,Real.norm_eq_abs]
      change |-Q x*u x-(-Q y*u y)|≤_
      rw [show -Q x*u x-(-Q y*u y)= -(Q x*(u x-u y)+(Q x-Q y)*u y) by ring,abs_neg,hCf]
      calc
        _≤|Q x*(u x-u y)|+|(Q x-Q y)*u y|:=abs_add_le _ _
        _≤Mq*((K:ℝ)*dist x y)+(Lq*dist x y)*(K:ℝ):=add_le_add J1 J2
        _=_:=by ring
    have hd:dist x y≤(dist x y)^((1/4:ℝ≥0):ℝ):=by
      calc
        dist x y=(dist x y)^(1:ℝ):=(Real.rpow_one _).symm
        _≤_:=
          Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) (hdist x hx y hy) (by norm_num)
    exact J3.trans (mul_le_mul_of_nonneg_left hd Cf.coe_nonneg)
  have hdU:HolderOnWith K (1/4:ℝ≥0) (fderiv ℝ u) B:=by
    apply radial4_holder_from_dist
    intro x hx y hy
    by_cases hxy:x=y
    · subst y;simp
    exact (hHu.dist_le hx hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) (hdist x hx y hy) (by norm_num)) K.coe_nonneg)
  let Z:=radialOpenCylinder4 r (-r) r
  let F:=lift4 (fun q=>(cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t upper) q*staticEdgeCoefficient v t upper q)
  have hAZ:A⊆Z:=(ball_subset_ball har).trans (density_ball_in_cylinder hr)
  have HAE:F=ᵐ[volume.restrict A](fun z=>Q z*u z):=
    (staticCornerEvenPotential_radial_source_ae (by positivity:0<2*a) (by linarith:2*a≤R/2)
      v σ Sconf t upper he).2
  have hweakA(φ:E₄→ℝ)(hφ:IsSmoothTestOn A φ):(∫z,u z*Δ φ z)=∫z,f z*φ z:=by
    have H:=scalar_one_weak_poisson hweak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hAZ⟩
    refine H.trans (integral_congr_ae ?_)
    have Hae:∀ᵐ z∂volume,z∈A→F z=Q z*u z:=(ae_restrict_iff' measurableSet_ball).mp HAE
    filter_upwards [Hae] with z hz
    by_cases hx:z∈A
    · change -F z*φ z= -Q z*u z*φ z
      rw [hz hx,neg_mul]
    · have h0:φ z=0:=image_eq_zero_of_notMem_tsupport (fun hz'=>hx (hφ.2.2 hz'))
      rw [h0,mul_zero,mul_zero]
  obtain ⟨U,hU,hEq⟩:=euclidean_local_weak_poisson_schauder (n:=4) (by norm_num) (α:=(1/4:ℝ≥0))
    (Cf:=Cf) (Cd:=K) (by norm_num) (by norm_num) ha (0:E₄) u f hu hf hdU hweakA
  have hc:ContDiffOn ℝ 2 u (ball (0:E₄) a):=U.contDiff.contDiffOn.congr hU.symm
  refine ⟨hc,⟨U,hU⟩,?_⟩
  intro z hz
  rw [(InnerProductSpace.laplacian_congr_nhds (hU.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))).eq_of_nhds]
  exact hEq z hz

/-- Signed section of the genuine C² radial density. Reflection
evenness is the already verified quotient property. -/
theorem signedRadialDensity_C2_of_lift4 {a:ℝ} (g:OrbitPlane→ℝ)
    (heven:∀s∈Icc (-a) a,∀d∈Icc (-a) a,g (-d,s)=g (d,s))
    (hu:ContDiffOn ℝ 2 (lift4 g) (ball (0:E₄) a)):
    ContDiffOn ℝ 2 (signedRadialDensity g) (ball (0:E₂) a):=by
  let J:=staticDensitySection4
  let B:=ball (0:E₂) a
  have hmap:MapsTo J B (ball (0:E₄) a):=by
    intro z hz
    change dist (J z) 0<a
    rw [dist_zero_right,staticDensitySection4_norm]
    exact mem_ball_zero_iff.mp hz
  have hEq:EqOn (signedRadialDensity g) ((lift4 g)∘J) B:=by
    intro z hz
    have hn:‖z‖<a:=mem_ball_zero_iff.mp hz
    have hC(i:Fin 2):z i∈Icc (-a) a:=abs_le.mp ((microscopic_coordinate_abs_le z i).trans hn.le)
    change g (z 0,z 1)=g (radialPoint4 (J z))
    rw [staticDensitySection4_radialPoint]
    by_cases h:0≤z 0
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact (heven (z 1) (hC 1) (z 0) (hC 0)).symm
  exact (hu.comp J.contDiff.contDiffOn hmap).congr hEq

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
