/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarSmoothPoissonNineHalves
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialNormalHolderMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
import Mathlib.Tactic

/-! # Signed planar conformal source at the first gradient bootstrap

The divided normal derivatives in the physical conformal equation
are controlled by the genuine 4/5-Hölder derivative and its zero
trace on the appropriate axis. In an ordinary planar disk their
9/2 moments are finite, since the one-dimensional Cartesian
exponent is -9/10. This supplies the actual signed source moment
for the quantitative planar smooth Poisson estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped ENNReal NNReal ContDiff Laplacian Topology
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Ordinary Cartesian negative power moment on a planar disk,
using the actual one-plus-one Euclidean Haar split. -/
theorem planar_coordinate_nineTenths_moment {R:ℝ}(hR:0<R):
    ∃N≥0,∀i:Fin 2,
      IntegrableOn (fun z:E₂=>|z i|^(-9/10:ℝ)) (ball 0 R)∧
      (∫z:E₂ in ball 0 R,|z i|^(-9/10:ℝ))≤N:=by
  let sp:=euclideanTwoBlockSplit 1 1
  have hn(z:E₂):‖(sp z).1‖=|z 0|∧‖(sp z).2‖=|z 1|:=by
    constructor
    · rw [←euclideanOneSignedIso.norm_map]
      change ‖z 0‖=|z 0|
      exact Real.norm_eq_abs _
    · rw [←euclideanOneSignedIso.norm_map]
      change ‖z 1‖=|z 1|
      exact Real.norm_eq_abs _
  have H0:=radialBlock_negative_power_moment (a:=1) (b:=1) (k:=2)
    (by norm_num) sp (euclideanTwoBlockSplit_measurePreserving 1 1)
    (euclideanTwoBlockSplit_norm_le 1 1) (γ:=(-9/10:ℝ)) hR (by norm_num) (by norm_num)
  have H1:=radialBlock_negative_power_moment (a:=1) (b:=1) (k:=2)
    (by norm_num) (Prod.swap∘sp)
    (Measure.measurePreserving_swap.comp (euclideanTwoBlockSplit_measurePreserving 1 1))
    (fun z=>(euclideanTwoBlockSplit_norm_le 1 1 z).symm)
    (γ:=(-9/10:ℝ)) hR (by norm_num) (by norm_num)
  let N:=euclideanSurfaceMass 1*(R^((1:ℝ)+(-9/10))/((1:ℝ)+(-9/10)))*
    (volume:Measure (Euclidean 1)).real (ball 0 R)
  have hN:0≤N:=by dsimp [N];positivity [euclideanSurfaceMass_pos (n:=1) (by norm_num)]
  refine ⟨N,hN,?_⟩
  intro i
  fin_cases i
  · change IntegrableOn (fun z:E₂=>|z (0:Fin 2)|^(-9/10:ℝ)) (ball 0 R)∧
      (∫z:E₂ in ball 0 R,|z (0:Fin 2)|^(-9/10:ℝ))≤N
    simpa only [(hn _).1,Nat.cast_one,N] using H0
  · change IntegrableOn (fun z:E₂=>|z (1:Fin 2)|^(-9/10:ℝ)) (ball 0 R)∧
      (∫z:E₂ in ball 0 R,|z (1:Fin 2)|^(-9/10:ℝ))≤N
    change IntegrableOn (fun z:E₂=>‖(sp z).2‖^(-9/10:ℝ)) (ball 0 R)∧
      (∫z:E₂ in ball 0 R,‖(sp z).2‖^(-9/10:ℝ))≤_ at H1
    simpa only [(hn _).2,N,Nat.cast_one] using H1

/-- The actual signed divided source from the conformal equation.
The flags select which radial logarithmic terms occur. -/
def planarSignedSigmaSource (i j:Bool)(v ell T:E₂→ℝ)(z:E₂):ℝ:=
  T z+(∑k:Fin 2,partialDeriv k ell z*partialDeriv k v z)+
    (if i then partialDeriv 0 v z/z 0 else 0)+
    (if j then partialDeriv 1 ell z/z 1 else 0)

private theorem planar_partial_le_fderiv (v:E₂→ℝ)(z:E₂)(k:Fin 2):
    |partialDeriv k v z|≤‖fderiv ℝ v z‖:=by
  rw [←Real.norm_eq_abs]
  unfold partialDeriv
  simpa only [norm_stdBasis,mul_one] using (fderiv ℝ v z).le_opNorm (stdBasis k)

private theorem signed_normal_quotient_nineHalves {R:ℝ}(hR:0<R)
    {H:ℝ≥0}(k:Fin 2)(v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (ball 0 (2*R)))
    (hV:HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ v) (closedBall 0 R))
    (hzero:∀z∈closedBall 0 R,z k=0→partialDeriv k v z=0)
    {z:E₂}(hz:z∈closedBall 0 R)(flag:Bool):
    |if flag then partialDeriv k v z/z k else 0|≤(H:ℝ)*|z k|^(-1/5:ℝ):=by
  cases flag
  · simpa only [Bool.false_eq_true,ite_false,abs_zero] using
      mul_nonneg H.coe_nonneg (Real.rpow_nonneg (abs_nonneg (z k)) (-1/5))
  · by_cases h:z k=0
    · simp [h]
    · have Q:=normalDerivative_quotient_holder_bound hR k (0:E₂) (by simp) v hv hV hzero hz h
      simpa only [ite_true,show ((4/5:ℝ≥0):ℝ)-1=(-1/5:ℝ) by norm_num] using Q

/-- A quantitative signed planar conformal source estimate under
the explicit 4/5-Hölder regular gradient, its true axial zero
traces, actual bounded kinetic term, and the physical scalar
equation almost everywhere. No value or regular gradient bound
is inferred from a weaker input. -/
theorem signed_planar_sigma_source_nineHalves {R M:ℝ}{H:ℝ≥0}
    (hR:0<R)(hM:0≤M):
    ∃N≥0,∃C:ℝ≥0,∀(i j:Bool)(u v ell T:E₂→ℝ),
      ContDiff ℝ ∞ u →
      ContDiffOn ℝ 1 v (ball 0 (2*R)) →
      ContDiffOn ℝ 1 ell (ball 0 (2*R)) →
      (∀z∈closedBall 0 R,|u z|≤M ∧ ‖fderiv ℝ v z‖≤M ∧
        ‖fderiv ℝ ell z‖≤M ∧ |T z|≤M) →
      HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ v) (closedBall 0 R) →
      HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ ell) (closedBall 0 R) →
      (i=true→∀z∈closedBall 0 R,z 0=0→partialDeriv 0 v z=0) →
      (j=true→∀z∈closedBall 0 R,z 1=0→partialDeriv 1 ell z=0) →
      (∀ᵐ z ∂volume.restrict (ball 0 R),Δ u z=planarSignedSigmaSource i j v ell T z) →
      let F:=planarSignedSigmaSource i j v ell T
      IntegrableOn (fun z=>|F z|^(9/2:ℝ)) (ball 0 R) ∧
      (∫z in ball 0 R,|F z|^(9/2:ℝ))≤N ∧
      (∀z∈closedBall 0 (R/32),|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ)) ∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 (R/32)):=by
  obtain ⟨L,hL,HL⟩:=planar_coordinate_nineTenths_moment hR
  let D:=ball (0:E₂) R
  let A:=M+2*M^2
  let B:= (2:ℝ)^(9/2:ℝ)
  let K:ℝ:=(H:ℝ)^(9/2:ℝ)
  let N:=B*(B*(A^(9/2:ℝ)*volume.real D+K*L)+K*L)
  have hN:0≤N:=by dsimp [N,B,K,A];positivity
  obtain ⟨C,HC⟩:=planar_smooth_poisson_C1_holder_of_nineHalves hR hM hN
  refine ⟨N,hN,C,?_⟩
  intro i j u v ell T hu hv hell hM0 hvH hEllH hv0 hell0 hEq F
  have hnormalX(z:E₂)(hz:z∈closedBall 0 R):
      |if i then partialDeriv 0 v z/z 0 else 0|≤(H:ℝ)*|z 0|^(-1/5:ℝ):=by
    cases i
    · simpa only [Bool.false_eq_true,ite_false,abs_zero] using
        mul_nonneg H.coe_nonneg (Real.rpow_nonneg (abs_nonneg (z 0)) (-1/5))
    · exact signed_normal_quotient_nineHalves hR 0 v hv hvH (hv0 rfl) hz true
  have hnormalY(z:E₂)(hz:z∈closedBall 0 R):
      |if j then partialDeriv 1 ell z/z 1 else 0|≤(H:ℝ)*|z 1|^(-1/5:ℝ):=by
    cases j
    · simpa only [Bool.false_eq_true,ite_false,abs_zero] using
        mul_nonneg H.coe_nonneg (Real.rpow_nonneg (abs_nonneg (z 1)) (-1/5))
    · exact signed_normal_quotient_nineHalves hR 1 ell hell hEllH (hell0 rfl) hz true
  have hdot(z:E₂)(hz:z∈closedBall 0 R):
      |T z+(∑k:Fin 2,partialDeriv k ell z*partialDeriv k v z)|≤A:=by
    have H0:=hM0 z hz
    have hd(k:Fin 2):|partialDeriv k ell z*partialDeriv k v z|≤M^2:=by
      rw [abs_mul,pow_two]
      exact mul_le_mul ((planar_partial_le_fderiv ell z k).trans H0.2.2.1)
        ((planar_partial_le_fderiv v z k).trans H0.2.1) (abs_nonneg _) hM
    have hd0:=hd 0
    have hd1:=hd 1
    rw [Fin.sum_univ_two]
    linarith [abs_add_le (T z) (partialDeriv 0 ell z*partialDeriv 0 v z+
      partialDeriv 1 ell z*partialDeriv 1 v z),
      abs_add_le (partialDeriv 0 ell z*partialDeriv 0 v z)
        (partialDeriv 1 ell z*partialDeriv 1 v z),H0.2.2.2]
  let G(z:E₂):ℝ:=B*(B*(A^(9/2:ℝ)+K*|z 0|^(-9/10:ℝ))+K*|z 1|^(-9/10:ℝ))
  have hA:0≤A:=by dsimp [A];positivity
  have hB:0≤B:=by dsimp [B];positivity
  have hK:0≤K:=by dsimp [K];positivity
  have hsrc(z:E₂)(hz:z∈D):|F z|^(9/2:ℝ)≤G z:=by
    have hzC:=ball_subset_closedBall hz
    let X:ℝ:=(H:ℝ)*|z 0|^(-1/5:ℝ)
    let Y:ℝ:=(H:ℝ)*|z 1|^(-1/5:ℝ)
    have hX:0≤X:=by dsimp [X];positivity
    have hY:0≤Y:=by dsimp [Y];positivity
    have hF:|F z|≤A+X+Y:=by
      change |(T z+∑k:Fin 2,partialDeriv k ell z*partialDeriv k v z)+
        (if i then partialDeriv 0 v z/z 0 else 0)+(if j then partialDeriv 1 ell z/z 1 else 0)|≤_
      have h1:=abs_add_le (T z+∑k:Fin 2,partialDeriv k ell z*partialDeriv k v z)
        (if i then partialDeriv 0 v z/z 0 else 0)
      have h2:=abs_add_le ((T z+∑k:Fin 2,partialDeriv k ell z*partialDeriv k v z)+
        (if i then partialDeriv 0 v z/z 0 else 0)) (if j then partialDeriv 1 ell z/z 1 else 0)
      have hx:|if i then partialDeriv 0 v z/z 0 else 0|≤X:=hnormalX z hzC
      have hy:|if j then partialDeriv 1 ell z/z 1 else 0|≤Y:=hnormalY z hzC
      linarith only [h1,h2,hdot z hzC,hx,hy]
    have hX9:X^(9/2:ℝ)=K*|z 0|^(-9/10:ℝ):=by
      dsimp [X,K]
      rw [Real.mul_rpow H.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ←Real.rpow_mul (abs_nonneg _),
        show (-1/5:ℝ)*(9/2)= -9/10 by norm_num]
    have hY9:Y^(9/2:ℝ)=K*|z 1|^(-9/10:ℝ):=by
      dsimp [Y,K]
      rw [Real.mul_rpow H.coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ←Real.rpow_mul (abs_nonneg _),
        show (-1/5:ℝ)*(9/2)= -9/10 by norm_num]
    calc
      _≤(A+X+Y)^(9/2:ℝ):=Real.rpow_le_rpow (abs_nonneg _) hF (by norm_num)
      _≤B*((A+X)^(9/2:ℝ)+Y^(9/2:ℝ)):=
        nonnegative_sum_rpow_bound (p:=9/2) (add_nonneg hA hX) hY (by norm_num)
      _≤B*(B*(A^(9/2:ℝ)+X^(9/2:ℝ))+Y^(9/2:ℝ)):=
        mul_le_mul_of_nonneg_left (add_le_add
          (nonnegative_sum_rpow_bound (p:=9/2) hA hX (by norm_num)) le_rfl) hB
      _=G z:=by rw [hX9,hY9]
  have hcoordX:=HL 0
  have hcoordY:=HL 1
  have hconst:IntegrableOn (fun _:E₂=>A^(9/2:ℝ)) D:=integrableOn_const measure_ball_lt_top.ne
  have hIX:IntegrableOn (fun z:E₂=>K*|z 0|^(-9/10:ℝ)) D:=hcoordX.1.const_mul _
  have hIY:IntegrableOn (fun z:E₂=>K*|z 1|^(-9/10:ℝ)) D:=hcoordY.1.const_mul _
  have hIB:IntegrableOn (fun z:E₂=>B*(A^(9/2:ℝ)+K*|z 0|^(-9/10:ℝ))) D:=
    (hconst.add hIX).const_mul _
  have hGI:IntegrableOn G D:=(hIB.add hIY).const_mul _
  have hGM:(∫z in D,G z)≤N:=by
    unfold G N
    rw [integral_const_mul,integral_add hIB hIY,integral_const_mul,
      integral_add hconst hIX,setIntegral_const,smul_eq_mul,mul_comm (volume.real D),
      integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hcoordX.2 hK)) hB)
      (mul_le_mul_of_nonneg_left hcoordY.2 hK)) hB
  have hg:Continuous (Δ u):=(euclidean_laplacian_smooth hu).continuous
  have hgI:IntegrableOn (fun z=>|Δ u z|^(9/2:ℝ)) D:=
    ((hg.abs.rpow_const (fun _=>Or.inr (by norm_num))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E₂) R)).mono_set ball_subset_closedBall
  have hE:∀ᵐ z ∂volume.restrict D,|Δ u z|^(9/2:ℝ)=|F z|^(9/2:ℝ):=
    hEq.mono (fun z hz=>by rw [hz])
  have hFI:IntegrableOn (fun z=>|F z|^(9/2:ℝ)) D:=hgI.congr hE
  have hFM:(∫z in D,|F z|^(9/2:ℝ))≤N:=by
    have hAE:∀ᵐ z ∂volume.restrict D,|F z|^(9/2:ℝ)≤G z:=
      (ae_restrict_mem measurableSet_ball).mono hsrc
    exact (integral_mono_ae hFI hGI hAE).trans hGM
  refine ⟨hFI,hFM,HC 0 u F hu (fun z hz=>(hM0 z hz).1) hFI hFM ?_⟩
  exact hEq.mono (fun z hz=>by rw [hz])

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
