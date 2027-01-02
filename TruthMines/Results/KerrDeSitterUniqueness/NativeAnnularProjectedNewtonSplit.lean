/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnnularNewtonScaledMajorants
import Mathlib.Tactic

/-! # Local annular Newton splitting from genuine projected sources

The source is cut off strictly within the annular ball. The reciprocal
radial coordinate is bounded only on that ball, and the flat moments
and the gradient majorant are restricted to the corresponding disk.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem annular_source_kernel_comparison {n:ℕ}{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (hn:0<n){r:ℝ}(hr:0<r){projection:Euclidean n→Euclidean 2}(hproj:Measurable projection)
    {V:Euclidean 2→ℝ}(hV:Measurable V)(_hV0:∀x,0≤V x)
    {f:Euclidean n→ℝ}{g:Euclidean n→F}{K:Euclidean n→ℝ}
    (hKm:Measurable K)(_hK0:∀x,0≤K x){A:ℝ}(hA:0≤A)
    (hK:∀z, z≠0→‖z‖<r→‖g z‖≤A*K z)
    (c x:Euclidean n)(hx:x∈ball c (r/8))
    (hf:∀y∉ball c (r/4),f y=0)(hfv:∀y,|f y|≤V (projection y))
    (hI:Integrable (fun y=>f y • g (x-y))):
    ENNReal.ofReal ‖euclideanConvolution f g x‖≤
      ENNReal.ofReal A*(∫⁻ y in ball x r,ENNReal.ofReal (K (x-y))*ENNReal.ofReal (V (projection y))):=by
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (fun y=>f y • g (x-y)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall (fun _=>norm_nonneg _)),
    ←lintegral_indicator measurableSet_ball]
  have hm:Measurable ((ball x r).indicator
    (fun y=>ENNReal.ofReal (K (x-y))*ENNReal.ofReal (V (projection y)))):=
    (((hKm.comp (measurable_const.sub measurable_id)).ennreal_ofReal).mul
      (hV.comp hproj).ennreal_ofReal).indicator measurableSet_ball
  rw [←lintegral_const_mul _ hm]
  let : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let : Nontrivial (Euclidean n):=inferInstance
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure (Euclidean n)).ae_ne x] with y hy
  by_cases hyB:y∈ball x r
  · rw [indicator_of_mem hyB,norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    have H:‖x-y‖<r:=by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hyB
    have H1:=hK (x-y) (sub_ne_zero.mpr (Ne.symm hy)) H
    rw [←mul_assoc,←ENNReal.ofReal_mul hA]
    calc
      _≤ENNReal.ofReal (V (projection y))*ENNReal.ofReal (A*K (x-y)):=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hfv y)) (ENNReal.ofReal_le_ofReal H1)
      _=_:=mul_comm _ _
  · have hyc:y∉ball c (r/4):=by
      intro H
      exact hyB (mem_ball.mpr (by linarith [mem_ball.mp H,mem_ball.mp hx,dist_triangle y c x,dist_comm c x]))
    rw [indicator_of_notMem hyB,hf y hyc,zero_smul,norm_zero,ENNReal.ofReal_zero,mul_zero]

theorem projected_annular_smooth_newton_bounds {p:ℕ}(hp:0<p){r:ℝ}(hr:0<r)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection){C:ℝ}(_hC:0≤C)
    (hker:HasFlatLiftKernelBounds projection p C)
    (V:Euclidean 2→ℝ)(hV:Measurable V)(hV0:∀x,0≤V x)
    (c:Euclidean (p+2))(f:Euclidean (p+2)→ℝ)(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)
    (hSupp:∀y∉ball c (r/4),f y=0)(hfv:∀y,|f y|≤V (projection y)):
    let u:=euclideanConvolution f (gamma (p+2))
    ContDiff ℝ ∞ u ∧ (∀x,Δ u x=f x) ∧
      (∀x∈ball c (r/8),ENNReal.ofReal |u x|≤ENNReal.ofReal (valueConstant (p+2)*C)*
        flatNewtonLogConvolution r V (projection x)) ∧
      (∀x∈ball c (r/8),ENNReal.ofReal ‖fderiv ℝ u x‖≤
        ENNReal.ofReal ((euclideanSurfaceMass (p+2))⁻¹*C)*
          flatNewtonInverseConvolution r V (projection x)):=by
  let u:=euclideanConvolution f (gamma (p+2))
  have hn:3≤p+2:=by omega
  have H:=smooth_compact_newton_potential hn f hf hc
  have hS:0<euclideanSurfaceMass (p+2):=euclideanSurfaceMass_pos (by omega)
  have hA:0≤valueConstant (p+2):=abs_nonneg _
  let K0:=fun z:Euclidean (p+2)=>(‖z‖^p)⁻¹
  let K1:=fun z:Euclidean (p+2)=>(‖z‖^(p+1))⁻¹
  have hK0:∀z,0≤K0 z:=fun z=>by dsimp[K0];positivity
  have hK1:∀z,0≤K1 z:=fun z=>by dsimp[K1];positivity
  have hm0:Measurable K0:=(continuous_norm.measurable.pow_const _).inv
  have hm1:Measurable K1:=(continuous_norm.measurable.pow_const _).inv
  have hVal:∀z:Euclidean (p+2),z≠0→‖z‖<r→‖gamma (p+2) z‖≤valueConstant (p+2)*K0 z:=by
    intro z hz _
    rw [Real.norm_eq_abs,gamma_abs,show (2:ℝ)-(p+2:ℕ)=-(p:ℝ) by push_cast;ring,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  have hV1:∀z:Euclidean (p+2),z≠0→‖z‖<r→
    ‖fderiv ℝ (gamma (p+2)) z‖≤(euclideanSurfaceMass (p+2))⁻¹*K1 z:=by
    intro z hz _
    rw [gamma_fderiv_norm hn hz,show (1:ℝ)-(p+2:ℕ)=-((p+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,div_eq_mul_inv]
    exact (mul_comm _ _).le
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro x hx
    have H0:=annular_source_kernel_comparison (by omega) hr hproj hV hV0 hm0 hK0 hA hVal c x hx hSupp hfv (H.2.2.2.1 x)
    have H1:=(hker x r (fun y=>ENNReal.ofReal (V y)) hV.ennreal_ofReal).1
    change ENNReal.ofReal ‖u x‖≤_ at H0
    rw [Real.norm_eq_abs] at H0
    refine H0.trans ?_
    rw [ENNReal.ofReal_mul hA,mul_assoc]
    exact mul_le_mul_of_nonneg_left H1 bot_le
  · intro x hx
    have H0:=annular_source_kernel_comparison (by omega) hr hproj hV hV0 hm1 hK1 (inv_nonneg.mpr hS.le)
      hV1 c x hx hSupp hfv (H.2.2.2.2 x)
    have H1:=(hker x r (fun y=>ENNReal.ofReal (V y)) hV.ennreal_ofReal).2
    rw [H.2.2.1]
    refine H0.trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hS.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left H1 bot_le


/-- A genuine compact smooth source, unchanged on the inner ball. -/
theorem annularNewtonSource_properties {n:ℕ}{projection:Euclidean n→Euclidean 2}
    {r:ℝ}(hr:0<r)(c:Euclidean n)(g:Euclidean n→ℝ)
    (hg:ContDiffOn ℝ ∞ g (ball c (r/4)))
    (V:Euclidean 2→ℝ)(hV0:∀x,0≤V x)
    (hComp:∀x∈ball c (r/4),|g x|≤V (projection x)):
    ∃gExt:Euclidean n→ℝ,ContDiff ℝ ∞ gExt ∧
      EqOn gExt g (closedBall c (3*r/16)) ∧
      let χ:ContDiffBump c:=⟨r/8,3*r/16,by positivity,by linarith⟩
      let f:=fun x=>χ x*gExt x
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∀x∈ball c (r/8),f x=g x) ∧
        (∀x∉ball c (r/4),f x=0) ∧ (∀x,|f x|≤V (projection x)):=by
  obtain ⟨gExt,hgExt,he,_⟩:=exists_smooth_ball_extension
    (r:=3*r/16) (R:=r/4) (by positivity) (by linarith) hg
  let χ:ContDiffBump c:=⟨r/8,3*r/16,by positivity,by linarith⟩
  let f:=fun x=>χ x*gExt x
  have hfs:ContDiff ℝ ∞ f:=χ.contDiff.mul hgExt
  have hfc:HasCompactSupport f:=χ.hasCompactSupport.mul_right
  have hsupp:∀x∉ball c (r/4),f x=0:=by
    intro x hx
    change χ x*gExt x=0
    rw [χ.zero_of_le_dist (by
      change 3*r/16≤dist x c
      have H:r/4≤dist x c:=le_of_not_gt (fun h=>hx (mem_ball.mpr h))
      linarith),zero_mul]
  refine ⟨gExt,hgExt,he,hfs,hfc,?_,hsupp,?_⟩
  · intro x hx
    have hχ:χ x=1:=χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    change χ x*gExt x=g x
    rw [hχ,he (closedBall_subset_closedBall (by linarith : r/8≤3*r/16)
      (ball_subset_closedBall hx)),one_mul]
  · intro x
    by_cases hx:x∈ball c (3*r/16)
    · change |χ x*gExt x|≤V (projection x)
      rw [abs_mul,abs_of_nonneg χ.nonneg,he (ball_subset_closedBall hx)]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans
        (hComp x (ball_subset_ball (by linarith : 3*r/16≤r/4) hx))
    · change |χ x*gExt x|≤V (projection x)
      rw [χ.zero_of_le_dist (by
        exact le_of_not_gt fun h=>hx (mem_ball.mpr h)),zero_mul,abs_zero]
      exact hV0 _

private theorem local_threeHalves_majorant {r M B:ℝ}(hr:0<r)(hr1:r≤1)
    (hM:0≤M)(hB:0≤B)(c:Euclidean 2)(V:Euclidean 2→ℝ)
    (hV:Measurable V)(_hV0:∀z,0≤V z)
    (hVM:(∫⁻ x in ball c (r/4),(ENNReal.ofReal (V x))^(3/2:ℝ))≤ENNReal.ofReal M):
    let D:=ball c (r/4)
    let W:=D.indicator (fun x=>2*max (V x) B)
    flatPotentialMomentThreeHalves W≤ENNReal.ofReal
      ((2:ℝ)^(3/2:ℝ)*(M+B^(3/2:ℝ)*Real.pi)):=by
  dsimp only
  let D:=ball c (r/4)
  let W:=D.indicator (fun x=>2*max (V x) B)
  have hD:MeasurableSet D:=measurableSet_ball
  have hbound:(volume:Measure (Euclidean 2)) D≤ENNReal.ofReal Real.pi:=by
    dsimp[D]
    rw [InnerProductSpace.volume_ball_of_dim_even (k:=1)
      (show Module.finrank ℝ (Euclidean 2)=2*1 by simp)]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    rw [show Module.finrank ℝ (Euclidean 2)=2 by simp,←ENNReal.ofReal_pow (by positivity : 0≤r/4),
      ←ENNReal.ofReal_mul (sq_nonneg (r/4))]
    apply ENNReal.ofReal_le_ofReal
    have H:(r/4)^2≤1:=by nlinarith [sq_nonneg (r/4),mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H Real.pi_pos.le
  have hW:∀x,ENNReal.ofReal (W x)^(3/2:ℝ)=
      D.indicator (fun y=>ENNReal.ofReal (2*max (V y) B)^(3/2:ℝ)) x:=by
    intro x
    by_cases hx:x∈D
    · simp [W,hx]
    · simp [W,hx,ENNReal.zero_rpow_of_pos (by norm_num : 0<(3/2:ℝ))]
  change (∫⁻ x,ENNReal.ofReal (W x)^(3/2:ℝ))≤_
  simp_rw [hW]
  rw [lintegral_indicator hD]
  have hp:0≤(3/2:ℝ):=by norm_num
  have hScale:∀x,ENNReal.ofReal (2*max (V x) B)^(3/2:ℝ)≤
      ENNReal.ofReal ((2:ℝ)^(3/2:ℝ))*
        (ENNReal.ofReal (V x)^(3/2:ℝ)+ENNReal.ofReal B^(3/2:ℝ)):=by
    intro x
    rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.mul_rpow_of_nonneg _ _ hp,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0≤(2:ℝ)) hp]
    apply mul_le_mul_of_nonneg_left _ bot_le
    rcases le_total (V x) B with H|H
    · rw [max_eq_right H]
      exact le_add_self
    · rw [max_eq_left H]
      exact le_self_add
  refine (lintegral_mono hScale).trans ?_
  have hVpow:Measurable (fun x:Euclidean 2=>ENNReal.ofReal (V x)^(3/2:ℝ)):=
    hV.ennreal_ofReal.pow_const _
  have hadd:Measurable (fun x:Euclidean 2=>ENNReal.ofReal (V x)^(3/2:ℝ)+ENNReal.ofReal B^(3/2:ℝ)):=
    hVpow.add measurable_const
  rw [lintegral_const_mul _ hadd,lintegral_add_left hVpow,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have HB:ENNReal.ofReal B^(3/2:ℝ)*(volume:Measure (Euclidean 2)) D≤
      ENNReal.ofReal (B^(3/2:ℝ)*Real.pi):=by
    rw [ENNReal.ofReal_rpow_of_nonneg hB hp,ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
    exact mul_le_mul_of_nonneg_left hbound bot_le
  refine (mul_le_mul_of_nonneg_left (add_le_add hVM HB) bot_le).trans_eq ?_
  rw [←ENNReal.ofReal_add hM (mul_nonneg (Real.rpow_nonneg hB _) Real.pi_pos.le),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) _)]

private theorem local_five_indicator {c:Euclidean 2}{r N:ℝ}
    (h:Euclidean 2→ℝ)
    (hM:(∫⁻ x in ball c (r/4),ENNReal.ofReal (h x)^(5:ℝ))≤ENNReal.ofReal N):
    flatPotentialMomentFive ((ball c (r/4)).indicator h)≤ENNReal.ofReal N:=by
  unfold flatPotentialMomentFive
  have E:∀x,ENNReal.ofReal ((ball c (r/4)).indicator h x)^(5:ℝ)=
      (ball c (r/4)).indicator (fun y=>ENNReal.ofReal (h y)^(5:ℝ)) x:=by
    intro x
    by_cases hx:x∈ball c (r/4)
    · simp [hx]
    · simp [hx,ENNReal.zero_rpow_of_pos (by norm_num : 0<(5:ℝ))]
  simp_rw [E,lintegral_indicator measurableSet_ball]
  exact hM

/-- Actual annular compact Newton source and its local projected L5
gradient majorant. The pointwise bound on the two data is allowed
to depend on the individual fields. No global divided drift is used. -/
theorem projected_annular_cutoff_newton_split_with_center_majorant {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    (hDist:∀x y,dist (projection x) (projection y)≤dist x y)
    {C M N B:ℝ}(hC:0≤C)(hM:0≤M)(hN:0≤N)(hB:0≤B)
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃W≥0,∃K≥0,∀(c:Euclidean (p+2)),
      let r:=‖projection c‖
      let D:=ball (projection c) (r/4)
      (0 < r) → (r ≤ 1) → ∀(Vp h:Euclidean 2→ℝ),Measurable Vp→Measurable h→
      (∀x,0≤Vp x)→(∀x,0≤h x)→
      (∃A≥0,∀x∈D,Vp x≤A∧h x≤A)→
      ((∫⁻ x in D,ENNReal.ofReal (Vp x)^(3/2:ℝ))≤ENNReal.ofReal M) →
      ((∫⁻ x in D,ENNReal.ofReal (h x)^(5:ℝ))≤ENNReal.ofReal N) →
      ∀g:Euclidean (p+2)→ℝ,ContDiffOn ℝ ∞ g (ball c (r/4))→
      (∀x∈ball c (r/4),|g x|≤Vp (projection x)+B+B*h (projection x)/‖projection x‖)→
      ∃f:Euclidean (p+2)→ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∀x∉ball c (r/4),f x=0) ∧ (∀x∈ball c (r/8),f x=g x) ∧
        let w₀:=euclideanConvolution f (gamma (p+2))
        ContDiff ℝ ∞ w₀ ∧ (∀x∈ball c (r/8),Δ w₀ x=g x) ∧
          (∀x∈ball c (r/8),|w₀ x|≤W*r^(3/5:ℝ)) ∧
          (let P:=D.indicator (fun z=>Vp z+B+B*h z/‖z‖)
           let I:=flatNewtonInverseConvolution r P (projection c)
           let b:=(euclideanSurfaceMass (p+2))⁻¹*C
           I≠⊤ ∧ ENNReal.ofReal ‖fderiv ℝ w₀ c‖≤ENNReal.ofReal b*I ∧
             ‖fderiv ℝ w₀ c‖≤b*I.toReal) ∧
          ∃G:Euclidean 2→ℝ,Measurable G ∧ (∀z,0≤G z) ∧ (∀z∉D,G z=0) ∧
            flatPotentialMomentFive G≤ENNReal.ofReal K ∧
            ∀x∈ball c (r/8),‖fderiv ℝ w₀ x‖≤G (projection x):=by
  let M':=(2:ℝ)^(3/2:ℝ)*(M+B^(3/2:ℝ)*Real.pi)
  let B':=4*B/3
  have hM':0≤M':=by dsimp[M'];positivity
  have hB':0≤B':=by dsimp[B'];positivity
  obtain ⟨A,hA,L,hL,hMaj⟩:=annular_scaled_flat_newton_majorants hM' hN hB'
  have hS:0<euclideanSurfaceMass (p+2):=euclideanSurfaceMass_pos (by omega)
  let a:=valueConstant (p+2)*C
  let b:=(euclideanSurfaceMass (p+2))⁻¹*C
  have ha:0≤a:=mul_nonneg (abs_nonneg _) hC
  have hb:0≤b:=by dsimp[b];positivity
  refine ⟨a*A,by positivity,b^5*L,by positivity,?_⟩
  intro c r D hr hr1 Vp h hVp hh hVp0 hh0 hBd hVM hHM g hg hComp
  let V:=D.indicator (fun x=>2*max (Vp x) B)
  let H:=D.indicator h
  have hV:Measurable V:=(measurable_const.mul (hVp.max measurable_const)).indicator measurableSet_ball
  have hH:Measurable H:=hh.indicator measurableSet_ball
  have hV0:∀x,0≤V x:=fun x=>Set.indicator_nonneg (fun y hy=>mul_nonneg (by norm_num)
    (le_trans (hVp0 y) (le_max_left _ _))) x
  have hH0:∀x,0≤H x:=fun x=>Set.indicator_nonneg (fun y hy=>hh0 y) x
  have hBound:∃Q≥0,∀x,V x≤Q∧H x≤Q:=by
    obtain ⟨J,hJ,hBd⟩:=hBd
    refine ⟨2*max J B+J,by positivity,?_⟩
    intro x
    by_cases hx:x∈D
    · rw [show V x=2*max (Vp x) B from indicator_of_mem hx _,
        show H x=h x from indicator_of_mem hx _]
      have hL:2*max (Vp x) B≤2*max J B:=
        mul_le_mul_of_nonneg_left (max_le_max_right B (hBd x hx).1) (by norm_num)
      have hN:0≤2*max J B:=by positivity
      exact ⟨by linarith only [hL,hJ],(hBd x hx).2.trans (by linarith only [hN])⟩
    · simp only [V,H,indicator_of_notMem hx];constructor <;> positivity
  have hV3:flatPotentialMomentThreeHalves V≤ENNReal.ofReal M':=
    local_threeHalves_majorant hr hr1 hM hB (projection c) Vp hVp hVp0 hVM
  have hH5:flatPotentialMomentFive H≤ENNReal.ofReal N:=local_five_indicator h hHM
  let F:=fun x=>V x+(B'/r)*H x
  have hF:Measurable F:=hV.add (hH.const_mul _)
  have hF0:∀x,0≤F x:=fun x=>add_nonneg (hV0 x) (mul_nonneg (div_nonneg hB' hr.le) (hH0 x))
  have hMap:∀x∈ball c (r/4),projection x∈D:=fun x hx=>
    mem_ball.mpr ((hDist x c).trans_lt (mem_ball.mp hx))
  have hNorm:∀z∈D,3*r/4≤‖z‖:=by
    intro z hz
    have hd:dist z (projection c)<r/4:=mem_ball.mp hz
    have Ht:=norm_sub_norm_le (projection c) z
    rw [←dist_eq_norm,dist_comm] at Ht
    change r-‖z‖≤_ at Ht
    linarith
  let P:=D.indicator (fun z=>Vp z+B+B*h z/‖z‖)
  have hP:Measurable P:=((hVp.add measurable_const).add
    ((hh.const_mul B).div continuous_norm.measurable)).indicator measurableSet_ball
  have hP0:∀z,0≤P z:=fun z=>Set.indicator_nonneg (fun y _=>add_nonneg
    (add_nonneg (hVp0 y) hB) (div_nonneg (mul_nonneg hB (hh0 y)) (norm_nonneg y))) z
  have hPBound:∃J≥0,∀z,P z≤J:=by
    obtain ⟨J,hJ,hJb⟩:=hBd
    refine ⟨J+B+B*J/(3*r/4),by positivity,fun z=>?_⟩
    by_cases hz:z∈D
    · rw [show P z=Vp z+B+B*h z/‖z‖ from indicator_of_mem hz _]
      have E₁:B*h z/‖z‖≤B*h z/(3*r/4):=
        div_le_div_of_nonneg_left (mul_nonneg hB (hh0 z)) (by positivity) (hNorm z hz)
      have E₂:B*h z/(3*r/4)≤B*J/(3*r/4):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hJb z hz).2 hB) (by positivity)
      linarith only [(hJb z hz).1,E₁,E₂]
    · rw [show P z=0 from indicator_of_notMem hz _];positivity
  have hPCap:∀x∈ball c (r/4),|g x|≤P (projection x):=by
    intro x hx
    rw [show P (projection x)=Vp (projection x)+B+B*h (projection x)/‖projection x‖
      from indicator_of_mem (hMap x hx) _]
    exact hComp x hx
  have hPF:∀z,P z≤F z:=by
    intro z
    by_cases hz:z∈D
    · rw [show P z=Vp z+B+B*h z/‖z‖ from indicator_of_mem hz _]
      change _≤V z+(B'/r)*H z
      rw [show V z=2*max (Vp z) B from indicator_of_mem hz _,
        show H z=h z from indicator_of_mem hz _]
      have E:B*h z/‖z‖≤(B'/r)*h z:=by
        calc
          _≤B*h z/(3*r/4):=
            div_le_div_of_nonneg_left (mul_nonneg hB (hh0 _)) (by positivity) (hNorm z hz)
          _=_:=by dsimp[B'];field_simp [hr.ne']
      have E':Vp z+B≤2*max (Vp z) B:=by
        linarith [le_max_left (Vp z) B,le_max_right (Vp z) B]
      linarith only [E,E']
    · rw [show P z=0 from indicator_of_notMem hz _]
      exact hF0 z
  obtain ⟨gExt,hgExt,he,hfs,hfc,hfEq,hSupp,hfvP⟩:=
    annularNewtonSource_properties hr c g hg P hP0 hPCap
  let χ:ContDiffBump c:=⟨r/8,3*r/16,by positivity,by linarith⟩
  let f:=fun x=>χ x*gExt x
  have hfv:∀x,|f x|≤F (projection x):=fun x=>(hfvP x).trans (hPF _)
  obtain ⟨hValue,hGm,hG0,hGConv,hG5⟩:=hMaj r hr hr1 V H hV hH hV0 hH0 hBound hV3 hH5
  have Hnew:=projected_annular_smooth_newton_bounds hp hr hproj hC hker F hF hF0 c f hfs hfc hSupp hfv
  have Hp:=projected_annular_smooth_newton_bounds hp hr hproj hC hker P hP hP0 c f hfs hfc hSupp hfvP
  have hc: c∈ball c (r/8):=mem_ball_self (by positivity)
  let I:=flatNewtonInverseConvolution r P (projection c)
  have hIf:I≠⊤:=flatNewtonInverseConvolution_ne_top hr P hP hPBound _
  have hI:ENNReal.ofReal ‖fderiv ℝ (euclideanConvolution f (gamma (p+2))) c‖≤
    ENNReal.ofReal b*I:=Hp.2.2.2 c hc
  have hIreal:‖fderiv ℝ (euclideanConvolution f (gamma (p+2))) c‖≤b*I.toReal:=by
    have E:=hI
    rw [←ENNReal.ofReal_toReal hIf,←ENNReal.ofReal_mul hb] at E
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb ENNReal.toReal_nonneg)).1 E
  let G:=D.indicator (fun z=>b*flatNewtonInverseMajorant r F z)
  have hG:Measurable G:=(hGm.const_mul b).indicator measurableSet_ball
  have hGpos:∀z,0≤G z:=fun z=>Set.indicator_nonneg (fun y hy=>mul_nonneg hb (hG0 y)) z
  refine ⟨f,hfs,hfc,hSupp,hfEq,Hnew.1,?_,?_,⟨hIf,hI,hIreal⟩,G,hG,hGpos,?_,?_,?_⟩
  · intro x hx
    exact (Hnew.2.1 x).trans (hfEq x hx)
  · intro x hx
    have E:ENNReal.ofReal |euclideanConvolution f (gamma (p+2)) x|≤
        ENNReal.ofReal a*ENNReal.ofReal (A*r^(3/5:ℝ)):=
      (Hnew.2.2.1 x hx).trans (mul_le_mul_of_nonneg_left (hValue _) bot_le)
    rw [←ENNReal.ofReal_mul ha] at E
    rw [mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 E
  · intro z hz
    exact indicator_of_notMem hz _
  · refine le_trans ?_ (flatPotentialMomentFive_scale hGm hb hL hG5)
    unfold flatPotentialMomentFive
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (G z)^(5:ℝ)≤ENNReal.ofReal (b*flatNewtonInverseMajorant r F z)^(5:ℝ)
    by_cases hz:z∈D
    · rw [show G z=b*flatNewtonInverseMajorant r F z from indicator_of_mem hz _]
    · rw [show G z=0 from indicator_of_notMem hz _,ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : 0<(5:ℝ))]
      exact bot_le
  · intro x hx
    have hDx:=hMap x (ball_subset_ball (by linarith : r/8≤r/4) hx)
    rw [show G (projection x)=b*flatNewtonInverseMajorant r F (projection x) from indicator_of_mem hDx _]
    have E:=Hnew.2.2.2 x hx
    rw [hGConv,←ENNReal.ofReal_mul hb] at E
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (hG0 _))).1 E

/-- The earlier local Newton split, retaining its original public type. -/
theorem projected_annular_cutoff_newton_split {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    (hDist:∀x y,dist (projection x) (projection y)≤dist x y)
    {C M N B:ℝ}(hC:0≤C)(hM:0≤M)(hN:0≤N)(hB:0≤B)
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃W≥0,∃K≥0,∀(c:Euclidean (p+2)),
      let r:=‖projection c‖
      let D:=ball (projection c) (r/4)
      (0 < r) → (r ≤ 1) → ∀(Vp h:Euclidean 2→ℝ),Measurable Vp→Measurable h→
      (∀x,0≤Vp x)→(∀x,0≤h x)→
      (∃A≥0,∀x∈D,Vp x≤A∧h x≤A)→
      ((∫⁻ x in D,ENNReal.ofReal (Vp x)^(3/2:ℝ))≤ENNReal.ofReal M) →
      ((∫⁻ x in D,ENNReal.ofReal (h x)^(5:ℝ))≤ENNReal.ofReal N) →
      ∀g:Euclidean (p+2)→ℝ,ContDiffOn ℝ ∞ g (ball c (r/4))→
      (∀x∈ball c (r/4),|g x|≤Vp (projection x)+B+B*h (projection x)/‖projection x‖)→
      ∃f:Euclidean (p+2)→ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∀x∉ball c (r/4),f x=0) ∧ (∀x∈ball c (r/8),f x=g x) ∧
        let w₀:=euclideanConvolution f (gamma (p+2))
        ContDiff ℝ ∞ w₀ ∧ (∀x∈ball c (r/8),Δ w₀ x=g x) ∧
          (∀x∈ball c (r/8),|w₀ x|≤W*r^(3/5:ℝ)) ∧
          ∃G:Euclidean 2→ℝ,Measurable G ∧ (∀z,0≤G z) ∧ (∀z∉D,G z=0) ∧
            flatPotentialMomentFive G≤ENNReal.ofReal K ∧
            ∀x∈ball c (r/8),‖fderiv ℝ w₀ x‖≤G (projection x):=by
  obtain ⟨W,hW,K,hK,H⟩:=projected_annular_cutoff_newton_split_with_center_majorant
    hp hproj hDist hC hM hN hB hker
  refine ⟨W,hW,K,hK,?_⟩
  intro c r D hr hr1 Vp h hVp hh hVp0 hh0 hBd hVM hHM g hg hComp
  obtain ⟨f,hfs,hfc,hSupp,hfEq,hw,hΔ,hValue,_,hGrad⟩:=
    H c hr hr1 Vp h hVp hh hVp0 hh0 hBd hVM hHM g hg hComp
  exact ⟨f,hfs,hfc,hSupp,hfEq,hw,hΔ,hValue,hGrad⟩

/-- Actual truncated flat inverse convolution is monotone in its
radius and in the nonnegative source majorant. -/
theorem flatNewtonInverseConvolution_le_of_radius_source {r R:ℝ}(hrR:r≤R)
    (V W:Euclidean 2→ℝ)(hVW:∀z,V z≤W z)(x:Euclidean 2):
    flatNewtonInverseConvolution r V x≤flatNewtonInverseConvolution R W x:=by
  unfold flatNewtonInverseConvolution positiveEuclideanConvolution
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (V y)*ENNReal.ofReal (radialPower (Ioo 0 r) (-1) (x-y))≤
    ENNReal.ofReal (W y)*ENNReal.ofReal (radialPower (Ioo 0 R) (-1) (x-y))
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hVW y))
  apply ENNReal.ofReal_le_ofReal
  unfold radialPower
  by_cases hy:‖x-y‖∈Ioo (0:ℝ) r
  · rw [indicator_of_mem hy,indicator_of_mem (show ‖x-y‖∈Ioo (0:ℝ) R from
      ⟨hy.1,hy.2.trans_le hrR⟩)]
  · rw [indicator_of_notMem hy]
    exact indicator_nonneg (fun t ht=>Real.rpow_nonneg ht.1.le _) _

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
