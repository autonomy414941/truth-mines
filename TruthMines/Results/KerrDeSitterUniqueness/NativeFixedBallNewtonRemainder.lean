/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedBallNewtonWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
import Mathlib.Tactic

/-! # The true harmonic remainder of fixed-ball projected potentials

The local weak equation is an explicit input. Subtracting the three
actual potentials gives a weakly harmonic scalar. The native local
Weyl theorem and continuity identify the original remainder pointwise.
An interior harmonic gradient estimate then bounds its actual Lipschitz
constant, so the derived three-fifths Hölder bound is quantitative.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem FixedBallPotentialEstimate.continuousOn {n:ℕ}{c:Euclidean n}{R α W H:ℝ}
    {K:Euclidean n→Euclidean n→ℝ}(hα:0<α)(hH:0≤H)
    (h:FixedBallPotentialEstimate c R K α W H):
    ContinuousOn (fun x=>∫ y in ball c R,K x y) (ball c (R/2)):=by
  let U:=fun x=>∫ y in ball c R,K x y
  have hh:HolderOnWith (Real.toNNReal H) (Real.toNNReal α) U (ball c (R/2)):=by
    intro x hx y hy
    rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ (Real.toNNReal α).coe_nonneg,
      ←ENNReal.coe_mul,ENNReal.coe_le_coe]
    have Hxy:‖U x-U y‖≤(H:ℝ)*‖x-y‖^α:=by simpa only [Real.norm_eq_abs] using h.2 x hx y hy
    exact_mod_cast (show (nndist (U x) (U y):ℝ)≤((Real.toNNReal H)*(nndist x y)^(Real.toNNReal α:ℝ):ℝ) by
      simpa only [NNReal.coe_mul,NNReal.coe_rpow,coe_nndist,Real.coe_toNNReal _ hH,Real.coe_toNNReal _ hα.le,dist_eq_norm] using Hxy)
  exact hh.continuousOn (Real.toNNReal_pos.mpr hα)

private theorem compact_test_product_integrable {n:ℕ}{U:Set (Euclidean n)}
    (hU:MeasurableSet U){u φ:Euclidean n→ℝ}
    (hu:IntegrableOn u U)(hφ:IsSmoothTestOn U φ):
    Integrable (fun x=>u x*φ x):=by
  have hI:Integrable (U.indicator u):=(integrable_indicator_iff hU).mpr hu
  obtain ⟨M,hM⟩:=hφ.2.1.isCompact.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hb(x:Euclidean n):‖φ x‖≤max M 0:=by
    by_cases hx:x∈tsupport φ
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero];positivity
  apply (hI.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hb)).congr
  filter_upwards with x
  by_cases hx:x∈U
  · rw [indicator_of_mem hx]
  · rw [hφ.eq_zero_of_notMem hx,mul_zero,mul_zero]

private theorem bounded_continuous_ball_integrable {n:ℕ}{u:Euclidean n→ℝ}{c:Euclidean n}{R M:ℝ}
    (hu:ContinuousOn u (ball c R))(hb:∀x∈ball c R,|u x|≤M):IntegrableOn u (ball c R):=by
  let ν:Measure (Euclidean n):=volume.restrict (ball c R)
  have :IsFiniteMeasure ν:=⟨by unfold ν;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_ball_lt_top⟩
  apply (integrable_const (μ:=ν) M).mono' (hu.aestronglyMeasurable measurableSet_ball)
  filter_upwards [ae_restrict_mem measurableSet_ball (μ:=volume)] with x hx
  simpa only [Real.norm_eq_abs] using hb x hx

private theorem rpow_lower_order {b d r:ℝ}(hb:0<b)(hd:0≤d)(_hr:0<r)
    {a:ℝ}(hab:b≤a)(hdr:d≤r):
    d^a≤r^(a-b)*d^b:=by
  by_cases h:d=0
  · subst d;rw [Real.zero_rpow (hb.trans_le hab).ne',Real.zero_rpow hb.ne',mul_zero]
  have hd':0<d:=lt_of_le_of_ne hd (Ne.symm h)
  calc
    d^a=d^(a-b)*d^b:=by rw [←Real.rpow_add hd'];congr 1;ring
    _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd hdr (sub_nonneg.mpr hab)) (Real.rpow_nonneg hd _)

/-- The local quantitative form of the remainder argument. The source
k may be the true inverse-radius scalar k_phys/radius; its L1 input is
explicit. The fixed ball is the same for the three potentials and the
weak compact-test equation. The conclusion uses a smaller genuine ball,
with a radius ratio independent of the data. -/
theorem fixedBall_poisson_divergence_holder {n:ℕ}(hn:3≤n)
    {R M Wg Wk Wf Hg Hk Hf:ℝ}
    (hR:0<R)(hM:0≤M)(hWg:0≤Wg)(hWk:0≤Wk)(hWf:0≤Wf)
    (hHg:0≤Hg)(hHk:0≤Hk)(hHf:0≤Hf):
    ∃H≥0,∀(c:Euclidean n)(w g k:Euclidean n→ℝ)(F:Euclidean n→Euclidean n),
    ContinuousOn w (ball c (R/2))→(∀x∈ball c (R/2),|w x|≤M)→
    IntegrableOn g (ball c R)→IntegrableOn k (ball c R)→
    Measurable F→IntegrableOn F (ball c R)→
    (∀φ,IsSmoothTestOn (ball c (R/2)) φ→
      (∫x,w x*Δ φ x)=(∫y in ball c R,g y*φ y)+(∫y in ball c R,k y*φ y)-
        ∫y in ball c R,fderiv ℝ φ y (F y))→
    FixedBallPotentialEstimate c R (fun x y=>gamma n (x-y)*g y) (2/3) Wg Hg→
    FixedBallPotentialEstimate c R (fun x y=>gamma n (x-y)*k y) (3/5) Wk Hk→
    FixedBallPotentialEstimate c R (fun x y=>fderiv ℝ (gamma n) (x-y) (F y)) (3/5) Wf Hf→
    let Ng:=fun x=>∫y in ball c R,gamma n (x-y)*g y
    let Nk:=fun x=>∫y in ball c R,gamma n (x-y)*k y
    let Nf:=fun x=>∫y in ball c R,fderiv ℝ (gamma n) (x-y) (F y)
    (∃v:Euclidean n→ℝ,ContDiff ℝ ∞ v∧
      EqOn (fun x=>w x-(Ng x+Nk x+Nf x)) v (ball c (R/8))∧
      (∀x∈ball c (R/8),Δ v x=0))∧
    ∀x∈ball c (R/16),∀y∈ball c (R/16),|w x-w y|≤H*‖x-y‖^(3/5:ℝ):=by
  obtain ⟨C,hC,hgrad⟩:=euclidean_local_center_gradient_estimate hn
  let r:=R/8
  let B:=M+Wg+Wk+Wf
  let L:=C*(2*B/(r/4))
  let H:=L*r^(2/5:ℝ)+Hg*r^(1/15:ℝ)+Hk+Hf
  have hr:0<r:=by dsimp[r];positivity
  have hB:0≤B:=by unfold B;positivity
  have hL:0≤L:=by unfold L;positivity
  have hH:0≤H:=by unfold H;positivity
  refine ⟨H,hH,?_⟩
  intro c w g k F hw hwB hg hk hF hFI hPDE hNg hNk hNf
  let U:=ball c (R/2)
  let Ng:=fun x=>∫y in ball c R,gamma n (x-y)*g y
  let Nk:=fun x=>∫y in ball c R,gamma n (x-y)*k y
  let Nf:=fun x=>∫y in ball c R,fderiv ℝ (gamma n) (x-y) (F y)
  let z:=fun x=>w x-(Ng x+Nk x+Nf x)
  have hzc:ContinuousOn z U:=hw.sub (((hNg.continuousOn (by norm_num) hHg).add
    (hNk.continuousOn (by norm_num) hHk)).add (hNf.continuousOn (by norm_num) hHf))
  have hzB(x:Euclidean n)(hx:x∈U):|z x|≤B:=by
    unfold z B
    calc
      _≤|w x|+|Ng x+Nk x+Nf x|:=abs_sub _ _
      _≤|w x|+(|Ng x|+|Nk x|+|Nf x|):=by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _≤M+(Wg+Wk+Wf):=add_le_add (hwB x hx)
        (add_le_add (add_le_add (hNg.1 x hx).2 (hNk.1 x hx).2) (hNf.1 x hx).2)
      _=_:=by ring
  have hwI:IntegrableOn w U:=bounded_continuous_ball_integrable hw hwB
  have hzI:IntegrableOn z U:=bounded_continuous_ball_integrable hzc hzB
  have hzWeak:∀φ,IsSmoothTestOn U φ→(∫x,z x*Δ φ x)=0:=by
    intro φ hφ
    have hφL:=euclidean_laplacian_test hφ
    have hwφ:=compact_test_product_integrable measurableSet_ball hwI hφL
    have hgφ:=fixedBall_gamma_weak hn c R g hg φ hφ.1 hφ.2.1
    have hkφ:=fixedBall_gamma_weak hn c R k hk φ hφ.1 hφ.2.1
    have hFφ:=fixedBall_gamma_divergence_weak hn c R F hF hFI φ hφ.1 hφ.2.1
    change Integrable (fun x=>Ng x*Δ φ x)∧(∫x,Ng x*Δ φ x)=∫y in ball c R,g y*φ y at hgφ
    change Integrable (fun x=>Nk x*Δ φ x)∧(∫x,Nk x*Δ φ x)=∫y in ball c R,k y*φ y at hkφ
    change Integrable (fun x=>Nf x*Δ φ x)∧(∫x,Nf x*Δ φ x)=-∫y in ball c R,fderiv ℝ φ y (F y) at hFφ
    simp only [z,sub_mul,add_mul]
    change (∫x,((fun x=>w x*Δ φ x)-((fun x=>Ng x*Δ φ x)+(fun x=>Nk x*Δ φ x)+(fun x=>Nf x*Δ φ x))) x)=0
    rw [integral_sub' hwφ ((hgφ.1.add hkφ.1).add hFφ.1),
      integral_add' (hgφ.1.add hkφ.1) hFφ.1,integral_add' hgφ.1 hkφ.1,
      hPDE φ hφ,hgφ.2,hkφ.2,hFφ.2]
    ring
  have hU:ball c (4*r)=U:=by unfold r U;congr 1;ring
  obtain ⟨v,hv,hAE,hvLap⟩:=weak_harmonic_local_smooth_representative
    (by omega : 0<n) hr c z (hU.symm ▸ hzI) (by rw [hU];exact hzWeak)
  have hsub:ball c r⊆U:=ball_subset_ball (by unfold r;linarith)
  have hEq:EqOn z v (ball c r):=
    Measure.eqOn_open_of_ae_eq hAE isOpen_ball (hzc.mono hsub) hv.continuous.continuousOn
  have hvB(x:Euclidean n)(hx:x∈ball c r):|v x|≤B:=by rw [←hEq hx];exact hzB x (hsub hx)
  have hDv(x:Euclidean n)(hx:x∈ball c (r/2)):‖fderiv ℝ v x‖≤L:=by
    have hs:ball x (r/4)⊆ball c r:=by
      intro y hy
      exact mem_ball.mpr ((dist_triangle y x c).trans_lt (by linarith [mem_ball.mp hy,mem_ball.mp hx]))
    have hosc(y:Euclidean n)(hy:y∈ball x (r/4)):|v y-v x|≤2*B:=
      (abs_sub _ _).trans (by linarith [hvB y (hs hy),hvB x (ball_subset_ball (by linarith) hx)])
    have hD:=hgrad v x (r/4) (r/2) (by positivity) (by linarith) hv.contDiffOn (2*B)
      (by positivity) hosc
    have hrhs:(∫ y in ball x (r/4),‖y-x‖^((1:ℝ)-n)*|Δ v y|)=0:=by
      trans (∫ _y in ball x (r/4),(0:ℝ))
      · apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        change ‖y-x‖^((1:ℝ)-n)*|Δ v y|=0
        rw [hvLap y (hs hy),abs_zero,mul_zero]
      · simp
    rw [hrhs,add_zero] at hD
    exact hD
  have hLip(x y:Euclidean n)(hx:x∈ball c (r/2))(hy:y∈ball c (r/2)):|v x-v y|≤L*‖x-y‖:=by
    have H:= (convex_ball c (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>hv.differentiable (by simp) x) hDv hy hx
    simpa only [Real.norm_eq_abs] using H
  change (∃v:Euclidean n→ℝ,ContDiff ℝ ∞ v∧EqOn z v (ball c r)∧
    (∀x∈ball c r,Δ v x=0))∧_
  refine ⟨⟨v,hv,hEq,hvLap⟩,?_⟩
  intro x hx y hy
  have hr16:r/2=R/16:=by unfold r;ring
  rw [←hr16] at hx hy
  have hx':x∈ball c r:=ball_subset_ball (by linarith) hx
  have hy':y∈ball c r:=ball_subset_ball (by linarith) hy
  have hxU:=hsub hx'
  have hyU:=hsub hy'
  let d:=‖x-y‖
  have hd:0≤d:=norm_nonneg _
  have hdr:d≤r:=by
    have ht:=dist_triangle x c y
    rw [dist_comm c y,dist_eq_norm x y] at ht
    linarith [mem_ball.mp hx,mem_ball.mp hy]
  have h1:|v x-v y|≤L*r^(2/5:ℝ)*d^(3/5:ℝ):=by
    apply (hLip x y hx hy).trans
    have hE:=rpow_lower_order (a:=1) (b:=3/5) (by norm_num) hd hr (by norm_num) hdr
    rw [Real.rpow_one,show (1:ℝ)-3/5=2/5 by norm_num] at hE
    exact (mul_le_mul_of_nonneg_left hE hL).trans_eq (by ring)
  have h2:|Ng x-Ng y|≤Hg*r^(1/15:ℝ)*d^(3/5:ℝ):=by
    apply (hNg.2 x hxU y hyU).trans
    have hE:=rpow_lower_order (a:=2/3) (b:=3/5) (by norm_num) hd hr (by norm_num) hdr
    rw [show (2/3:ℝ)-3/5=1/15 by norm_num] at hE
    exact (mul_le_mul_of_nonneg_left hE hHg).trans_eq (by ring)
  have hX:w x=v x+Ng x+Nk x+Nf x:=by have Hx:=hEq hx';change w x-(Ng x+Nk x+Nf x)=v x at Hx;linarith
  have hY:w y=v y+Ng y+Nk y+Nf y:=by have Hy:=hEq hy';change w y-(Ng y+Nk y+Nf y)=v y at Hy;linarith
  rw [hX,hY,show v x+Ng x+Nk x+Nf x-(v y+Ng y+Nk y+Nf y)=
    (v x-v y)+(Ng x-Ng y)+(Nk x-Nk y)+(Nf x-Nf y) by ring]
  calc
    _≤|v x-v y|+|Ng x-Ng y|+|Nk x-Nk y|+|Nf x-Nf y|:=by
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _≤(L*r^(2/5:ℝ)*d^(3/5:ℝ))+(Hg*r^(1/15:ℝ)*d^(3/5:ℝ))+
      Hk*d^(3/5:ℝ)+Hf*d^(3/5:ℝ):=
      add_le_add (add_le_add (add_le_add h1 h2) (hNk.2 x hxU y hyU)) (hNf.2 x hxU y hyU)
    _=_:=by unfold H d;ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
