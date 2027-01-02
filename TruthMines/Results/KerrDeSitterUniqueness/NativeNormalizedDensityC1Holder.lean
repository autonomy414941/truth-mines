/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import Mathlib.Tactic

/-! # Quantitative normalized density estimate with bounded potential

With a true two-sided normalized Harnack interval, a bounded potential
gives the ordinary L48 source of the actual smooth normalized equation.
The verified linear-drift estimate with zero drift gives a common
C1,7/8 bound in dimensions 4 and 6. The logarithmic gradient estimate
uses only the positive normalized lower bound. No conformal ceiling
is obtained here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ENNReal NNReal Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def densityNormalizedAt {n:ℕ}(q:Euclidean n→ℝ)(c:Euclidean n)(z:Euclidean n):ℝ:=
  q z/q c

structure NormalizedDensityC1Data {n:ℕ}(u:Euclidean n→ℝ)(c:Euclidean n)(r K:ℝ)
    (C L:ℝ≥0):Prop where
  positive_range:∀z∈closedBall c r,K⁻¹≤u z∧u z≤K
  value_gradient:∀z∈closedBall c r,|u z|≤C∧‖fderiv ℝ u z‖≤C
  derivative_holder:HolderOnWith C (7/8:ℝ≥0) (fderiv ℝ u) (closedBall c r)
  log_value_gradient:∀z∈closedBall c r,|Real.log (u z)|≤L∧
    ‖fderiv ℝ (fun x=>Real.log (u x)) z‖≤L
  log_derivative_holder:HolderOnWith L (7/8:ℝ≥0) (fderiv ℝ (fun x=>Real.log (u x))) (closedBall c r)

structure NormalizedDensityC1DataAt {n:ℕ}(u:Euclidean n→ℝ)(c:Euclidean n)(r K:ℝ)
    (C L α:ℝ≥0):Prop where
  positive_range:∀z∈closedBall c r,K⁻¹≤u z∧u z≤K
  value_gradient:∀z∈closedBall c r,|u z|≤C∧‖fderiv ℝ u z‖≤C
  derivative_holder:HolderOnWith C α (fderiv ℝ u) (closedBall c r)
  log_value_gradient:∀z∈closedBall c r,|Real.log (u z)|≤L∧
    ‖fderiv ℝ (fun x=>Real.log (u x)) z‖≤L
  log_derivative_holder:HolderOnWith L α (fderiv ℝ (fun x=>Real.log (u x))) (closedBall c r)

theorem NormalizedDensityC1Data.ofAt {n:ℕ}{u:Euclidean n→ℝ}{c:Euclidean n}{r K:ℝ}{C L:ℝ≥0}
    (H:NormalizedDensityC1DataAt u c r K C L (7/8)):
    NormalizedDensityC1Data u c r K C L:=
  ⟨H.positive_range,H.value_gradient,H.derivative_holder,H.log_value_gradient,H.log_derivative_holder⟩

theorem NormalizedDensityC1Data.toAt {n:ℕ}{u:Euclidean n→ℝ}{c:Euclidean n}{r K:ℝ}{C L:ℝ≥0}
    (H:NormalizedDensityC1Data u c r K C L):
    NormalizedDensityC1DataAt u c r K C L (7/8):=
  ⟨H.positive_range,H.value_gradient,H.derivative_holder,H.log_value_gradient,H.log_derivative_holder⟩

private theorem smallBall_diam_one {n:ℕ}{c:Euclidean n}{r:ℝ}(hr:r≤1/2)
    {x y:Euclidean n}(hx:x∈closedBall c r)(hy:y∈closedBall c r):dist x y≤1:=by
  have H:=dist_triangle x c y
  rw [dist_comm c y] at H
  linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]

private theorem holder_of_dist {X Y:Type*}[PseudoMetricSpace X][PseudoMetricSpace Y]
    {C α:ℝ≥0}{D:Set X}{f:X→Y}
    (h:∀x∈D,∀y∈D,dist (f x) (f y)≤(C:ℝ)*dist x y^(α:ℝ)):
    HolderOnWith C α f D:=by
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  exact_mod_cast h x hx y hy

private theorem local_positive_log_Holder {n:ℕ}{r m M:ℝ}{α:ℝ≥0}(hα0:0<α)(hα:α≤1)
    (hr:r≤1/2)(hm:0<m)(_hM:m≤M)(C:ℝ≥0):
    ∃L:ℝ≥0,∀c:Euclidean n,∀u:Euclidean n→ℝ,ContDiff ℝ ∞ u→
      (∀z∈closedBall c r,m≤u z∧u z≤M∧‖fderiv ℝ u z‖≤C)→
      HolderOnWith C α (fderiv ℝ u) (closedBall c r)→
      (∀z∈closedBall c r,|Real.log (u z)|≤L∧
        ‖fderiv ℝ (fun x=>Real.log (u x)) z‖≤L)∧
      HolderOnWith L α (fderiv ℝ (fun x=>Real.log (u x))) (closedBall c r):=by
  let B:ℝ:= (C:ℝ)/m+(C:ℝ)^2/m^2
  have hB:0≤B:=by dsimp[B];positivity
  let L:ℝ≥0:=⟨max (max |Real.log m| |Real.log M|) B,
    hB.trans (le_max_right _ _)⟩
  refine ⟨L,?_⟩
  intro c u hu hb hh
  let D:=closedBall c r
  have hL:B≤(L:ℝ):=le_max_right _ _
  have hpos(z:Euclidean n)(hz:z∈D):0<u z:=hm.trans_le (hb z hz).1
  have hD(z:Euclidean n)(hz:z∈D):
      fderiv ℝ (fun x=>Real.log (u x)) z=(u z)⁻¹ • fderiv ℝ u z:=
    ((hu.differentiable (by simp) z).hasFDerivAt.log (hpos z hz).ne').fderiv
  have hInv(z:Euclidean n)(hz:z∈D):(u z)⁻¹≤m⁻¹:=by
    simpa only [one_div] using one_div_le_one_div_of_le hm (hb z hz).1
  refine ⟨?_,?_⟩
  · intro z hz
    have H:=hb z hz
    have h1:=Real.log_le_log hm H.1
    have h2:=Real.log_le_log (hpos z hz) H.2.1
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
    · have H:|Real.log m|≤(L:ℝ):=(le_max_left _ _).trans (le_max_left _ _)
      exact (neg_le_neg H).trans ((neg_abs_le _).trans h1)
    · have H:|Real.log M|≤(L:ℝ):=(le_max_right _ _).trans (le_max_left _ _)
      exact h2.trans ((le_abs_self _).trans H)
    · rw [hD z hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos z hz).le)]
      calc
        _≤m⁻¹*(C:ℝ):=mul_le_mul (hInv z hz) H.2.2 (norm_nonneg _) (inv_nonneg.mpr hm.le)
        _≤B:=by
          dsimp[B]
          rw [show m⁻¹*(C:ℝ)=(C:ℝ)/m by ring]
          exact le_add_of_nonneg_right (by positivity)
        _≤L:=hL
  · apply holder_of_dist
    intro x hx y hy
    have hxB:=hb x hx
    have hyB:=hb y hy
    have hxp:=hpos x hx
    have hyp:=hpos y hy
    have Hdg:‖fderiv ℝ u x-fderiv ℝ u y‖≤(C:ℝ)*dist x y^(α:ℝ):=by
      have J:=hh.dist_le hx hy
      rw [dist_eq_norm] at J
      exact J
    have hLip:|u x-u y|≤(C:ℝ)*dist x y:=by
      simpa only [Real.norm_eq_abs,dist_eq_norm] using
        (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
          (fun z _=>hu.differentiable (by simp) z) (fun z hz=>(hb z hz).2.2) hy hx
    have hProd:m*m≤u x*u y:=mul_le_mul hxB.1 hyB.1 hm.le hxp.le
    have hInvDiff:|(u x)⁻¹-(u y)⁻¹|≤((C:ℝ)/m^2)*dist x y:=by
      have E:(u x)⁻¹-(u y)⁻¹=(u y-u x)/(u x*u y):=by field_simp [hxp.ne',hyp.ne']
      rw [E,abs_div,abs_of_pos (mul_pos hxp hyp),abs_sub_comm]
      calc
        _≤((C:ℝ)*dist x y)/(u x*u y):=div_le_div_of_nonneg_right hLip (mul_nonneg hxp.le hyp.le)
        _≤((C:ℝ)*dist x y)/(m*m):=div_le_div_of_nonneg_left (by positivity) (mul_pos hm hm) hProd
        _=_:=by ring
    have hd1:=smallBall_diam_one hr hx hy
    have hd:dist x y≤(dist x y)^(α:ℝ):=by
      by_cases h:x=y
      · subst y;simp [Real.zero_rpow (show (α:ℝ)≠0 by exact_mod_cast hα0.ne')]
      · calc
          dist x y=(dist x y)^(1:ℝ):=(Real.rpow_one _).symm
          _≤_:=Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) hd1 (by exact_mod_cast hα)
    change dist (fderiv ℝ (fun z=>Real.log (u z)) x) (fderiv ℝ (fun z=>Real.log (u z)) y)≤
      (L:ℝ)*dist x y^(α:ℝ)
    rw [dist_eq_norm,hD x hx,hD y hy,
      show (u x)⁻¹ • fderiv ℝ u x-(u y)⁻¹ • fderiv ℝ u y=
        (u x)⁻¹ • (fderiv ℝ u x-fderiv ℝ u y)+((u x)⁻¹-(u y)⁻¹) • fderiv ℝ u y by ext w;simp;ring]
    have hA:‖(u x)⁻¹ • (fderiv ℝ u x-fderiv ℝ u y)‖≤m⁻¹*((C:ℝ)*dist x y^(α:ℝ)):=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxp.le)]
      exact mul_le_mul (hInv x hx) Hdg (norm_nonneg _) (inv_nonneg.mpr hm.le)
    have hB':‖((u x)⁻¹-(u y)⁻¹) • fderiv ℝ u y‖≤((C:ℝ)/m^2*dist x y)*(C:ℝ):=by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hInvDiff hyB.2.2 (norm_nonneg _) (by positivity)
    have H:‖(u x)⁻¹ • (fderiv ℝ u x-fderiv ℝ u y)+((u x)⁻¹-(u y)⁻¹) • fderiv ℝ u y‖≤
        B*dist x y^(α:ℝ):=by
      calc
        _≤_:=norm_add_le _ _
        _≤m⁻¹*((C:ℝ)*dist x y^(α:ℝ))+((C:ℝ)/m^2*dist x y)*(C:ℝ):=add_le_add hA hB'
        _≤m⁻¹*((C:ℝ)*dist x y^(α:ℝ))+((C:ℝ)/m^2*dist x y^(α:ℝ))*(C:ℝ):=by
          gcongr
        _=_:=by dsimp[B];ring
    have H':B*dist x y^(α:ℝ)≤(L:ℝ)*dist x y^(α:ℝ):=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg dist_nonneg _)
    exact H.trans H'

/-- The normalized equation has a uniform Lp source bound. The
larger-ball input, and not an assumed derivative estimate, yields
the actual smaller-ball density and logarithmic Hölder bounds. -/
theorem normalizedDensity_C1_of_bounded_potential_at {n:ℕ}(hn:3≤n)
    {p p':ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate p')
    {α:ℝ≥0}(hα0:0<α)(hα1:α≤1)(hα:α≤Real.toNNReal (1-(n:ℝ)/p))
    {R K U:ℝ}(hR:0<R)(hR1:R≤1)(hK:1≤K)(hU:0≤U):
    ∃C L:ℝ≥0,∀(c:Euclidean n)(q Q:Euclidean n→ℝ),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ Q→0<q c→
      (∀z∈closedBall c R,q c/K≤q z∧q z≤K*q c)→
      (∀z∈ball c R,0≤Q z∧Q z≤U∧Δ q z= -Q z*q z)→
      NormalizedDensityC1DataAt (densityNormalizedAt q c) c (R/32) K C L α:=by
  have hK0:0<K:=lt_of_lt_of_le zero_lt_one hK
  let P:ℝ:=(U*K)^p*volume.real (ball (0:Euclidean n) R)
  have hP:0≤P:=by dsimp[P];positivity
  have hp0:0<p:=hpq.pos
  obtain ⟨C,HC⟩:=euclidean_linearDrift_C1_holder_bound hn hp hpq hR hK0.le (B:=0) (by norm_num) hP
  have hm:0<K⁻¹:=inv_pos.mpr hK0
  have hmK:K⁻¹≤K:=(inv_le_one_of_one_le₀ hK).trans hK
  obtain ⟨L,HL⟩:=local_positive_log_Holder (n:=n) (r:=R/32) hα0 hα1 (by linarith) hm hmK C
  refine ⟨C,L,?_⟩
  intro c q Q hqs hQs hc hcmp hEq
  let u:=densityNormalizedAt q c
  let f:=fun z=> -Q z*u z
  have hs:ContDiff ℝ ∞ u:=hqs.div_const _
  have hf:ContDiff ℝ ∞ f:=hQs.neg.mul hs
  have hB:∀z∈closedBall c R,K⁻¹≤u z∧u z≤K:=by
    intro z hz
    have H:=hcmp z hz
    refine ⟨(le_div_iff₀ hc).2 ?_,(div_le_iff₀ hc).2 H.2⟩
    rw [show K⁻¹*q c=q c/K by ring]
    exact H.1
  have hval:∀z∈closedBall c R,|u z|≤K:=fun z hz=>by
    rw [abs_of_nonneg (hm.le.trans (hB z hz).1)];exact (hB z hz).2
  have hF:∀z∈ball c R,|f z|≤U*K:=by
    intro z hz
    have H:=hEq z hz
    have hh:=hB z (ball_subset_closedBall hz)
    dsimp[f]
    rw [abs_mul,abs_neg,abs_of_nonneg H.1,abs_of_nonneg (hm.le.trans hh.1)]
    exact mul_le_mul H.2.1 hh.2 (hm.le.trans hh.1) hU
  have hmem:MemLp f (ENNReal.ofReal p) (volume.restrict (ball c R)):=by
    let :IsFiniteMeasure (volume.restrict (ball c R)):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact MemLp.of_bound hf.continuous.aestronglyMeasurable (U*K) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      simpa only [Real.norm_eq_abs] using hF z hz)
  have hI:IntegrableOn (fun z=>|f z|^p) (ball c R):=by
    apply (hf.continuous.abs.rpow_const (fun _=>Or.inr hp0.le)).continuousOn.integrableOn_compact
      (isCompact_closedBall c R) |>.mono_set ball_subset_closedBall
  have hPM:(∫z in ball c R,|f z|^p)≤P:=by
    have H:=setIntegral_mono_on hI (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
      (fun z hz=>Real.rpow_le_rpow (abs_nonneg _) (hF z hz) hp0.le)
    exact H.trans_eq (by rw [setIntegral_const,smul_eq_mul,euclidean_ball_volume_center];unfold P;ring)
  have hLap:∀z∈ball c R,Δ u z=f z:=by
    intro z hz
    have E:u=(q c)⁻¹ • q:=by funext x;unfold u densityNormalizedAt;simp [div_eq_mul_inv,mul_comm]
    rw [E,InnerProductSpace.laplacian_smul _ (hqs.contDiffAt.of_le (by simp)),(hEq z hz).2.2]
    simp only [smul_eq_mul]
    unfold f u densityNormalizedAt
    ring
  obtain ⟨hC,hH⟩:=HC c u f hs hval hmem hPM (fun z hz=>by rw [hLap z hz,zero_mul,zero_add])
  have hHd:∀x∈closedBall c (R/32),∀y∈closedBall c (R/32),edist x y≤(1:ℝ≥0):=by
    intro x hx y hy
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal (smallBall_diam_one (by linarith) hx hy)).trans_eq (by norm_num)
  have H7:HolderOnWith C α (fderiv ℝ u) (closedBall c (R/32)):=by
    simpa using hH.of_le hHd hα
  have Hsub:closedBall c (R/32)⊆closedBall c R:=closedBall_subset_closedBall (by linarith)
  have hBsmall:∀z∈closedBall c (R/32),K⁻¹≤u z∧u z≤K∧‖fderiv ℝ u z‖≤C:=
    fun z hz=>⟨(hB z (Hsub hz)).1,(hB z (Hsub hz)).2,(hC z hz).2⟩
  exact ⟨fun z hz=>hB z (Hsub hz),hC,H7,(HL c u hs hBsmall H7).1,(HL c u hs hBsmall H7).2⟩

theorem normalizedDensity_C1_of_bounded_potential {n:ℕ}(hn:3≤n)(hn6:n≤6)
    {R K U:ℝ}(hR:0<R)(hR1:R≤1)(hK:1≤K)(hU:0≤U):
    ∃C L:ℝ≥0,∀(c:Euclidean n)(q Q:Euclidean n→ℝ),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ Q→0<q c→
      (∀z∈closedBall c R,q c/K≤q z∧q z≤K*q c)→
      (∀z∈ball c R,0≤Q z∧Q z≤U∧Δ q z= -Q z*q z)→
      NormalizedDensityC1Data (densityNormalizedAt q c) c (R/32) K C L:=by
  have hp:(n:ℝ)<48:=by
    have H:(n:ℝ)≤6:=by exact_mod_cast hn6
    linarith
  have hα:(7/8:ℝ≥0)≤Real.toNNReal (1-(n:ℝ)/48):=by
    rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by linarith : 0≤1-(n:ℝ)/48)]
    have H:(n:ℝ)≤6:=by exact_mod_cast hn6
    norm_num
    linarith
  obtain ⟨C,L,H⟩:=normalizedDensity_C1_of_bounded_potential_at hn hp
    (Real.holderConjugate_iff.mpr (by norm_num) : (48:ℝ).HolderConjugate (48/47))
    (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num) hα hR hR1 hK hU
  exact ⟨C,L,fun c q Q hq hQ hc hcmp he=>NormalizedDensityC1Data.ofAt (H c q Q hq hQ hc hcmp he)⟩

/-- The derivative of the logarithm is unchanged by a positive
constant normalization, at every actual positive point. -/
theorem densityNormalizedAt_log_derivative {n:ℕ}{q:Euclidean n→ℝ}{c z:Euclidean n}
    (hs:DifferentiableAt ℝ q z)(hc:0<q c)(hz:0<q z):
    fderiv ℝ (fun x=>Real.log (densityNormalizedAt q c x)) z=
      fderiv ℝ (fun x=>Real.log (q x)) z:=by
  have hq:∀ᶠ x in 𝓝 z,0<q x:=hs.continuousAt.eventually (lt_mem_nhds hz)
  have H:(fun x=>Real.log (densityNormalizedAt q c x))=ᶠ[𝓝 z]
      fun x=>Real.log (q x)-Real.log (q c):=by
    filter_upwards [hq] with x hx
    exact Real.log_div hx.ne' hc.ne'
  rw [H.fderiv_eq]
  exact (((hs.hasFDerivAt.log hz.ne').sub_const (Real.log (q c))).fderiv).trans
    (hs.hasFDerivAt.log hz.ne').fderiv.symm

private theorem section_derivative_holder {n k:ℕ}
    (s:Euclidean k→L[ℝ]Euclidean n)(hs:‖s‖≤1)(hiso:∀x,‖s x‖=‖x‖)
    {u:Euclidean n→ℝ}{c:Euclidean k}{r:ℝ}{C α:ℝ≥0}
    (hu:∀z∈closedBall (s c) r,DifferentiableAt ℝ u z)
    (hH:HolderOnWith C α (fderiv ℝ u) (closedBall (s c) r)):
    HolderOnWith C α (fderiv ℝ (u∘s)) (closedBall c r):=by
  have hsec:MapsTo s (closedBall c r) (closedBall (s c) r):=by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,←map_sub,hiso]
    simpa only [mem_closedBall,dist_eq_norm] using hz
  have hD(z:Euclidean k)(hz:z∈closedBall c r):
      fderiv ℝ (u∘s) z=(fderiv ℝ u (s z)).comp s:=
    ((hu _ (hsec hz)).hasFDerivAt.comp z s.hasFDerivAt).fderiv
  apply holder_of_dist
  intro x hx y hy
  have H:=hH.dist_le (hsec hx) (hsec hy)
  rw [dist_eq_norm (fderiv ℝ u (s x)) (fderiv ℝ u (s y)),dist_eq_norm (s x) (s y),←map_sub,hiso] at H
  rw [dist_eq_norm,hD x hx,hD y hy,
    show (fderiv ℝ u (s x)).comp s-(fderiv ℝ u (s y)).comp s=
      (fderiv ℝ u (s x)-fderiv ℝ u (s y)).comp s by ext z;rfl]
  calc
    _≤‖fderiv ℝ u (s x)-fderiv ℝ u (s y)‖*‖s‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖fderiv ℝ u (s x)-fderiv ℝ u (s y)‖:=mul_le_of_le_one_right (norm_nonneg _) hs
    _≤_:=by simpa only [dist_eq_norm] using H

/-- The actual signed meridian inherits the same bounds through
the literal isometric linear section, without choosing a new
representative of either the density or its derivative. -/
theorem NormalizedDensityC1DataAt.comp_section {n k:ℕ}
    (s:Euclidean k→L[ℝ]Euclidean n)(hs:‖s‖≤1)(hiso:∀x,‖s x‖=‖x‖)
    {u:Euclidean n→ℝ}{c:Euclidean k}{r K:ℝ}{C L α:ℝ≥0}
    (hK:0<K)(hu:ContDiff ℝ ∞ u)
    (H:NormalizedDensityC1DataAt u (s c) r K C L α):
    NormalizedDensityC1DataAt (u∘s) c r K C L α:=by
  have hsec:MapsTo s (closedBall c r) (closedBall (s c) r):=by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,←map_sub,hiso]
    simpa only [mem_closedBall,dist_eq_norm] using hz
  have hlog(z:Euclidean n)(hz:z∈closedBall (s c) r):
      DifferentiableAt ℝ (fun x=>Real.log (u x)) z:=
    (hu.contDiffAt.log ((inv_pos.mpr hK).trans_le (H.positive_range z hz).1).ne').differentiableAt (by simp)
  refine ⟨fun z hz=>H.positive_range _ (hsec hz),?_,?_,?_,?_⟩
  · intro z hz
    have HH:=H.value_gradient _ (hsec hz)
    refine ⟨HH.1,?_⟩
    rw [((hu.differentiable (by simp) _).hasFDerivAt.comp z s.hasFDerivAt).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hs)).trans HH.2
  · exact section_derivative_holder s hs hiso (fun z _=>hu.differentiable (by simp) z) H.derivative_holder
  · intro z hz
    have HH:=H.log_value_gradient _ (hsec hz)
    refine ⟨HH.1,?_⟩
    change ‖fderiv ℝ ((fun x=>Real.log (u x))∘s) z‖≤_
    rw [((hlog _ (hsec hz)).hasFDerivAt.comp z s.hasFDerivAt).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hs)).trans HH.2
  · change HolderOnWith L α (fderiv ℝ ((fun x=>Real.log (u x))∘s)) (closedBall c r)
    exact section_derivative_holder s hs hiso (u:=fun x=>Real.log (u x)) (c:=c) (r:=r) (C:=L) hlog H.log_derivative_holder

theorem NormalizedDensityC1Data.comp_section {n k:ℕ}
    (s:Euclidean k→L[ℝ]Euclidean n)(hs:‖s‖≤1)(hiso:∀x,‖s x‖=‖x‖)
    {u:Euclidean n→ℝ}{c:Euclidean k}{r K:ℝ}{C L:ℝ≥0}
    (hK:0<K)(hu:ContDiff ℝ ∞ u)
    (H:NormalizedDensityC1Data u (s c) r K C L):
    NormalizedDensityC1Data (u∘s) c r K C L:=by
  exact NormalizedDensityC1Data.ofAt
    (NormalizedDensityC1DataAt.comp_section s hs hiso (u:=u) (c:=c) (r:=r) (K:=K)
      (C:=C) (L:=L) (α:=7/8) hK hu H.toAt)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
