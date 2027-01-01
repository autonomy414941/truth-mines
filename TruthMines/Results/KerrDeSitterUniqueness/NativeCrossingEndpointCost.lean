/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCrossingJacobi
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Linear endpoint control of the squared radius in area arclength

The cancellation (UV)/(V exp a)=U exp(-a) makes the derivative of
the squared radius uniformly bounded along every interior unit-speed
area curve. This remains true at a collapsed polar end and gives the
precise linear weight for the logarithmic cutoff, without assuming
that the area arclength parameter is smooth at the collapsed axis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem nativeRadiusSq_derivative_bound (S:Space)(T:GlobalTwist S):
    ∃ C≥0,∀p∈Exterior,∀v:OrbitPlane,
      areaMetric S.μ (nativeAreaFields S T) p v v=1→
      |2*orbitRadius (nativeAreaFields S T) p*directional v (orbitRadius (nativeAreaFields S T)) p|≤C:=by
  let F:=nativeAreaFields S T
  let D:=closedOrbitRect2
  have Dc:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  let R:=orbitRadius F
  have Rs:ContDiff ℝ ∞ R:=(U_smooth S).mul (V_smooth S)
  let g:=fun p=>S.U p*(Real.exp (S.a p))⁻¹
  have gs:Continuous g:=(U_smooth S).continuous.mul
    ((Real.continuous_exp.comp S.a_smooth.continuous).inv₀ (fun _=>Real.exp_ne_zero _))
  obtain ⟨M₀,hM₀⟩:=Dc.exists_bound_of_continuousOn gs.continuousOn
  obtain ⟨M₁,hM₁⟩:=Dc.exists_bound_of_continuousOn (orbD_smooth Rs 0).continuous.continuousOn
  obtain ⟨M₂,hM₂⟩:=Dc.exists_bound_of_continuousOn (orbD_smooth Rs 1).continuous.continuousOn
  let M:=max 1 (max M₀ (max M₁ M₂))
  have Mp:0<M:=zero_lt_one.trans_le (le_max_left _ _)
  have mg (p:OrbitPlane)(hp:p∈D):|g p|≤M:=
    (hM₀ p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m1 (p:OrbitPlane)(hp:p∈D):|orbD 0 R p|≤M:=
    (hM₁ p hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have m2 (p:OrbitPlane)(hp:p∈D):|orbD 1 R p|≤M:=
    (hM₂ p hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨2*(M*(S.μ⁻¹*M+M)),mul_nonneg (by norm_num)
    (mul_nonneg Mp.le (add_nonneg (mul_nonneg (inv_nonneg.mpr S.μ_pos.le) Mp.le) Mp.le)),?_⟩
  intro p hp v hunit
  have hpc:p∈D:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  let w:=completionDensity F p
  have wp:0<w:=mul_pos (V_pos S hp) (Real.exp_pos _)
  have E:areaScale F p=w^2:=by
    rw [areaScale_eq F (V_pos S hp)]
    unfold w completionDensity
    rw [show 2*F.conformal p=F.conformal p+F.conformal p by ring,Real.exp_add]
    ring
  change areaMetric S.μ F p v v=1 at hunit
  unfold areaMetric at hunit
  rw [E] at hunit
  have h0:|S.μ*w*v.1|≤1:=by
    have H:(S.μ*w*v.1)^2≤(1:ℝ)^2:=by nlinarith [sq_nonneg (w*v.2)]
    simpa using sq_le_sq.mp H
  have h1:|w*v.2|≤1:=by
    have H:(w*v.2)^2≤(1:ℝ)^2:=by nlinarith [sq_nonneg (S.μ*w*v.1)]
    simpa using sq_le_sq.mp H
  have hx:|w*v.1|≤S.μ⁻¹:=by
    rw [show S.μ*w*v.1=S.μ*(w*v.1) by ring,abs_mul,abs_of_pos S.μ_pos] at h0
    simpa [one_div] using (le_div_iff₀ S.μ_pos).mpr (by rwa [mul_comm] : |w*v.1| *S.μ≤1)
  have Er:R p=g p*w:=by
    change S.U p*S.V p=(S.U p*(Real.exp (S.a p))⁻¹)*(S.V p*Real.exp (S.a p))
    field_simp [(Real.exp_pos _).ne']
  change |2*R p*directional v R p|≤_
  rw [Er,directional_components]
  calc |2*(g p*w)*(v.1*orbitD 0 R p+v.2*orbitD 1 R p)|
       =2 * |g p| * |w*v.1*orbitD 0 R p+w*v.2*orbitD 1 R p|:=by
          rw [show 2*(g p*w)*(v.1*orbitD 0 R p+v.2*orbitD 1 R p)=
            2*g p*(w*v.1*orbitD 0 R p+w*v.2*orbitD 1 R p) by ring]
          simp [abs_mul,mul_assoc]
    _≤2 * |g p| * (|w*v.1*orbitD 0 R p| + |w*v.2*orbitD 1 R p|):=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _≤2*(M*(S.μ⁻¹*M+M)):=by
        rw [abs_mul (w*v.1),abs_mul (w*v.2)]
        have F₀:|w*v.1| * |orbitD 0 R p|≤S.μ⁻¹*M:=
          mul_le_mul hx (m1 p hpc) (abs_nonneg _) (inv_nonneg.mpr S.μ_pos.le)
        have F₁:|w*v.2| * |orbitD 1 R p|≤M:=by
          simpa using mul_le_mul h1 (m2 p hpc) (abs_nonneg _) zero_le_one
        have D:=mul_le_mul (mg p hpc) (add_le_add F₀ F₁) (by positivity) Mp.le
        calc
          _ = 2*(|g p| *(|w*v.1| * |orbitD 0 R p| + |w*v.2| * |orbitD 1 R p|)):=by ring
          _ ≤ _:=mul_le_mul_of_nonneg_left D (by norm_num)

theorem nativeRadiusSq_endpoint_bound (S:Space)(T:GlobalTwist S){r:ℝ}(hr:0<r)
    {γ:ℝ→OrbitPlane}(hc:ContinuousOn γ (Icc 0 r))
    (hd:∀t∈Ioo 0 r,DifferentiableAt ℝ γ t)
    (hin:∀t∈Ioo 0 r,γ t∈Exterior)
    (unit:∀t∈Ioo 0 r,areaMetric S.μ (nativeAreaFields S T) (γ t) (deriv γ t) (deriv γ t)=1)
    (h0:orbitRadius (nativeAreaFields S T) (γ 0)=0)
    (h1:orbitRadius (nativeAreaFields S T) (γ r)=0):
    ∃C≥0,∀t∈Icc 0 r,(orbitRadius (nativeAreaFields S T) (γ t))^2≤C*min t (r-t):=by
  let R:=orbitRadius (nativeAreaFields S T)
  let f:=fun t=>R (γ t)^2
  have Rs:ContDiff ℝ ∞ R:=(U_smooth S).mul (V_smooth S)
  obtain ⟨C,C0,H⟩:=nativeRadiusSq_derivative_bound S T
  have fc:ContinuousOn f (Icc 0 r):=(Rs.continuous.comp_continuousOn hc).pow 2
  have D(t:ℝ)(ht:t∈Ioo 0 r):HasDerivAt f
      (2*R (γ t)*directional (deriv γ t) R (γ t)) t:=by
    have h:HasDerivAt (fun s=>R (γ s)) (directional (deriv γ t) R (γ t)) t:=
      (Rs.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t ht).hasDerivAt
    have hh:=h.pow 2
    convert hh using 1
    norm_num
  have de(t:ℝ)(ht:t∈Ioo 0 r):|deriv f t|≤C:=by
    rw [(D t ht).deriv]
    exact H _ (hin t ht) _ (unit t ht)
  refine ⟨C,C0,?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h|h
  · subst t
    simp [h0,hr.le]
  rcases lt_or_eq_of_le ht.2 with h'|h'
  · have fd:DifferentiableOn ℝ f (Ioo 0 r):=fun t ht=>(D t ht).differentiableAt.differentiableWithinAt
    obtain ⟨s,hs,es⟩:=exists_deriv_eq_slope f h
      (fc.mono (Icc_subset_Icc_right ht.2))
      (fd.mono (Ioo_subset_Ioo_right ht.2))
    obtain ⟨u,hu,eu⟩:=exists_deriv_eq_slope f h'
      (fc.mono (Icc_subset_Icc_left ht.1))
      (fd.mono (Ioo_subset_Ioo_left ht.1))
    have sl:deriv f s≤C:=(le_abs_self _).trans (de s ⟨hs.1,hs.2.trans_le ht.2⟩)
    have ul:-C≤deriv f u:=(abs_le.mp (de u ⟨ht.1.trans_lt hu.1,hu.2⟩)).1
    have f0:f 0=0:=by simp [f,R,h0]
    have f1:f r=0:=by simp [f,R,h1]
    rw [es,f0,sub_zero,sub_zero] at sl
    rw [eu,f1,zero_sub] at ul
    have L:f t≤C*t:=(div_le_iff₀ h).mp sl
    have U:f t≤C*(r-t):=by
      have := (le_div_iff₀ (sub_pos.mpr h')).mp ul
      linarith
    change f t≤C*min t (r-t)
    rcases le_total t (r-t) with K|K
    · rwa [min_eq_left K]
    · rwa [min_eq_right K]
  · subst t
    simp [h1,min_eq_right hr.le]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
