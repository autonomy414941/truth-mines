/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformFourthTwistValue
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorocycleMaximum
import Mathlib.Tactic

/-! Uniform values of the existing regular twist profile in the
original closed cell. The fourth-order estimate, real sine and
reference factors, and the already smooth native axis profile
are used at their actual values. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem interval_positive_floor {f:ℝ→ℝ}{a b:ℝ}(hab:a≤b)
    (hf:Continuous f)(hp:∀t∈Icc a b,0<f t):∃m>0,∀t∈Icc a b,m≤f t:=by
  obtain ⟨t,ht,hm⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
  exact ⟨f t,hp t ht,fun x hx=>hm hx⟩

theorem fixedSpin_nativeRegularTwist_uniform_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃N≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈closedOrbitRect2,|(nativeRegularFields S T).W p|≤N:=by
  obtain ⟨C,hC,HC⟩:=fixedSpin_native_regularTwistZ_uniform (A:=A) hΛ hJ hδ hδπ
  let ε:=min δ (1/4)
  have hε:0<ε:=lt_min hδ (by norm_num)
  have hεπ:ε<Real.pi/2:=(min_le_left _ _).trans_lt hδπ
  obtain ⟨a,ha,HA⟩:=interval_positive_floor hε.le sineRatio_smooth.continuous
    (fun t ht=>sineRatio_pos ⟨ht.1,ht.2.trans_lt (by linarith [Real.pi_pos])⟩)
  obtain ⟨b,hb,HB⟩:=interval_positive_floor hε.le positiveAxisTwistDenominator_smooth.continuous
    (fun t _=>positiveAxisTwistDenominator_pos t)
  obtain ⟨s,hs,HS⟩:=interval_positive_floor (by linarith:ε≤Real.pi-ε)
    Real.continuous_sin (fun t ht=>Real.sin_pos_of_pos_of_lt_pi (hε.trans_le ht.1)
      (ht.2.trans_lt (sub_lt_self _ hε)))
  let N₁:=C/a^4+6*|J| /b^2
  let N₂:=12*|J| /s^4
  refine ⟨max N₁ N₂,(by positivity:0≤N₁).trans (le_max_left _ _),?_⟩
  intro S T hS hT hAl hAr p hp
  let W:OrbitPlane→ℝ:=(nativeRegularFields S T).W
  have near(north:Bool)(t:ℝ)(ht:t∈Icc 0 ε)(he:p.2=if north then t else Real.pi-t):
      |W p|≤N₁:=by
    let c:=p.1*S.μ
    have hx:(unitPhysicalChart S false true false north c 0 (0,0)).1∈Icc 0 Real.pi:=by
      rw [unitPhysicalChart_coords]
      simpa [c,S.μ_pos.ne'] using hp.1
    have hchart:unitPhysicalChart S false true false north c 0 (0,t)=p:=by
      rw [unitPhysicalChart_coords]
      apply Prod.ext
      · simp [c,S.μ_pos.ne']
      · exact he.symm
    have Z:=HC S T hS hT hAl hAr false false north c 0 0 t hx
      (by simpa [abs_of_nonneg ht.1,ε] using ht.2)
    unfold unitPhysicalRegularTwistZ at Z
    rw [hchart,hT] at Z
    let R₀:=2*J*relativeAxisSign north*(Real.cos t+2)/(positiveAxisTwistDenominator t)^2
    change |(sineRatio t)^4*(R₀+W p)|≤C at Z
    have has:=HA t ht
    have hbs:=HB t ht
    have hst:0<sineRatio t:=ha.trans_le has
    have hdt:0<positiveAxisTwistDenominator t:=hb.trans_le hbs
    rw [abs_mul,abs_of_nonneg (pow_nonneg hst.le 4)] at Z
    have hsum:|R₀+W p|≤C/a^4:=by
      apply (le_div_iff₀ (pow_pos ha 4)).mpr
      calc
        _≤|R₀+W p| *(sineRatio t)^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le has _) (abs_nonneg _)
        _≤C:=by simpa [mul_comm] using Z
    have hR:|R₀|≤6*|J| /b^2:=by
      unfold R₀
      rw [abs_div,abs_of_nonneg (pow_nonneg hdt.le 2),abs_mul,abs_mul,abs_mul,
        abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have hsign:|relativeAxisSign north|=1:=by cases north <;> simp [relativeAxisSign]
      rw [hsign,mul_one]
      have hcos:|Real.cos t+2|≤3:=(abs_le).mpr (by
        obtain ⟨h₁,h₂⟩:=abs_le.mp (Real.abs_cos_le_one t)
        constructor <;> linarith)
      calc
        _≤(2*|J| *3)/(positiveAxisTwistDenominator t)^2:=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) (by positivity)
        _≤6*|J| /b^2:=by
          rw [show 2*|J| *3=6*|J| by ring]
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hb 2) (pow_le_pow_left₀ hb.le hbs _)
    calc
      |W p|=|(R₀+W p)-R₀|:=by congr 1;ring
      _≤|R₀+W p| +|R₀|:=abs_sub _ _
      _≤N₁:=add_le_add hsum hR
  by_cases hlow:p.2≤ε
  · exact (near true p.2 ⟨hp.2.1,hlow⟩ rfl).trans (le_max_left _ _)
  by_cases hhigh:Real.pi-ε≤p.2
  · exact (near false (Real.pi-p.2) ⟨sub_nonneg.mpr hp.2.2,by linarith⟩
      (by simp)).trans (le_max_left _ _)
  have hband:p.2∈Icc ε (Real.pi-ε):=⟨le_of_not_ge hlow,le_of_not_ge hhigh⟩
  have hsp:=HS p.2 hband
  have H:T.Y p=referenceTwist T.J p+(Real.sin p.2)^4*W p:=
    congrFun (nativeRegularFields_twist S T).symm p
  rw [hT] at H
  have hY:|T.Y p|≤4*|J|:=by simpa [hT] using actualTwist_abs_bound S T hp
  have hRef:|referenceTwist J p|≤8*|J|:=by
    rw [referenceTwist,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have hcos:=Real.abs_cos_le_one p.2
    have hc2:Real.cos p.2^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq p.2,sq_nonneg (Real.sin p.2)]
    have hterm:|3-Real.cos p.2^2|≤4:=by rw [abs_le];constructor <;> nlinarith
    calc
      _≤2*|J| *1*4:=mul_le_mul (mul_le_mul_of_nonneg_left hcos (by positivity)) hterm
        (abs_nonneg _) (by positivity)
      _=8*|J|:=by ring
  have hdiff:(Real.sin p.2)^4*W p=T.Y p-referenceTwist J p:=by linarith only [H]
  have hbnd:(Real.sin p.2)^4*|W p|≤12*|J|:=by
    have h:=abs_sub (T.Y p) (referenceTwist J p)
    rw [←hdiff,abs_mul,abs_of_nonneg (pow_nonneg (hs.trans_le hsp).le _)] at h
    linarith only [h,hY,hRef]
  refine (?_ : |W p|≤N₂).trans (le_max_right _ _)
  apply (le_div_iff₀ (pow_pos hs 4)).mpr
  calc
    _≤|W p| *(Real.sin p.2)^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsp _) (abs_nonneg _)
    _≤12*|J|:=by simpa [mul_comm] using hbnd

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
