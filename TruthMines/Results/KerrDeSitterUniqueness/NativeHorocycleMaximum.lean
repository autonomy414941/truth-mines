/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorocycleFields
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
import Mathlib.Tactic

/-! # Literal horocycle and polar-collar maximum principles

The true current is regular and has zero boundary trace at
vanishing density. A strict divergence sign at violations suffices;
the existing smooth positive-part current and collar-flux identity
then exclude any such violation. The twist square is controlled by
its actual outer-line bound. The resulting normalized-twist collar
bound uses the already proved stronger equation, with the outer X
floor explicitly retained. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The same positive-part argument as the weighted rod maximum,
now requiring only a strict divergence sign at a violation of the
bound, rather than a globally positive zeroth-order coefficient. -/
theorem weighted_strict_divergence_bound {μ B a b c d:ℝ}(ab:a<b)(cd:c<d)
    {w q:OrbitPlane→ℝ}
    (qreg:∀p∈orbitRect a b c d,ContDiffAt ℝ 2 q p)
    (wreg:∀p∈Ioo a b×ˢIoo c d,DifferentiableAt ℝ w p)
    (wpos:∀p∈Ioo a b×ˢIoo c d,0<w p)
    (strict:∀p∈Ioo a b×ˢIoo c d,B<q p→0<conformalDiv μ w q p)
    (Jreg:∀i,∀p∈orbitRect a b c d,ContDiffAt ℝ 1 (positivePartCurrent μ B w q i) p)
    (xzero:∀y∈Icc c d,positivePartCurrent μ B w q 0 (a,y)=0∧positivePartCurrent μ B w q 0 (b,y)=0)
    (yzero:∀x∈Icc a b,positivePartCurrent μ B w q 1 (x,c)=0∧positivePartCurrent μ B w q 1 (x,d)=0):
    ∀p∈orbitRect a b c d,q p≤B := by
  let Ω:=Ioo a b×ˢIoo c d
  let D:=orbitRect a b c d
  let J:=positivePartCurrent μ B w q
  have sub:Ω⊆D:=Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have reg(i:Fin 2):ContDiffOn ℝ 1 (fun p=>1*J i p) Ω:=by
    simp only [one_mul]
    exact fun p hp=>(Jreg i p (sub hp)).contDiffWithinAt
  have X(p:OrbitPlane)(hp:p∈Ω):
      weightedDivergence directions (fun _ _=>1) J p=
        conformalDiv μ w q p*expNegInvGlue (q p-B)+
          w p*conformalDot μ q q p*deriv expNegInvGlue (q p-B):=
    positivePart_divergence (wreg p hp) (qreg p (sub hp))
  have der(z:ℝ):0≤deriv expNegInvGlue z:=expNegInvGlue.monotone.deriv_nonneg
  have dot(p:OrbitPlane):0≤conformalDot μ q q p:=by
    unfold conformalDot
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have nn:∀p∈Ω,0≤weightedDivergence directions (fun _ _=>1) J p:=by
    intro p hp
    rw [X p hp]
    have A:0≤conformalDiv μ w q p*expNegInvGlue (q p-B):=by
      by_cases h:q p≤B
      · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]
      · exact mul_nonneg (strict p hp (lt_of_not_ge h)).le (expNegInvGlue.nonneg _)
    exact add_nonneg A (mul_nonneg (mul_nonneg (wpos p hp).le (dot p)) (der _))
  have z:=nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    (reg 0) (reg 1) nn (zero_normal_trace_collar_flux ab cd Jreg xzero yzero)
  have upper:∀p∈Ω,q p≤B:=by
    intro p hp
    by_contra! h
    have A:0<conformalDiv μ w q p*expNegInvGlue (q p-B):=
      mul_pos (strict p hp h) (expNegInvGlue.pos_of_pos (sub_pos.mpr h))
    have V:=z p hp
    rw [X p hp] at V
    have n:0≤w p*conformalDot μ q q p*deriv expNegInvGlue (q p-B):=
      mul_nonneg (mul_nonneg (wpos p hp).le (dot p)) (der _)
    linarith only [A,n,V]
  have dense:D⊆closure Ω:=by
    simp [D,Ω,orbitRect,closure_prod_eq,closure_Ioo ab.ne,closure_Ioo cd.ne]
    intro z hz
    exact ⟨⟨hz.1.1,hz.2.1⟩,⟨hz.1.2,hz.2.2⟩⟩
  intro p hp
  let : NeBot (𝓝[Ω] p):=mem_closure_iff_nhdsWithin_neBot.mp (dense hp)
  have E:∀ᶠ z in 𝓝[Ω] p,q z≤B:=
    (show ∀ᶠ z in 𝓝[Ω] p,z∈Ω from self_mem_nhdsWithin).mono upper
  exact le_of_tendsto ((qreg p hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) E

private theorem targetDensity_pos (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    0<(actualTargetBackground S T).ρ z:=by
  change 0<(nativeRegularFields S T).rho z
  rw [nativeRegularFields_rho]
  exact mul_pos (U_pos S hz) (V_pos S hz)

private theorem targetDensity_horizons (S:Space)(T:GlobalTwist S)(y:ℝ):
    (actualTargetBackground S T).ρ (0,y)=0 ∧ (actualTargetBackground S T).ρ (Real.pi,y)=0:=by
  change (nativeRegularFields S T).rho (0,y)=0 ∧ (nativeRegularFields S T).rho (Real.pi,y)=0
  rw [nativeRegularFields_rho]
  simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]

private theorem targetDensity_axes (S:Space)(T:GlobalTwist S)(x:ℝ):
    (actualTargetBackground S T).ρ (x,0)=0 ∧ (actualTargetBackground S T).ρ (x,Real.pi)=0:=by
  change (nativeRegularFields S T).rho (x,0)=0 ∧ (nativeRegularFields S T).rho (x,Real.pi)=0
  rw [nativeRegularFields_rho]
  simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]

private theorem targetP_energy_nonneg (μ:ℝ)(A:TargetBackground)(z:OrbitPlane):
    0≤targetGradientDot μ A.p A.p z:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _

private theorem targetTwist_energy_nonneg (μ:ℝ)(A:TargetBackground)(z:OrbitPlane):
    0≤targetTwistEnergy μ A z:=by
  rw [targetTwistEnergy_eq_sum_B]
  exact Finset.sum_nonneg fun _ _=>sq_nonneg _

/-- Exact global horocycle barrier across both true horizons and
both axes of the closed rectangle. -/
theorem nativeHorocycle_nonneg (S:Space)(T:GlobalTwist S):
    ∀z∈closedOrbitRect2,0≤nativeHorocycle S T z:=by
  let A:=actualTargetBackground S T
  let w:=A.ρ
  let q:=fun z=> -nativeHorocycle S T z
  have ws:ContDiff ℝ ∞ w:=(nativeRegularFields S T).rho_smooth
  have qs:ContDiff ℝ ∞ q:=(nativeHorocycle_smooth S T).neg
  have strict(z:OrbitPlane)(hz:z∈Exterior)(hn:0<q z):0<conformalDiv S.μ w q z:=by
    change 0< -nativeHorocycle S T z at hn
    change 0<conformalDiv S.μ A.ρ (fun z=> -nativeHorocycle S T z) z
    rw [conformalDiv_scalar_neg,nativeHorocycle_divergence S T hz]
    have hp:=targetP_energy_nonneg S.μ A z
    have ht:=targetTwist_energy_nonneg S.μ A z
    have hV:0<targetPotential A z:=mul_pos S.Λ_pos (Real.exp_pos _)
    have hx:0<(S.V z)^2:=pow_pos (V_pos S hz) 2
    have hf:(S.V z)^2+nativeHorocycleProduct S T z=nativeHorocycle S T z:=rfl
    have hC:0<(S.V z)^2-nativeHorocycleProduct S T z:=by linarith
    have H1:=mul_nonpos_of_nonneg_of_nonpos
      (show 0≤4*(targetGradientDot S.μ A.p A.p z+targetTwistEnergy S.μ A z) by positivity)
      (show nativeHorocycle S T z≤0 by linarith)
    have H2:=mul_pos (show 0<2*targetPotential A z by positivity) hC
    have H3:=mul_neg_of_pos_of_neg (targetDensity_pos S T hz) (show
      4*(targetGradientDot S.μ A.p A.p z+targetTwistEnergy S.μ A z)*nativeHorocycle S T z-
        2*targetPotential A z*((S.V z)^2-nativeHorocycleProduct S T z)<0 by linarith)
    exact neg_pos.mpr H3
  have Jreg(i:Fin 2)(z:OrbitPlane)(_hz:z∈closedOrbitRect2):
      ContDiffAt ℝ 1 (positivePartCurrent S.μ 0 w q i) z:=
    positive_part_current_smooth (ws.contDiffAt.of_le (by simp)) (qs.contDiffAt.of_le (by simp)) i
  have xzero(y:ℝ)(_hy:y∈Icc 0 Real.pi):
      positivePartCurrent S.μ 0 w q 0 (0,y)=0∧positivePartCurrent S.μ 0 w q 0 (Real.pi,y)=0:=by
    change positivePartCurrent S.μ 0 A.ρ q 0 (0,y)=0∧positivePartCurrent S.μ 0 A.ρ q 0 (Real.pi,y)=0
    have E1:A.ρ (0,y)=0:=(targetDensity_horizons S T y).1
    have E2:A.ρ (Real.pi,y)=0:=(targetDensity_horizons S T y).2
    simp only [positivePartCurrent,E1,E2,mul_zero,zero_mul,and_self]
  have yzero(x:ℝ)(_hx:x∈Icc 0 Real.pi):
      positivePartCurrent S.μ 0 w q 1 (x,0)=0∧positivePartCurrent S.μ 0 w q 1 (x,Real.pi)=0:=by
    change positivePartCurrent S.μ 0 A.ρ q 1 (x,0)=0∧positivePartCurrent S.μ 0 A.ρ q 1 (x,Real.pi)=0
    have E1:A.ρ (x,0)=0:=(targetDensity_axes S T x).1
    have E2:A.ρ (x,Real.pi)=0:=(targetDensity_axes S T x).2
    simp only [positivePartCurrent,E1,E2,mul_zero,zero_mul,and_self]
  have H:=weighted_strict_divergence_bound (μ:=S.μ) (B:=0) Real.pi_pos Real.pi_pos
    (w:=w) (q:=q) (fun z _=>qs.contDiffAt.of_le (by simp))
    (fun z _=>ws.differentiable (by simp) z) (fun z hz=>targetDensity_pos S T hz) strict Jreg xzero yzero
  intro z hz
  exact neg_nonpos.mp (H z hz)

/-- The same barrier in the physical squared radius and both
literal rod values, including the zero-radius endpoints. -/
theorem nativeHorocycle_barrier (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈closedOrbitRect2):
    (4*|T.J|-T.Y z)*(T.Y z+4*|T.J|)≤(S.V z)^4:=by
  have H:=nativeHorocycle_nonneg S T z hz
  by_cases h:S.V z=0
  · have hy:z.2=0∨z.2=Real.pi:=by
      by_contra! h'
      have hs:0<Real.sin z.2:=Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne hz.2.1 h'.1.symm) (lt_of_le_of_ne hz.2.2 h'.2)
      exact (mul_pos hs (vProfile_pos S z)).ne' h
    rcases hy with hy|hy
    · rw [h,show z=(z.1,0) from Prod.ext rfl hy,T.axisLeft]
      nlinarith [sq_abs T.J]
    · rw [h,show z=(z.1,Real.pi) from Prod.ext rfl hy,T.axisRight]
      nlinarith [sq_abs T.J]
  · have hp:=sq_nonneg (S.V z)
    have hv:0<(S.V z)^2:=lt_of_le_of_ne hp (pow_ne_zero 2 h).symm
    unfold nativeHorocycle nativeHorocycleProduct at H
    have E:=mul_nonneg hv.le H
    rw [mul_add] at E
    have F: (S.V z)^2*((T.Y z-relativeAxisTwistValue T true)*
      (T.Y z-relativeAxisTwistValue T false)/(S.V z)^2)=
      (T.Y z-relativeAxisTwistValue T true)*(T.Y z-relativeAxisTwistValue T false):=by
      field_simp [h]
    rw [F] at E
    simp [relativeAxisTwistValue,relativeAxisSign] at E
    nlinarith [E,sq_abs T.J]

private theorem collarBounds (north:Bool){δ:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi):
    0≤relativeAxisCollarLower north δ∧relativeAxisCollarUpper north δ≤Real.pi∧
      relativeAxisCollarLower north δ<relativeAxisCollarUpper north δ:=by
  cases north
  · exact ⟨sub_nonneg.mpr hδπ.le,le_rfl,sub_lt_self _ hδ⟩
  · exact ⟨le_rfl,hδπ.le,hδ⟩

private theorem collarDenum (north:Bool){δ y:ℝ}(hδπ:δ<Real.pi)
    (hy:y∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)):
    1+relativeAxisSign north*Real.cos y≠0:=by
  cases north
  · have hy':y∈Icc (Real.pi-δ) Real.pi:=by simpa [relativeAxisCollarLower,relativeAxisCollarUpper] using hy
    have H:=Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num) hy'.2
      (show 0<y by linarith [hy'.1])
    rw [Real.cos_zero] at H
    simp [relativeAxisSign]
    linarith
  · have hy':y∈Icc 0 δ:=by simpa [relativeAxisCollarLower,relativeAxisCollarUpper] using hy
    have H:=Real.cos_lt_cos_of_nonneg_of_le_pi hy'.1 (le_refl Real.pi) (hy'.2.trans_lt hδπ)
    rw [Real.cos_pi] at H
    simp [relativeAxisSign]
    linarith

/-- The exact square quotient cannot exceed its specified outer-line
bound in the collar, including both horizon corners. -/
theorem nativeTwistSquarePotential_collar_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {δ B:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)
    (hOuter:∀x∈Icc 0 Real.pi,nativeTwistSquarePotential S T north
      (x,relativeAxisCollarOuter north δ)≤B):
    ∀z∈relativeAxisCollar north δ,nativeTwistSquarePotential S T north z≤B:=by
  let lo:=relativeAxisCollarLower north δ
  let hi:=relativeAxisCollarUpper north δ
  let Ω:=Ioo (0:ℝ) Real.pi×ˢIoo lo hi
  let D:=orbitRect 0 Real.pi lo hi
  let A:=actualTargetBackground S T
  let w:=A.ρ
  let q:=nativeTwistSquarePotential S T north
  have hBds:=collarBounds north hδ hδπ
  have hInt:Ω⊆Exterior:=fun z hz=>⟨hz.1,hBds.1.trans_lt hz.2.1,hz.2.2.trans_le hBds.2.1⟩
  have ws:ContDiff ℝ ∞ w:=(nativeRegularFields S T).rho_smooth
  have qr(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ ∞ q z:=
    nativeTwistSquarePotential_smoothAt S T north (collarDenum north hδπ hz.2)
  have strict(z:OrbitPlane)(hz:z∈Ω)(hn:B<q z):0<conformalDiv S.μ w q z:=by
    change 0<conformalDiv S.μ A.ρ (nativeTwistSquarePotential S T north) z
    rw [nativeTwistSquarePotential_divergence S T north (hInt hz)]
    have H1:=mul_pos (targetRelativeTwistCoefficient_pos S.μ A S.Λ_pos z) (hB.trans_lt hn)
    have H2:=mul_nonneg (mul_nonneg (by norm_num:0≤(8:ℝ)) (sq_nonneg (S.V z)))
      (targetTwist_energy_nonneg S.μ A z)
    exact mul_pos (targetDensity_pos S T (hInt hz)) (add_pos_of_pos_of_nonneg H1 H2)
  have Jreg(i:Fin 2)(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ 1 (positivePartCurrent S.μ B w q i) z:=
    positive_part_current_smooth (ws.contDiffAt.of_le (by simp)) ((qr z hz).of_le (by simp)) i
  have xzero(y:ℝ)(_hy:y∈Icc lo hi):
      positivePartCurrent S.μ B w q 0 (0,y)=0∧positivePartCurrent S.μ B w q 0 (Real.pi,y)=0:=by
    change positivePartCurrent S.μ B A.ρ q 0 (0,y)=0∧positivePartCurrent S.μ B A.ρ q 0 (Real.pi,y)=0
    have E1:A.ρ (0,y)=0:=(targetDensity_horizons S T y).1
    have E2:A.ρ (Real.pi,y)=0:=(targetDensity_horizons S T y).2
    simp only [positivePartCurrent,E1,E2,mul_zero,zero_mul,and_self]
  have yzero(x:ℝ)(hx:x∈Icc 0 Real.pi):
      positivePartCurrent S.μ B w q 1 (x,lo)=0∧positivePartCurrent S.μ B w q 1 (x,hi)=0:=by
    cases north
    · have hLo:q (x,lo)≤B:=hOuter x hx
      constructor
      · simp [positivePartCurrent,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hLo)]
      · change positivePartCurrent S.μ B A.ρ q 1 (x,Real.pi)=0
        have E:A.ρ (x,Real.pi)=0:=(targetDensity_axes S T x).2
        simp only [positivePartCurrent,E,mul_zero,zero_mul]
    · have hHi:q (x,hi)≤B:=hOuter x hx
      constructor
      · change positivePartCurrent S.μ B A.ρ q 1 (x,0)=0
        have E:A.ρ (x,0)=0:=(targetDensity_axes S T x).1
        simp only [positivePartCurrent,E,mul_zero,zero_mul]
      · simp [positivePartCurrent,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hHi)]
  exact weighted_strict_divergence_bound (μ:=S.μ) Real.pi_pos hBds.2.2
    (w:=w) (q:=q) (fun z hz=>(qr z hz).of_le (by simp))
    (fun z _=>ws.differentiable (by simp) z) (fun z hz=>targetDensity_pos S T (hInt hz))
    strict Jreg xzero yzero

theorem actualTwist_abs_bound (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈closedOrbitRect2):
    |T.Y z|≤4*|T.J|:=by
  exact native_twist_range (nativeAreaFields_solves S T) S.u₀_smooth S.v₀_smooth T.smooth
    (fun _=>rfl) (fun _=>rfl) (fun p _=>uProfile_pos S p) (fun p _=>vProfile_pos S p)
    (fun x _=>⟨T.axisLeft x,T.axisRight x⟩) z hz

private theorem actualTwist_relative_abs_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈closedOrbitRect2):
    |T.Y z-relativeAxisTwistValue T north|≤8*|T.J|:=by
  have H:=abs_sub (T.Y z) (relativeAxisTwistValue T north)
  have h:=actualTwist_abs_bound S T hz
  have he:|relativeAxisTwistValue T north|=4*|T.J|:=by
    cases north <;> simp [relativeAxisTwistValue,relativeAxisSign,abs_mul]
  rw [he] at H
  linarith

private theorem outerLine_in_rect (north:Bool){δ x:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)
    (hx:x∈Icc 0 Real.pi):
    (x,relativeAxisCollarOuter north δ)∈closedOrbitRect2:=by
  cases north
  · exact ⟨hx,sub_nonneg.mpr hδπ.le,(sub_le_self _ hδ.le)⟩
  · exact ⟨hx,hδ.le,hδπ.le⟩

/-- An explicit positive lower bound for X on the outer line is the
only additional hypothesis. The stronger existing normalized-twist
equation avoids a separate horocycle case split. -/
theorem nativeAxisNormalizedTwist_collar_bound_of_outer_floor (S:Space)(T:GlobalTwist S)(north:Bool)
    {δ m:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)(hm:0<m)
    (hOuter:∀x∈Icc 0 Real.pi,m≤(S.V (x,relativeAxisCollarOuter north δ))^2):
    ∀z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤8*|T.J|/m:=by
  apply nativeAxisNormalizedTwist_collar_bound S T north hδ hδπ (by positivity)
  intro x hx
  have hv:=hm.trans_le (hOuter x hx)
  rw [abs_div,abs_of_pos hv]
  exact (div_le_div_of_nonneg_right (actualTwist_relative_abs_bound S T north (outerLine_in_rect north hδ hδπ hx)) hv.le).trans
    (div_le_div_of_nonneg_left (by positivity) hm (hOuter x hx))

theorem nativeTwistSquarePotential_collar_bound_of_outer_floor (S:Space)(T:GlobalTwist S)(north:Bool)
    {δ m:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)(hm:0<m)
    (hOuter:∀x∈Icc 0 Real.pi,m≤(S.V (x,relativeAxisCollarOuter north δ))^2):
    ∀z∈relativeAxisCollar north δ,nativeTwistSquarePotential S T north z≤(8*|T.J|)^2/m:=by
  apply nativeTwistSquarePotential_collar_bound S T north hδ hδπ (by positivity)
  intro x hx
  have hv:=hm.trans_le (hOuter x hx)
  have H:=actualTwist_relative_abs_bound S T north (outerLine_in_rect north hδ hδπ hx)
  have H':(T.Y (x,relativeAxisCollarOuter north δ)-relativeAxisTwistValue T north)^2≤(8*|T.J|)^2:=by
    rw [←sq_abs (T.Y (x,relativeAxisCollarOuter north δ)-relativeAxisTwistValue T north)]
    exact pow_le_pow_left₀ (abs_nonneg _) H 2
  unfold nativeTwistSquarePotential
  exact (div_le_div_of_nonneg_right H' hv.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hm (hOuter x hx))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
