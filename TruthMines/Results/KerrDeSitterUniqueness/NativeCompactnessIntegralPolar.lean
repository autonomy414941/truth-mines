/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The weighted polar coercivity estimate

This is the one-dimensional fixed-jump estimate used in (6.4)--(6.6).
The logarithmic polar coordinate is written in equivalent sine/cosine
form. Using Young's inequality directly avoids changing variables
in the improper integrals, while retaining a coefficient strictly
less than one in the energy bound. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessPolar

def polarLog (y : ℝ) : ℝ := Real.log (Real.sin y)-Real.log (1+Real.cos y)

private theorem one_add_cos_pos {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) :
    0<1+Real.cos y := by
  have h := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have c := Real.neg_one_le_cos y
  by_contra! hn
  have e : Real.cos y = -1 := by linarith
  have E := Real.sin_sq_add_cos_sq y
  rw [e] at E
  nlinarith

theorem polarLog_deriv {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) :
    HasDerivAt polarLog (Real.sin y)⁻¹ y := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hc := one_add_cos_pos hy
  have D := ((Real.hasDerivAt_sin y).log hs.ne').sub
    (((hasDerivAt_const y (1:ℝ)).add (Real.hasDerivAt_cos y)).log hc.ne')
  change HasDerivAt polarLog (Real.cos y/Real.sin y-(0+ -Real.sin y)/(1+Real.cos y)) y at D
  convert D using 1
  field_simp [hs.ne',hc.ne']
  nlinarith [Real.sin_sq_add_cos_sq y]

theorem polarLog_mid : polarLog (Real.pi/2)=0 := by
  simp [polarLog,Real.sin_pi_div_two,Real.cos_pi_div_two]

theorem polarLog_exp_abs_le {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) :
    Real.sin y*Real.exp |polarLog y|≤2 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hc := one_add_cos_pos hy
  rcases le_total 0 (polarLog y) with h|h
  · rw [abs_of_nonneg h,polarLog,Real.exp_sub,Real.exp_log hs,Real.exp_log hc]
    -- Cancel the nonzero (1+cos y) using the trigonometric identity.
    have s : Real.sin y*(Real.sin y/(1+Real.cos y))=1-Real.cos y := by
      field_simp [hc.ne']
      nlinarith [Real.sin_sq_add_cos_sq y]
    rw [s]
    linarith [Real.neg_one_le_cos y]
  · rw [abs_of_nonpos h,polarLog,neg_sub,Real.exp_sub,Real.exp_log hc,Real.exp_log hs]
    have s : Real.sin y*((1+Real.cos y)/Real.sin y)=1+Real.cos y := by field_simp [hs.ne']
    rw [s]
    linarith [Real.cos_le_one y]

theorem polarLog_abs_weight_le {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) :
    Real.sin y*|polarLog y|≤2 := by
  have E : |polarLog y|≤Real.exp |polarLog y| := by linarith [Real.add_one_le_exp |polarLog y|]
  exact (mul_le_mul_of_nonneg_left E (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).le).trans
    (polarLog_exp_abs_le hy)

def sliceEnergy (d B : ℝ→ℝ) : ℝ :=
  ∫ y in (0:ℝ)..Real.pi, Real.sin y*(d y^2+B y^2)

private theorem sliceEnergy_nonneg (d B : ℝ→ℝ) : 0≤sliceEnergy d B := by
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro y hy
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2) (by positivity)

private theorem young_scalar {c : ℝ} (hc : 0<c) (a : ℝ) :
    |a|≤(c/2)*a^2+1/(2*c) := by
  have H : 2*c*|a|≤c^2*a^2+1 := by
    nlinarith [sq_nonneg (c*|a|-1), sq_abs a]
  calc |a| = (2*c*|a|)/(2*c) := by field_simp [hc.ne']
    _ ≤ (c^2*a^2+1)/(2*c) := div_le_div_of_nonneg_right H (by positivity)
    _ = (c/2)*a^2+1/(2*c) := by field_simp [hc.ne']

theorem polar_difference {v d B : ℝ→ℝ} (hd : Continuous d) (hB : Continuous B)
    (hv : ∀ y, HasDerivAt v (d y) y) {α : ℝ} (hα : 0<α)
    {y : ℝ} (hy : y∈Ioo (0:ℝ) Real.pi) :
    |v y-v (Real.pi/2)|≤(α/2)*sliceEnergy d B+(1/(2*α))*|polarLog y| := by
  let m := Real.pi/2
  let a := min y m
  let b := max y m
  have hm : m∈Ioo (0:ℝ) Real.pi := ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hab : a≤b := min_le_max
  have ha : 0<a := lt_min hy.1 hm.1
  have hb : b<Real.pi := max_lt hy.2 hm.2
  have hh (t : ℝ) (ht : t∈Icc a b) : t∈Ioo (0:ℝ) Real.pi :=
    ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have cs : ContinuousOn (fun t=> (Real.sin t)⁻¹) (Icc a b) :=
    Real.continuous_sin.continuousOn.inv₀ (fun t ht=>(Real.sin_pos_of_pos_of_lt_pi (hh t ht).1 (hh t ht).2).ne')
  have ii : IntervalIntegrable (fun t=>(Real.sin t)⁻¹) volume a b :=
    (show ContinuousOn (fun t=>(Real.sin t)⁻¹) (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have IT : (∫ t in a..b,(Real.sin t)⁻¹)=polarLog b-polarLog a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ii
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact polarLog_deriv (hh t ht)
  have Tle : (∫ t in a..b,(Real.sin t)⁻¹)≤|polarLog y| := by
    rw [IT]
    by_cases h : y≤m
    · simp [a,b,min_eq_left h,max_eq_right h,m,polarLog_mid]
      exact neg_le_abs _
    · have h' := le_of_not_ge h
      simp [a,b,min_eq_right h',max_eq_left h',m,polarLog_mid,le_abs_self]
  have IV : (∫ t in a..b,d t)=v b-v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hv t) (hd.intervalIntegrable _ _)
  have av : |v y-v m|=|∫ t in a..b,d t| := by
    rw [IV]
    by_cases h : y≤m
    · simp [a,b,min_eq_left h,max_eq_right h,abs_sub_comm]
    · have h' := le_of_not_ge h
      simp [a,b,min_eq_right h',max_eq_left h']
  let E := fun t=>Real.sin t*(d t^2+B t^2)
  have Ec : Continuous E := Real.continuous_sin.mul ((hd.pow 2).add (hB.pow 2))
  have EM : (∫ t in a..b,E t)≤sliceEnergy d B := by
    apply intervalIntegral.integral_mono_interval ha.le hab hb.le _ (Ec.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) (by positivity)
  have iE : IntervalIntegrable E volume a b := Ec.intervalIntegrable _ _
  have L : (∫ t in a..b,|d t|)≤∫ t in a..b,(α/2)*E t+(1/(2*α))*(Real.sin t)⁻¹ := by
    apply intervalIntegral.integral_mono_on hab (hd.abs.intervalIntegrable _ _)
      ((iE.const_mul _).add (ii.const_mul _))
    intro t ht
    have s := Real.sin_pos_of_pos_of_lt_pi (hh t ht).1 (hh t ht).2
    have h := young_scalar (mul_pos hα s) (d t)
    have H : (α*Real.sin t/2)*d t^2+1/(2*(α*Real.sin t))=
        (α/2)*(Real.sin t*d t^2)+(1/(2*α))*(Real.sin t)⁻¹ := by
      field_simp [hα.ne',s.ne']
    rw [H] at h
    have bn := mul_nonneg (mul_nonneg hα.le s.le) (sq_nonneg (B t))
    exact h.trans (by dsimp [E]; nlinarith only [bn])
  rw [av]
  calc |∫ t in a..b,d t|≤∫ t in a..b,|d t|:=intervalIntegral.abs_integral_le_integral_abs hab
    _≤_:=L
    _=(α/2)*(∫ t in a..b,E t)+(1/(2*α))*(∫ t in a..b,(Real.sin t)⁻¹):=by
      rw [intervalIntegral.integral_add (iE.const_mul _) (ii.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left EM (by positivity))
        (mul_le_mul_of_nonneg_left Tle (by positivity))

/-- Direct weighted integral bound from Young's inequality. -/
theorem polar_difference_integral {v d B : ℝ→ℝ} (hd : Continuous d) (hB : Continuous B)
    (hv : ∀ y, HasDerivAt v (d y) y) {α : ℝ} (hα : 0<α) :
    (∫ y in (0:ℝ)..Real.pi,Real.sin y*|v y-v (Real.pi/2)|)
      ≤α*sliceEnergy d B+Real.pi/α := by
  have vc : Continuous v := continuous_iff_continuousAt.mpr (fun y=>(hv y).continuousAt)
  have D := sliceEnergy_nonneg d B
  have h (y : ℝ) (hy : y∈Ioo (0:ℝ) Real.pi) :
      Real.sin y*|v y-v (Real.pi/2)|≤(α/2)*sliceEnergy d B*Real.sin y+α⁻¹ := by
    have s := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    have H := mul_le_mul_of_nonneg_left (polar_difference hd hB hv hα hy) s.le
    have K := mul_le_mul_of_nonneg_left (polarLog_abs_weight_le hy) (show 0≤1/(2*α) by positivity)
    linarith only [H,K,show (1/(2*α))*2=α⁻¹ by field_simp [hα.ne'] ]
  have hc : Continuous (fun y=>Real.sin y*|v y-v (Real.pi/2)|) :=
    Real.continuous_sin.mul ((vc.sub continuous_const).abs)
  have sc : Continuous (fun y=>(α/2)*sliceEnergy d B*Real.sin y+α⁻¹) :=
    (continuous_const.mul Real.continuous_sin).add continuous_const
  have I := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) Real.pi_pos.le
    (hc.intervalIntegrable _ _) (sc.intervalIntegrable _ _) h
  have iA : IntervalIntegrable (fun y=>(α/2)*sliceEnergy d B*Real.sin y) volume 0 Real.pi :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have iB : IntervalIntegrable (fun _ : ℝ=>α⁻¹) volume 0 Real.pi := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul,
    integral_sin,intervalIntegral.integral_const] at I
  simp at I
  exact I.trans_eq (by ring)

def polarConstant (J : ℝ) : ℝ :=
  |(Real.log (2*|J|^2/Real.pi)-Real.log 8)/2|+8*Real.pi

/-- The actual jump controls the weighted negative logarithmic radius,
with a strict absorption coefficient. -/
theorem polar_negative_bound {v d B : ℝ→ℝ} (hd : Continuous d) (hB : Continuous B)
    (hv : ∀ y, HasDerivAt v (d y) y) {J : ℝ} (hJ : J≠0)
    (jump : |∫ y in (0:ℝ)..Real.pi,2*Real.sin y^2*Real.exp (2*v y)*B y|=8*|J|) :
    (∫ y in (0:ℝ)..Real.pi,Real.sin y*max (-v y) 0)
      ≤(15/16)*sliceEnergy d B+polarConstant J := by
  let D := sliceEnergy d B
  let K := fun y=>Real.sin y^3*Real.exp (4*v y)
  let E := fun y=>Real.sin y*(d y^2+B y^2)
  let A := fun y=>2*Real.sin y^2*Real.exp (2*v y)*B y
  let b := 4*|J|/(D+1)
  have hd0 : 0≤D := sliceEnergy_nonneg d B
  have jpos := abs_pos.mpr hJ
  have bp : 0<b := by dsimp [b]; positivity
  have vc : Continuous v := continuous_iff_continuousAt.mpr (fun y=>(hv y).continuousAt)
  have Kc : Continuous K := (Real.continuous_sin.pow 3).mul
    (Real.continuous_exp.comp (continuous_const.mul vc))
  have Ec : Continuous E := Real.continuous_sin.mul ((hd.pow 2).add (hB.pow 2))
  have Ac : Continuous A :=
    ((continuous_const.mul (Real.continuous_sin.pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul vc))).mul hB
  have H (y : ℝ) (hy : y∈Icc (0:ℝ) Real.pi) : |A y|≤b*E y+b⁻¹*K y := by
    have s := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
    have z : 0≤Real.sin y*Real.exp (2*v y) := mul_nonneg s (Real.exp_pos _).le
    have sq := sq_nonneg (b*|B y|-Real.sin y*Real.exp (2*v y))
    have q : 2*(Real.sin y*Real.exp (2*v y))*|B y|≤b*B y^2+b⁻¹*(Real.sin y*Real.exp (2*v y))^2 := by
      apply (mul_le_mul_iff_left₀ bp).mp
      field_simp [bp.ne']
      nlinarith [sq, sq_abs (B y)]
    have P := mul_le_mul_of_nonneg_left q s
    have ex : Real.exp (2*v y)^2=Real.exp (4*v y) := by rw [pow_two,←Real.exp_add];congr 1;ring
    unfold A E K
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),
      abs_of_nonneg (sq_nonneg (Real.sin y)),abs_of_nonneg (Real.exp_pos _).le]
    rw [mul_pow,ex] at P
    have nn := mul_nonneg (mul_nonneg bp.le s) (sq_nonneg (d y))
    nlinarith only [P,nn]
  have H1 : 8*|J|≤b*D+b⁻¹*(∫ y in (0:ℝ)..Real.pi,K y) := by
    change |∫ y in (0:ℝ)..Real.pi,A y|=8*|J| at jump
    rw [←jump]
    calc _≤∫ y in (0:ℝ)..Real.pi,|A y|:=intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _≤∫ y in (0:ℝ)..Real.pi,b*E y+b⁻¹*K y:=
        intervalIntegral.integral_mono_on Real.pi_pos.le (Ac.abs.intervalIntegrable _ _)
          (((Ec.const_mul b).add (Kc.const_mul b⁻¹)).intervalIntegrable _ _) H
      _= _:=by
        rw [intervalIntegral.integral_add ((Ec.intervalIntegrable _ _).const_mul b) ((Kc.intervalIntegrable _ _).const_mul b⁻¹),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
        rfl
  have bD : b*D≤4*|J| := by
    dsimp [b]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity:0<D+1)).2
    linarith only [jpos]
  have low : 16*|J|^2≤(D+1)*(∫ y in (0:ℝ)..Real.pi,K y) := by
    have H2 : 4*|J|≤ b⁻¹*(∫ y in (0:ℝ)..Real.pi,K y) := by linarith only [H1,bD]
    have H3 := mul_le_mul_of_nonneg_left H2 bp.le
    rw [show b*(b⁻¹*(∫ y in (0:ℝ)..Real.pi,K y))=(∫ y in (0:ℝ)..Real.pi,K y) by field_simp [bp.ne'] ] at H3
    dsimp [b] at H3
    have H4 : 16*|J|^2/(D+1)≤(∫ y in (0:ℝ)..Real.pi,K y) := by
      calc 16*|J|^2/(D+1)=(4*|J|/(D+1))*(4*|J|):=by ring
        _≤_:=H3
    simpa [mul_comm] using (div_le_iff₀ (by positivity:0<D+1)).mp H4
  have upper (y : ℝ) (hy : y∈Ioo (0:ℝ) Real.pi) :
      K y≤8*Real.exp (4*v (Real.pi/2)+(3/2)*D) := by
    have H := polar_difference hd hB hv (show 0<(3/4:ℝ) by norm_num) hy
    have H' : 4*v y≤4*v (Real.pi/2)+(3/2)*D+3*|polarLog y| := by
      change |v y-v (Real.pi/2)| ≤ (3/4:ℝ)/2*D+(1/(2*(3/4:ℝ)))*|polarLog y| at H
      linarith only [H,le_abs_self (v y-v (Real.pi/2)),abs_nonneg (polarLog y)]
    have sy := (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).le
    have s := polarLog_exp_abs_le hy
    calc K y≤Real.sin y^3*Real.exp (4*v (Real.pi/2)+(3/2)*D+3*|polarLog y|):=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H') (by positivity)
      _=Real.exp (4*v (Real.pi/2)+(3/2)*D)*(Real.sin y*Real.exp |polarLog y|)^3:=by
        have E : Real.exp (3*|polarLog y|)=Real.exp |polarLog y|^3 := by
          simpa using Real.exp_nat_mul |polarLog y| 3
        rw [Real.exp_add,E,mul_pow];ring
      _≤_:=by
        have P := pow_le_pow_left₀ (mul_nonneg sy (Real.exp_pos _).le) s 3
        calc _≤Real.exp (4*v (Real.pi/2)+(3/2)*D)*(2:ℝ)^3:=
          mul_le_mul_of_nonneg_left P (Real.exp_pos _).le
          _=_:=by ring
  have Ku : (∫ y in (0:ℝ)..Real.pi,K y)≤8*Real.pi*Real.exp (4*v (Real.pi/2)+(3/2)*D) := by
    have I := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) Real.pi_pos.le
      (Kc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) upper
    rw [intervalIntegral.integral_const] at I
    simp at I
    linarith only [I]
  have l := low.trans (mul_le_mul_of_nonneg_left Ku (by positivity:0≤D+1))
  have hpos : 0<2*|J|^2/Real.pi/(D+1) := by positivity
  have l2 : 2*|J|^2/Real.pi/(D+1)≤Real.exp (4*v (Real.pi/2)+(3/2)*D) := by
    apply (div_le_iff₀ (by positivity:0<D+1)).2
    apply (div_le_iff₀ Real.pi_pos).2
    linarith only [l]
  have L := Real.log_le_log hpos l2
  rw [Real.log_div (by positivity:2*|J|^2/Real.pi≠0) (by positivity:D+1≠0),Real.log_exp] at L
  have LD := Real.log_le_sub_one_of_pos (show 0<(D+1)/8 by positivity)
  rw [Real.log_div (by positivity:D+1≠0) (by norm_num:(8:ℝ)≠0)] at LD
  have midneg : 2*max (-v (Real.pi/2)) 0≤(13/16)*D+|(Real.log (2*|J|^2/Real.pi)-Real.log 8)/2| := by
    rcases le_total 0 (-v (Real.pi/2)) with h|h
    · rw [max_eq_left h]
      linarith only [L,LD,le_abs_self ((Real.log (2*|J|^2/Real.pi)-Real.log 8)/2),
        neg_le_abs ((Real.log (2*|J|^2/Real.pi)-Real.log 8)/2)]
    · rw [max_eq_right h]
      simp only [mul_zero]
      positivity
  have diff := polar_difference_integral hd hB hv (show 0<(1/8:ℝ) by norm_num)
  have npoint (y : ℝ) (hy : y∈Icc (0:ℝ) Real.pi) :
      Real.sin y*max (-v y) 0≤Real.sin y*max (-v (Real.pi/2)) 0+
        Real.sin y*|v y-v (Real.pi/2)| := by
    have H : max (-v y) 0≤max (-v (Real.pi/2)) 0+|v y-v (Real.pi/2)| := by
      apply max_le
      · linarith only [le_max_left (-v (Real.pi/2)) 0,neg_le_abs (v y-v (Real.pi/2))]
      · positivity
    exact (mul_le_mul_of_nonneg_left H (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)).trans_eq (by ring)
  have nc : Continuous (fun y=>Real.sin y*max (-v y) 0) := Real.continuous_sin.mul (vc.neg.max continuous_const)
  have mc : Continuous (fun y=>Real.sin y*max (-v (Real.pi/2)) 0) := Real.continuous_sin.mul continuous_const
  have dc : Continuous (fun y=>Real.sin y*|v y-v (Real.pi/2)|) :=
    Real.continuous_sin.mul (vc.sub continuous_const).abs
  have I := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le (nc.intervalIntegrable _ _)
    ((mc.add dc).intervalIntegrable _ _) npoint
  change (∫ y in (0:ℝ)..Real.pi,Real.sin y*max (-v y) 0)≤
    ∫ y in (0:ℝ)..Real.pi,Real.sin y*max (-v (Real.pi/2)) 0+Real.sin y*|v y-v (Real.pi/2)| at I
  rw [intervalIntegral.integral_add (mc.intervalIntegrable _ _) (dc.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,integral_sin] at I
  simp at I
  change (∫ y in (0:ℝ)..Real.pi,Real.sin y*|v y-v (Real.pi/2)|)≤(1/8)*D+Real.pi/(1/8) at diff
  unfold polarConstant
  change _≤(15/16)*D+_
  linarith only [I,midneg,diff]

end TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessPolar
