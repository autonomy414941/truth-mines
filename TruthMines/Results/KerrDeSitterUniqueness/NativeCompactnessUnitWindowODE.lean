/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Uniform scalar coercivity on periodic intervals

A periodic twice differentiable function satisfying
f'' ≤ C - c |f| has uniform value and derivative bounds independent
of its period. If a nonnegative physical energy is further controlled
by the second derivative on an interval, its integral is at most a
fixed constant times one plus the interval length.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Function MeasureTheory
open scoped Topology Interval

namespace TruthMines.Results.KerrDeSitterUniqueness.UnitWindowODE

private theorem second_nonneg_at_min {f d dd : ℝ→ℝ}
    (hf : ∀ x,HasDerivAt f (d x) x) (hd : ∀ x,HasDerivAt d (dd x) x)
    (hdd : Continuous dd) {a : ℝ} (hmin : ∀ x,f a≤f x) : 0≤dd a := by
  have hm : IsMinOn f univ a := fun x _=>hmin x
  have hda : d a=0 := (hm.isLocalMin univ_mem).hasDerivAt_eq_zero (hf a)
  by_contra! hneg
  have hev : ∀ᶠ x in 𝓝 a, dd x<0 := hdd.continuousAt.eventually_lt continuousAt_const hneg
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hev
  let b := a+δ/2
  have hab : a<b := by dsimp [b]; linarith
  let H (x : ℝ) (hx : x∈Ioo a b) : d x<0 := by
    obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope d dd hx.1
      (fun _ _=>(hd _).continuousAt.continuousWithinAt) (fun _ _=>hd _)
    have htd : dist t a<δ := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      dsimp [b] at hx
      linarith [ht.2,hx.2]
    have hn := he htd
    rw [hda,sub_zero] at H
    have H' : d x/(x-a)<0 := H ▸ hn
    have hh := (div_lt_iff₀ (sub_pos.mpr hx.1)).mp H'
    simpa using hh
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f d hab
    (fun _ _=>(hf _).continuousAt.continuousWithinAt) (fun _ _=>hf _)
  have hneg' : (f b-f a)/(b-a)<0 := ht' ▸ H t ht
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hmin b)) (sub_nonneg.mpr hab.le))) hneg'

private theorem quadratic_upper_support {f d dd : ℝ→ℝ} {C : ℝ}
    (hf : ∀ x,HasDerivAt f (d x) x) (hd : ∀ x,HasDerivAt d (dd x) x)
    (hC : ∀ x,dd x≤C) (x y : ℝ) :
    f y≤f x+d x*(y-x)+C/2*(y-x)^2 := by
  let g (t : ℝ) := f t-d x*(t-x)-C/2*(t-x)^2
  let D (t : ℝ) := d t-d x-C*(t-x)
  have hg (t : ℝ) : HasDerivAt g (D t) t := by
    have ht : HasDerivAt (fun z:ℝ=>z-x) 1 t := (hasDerivAt_id t).sub_const x
    have h1 : HasDerivAt (fun z:ℝ=>d x*(z-x)) (d x) t := by simpa using ht.const_mul (d x)
    have h2 : HasDerivAt (fun z:ℝ=>C/2*(z-x)^2) (C*(t-x)) t := by
      convert (ht.pow 2).const_mul (C/2) using 1
      ring
    exact ((hf t).sub h1).sub h2
  have hD (t : ℝ) : HasDerivAt D (dd t-C) t := by
    have h1 : HasDerivAt (fun z:ℝ=>C*(z-x)) C t := by
      simpa using (((hasDerivAt_id t).sub_const x).const_mul C)
    exact ((hd t).sub_const (d x)).sub h1
  have ha := antitone_of_hasDerivAt_nonpos hD (fun t=>sub_nonpos.mpr (hC t))
  have hx : D x=0 := by simp [D]
  have hle : g y≤g x := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope g D h
        (fun _ _=>(hg _).continuousAt.continuousWithinAt) (fun _ _=>hg _)
      have hdt : D t≤0 := (ha ht.1.le).trans_eq hx
      have H := (div_le_iff₀ (sub_pos.mpr h)).mp (ht' ▸ hdt)
      linarith
    · rw [h]
    · obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope g D h
        (fun _ _=>(hg _).continuousAt.continuousWithinAt) (fun _ _=>hg _)
      have hdt : 0≤D t := hx.symm.le.trans (ha ht.2.le)
      have H := (le_div_iff₀ (sub_pos.mpr h)).mp (ht' ▸ hdt)
      linarith
  dsimp [g] at hle
  linarith

private theorem abs_image_sub_le {f d : ℝ→ℝ} {D a b : ℝ}
    (hf : ∀ x,HasDerivAt f (d x) x) (hD : ∀ x,|d x|≤D) (hab : a≤b) :
    |f b-f a|≤D*(b-a) := by
  rcases hab.lt_or_eq with lt|eq
  · obtain ⟨x,hx,H⟩ := exists_hasDerivAt_eq_slope f d lt
      (fun _ _=>(hf _).continuousAt.continuousWithinAt) (fun _ _=>hf _)
    have he : f b-f a=d x*(b-a) := ((eq_div_iff (sub_ne_zero.mpr lt.ne')).1 H).symm
    rw [he,abs_mul,abs_of_pos (sub_pos.mpr lt)]
    exact mul_le_mul_of_nonneg_right (hD x) (sub_nonneg.mpr hab)
  · simp [eq]

/-- Genuine uniform bounds from scalar periodic differential
coercivity. The derivative bound does not depend on the period. -/
theorem periodic_coercive_bounds {C c : ℝ} (hC : 0<C) (hc : 0<c) :
    ∃ B>0,∃ D>0,∀ (f d dd : ℝ→ℝ) {P : ℝ}, 0<P→Periodic f P→
      (∀ x,HasDerivAt f (d x) x)→(∀ x,HasDerivAt d (dd x) x)→
      Continuous dd→(∀ x,dd x≤C-c*|f x|)→∀ x,|f x|≤B∧|d x|≤D := by
  let K := C/c
  let A := 2*C*((1+c)/c)
  let A₀ := 2*C*(C/c+K)
  let D := 1+A+A₀
  let B := K+C/c+((1+c)/c)*D
  have hK : 0<K := div_pos hC hc
  have hA : 0≤A := by dsimp [A]; positivity
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  have hD : 0<D := by dsimp [D]; linarith
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨B,hB,D,hD,?_⟩
  intro f d dd P hP hp hf hd hdd hineq x
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t=>(hf t).continuousAt
  have hk := hp.compact_of_continuous hP.ne' hfc
  obtain ⟨m,hm,hmin⟩ := hk.exists_isMinOn (range_nonempty f) continuous_id.continuousOn
  obtain ⟨a,ha⟩ := hm
  have hmin' (t : ℝ) : f a≤f t := by
    rw [ha]
    exact hmin (mem_range_self t)
  have hdd0 := second_nonneg_at_min hf hd hdd hmin'
  have hamin : |f a|≤K := by
    apply (le_div_iff₀ hc).2
    nlinarith only [hdd0,hineq a]
  have hlow (t : ℝ) : -K≤f t := by linarith [abs_le.mp hamin,hmin' t]
  obtain ⟨M,hM,hmax⟩ := hk.exists_isMaxOn (range_nonempty f) continuous_id.continuousOn
  obtain ⟨b,hb⟩ := hM
  have hmax' (t : ℝ) : f t≤f b := by
    rw [hb]
    exact hmax (mem_range_self t)
  have hxx (t : ℝ) : d t ^ 2≤2*C*(f t+K) := by
    have hC' (t:ℝ) : dd t≤C := (hineq t).trans (by nlinarith [mul_nonneg hc.le (abs_nonneg (f t))])
    have E := quadratic_upper_support hf hd hC'
      t (t-d t/C)
    have L := hlow (t-d t/C)
    have e : f t+d t*(t-d t/C-t)+C/2*(t-d t/C-t)^2=f t-(d t)^2/(2*C) := by
      field_simp [hC.ne']
      ring
    rw [e] at E
    have H' : (d t)^2/(2*C)≤f t+K := by linarith
    have T := (div_le_iff₀ (by positivity : 0<2*C)).1 H'
    nlinarith only [T]
  let D₀ := Real.sqrt (2*C*(f b+K))
  have hDb : 0≤D₀ := Real.sqrt_nonneg _
  have hDsq : D₀^2=2*C*(f b+K) := Real.sq_sqrt (by
    exact mul_nonneg (by positivity) (by linarith [hlow b]))
  have hder (t : ℝ) : |d t|≤D₀ := by
    have H := (hxx t).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hmax' t) (le_refl K)) (by positivity : 0≤2*C))
    rw [← hDsq] at H
    exact (sq_le_sq₀ (abs_nonneg _) hDb).mp (by simpa [sq_abs] using H)
  have hnear (t : ℝ) (ht : t∈Icc b (b+1)) : f b-D₀≤f t := by
    have H := abs_image_sub_le hf hder ht.1
    have H' : D₀*(t-b)≤D₀ := by
      nlinarith only [mul_le_mul_of_nonneg_left (show t-b≤1 by linarith [ht.2]) hDb]
    linarith [le_abs_self (f b-f t),abs_sub_comm (f b) (f t)]
  have hdj := exists_hasDerivAt_eq_slope d dd (show b<b+1 by linarith)
    (fun _ _=>(hd _).continuousAt.continuousWithinAt) (fun _ _=>hd _)
  obtain ⟨t,ht,ht'⟩ := hdj
  have H : c*f b≤C+(1+c)*D₀ := by
    have hdb : d b=0 := by
      have hm' : IsMaxOn f univ b := fun z _=>hmax' z
      exact (hm'.isLocalMax univ_mem).hasDerivAt_eq_zero (hf b)
    rw [hdb,sub_zero,show b+1-b=1 by ring,div_one] at ht'
    have htnear := hnear t (Ioo_subset_Icc_self ht)
    have htineq := hineq t
    have htder := hder (b+1)
    nlinarith only [ht',htineq,
      mul_le_mul_of_nonneg_left (le_abs_self (f t)) hc.le,
      mul_le_mul_of_nonneg_left htnear hc.le,(abs_le.mp htder).1,hDb]
  have H' : f b≤C/c+((1+c)/c)*D₀ := by
    have E : f b≤(C+(1+c)*D₀)/c := (le_div_iff₀ hc).2 (by nlinarith only [H])
    convert E using 1
    ring
  have Hsq : D₀^2≤A*D₀+A₀ := by
    rw [hDsq]
    have he := mul_le_mul_of_nonneg_left (add_le_add H' (le_refl K)) (by positivity : 0≤2*C)
    dsimp [A,A₀]
    nlinarith only [he]
  have hDD : D₀≤D := by
    by_contra! h
    have h1 : 1≤D₀ := by dsimp [D] at h; linarith
    have h2 : A+A₀<D₀ := by dsimp [D] at h; linarith
    have hmul := mul_pos (show 0<D₀ by linarith) (sub_pos.mpr h2)
    have hmul2 := mul_le_mul_of_nonneg_left h1 hA₀
    nlinarith only [Hsq,hmul,hmul2]
  constructor
  · apply abs_le.mpr
    have hb0 : f b≤C/c+((1+c)/c)*D :=
      H'.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hDD (by positivity)))
    dsimp [B]
    constructor
    · have hrest : 0≤C/c+((1+c)/c)*D := by positivity
      linarith only [hlow x,hrest]
    · linarith [hmax' x,hb0,hK]
  · exact (hder x).trans hDD

/-- The actual energy on an interval, bounded independently of the
period of its twice differentiable scalar control. -/
theorem periodic_coercive_interval_energy {C c : ℝ} (hC : 0<C) (hc : 0<c) :
    ∃ K>0,∀ (f d dd E : ℝ→ℝ) {P : ℝ},0<P→Periodic f P→
      (∀ x,HasDerivAt f (d x) x)→(∀ x,HasDerivAt d (dd x) x)→
      Continuous dd→(∀ x,dd x≤C-c*|f x|)→Continuous E→
      ∀ a b,a≤b→(∀ x∈Icc a b,dd x≤C-c*E x)→
      (∫ x in a..b,E x)≤K*(1+(b-a)) := by
  obtain ⟨B,hB,D,hD,H⟩ := periodic_coercive_bounds hC hc
  refine ⟨(C+2*D)/c,by positivity,?_⟩
  intro f d dd E P hp hper hf hder hdd hco hE a b hab hbound
  have Hd := H f d dd hp hper hf hder hdd hco
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hab
    (hdd.intervalIntegrable a b)
    ((continuous_const.sub (continuous_const.mul hE)).intervalIntegrable a b) hbound
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hder x) (hdd.intervalIntegrable a b)
  have hi₁ : IntervalIntegrable (fun _ : ℝ=>C) volume a b := continuous_const.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x : ℝ=>c*E x) volume a b :=
    (continuous_const.mul hE).intervalIntegrable _ _
  rw [hFTC] at hi
  change d b-d a≤∫ x in a..b,C-c*E x at hi
  rw [intervalIntegral.integral_sub hi₁ hi₂,intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at hi
  have H1 : c*(∫ x in a..b,E x)≤C*(b-a)+2*D := by
    simp only [smul_eq_mul] at hi
    linarith only [hi,(abs_le.mp (Hd a).2).2,(abs_le.mp (Hd b).2).1]
  exact ((le_div_iff₀ hc).2 (by linarith only [H1]) :
      (∫ x in a..b,E x)≤(C*(b-a)+2*D)/c).trans (by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr hab),hC.le])

end TruthMines.Results.KerrDeSitterUniqueness.UnitWindowODE
end
