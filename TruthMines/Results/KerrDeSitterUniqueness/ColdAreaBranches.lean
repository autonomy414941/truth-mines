/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Cold and Nariai area branches at fixed spin

The strict stability inequality places the dimensionless area in the
open interval between the two roots of the exact extremal charge
curve. The double-root formulas for the Kerr radial polynomial
identify the sign of its second derivative on those two branches. -/

@[expose] public noncomputable section
open Set Real
namespace TruthMines.Results.KerrDeSitterUniqueness.ColdArea

def spinPolynomial (L : ℝ) : ℝ := L^2*(1-L)*(1-L/3)

def criticalArea : ℝ := (3-Real.sqrt 3)/2

def peakSpinSquared : ℝ := (2*Real.sqrt 3-3)/4

theorem criticalArea_mem : criticalArea ∈ Ioo (0:ℝ) 1 := by
  have h : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (3:ℝ)
  unfold criticalArea
  constructor <;> nlinarith

theorem spinPolynomial_derivative (L : ℝ) :
    HasDerivAt spinPolynomial (2*L/3*(3-6*L+2*L^2)) L := by
  unfold spinPolynomial
  have h1 := (hasDerivAt_id L).pow 2
  have h2 := (hasDerivAt_id L).const_sub 1
  have h3 := ((hasDerivAt_id L).div_const 3).const_sub 1
  convert (h1.mul h2).mul h3 using 1
  · funext t; simp
  · simp; ring

theorem spinPolynomial_continuous : Continuous spinPolynomial := by
  unfold spinPolynomial
  fun_prop

theorem critical_factor (L : ℝ) :
    3-6*L+2*L^2=2*(L-criticalArea)*(L-(3+Real.sqrt 3)/2) := by
  unfold criticalArea
  ring_nf
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem spinPolynomial_at_critical : spinPolynomial criticalArea=peakSpinSquared := by
  have h : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold spinPolynomial criticalArea peakSpinSquared
  ring_nf
  nlinarith only [h, congrArg (fun z:ℝ=>z*Real.sqrt 3) h,
    congrArg (fun z:ℝ=>z^2) h]

theorem spinPolynomial_mono : StrictMonoOn spinPolynomial (Icc 0 criticalArea) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) spinPolynomial_continuous.continuousOn
  intro L hL
  rw [interior_Icc] at hL
  rw [(spinPolynomial_derivative L).deriv,critical_factor]
  have ht : L-(3+Real.sqrt 3)/2<0 := by
    have h := hL.2
    unfold criticalArea at h
    linarith [Real.sqrt_nonneg (3:ℝ)]
  exact mul_pos (by positivity [hL.1]) (mul_pos_of_neg_of_neg
    (by linarith [hL.2] : 2*(L-criticalArea)<0) ht)

theorem spinPolynomial_anti : StrictAntiOn spinPolynomial (Icc criticalArea 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) spinPolynomial_continuous.continuousOn
  intro L hL
  rw [interior_Icc] at hL
  rw [(spinPolynomial_derivative L).deriv,critical_factor]
  have h0 : 0<L := criticalArea_mem.1.trans hL.1
  have ht : L-(3+Real.sqrt 3)/2<0 := by linarith [hL.2,Real.sqrt_nonneg (3:ℝ)]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg
    (by linarith [hL.1] : 0<2*(L-criticalArea)) ht)

/-- The two roots are both strict interior roots and the superlevel
region is exactly the open interval between them. -/
theorem cold_nariai_roots {j : ℝ} (hj : 0<j) (hmax : j<peakSpinSquared) :
    ∃ l u : ℝ, l∈Ioo 0 criticalArea ∧ u∈Ioo criticalArea 1 ∧
      spinPolynomial l=j ∧ spinPolynomial u=j ∧
      (∀ L∈Icc (0:ℝ) 1, j<spinPolynomial L ↔ l<L ∧ L<u) ∧
      (∀ x∈Icc 0 criticalArea,spinPolynomial x=j→x=l) ∧
      (∀ x∈Icc criticalArea 1,spinPolynomial x=j→x=u) := by
  have hc0 := criticalArea_mem.1
  have hc1 := criticalArea_mem.2
  have h0 : spinPolynomial 0 = 0 := by simp [spinPolynomial]
  have h1 : spinPolynomial 1 = 0 := by simp [spinPolynomial]
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc hc0.le
    spinPolynomial_continuous.continuousOn
    (show j∈Icc (spinPolynomial 0) (spinPolynomial criticalArea) by
      rw [h0,spinPolynomial_at_critical]; exact ⟨hj.le,hmax.le⟩)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' hc1.le
    spinPolynomial_continuous.continuousOn
    (show j∈Icc (spinPolynomial 1) (spinPolynomial criticalArea) by
      rw [h1,spinPolynomial_at_critical]; exact ⟨hj.le,hmax.le⟩)
  have hl0 : 0<l := by
    rcases eq_or_lt_of_le hl.1 with e|e
    · rw [←e,h0] at el
      linarith
    · exact e
  have hlc : l<criticalArea := by
    rcases eq_or_lt_of_le hl.2 with e|e
    · rw [e,spinPolynomial_at_critical] at el
      linarith
    · exact e
  have huc : criticalArea<u := by
    rcases eq_or_lt_of_le hu.1 with e|e
    · rw [←e,spinPolynomial_at_critical] at eu
      linarith
    · exact e
  have hu1 : u<1 := by
    rcases eq_or_lt_of_le hu.2 with e|e
    · rw [e,h1] at eu
      linarith
    · exact e
  refine ⟨l,u,⟨hl0,hlc⟩,⟨huc,hu1⟩,el,eu,?_,?_,?_⟩
  · intro L hL
    by_cases hc : L≤criticalArea
    · have hL' : L∈Icc 0 criticalArea := ⟨hL.1,hc⟩
      rw [←el, spinPolynomial_mono.lt_iff_lt hl hL']
      exact ⟨fun h => ⟨h,hc.trans_lt huc⟩,fun h=>h.1⟩
    · have hc' : criticalArea<L := lt_of_not_ge hc
      have hL' : L∈Icc criticalArea 1 := ⟨hc'.le,hL.2⟩
      constructor
      · intro H
        refine ⟨hlc.trans hc',?_⟩
        by_contra! h
        have e:=spinPolynomial_anti.antitoneOn hu hL' h
        linarith
      · intro H
        have e:=spinPolynomial_anti hL' hu H.2
        linarith
  · intro x hx e
    exact spinPolynomial_mono.injOn hx hl (e.trans el.symm)
  · intro x hx e
    exact spinPolynomial_anti.injOn hx hu (e.trans eu.symm)

/-- Strict area-spin inequality, squared in dimensionless variables. -/
theorem strict_spin_polynomial {Λ R2 J : ℝ} (hΛ : 0<Λ) (_hR : 0<R2)
    (hL : Λ*R2<1)
    (h : |J|<R2/2*Real.sqrt ((1-Λ*R2)*(1-Λ*R2/3))) :
    4*(Λ*J)^2 < spinPolynomial (Λ*R2) := by
  have C : 0≤(1-Λ*R2)*(1-Λ*R2/3) := by
    exact mul_nonneg (by linarith) (by linarith)
  have H := mul_lt_mul_of_pos_left h (show 0<2*Λ by positivity)
  have H' : 2*Λ*|J| < (Λ*R2)*Real.sqrt ((1-Λ*R2)*(1-Λ*R2/3)) := by linarith
  have hl : 0≤2*Λ*|J| := by positivity
  have hr := hl.trans H'.le
  have hs := (sq_lt_sq₀ hl hr).2 H'
  simp only [mul_pow, sq_abs, Real.sq_sqrt C] at hs
  unfold spinPolynomial
  nlinarith only [hs]

/-- Exact double-root angular parameter in units `v=Λ*r_e²`. -/
def doubleRootW (v:ℝ) : ℝ := v*(1-v)/(1+v/3)

/-- The dimensionless horizon area of a Kerr double root. -/
def doubleRootArea (v:ℝ) : ℝ := (v+doubleRootW v)/(1+doubleRootW v/3)

def doubleRootSpinSquared (v:ℝ) : ℝ :=
  v*doubleRootW v*(1-(2*v+doubleRootW v)/3)^2/(1+doubleRootW v/3)^4

def doubleRootSecond (v:ℝ) : ℝ := (1-2*v-v^2/3)/(1+v/3)

private theorem doubleRootW_frac {v:ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    doubleRootW v=3*v*(1-v)/(3+v) := by
  have h3 : 3+v≠0 := by linarith [hv.1]
  unfold doubleRootW
  rw [show 1+v/3=(3+v)/3 by ring]
  field_simp [h3]

private theorem doubleRootXi_frac {v:ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    1+doubleRootW v/3=(3-v)*(1+v)/(3+v) := by
  rw [doubleRootW_frac hv]
  field_simp [show 3+v≠0 by linarith [hv.1]]
  ring

private theorem doubleRootMass_frac {v:ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    1-(2*v+doubleRootW v)/3=(3-v)^2/(3*(3+v)) := by
  rw [doubleRootW_frac hv]
  field_simp [show 3+v≠0 by linarith [hv.1]]
  ring

theorem doubleRootArea_eq {v:ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    doubleRootArea v=2*v/(1+v) := by
  unfold doubleRootArea
  rw [doubleRootXi_frac hv,doubleRootW_frac hv]
  field_simp [show 3+v≠0 by linarith [hv.1],
    show 1+v≠0 by linarith [hv.1],show 3-v≠0 by linarith [hv.2]]
  ring

theorem doubleRootSpin_sq {v:ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    4*doubleRootSpinSquared v=spinPolynomial (doubleRootArea v) := by
  rw [doubleRootArea_eq hv]
  unfold doubleRootSpinSquared spinPolynomial
  rw [doubleRootXi_frac hv,doubleRootMass_frac hv,doubleRootW_frac hv]
  field_simp [show 3+v≠0 by linarith [hv.1],
    show 1+v≠0 by linarith [hv.1],show 3-v≠0 by linarith [hv.2]]
  ring

theorem doubleRootSecond_sign {v:ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    (0<doubleRootSecond v ↔ doubleRootArea v<criticalArea) ∧
      (doubleRootSecond v<0 ↔ criticalArea<doubleRootArea v) := by
  let L := doubleRootArea v
  have hL : L∈Ioo (0:ℝ) 1 := by
    dsimp [L]
    rw [doubleRootArea_eq hv]
    constructor
    · exact div_pos (mul_pos (by norm_num) hv.1) (by linarith [hv.1])
    · apply (div_lt_iff₀ (show 0<1+v by linarith [hv.1])).2
      linarith [hv.2]
  have hp : 0<1+v/3 := by linarith [hv.1]
  have he : 3*(1+v/3)*doubleRootSecond v =
      (1+v)^2*(3-6*L+2*L^2) := by
    dsimp [L]
    rw [doubleRootArea_eq hv]
    unfold doubleRootSecond
    rw [show 1+v/3=(3+v)/3 by ring]
    field_simp [show 3+v≠0 by linarith [hv.1],show (1+v:ℝ)≠0 by linarith [hv.1]]
    ring
  have hj : (3+Real.sqrt 3)/2>L := by linarith [hL.2,Real.sqrt_nonneg (3:ℝ)]
  have H : 3*(1+v/3)*doubleRootSecond v = 2*(1+v)^2*((3+Real.sqrt 3)/2-L)*(criticalArea-L) := by
    rw [he,critical_factor]
    ring
  have A : 0<3*(1+v/3) := by positivity
  have B : 0<2*(1+v)^2*((3+Real.sqrt 3)/2-L) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hv.1]))) (sub_pos.mpr hj)
  constructor
  · rw [← mul_pos_iff_of_pos_left A,H,mul_pos_iff_of_pos_left B,sub_pos]
  · change doubleRootSecond v<0 ↔ criticalArea<L
    constructor
    · intro hn
      by_contra! h
      have hn' := mul_neg_of_pos_of_neg A hn
      have hp' := mul_nonneg B.le (sub_nonneg.mpr h)
      linarith [H]
    · intro hn
      by_contra! h
      have hp' := mul_nonneg A.le h
      have hn' := mul_neg_of_pos_of_neg B (sub_neg.mpr hn)
      linarith [H]
end TruthMines.Results.KerrDeSitterUniqueness.ColdArea
