/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # Weighted integrability excludes the growing line modes

The weight (1+y²)⁻¹ excludes any nonzero affine slope or a
growing exponential. This is the real one-dimensional step in
the harmonic-cylinder argument of §6.4. All integrability is
with respect to the actual Lebesgue measure on the whole line. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem weightedLine_no_linear_growth {g : ℝ→ℝ}
    (hI : Integrable (fun y=>|g y|/(1+y^2))) {d R : ℝ} (hd : 0<d) (hR : 1≤R)
    (hg : ∀ y>R,d*y≤|g y|) : False := by
  have hJ : IntegrableOn (fun y=>|g y|/(1+y^2)) (Ioi R) volume := hI.integrableOn
  have K : IntegrableOn (fun y=>(2/d)*(|g y|/(1+y^2))) (Ioi R) volume := hJ.const_mul _
  apply not_integrableOn_Ioi_inv (a:=R)
  apply K.mono' ((measurable_id.inv).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h1 : 1≤y := hR.trans hy.le
  have yp : 0<y := zero_lt_one.trans_le h1
  have H : d/2*(1+y^2)≤y*|g y| := calc
    _ ≤ d*y^2 := by
      have H := mul_nonneg hd.le (show 0≤y^2-1 by nlinarith)
      linarith
    _ = y*(d*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg y hy) yp.le
  have h : (d/2)/y≤|g y|/(1+y^2) :=
    (div_le_div_iff₀ yp (by positivity)).2 (by simpa only [mul_comm y |g y|] using H)
  change ‖y⁻¹‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr yp.le)]
  calc
    y⁻¹ = (2/d)*((d/2)/y) := by field_simp [hd.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem weightedLine_reflect {g : ℝ→ℝ}
    (hI : Integrable (fun y=>|g y|/(1+y^2))) :
    Integrable (fun y=>|g (-y)|/(1+y^2)) := by
  have H := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hI
  convert H using 1
  funext y
  change |g (-y)|/(1+y^2)=|g (-y)|/(1+(-y)^2)
  rw [neg_sq]

private theorem weightedLine_affine_slope {g : ℝ→ℝ} {A B : ℝ}
    (hI : Integrable (fun y=>|g y|/(1+y^2))) (hg : ∀ y,g y=A*y+B) : A=0 := by
  by_contra hA
  let d := |A|/2
  have hd : 0<d := half_pos (abs_pos.mpr hA)
  let R := max 1 (|B|/d)
  apply weightedLine_no_linear_growth hI hd (le_max_left _ _) (R:=R)
  intro y hy
  have h := (div_lt_iff₀ hd).1 ((le_max_right 1 (|B|/d)).trans_lt hy)
  have yp : 0<y := zero_lt_one.trans_le ((le_max_left _ _).trans hy.le)
  have htri := abs_add_le (A*y+B) (-B)
  rw [show A*y+B+ -B=A*y by ring,abs_neg,abs_mul,abs_of_pos yp,←hg y] at htri
  change |A|/2*y≤|g y|
  unfold d at h
  nlinarith

theorem weightedLine_constant_of_second_zero {g g' : ℝ→ℝ}
    (hI : Integrable (fun y=>|g y|/(1+y^2)))
    (h1 : ∀ y,HasDerivAt g (g' y) y) (h2 : ∀ y,HasDerivAt g' 0 y) :
    ∀ y,g y=g 0 := by
  have H (y : ℝ) : g' y=g' 0 :=
    is_const_of_deriv_eq_zero (fun y=>(h2 y).differentiableAt) (fun y=>(h2 y).deriv) y 0
  have E (y : ℝ) : HasDerivAt (fun y=>g y-g' 0*y) 0 y := by
    have E := (h1 y).sub ((hasDerivAt_id y).const_mul (g' 0))
    convert E using 1
    · funext t
      rfl
    · rw [H,mul_one,sub_self]
  have C (y : ℝ) : g y-g' 0*y=g 0-g' 0*0 :=
    is_const_of_deriv_eq_zero (fun y=>(E y).differentiableAt) (fun y=>(E y).deriv) y 0
  have F (y : ℝ) : g y=g' 0*y+g 0 := by linarith [C y]
  have Z := weightedLine_affine_slope hI F
  intro y
  rw [F,Z,zero_mul,zero_add]

private theorem weightedLine_growing_coefficient {g : ℝ→ℝ} {k A B : ℝ} (hk : 0<k)
    (hI : Integrable (fun y=>|g y|/(1+y^2)))
    (hg : ∀ y,g y=A*Real.exp (k*y)+B*Real.exp (-k*y)) :
    A=0 := by
  by_contra hA
  let d := |A| * k/2
  have hd : 0<d := half_pos (mul_pos (abs_pos.mpr hA) hk)
  let R := max 1 (|B|/d)
  apply weightedLine_no_linear_growth hI hd (le_max_left _ _) (R:=R)
  intro y hy
  have yp : 0<y := zero_lt_one.trans_le ((le_max_left _ _).trans hy.le)
  have h := (div_lt_iff₀ hd).1 ((le_max_right 1 (|B|/d)).trans_lt hy)
  have he : k*y+1≤Real.exp (k*y) := by linarith [Real.add_one_le_exp (k*y)]
  have hn : Real.exp (-k*y)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he' := mul_le_mul_of_nonneg_left he (abs_nonneg A)
  have hn' := mul_le_mul_of_nonneg_left hn (abs_nonneg B)
  have htri := abs_add_le (A*Real.exp (k*y)+B*Real.exp (-k*y)) (-(B*Real.exp (-k*y)))
  rw [show A*Real.exp (k*y)+B*Real.exp (-k*y)+ -(B*Real.exp (-k*y))=A*Real.exp (k*y) by ring,
    abs_neg,←hg y,abs_mul,abs_mul,
    abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)] at htri
  unfold d at *
  nlinarith [abs_nonneg A]

/-- The exact two-exponential representation of an ordinary line
solution of the positive-frequency second-order equation. -/
theorem line_second_mul_expansion {g g' : ℝ→ℝ} {k : ℝ} (hk : 0<k)
    (h1 : ∀ y,HasDerivAt g (g' y) y)
    (h2 : ∀ y,HasDerivAt g' (k^2*g y) y) :
    ∃ A B : ℝ, ∀ y,g y=A*Real.exp (k*y)+B*Real.exp (-k*y) := by
  let p := fun y=>Real.exp (-k*y)*(g' y+k*g y)
  let m := fun y=>Real.exp (k*y)*(g' y-k*g y)
  have hp (y : ℝ) : HasDerivAt p 0 y := by
    have he := (Real.hasDerivAt_exp (-k*y)).comp y ((hasDerivAt_id y).const_mul (-k))
    convert he.mul ((h2 y).add ((h1 y).const_mul k)) using 1
    · funext t
      simp only [p,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
    · simp only [Pi.add_apply,Function.comp_apply]
      ring
  have hm (y : ℝ) : HasDerivAt m 0 y := by
    have he := (Real.hasDerivAt_exp (k*y)).comp y ((hasDerivAt_id y).const_mul k)
    convert he.mul ((h2 y).sub ((h1 y).const_mul k)) using 1
    · funext t
      simp only [m,Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    · simp only [Pi.sub_apply,Function.comp_apply]
      ring
  have P (y : ℝ) : p y=p 0 :=
    is_const_of_deriv_eq_zero (fun y=>(hp y).differentiableAt) (fun y=>(hp y).deriv) y 0
  have M (y : ℝ) : m y=m 0 :=
    is_const_of_deriv_eq_zero (fun y=>(hm y).differentiableAt) (fun y=>(hm y).deriv) y 0
  have EP (y : ℝ) : g' y+k*g y=p 0*Real.exp (k*y) := by
    have E := P y
    change Real.exp (-k*y)*(g' y+k*g y)=p 0 at E
    rw [show -k*y= -(k*y) by ring,Real.exp_neg] at E
    field_simp [(Real.exp_pos (k*y)).ne'] at E
    nlinarith [E]
  have EM (y : ℝ) : g' y-k*g y=m 0*Real.exp (-k*y) := by
    have E := M y
    change Real.exp (k*y)*(g' y-k*g y)=m 0 at E
    rw [show -k*y= -(k*y) by ring,Real.exp_neg]
    field_simp [(Real.exp_pos (k*y)).ne']
    linarith
  let A := p 0/(2*k)
  let B := -m 0/(2*k)
  have F (y : ℝ) : g y=A*Real.exp (k*y)+B*Real.exp (-k*y) := by
    have E : (2*k)*g y=p 0*Real.exp (k*y)-m 0*Real.exp (-k*y) := by
      linarith [EP y,EM y]
    calc
      g y=((2*k)*g y)/(2*k) := by field_simp [hk.ne']
      _ = _ := by rw [E];unfold A B;ring
  exact ⟨A,B,F⟩

/-- Both exponential coefficients of a positive-frequency weighted
solution vanish. No hypothesis of decay of derivatives is needed. -/
theorem weightedLine_zero_of_second_mul {g g' : ℝ→ℝ} {k : ℝ} (hk : 0<k)
    (hI : Integrable (fun y=>|g y|/(1+y^2)))
    (h1 : ∀ y,HasDerivAt g (g' y) y)
    (h2 : ∀ y,HasDerivAt g' (k^2*g y) y) :
    ∀ y,g y=0 := by
  obtain ⟨A,B,F⟩:=line_second_mul_expansion hk h1 h2
  have HA := weightedLine_growing_coefficient hk hI F
  have Fr (y : ℝ) : g (-y)=B*Real.exp (k*y)+A*Real.exp (-k*y) := by
    rw [F,show k*(-y)= -k*y by ring,show -k*(-y)=k*y by ring,add_comm]
  have HB := weightedLine_growing_coefficient hk (weightedLine_reflect hI) Fr
  intro y
  rw [F,HA,HB,zero_mul,zero_mul,zero_add]

end TruthMines.Results.KerrDeSitterUniqueness
