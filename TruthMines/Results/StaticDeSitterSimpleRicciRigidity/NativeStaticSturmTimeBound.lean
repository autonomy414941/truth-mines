/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Positive Sturm comparison in the conformal time coordinate

If the original arclength derivative is A, conformal time has
u'=A/r, A'≤−k u/r for r>0. With r bounded above, the angular phase
arctan(A/u) decreases at a definite rate. The comparison works on every
finite admitted interval; it does not assume a complete trajectory. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

theorem positive_sturm_conformal_time_bound {a b k R : ℝ}
    (hab : a≤b) (hk : 0<k) (hR : 0<R)
    (u A r B : ℝ→ℝ)
    (h : ∀ t∈Icc a b, 0<u t ∧ 0<r t ∧ r t≤R ∧
      HasDerivAt u (A t/r t) t ∧ HasDerivAt A (B t) t ∧ B t≤-k*u t/r t) :
    b-a<Real.pi*R/(min k 1) := by
  let m := min k 1
  let c := m/R
  let θ : ℝ→ℝ := fun t=>Real.arctan (A t/u t)
  have hm : 0<m := lt_min hk zero_lt_one
  have hc : 0<c := div_pos hm hR
  have hθ (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt θ ((B t*u t-A t*(A t/r t))/(u t^2+A t^2)) t := by
    obtain ⟨hu,hr,hrR,hu',hA',hB⟩ := h t ht
    have hd := (hA'.div hu' hu.ne').arctan
    simp only [Pi.div_apply] at hd
    convert hd using 1
    have hp : 0<u t^2+A t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _)
    field_simp [hu.ne',hp.ne']
  have hθle (t : ℝ) (ht : t∈Icc a b) :
      (B t*u t-A t*(A t/r t))/(u t^2+A t^2)≤-c := by
    obtain ⟨hu,hr,hrR,hu',hA',hB⟩ := h t ht
    have hcr : c*r t≤m := calc
      c*r t≤c*R := mul_le_mul_of_nonneg_left hrR hc.le
      _=m := div_mul_cancel₀ _ hR.ne'
    have hck : c≤k/r t := (le_div_iff₀ hr).mpr (hcr.trans (min_le_left _ _))
    have hc1 : c≤1/r t := (le_div_iff₀ hr).mpr (hcr.trans (min_le_right _ _))
    have hB₁ : B t≤-(k/r t)*u t := by
      calc B t≤-k*u t/r t := hB
           _=-(k/r t)*u t := by ring
    have hB₂ := mul_le_mul_of_nonneg_right hB₁ hu.le
    have hB₃ := mul_le_mul_of_nonneg_right hck (sq_nonneg (u t))
    have hB₄ := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (A t))
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _))).mpr
    rw [show A t*(A t/r t)= (1/r t)*(A t)^2 by ring]
    nlinarith only [hB₂,hB₃,hB₄]
  let f : ℝ→ℝ := fun t=>θ t+c*t
  have hf (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt f ((B t*u t-A t*(A t/r t))/(u t^2+A t^2)+c) t :=
    (hθ t ht).add (by simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul c)
  have hanti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht=>(hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht=>(hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t (interior_subset ht)).deriv]
      linarith [hθle t (interior_subset ht)]
  have hh := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change θ b+c*b≤θ a+c*a at hh
  have ha := Real.arctan_lt_pi_div_two (A a/u a)
  have hb := Real.neg_pi_div_two_lt_arctan (A b/u b)
  change θ a<Real.pi/2 at ha
  change -(Real.pi/2)<θ b at hb
  have hlt : c*(b-a)<Real.pi := by linarith
  apply (lt_div_iff₀ hm).mpr
  have hh' := (div_lt_iff₀ hR).mp (show (b-a)*m/R<Real.pi by
    calc
      (b-a)*m/R=c*(b-a) := by dsimp [c]; ring
      _<Real.pi := hlt)
  exact hh'

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
