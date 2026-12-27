module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBalancedSeam

/-!
# From a multiplicative seam covariance to a Wilson transfer test

A one-sided estimate on either of the two matched laws suffices.
The complementary estimate for a signed spectrum can be obtained by
a second comparison to a positive transfer. That error is paid only
on the lower side.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedSeam

open _root_.MeasureTheory WilsonSlabExit WilsonShapeTwo WilsonBallBridge.Geometry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L R L' R' : X → ℝ} {Q P : Pair} {c d x f : ℝ}

namespace Four

theorem upper_iff (h : Four μ L R L' R' (Q.small^2) Q.big)
    (hc : 0 < c) (hd : 0 < d) :
    relative μ L R (gate L L' c) (gate R R' d) ≤ x ↔
      Q.small^2 * (1-x) ≤ (1+x) * Q.big := by
  rw [h.identity hc hd, div_le_iff₀ (add_pos h.pos h.pos')]
  constructor <;> intro hx <;> linarith only [hx]

theorem lower_iff (h : Four μ L R L' R' (Q.small^2) Q.big)
    (hc : 0 < c) (hd : 0 < d) :
    -x ≤ relative μ L R (gate L L' c) (gate R R' d) ↔
      Q.big * (1-x) ≤ (1+x) * Q.small^2 := by
  rw [h.identity hc hd, le_div_iff₀ (add_pos h.pos h.pos')]
  constructor <;> intro hx <;> linarith only [hx]

theorem two_sided (h : Four μ L R L' R' (Q.small^2) Q.big)
    (hc : 0 < c) (hd : 0 < d) (hx : 0 ≤ x) (hx' : x < 1)
    (hr : Q.small^2 / Q.big ≤ (1+x)^2)
    (hl : Q.big * (1-x) ≤ (1+x) * Q.small^2) :
    |relative μ L R (gate L L' c) (gate R R' d)| ≤ x ∧
    |relative μ L R' (gate L L' c) (gate R' R d)| ≤ x := by
  rw [h.opposite hc hd, abs_neg, and_self, abs_le, h.lower_iff hc hd, h.upper_iff hc hd]
  refine ⟨hl, (mul_le_mul_of_nonneg_right ((div_le_iff₀ Q.b).mp hr)
    (sub_nonneg.mpr hx'.le)).trans ?_⟩
  have p := mul_nonneg (sq_nonneg x) (mul_nonneg (add_nonneg zero_le_one hx) Q.b.le)
  linarith only [p]

theorem ratio (h : Four μ L R L' R' (Q.small^2) Q.big)
    (hc : 0 < c) (hd : 0 < d) (hx : x < 1)
    (hr : relative μ L R (gate L L' c) (gate R R' d) ≤ x) :
    Q.small^2 / Q.big ≤ (1+x)/(1-x) := by
  rw [le_div_iff₀ (sub_pos.mpr hx), div_mul_eq_mul_div, div_le_iff₀ Q.b]
  exact (h.upper_iff hc hd).mp hr

theorem near_three {N s : ℕ} [NeZero s] {β : ℝ} (hβ : 0 ≤ β)
    (hm : Match ((adjacent 3 0.00255).pair N β s) Q f)
    (h : Four μ L R L' R' (Q.small^2) Q.big)
    (hc : 0 < c) (hd : 0 < d) (hx : x < 1)
    (hr : relative μ L R (gate L L' c) (gate R R' d) ≤ x)
    (hb : (1+x)/(1-x) * Real.exp f ≤ (1+0.00255)^2) :
    seam N β (3*s) ≤ 0.03 := by
  apply near3.close hβ
  have he := Real.exp_le_exp.mpr hm.transport
  unfold Pair.excess at he
  rw [Real.exp_add, Real.exp_log (div_pos (pow_pos (Pair.s _) _) (Pair.b _)),
    Real.exp_log (div_pos (pow_pos Q.s _) Q.b)] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (h.ratio hc hd hx hr) (Real.exp_pos _).le).trans hb)

end Four

/-- A comparison in the opposite direction suffices for the remaining
side when the auxiliary kernel itself lacks positivity. -/
theorem lower_of_comparison (hm : Match P Q f)
    (hp : P.big ≤ P.small^2) (hx : 0 ≤ x)
    (hf : (1-x) * Real.exp f ≤ 1+x) :
    Q.big * (1-x) ≤ (1+x) * Q.small^2 := by
  have he := Real.exp_le_exp.mpr hm.transport
  unfold Pair.excess at he
  rw [Real.exp_add, Real.exp_log (div_pos (pow_pos P.s _) P.b),
    Real.exp_log (div_pos (pow_pos Q.s _) Q.b)] at he
  have hr := ((one_le_div P.b).mpr hp).trans he
  rw [div_mul_eq_mul_div, le_div_iff₀ Q.b, one_mul] at hr
  rcases le_total 1 x with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos Q.b.le (sub_nonpos.mpr h)).trans
      (mul_nonneg (add_nonneg zero_le_one hx) (sq_nonneg _))
  have hb := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)
  linarith only [hb, mul_le_mul_of_nonneg_right hf (sq_nonneg Q.small)]

theorem lower_of_clipping (hm : Match P Q f)
    (hp : P.big ≤ P.small^2) (hf : f ≤ 0.0000014) :
    Q.big * (1-0.0000007) ≤ (1+0.0000007) * Q.small^2 := by
  apply lower_of_comparison hm hp (by norm_num)
  have hx := (Real.exp_le_exp.mpr hf).trans
    (Real.exp_bound' (x := 0.0000014) (by norm_num) (by norm_num) (n := 4) (by decide))
  apply (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 1-0.0000007)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedSeam
