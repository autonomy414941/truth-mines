module

public import TruthMines.Results.OddTensorRank.Ellipse

/-!
# A sharper estimate at each focus

Write `w = √(1 - D)`. We keep the diameter constraint as well as the
ellipse constraint. At a touching point `t`, their two bounds for the
squared distance coincide when `D s = 2 w^4`. For `s ≤ t` and `t ≥ w`
this gives an upper bound with an error proportional to `D - t`.

The minimum estimate also allows for a corner of the distance profile.
The one-sided projections would have to be far apart if the minimum
exceeded `√5 w / 2`. This contradicts the pairwise bound on a triple.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.OddTensorRank

variable {D w t c : ℝ} {r : ℝ → ℝ}

namespace Shadow

private lemma axis_bound (g : Shadow D r t) :
    (2 - D) * g.a ≤ 2 * (1 - D) + D * g.s := by
  have h : g.b ^ 2 ≤ (2 - D - g.a)^2 :=
    pow_le_pow_left₀ g.hb (by linarith [g.perimeter]) _
  linarith [g.left,g.right]

private lemma slope_sign (hd : 0 ≤ D) (hw : 0 ≤ w) (he : w ^ 2 = 1 - D) (ht : w ≤ t) :
    D * (4 * (1-D) + D * t + 2 * (1-D)^2) ≤ 2 * t * (2-D)^2 := by
  have h1 : D ≤ 1 := by linarith [sq_nonneg w]
  have h2 : w ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
  have h3 : 4 * (1-D) + 2 * (1-D)^2 ≤ w * (1 + 6 * (1-D) + (1-D)^2) := by
    rw [← he]
    nlinarith only [mul_nonneg hw (sq_nonneg (1 - 2*w)),
      mul_nonneg (sub_nonneg.mpr h2) (pow_nonneg hw 3), pow_nonneg hw 5]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have hp : 0 ≤ 1 + 6 * (1-D) + (1-D)^2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (show D*w ≤ t by nlinarith) hp
  linarith only [h4,h5]

lemma square_cost (g : Shadow D r t) (m : Profile D r) (hd : 0 ≤ D)
    (hw : 0 ≤ w) (he : w^2 = 1-D) (ht : w ≤ t) (htD : t ≤ D)
    (hs : g.s ≤ t) : D * (r t ^ 2 - t^2) ≤ 4 * (1-D)^2 * (D-t) := by
  rcases le_total (D*g.s) (2 * (1-D)^2) with h|h
  · have hb := (g.lower D (right_mem_Icc.mpr hd)).trans
      (pow_le_pow_left₀ (m.nonneg D) m.right 2)
    linear_combination D * g.tight + D * hb + 2 * (D-t) * h
  have h1 : D ≤ 1 := by linarith [sq_nonneg w]
  have h2 : D * (4 * (1-D) + D * g.s + 2 * (1-D)^2) ≤ 2 * t * (2-D)^2 := by
    exact le_trans (by gcongr) (slope_sign hd hw he ht)
  have h3 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 2-D) g.ha)
    g.axis_bound 2
  have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr h2)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2-D)^2 by nlinarith)
  linear_combination D * (2-D)^2 * (g.tight - g.left) + D * h3 + h4

end Shadow

namespace Profile

lemma focus_sq (m : Profile D r) (hw : 0 ≤ w) (he : w^2 = 1-D)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c)
    (hct : c ≤ t) (ht : t ≤ D) (hwt : w ≤ t) :
    D * (r t ^ 2 - t^2) ≤ 4 * (1-D)^2 * (D-t) := by
  have hd := hc.1.trans hc.2
  rcases ht.eq_or_lt with e|e
  · rw [e, sub_self, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hd
      (sub_nonpos.mpr (pow_le_pow_left₀ (m.nonneg D) m.right 2))
  refine dense_right m.models e (f := fun u => D * (r u ^ 2 - u^2))
    (g := fun u => 4 * (1-D)^2 * (D-u)) (by have := m.lip.continuous; fun_prop)
    (by fun_prop) ?_
  intro u hu h
  obtain ⟨g⟩ := h ⟨(hc.1.trans hct).trans_lt hu.1, hu.2⟩
  exact g.square_cost m hd hw he (hwt.trans hu.1.le) hu.2.le
    (g.right_of_min m hc hm ⟨hct.trans_lt hu.1, hu.2⟩)

lemma focus_cost (m : Profile D r) (hd : 0 < D) (hw : 0 ≤ w) (he : w^2 = 1-D)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c)
    (hct : c ≤ t) (ht : t ≤ D) (hwt : w ≤ t) :
    r t ≤ t + 2 * w^3 * (D-t) / D := by
  have h := m.focus_sq hw he hc hm hct ht hwt
  rw [← he] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  rcases (hw.trans hwt).eq_or_lt with e|e
  · have z : w = 0 := by linarith
    have q : r t ^ 2 ≤ t ^ 2 := by
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ hd
      simpa [z] using h
    simpa [z] using mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_sq_le_sq q e.le)) hd.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  have a := mul_le_mul_of_nonneg_right hwt (mul_nonneg (pow_nonneg hw 3) (sub_nonneg.mpr ht))
  linarith only [h, a, mul_nonneg hd.le (sq_nonneg (r t - t))]

private lemma from_end (m : Profile D r) (he : w^2 = 1-D)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c) (h : 5 * w^2 / 4 < r c ^ 2) :
    (D-c+w/2)^2 + w^2 ≤ r D ^ 2 := by
  rcases hc.2.eq_or_lt with e|e
  · subst c
    linarith
  refine dense_right m.models e (f := fun u => (D-u+w/2)^2 + w^2)
    (g := fun _ => r D ^ 2) (by fun_prop) continuous_const ?_
  intro u hu hmodel
  have hu' : u ∈ Ioo 0 D := ⟨hc.1.trans_lt hu.1,hu.2⟩
  obtain ⟨g⟩ := hmodel hu'
  have hu₀ := pow_le_pow_left₀ (m.nonneg _) (hm (Ioo_subset_Icc_self hu')) 2
  have hsu := g.right_of_min m hc hm hu
  have hws : w/2 ≤ u - g.s := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hsu)
    linarith only [h,he,hu₀,g.tight,g.height]
  have low := g.lower D (right_mem_Icc.mpr (hc.1.trans hc.2))
  linarith only [g.tight,h,hu₀,low,mul_le_mul_of_nonneg_left hws (sub_nonneg.mpr hu.2.le)]

lemma closest (m : Profile D r) (hw : 0 ≤ w) (he : w^2 = 1-D)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c) :
    r c ≤ √5 * w / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  by_contra! h
  have h' : 5 * w^2 / 4 < r c ^ 2 := by linarith
  have a := m.rev.from_end he (c := D-c)
    ⟨by linarith [hc.2],by linarith [hc.1]⟩ (rev_min hm) (by simpa using h')
  simp only [sub_sub_cancel,sub_self] at a
  have b := m.from_end he hc hm h'
  have j : (c+w/2)*(D-c+w/2) + w^2 ≤ r 0 * r D := by
    apply le_of_sq_le_sq _ (mul_nonneg (m.nonneg _) (m.nonneg _))
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul a b (by positivity) (sq_nonneg _))
    nlinarith only [sq_nonneg (w * (D-2*c))]
  have e : √(1-D) = w := by rw [← he,Real.sqrt_sq hw]
  have z := m.tripod
  rw [e] at z
  have lo : (D + w)^2 + 4*w^2 ≤ (1+w)^2 := by
    linarith only [a,b,j,pow_le_pow_left₀ (add_nonneg (m.nonneg _) (m.nonneg _)) z 2]
  rw [show D = 1 - w^2 by linarith] at lo
  have eq : w = 0 := by
    nlinarith only [lo,sq_nonneg (w*(1-w)),sq_nonneg w]
  have md := m.minimum (by linarith [sq_nonneg w]) hc hm
  rw [e,eq] at md
  rw [eq] at h'
  nlinarith [m.nonneg c]

end Profile

end TruthMines.OddTensorRank
