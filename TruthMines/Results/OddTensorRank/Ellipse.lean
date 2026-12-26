module

public import TruthMines.Results.OddTensorRank.Axis

/-!
# Stability along a diameter

A first-order comparison at an interior time gives a point in the ellipse with
foci 0 and D and major axis 2 − D. The estimate near either focus is stronger
than the uniform height bound. A projected point to the left of the observation
time contributes at most the distance to the left endpoint, up to a quadratic
error in the diameter deficit divided by the square of the observation time.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.OddTensorRank

/-- A Euclidean lower model for a distance profile, touching at time `t`.
The coordinate `V` is the squared height. -/
structure Shadow (D : ℝ) (r : ℝ → ℝ) (t : ℝ) where
  s : ℝ
  V : ℝ
  a : ℝ
  b : ℝ
  hV : 0 ≤ V
  ha : 0 ≤ a
  hb : 0 ≤ b
  left : a ^ 2 = s ^ 2 + V
  right : b ^ 2 = (D - s) ^ 2 + V
  tight : r t ^ 2 = (t - s) ^ 2 + V
  lower : ∀ u ∈ Icc 0 D, (u - s) ^ 2 + V ≤ r u ^ 2
  perimeter : D + a + b ≤ 2

/-- One site's profile relative to a diameter. -/
structure Profile (D : ℝ) (r : ℝ → ℝ) : Prop where
  lip : LipschitzWith 1 r
  nonneg : ∀ t, 0 ≤ r t
  left : r 0 ≤ D
  right : r D ≤ D
  tripod : r 0 + r D ≤ 1 + √(1 - D)
  models : Dense {t | t ∈ Ioo 0 D → Nonempty (Shadow D r t)}

variable {D t c : ℝ} {r : ℝ → ℝ}

namespace Shadow

lemma height (g : Shadow D r t) : g.V ≤ 1 - D := by
  have ab : g.s * (D - g.s) + g.V ≤ g.a * g.b := by
    apply le_of_sq_le_sq _ (mul_nonneg g.ha g.hb)
    rw [mul_pow, g.left, g.right]
    linear_combination neg_nonpos.mpr (mul_nonneg g.hV (sq_nonneg (D - 2 * g.s)))
  have p := pow_le_pow_left₀ (add_nonneg g.ha g.hb)
    (show g.a + g.b ≤ 2 - D by linarith [g.perimeter]) 2
  nlinarith [g.left, g.right]

lemma focus (g : Shadow D r t) : g.V ≤ 4 * (1 - D) * (g.s + (1 - D)) := by
  have h : D - g.s ≤ g.b := le_of_sq_le_sq (by linarith [g.right, g.hV]) g.hb
  have a : g.a ≤ g.s + 2 * (1 - D) := by linarith [g.perimeter]
  nlinarith [g.left, pow_le_pow_left₀ g.ha a 2]

lemma right_of_min (g : Shadow D r t) (m : Profile D r)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c)
    (ht : t ∈ Ioo c D) : g.s ≤ t := by
  have e := pow_le_pow_left₀ (m.nonneg c) (hm (show t ∈ Icc 0 D by
    exact ⟨hc.1.trans ht.1.le, ht.2.le⟩)) 2
  by_contra! h
  nlinarith [g.tight, g.lower c hc, mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr h)]

lemma near_focus (g : Shadow D r t) (m : Profile D r)
    (hd : D ∈ Icc (1 - 1 / 121) 1) (ht : t ∈ Ioo 0 D)
    (hs : g.s ≤ t) (hw : 4 * √(1 - D) ≤ t) :
    r t ≤ t + (1 - D) / 3 := by
  have hη := sub_nonneg.mpr hd.2
  have he := Real.sq_sqrt hη
  have hsqrt : √(1 - D) ≤ 1 / 11 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith [hd.1]
  have qt := (g.lower D (right_mem_Icc.mpr (ht.1.trans ht.2).le)).trans
    (pow_le_pow_left₀ (m.nonneg _) m.right 2)
  by_cases h : r t ≤ t
  · linarith
  have h₀ : t ^ 2 < r t ^ 2 := pow_lt_pow_left₀ (not_le.mp h) ht.1.le (by decide)
  have spos : 0 < g.s := by
    by_contra! hn
    nlinarith [g.tight, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hn]
  have vs : t * g.s ≤ g.V := by nlinarith [g.tight, mul_le_mul_of_nonneg_left hs spos.le]
  have tv : 4 * (1 - D) ≤ t / 11 := by
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (1 - D))]
  have ts : t * g.s ≤ 5 * (1 - D)^2 := by
    nlinarith [g.focus, mul_le_mul_of_nonneg_right tv spos.le, sq_nonneg (1 - D)]
  have st : g.s ≤ t * (1 - D) / 3 := by
    apply le_of_mul_le_mul_left _ ht.1
    have e : 16 * (1 - D) ≤ t ^ 2 := by
      nlinarith [pow_le_pow_left₀ (show 0 ≤ 4 * √(1 - D) by positivity) hw 2]
    nlinarith [mul_le_mul_of_nonneg_right e hη, sq_nonneg (1 - D)]
  apply le_of_sq_le_sq _ (by linarith [ht.1])
  have ts' : (D - t) * g.s ≤ g.s := by nlinarith [ht.1, hd.2]
  nlinarith [g.tight, sq_nonneg (1 - D)]

end Shadow

namespace Profile

private def flip (D : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := D - x
  invFun x := D - x
  left_inv x := sub_sub_cancel D x
  right_inv x := sub_sub_cancel D x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma rev (m : Profile D r) : Profile D (fun u => r (D - u)) where
  lip := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    have e : dist (D - x) (D - y) = dist x y := by
      rw [Real.dist_eq, show D - x - (D - y) = y - x by ring, abs_sub_comm, Real.dist_eq]
    exact (m.lip.dist_le_mul _ _).trans_eq (congrArg _ e)
  nonneg u := m.nonneg _
  left := by simpa using m.right
  right := by simpa using m.left
  tripod := by simpa [add_comm] using m.tripod
  models := by
    refine (m.models.preimage (flip D).isOpenMap).mono ?_
    intro u hu hi
    change D - u ∈ Ioo 0 D → Nonempty (Shadow D r (D - u)) at hu
    obtain ⟨g⟩ := hu ⟨by linarith [hi.2], by linarith [hi.1]⟩
    exact ⟨⟨D - g.s, g.V, g.b, g.a, g.hV, g.hb, g.ha, g.right, by simpa using g.left,
      by linear_combination g.tight,
      fun t ht => by
        linear_combination g.lower (D - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      by linarith [g.perimeter]⟩⟩

lemma rev_min (hm : IsMinOn r (Icc 0 D) c) :
    IsMinOn (fun u => r (D - u)) (Icc 0 D) (D - c) := by
  intro u hu
  dsimp
  rw [sub_sub_cancel]
  exact hm (show D - u ∈ Icc 0 D from ⟨by linarith [hu.2], by linarith [hu.1]⟩)

lemma right_lower (m : Profile D r) (hd : D ≤ 1) (hc : c ∈ Icc 0 D)
    (hm : IsMinOn r (Icc 0 D) c) :
    D - c + r c ≤ r D + √(1 - D) := by
  rcases hc.2.eq_or_lt with e|e
  · rw [e, sub_self, zero_add]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine dense_right m.models e (f := fun t => D - t + r c)
    (g := fun _ => r D + √(1 - D)) (by fun_prop) continuous_const ?_
  intro t ht h
  obtain ⟨g⟩ := h ⟨hc.1.trans_lt ht.1, ht.2⟩
  have hst := g.right_of_min m hc hm ht
  have hη := Real.sqrt_nonneg (1 - D)
  have he := Real.sq_sqrt (sub_nonneg.mpr hd)
  have h₁ : r t ≤ t - g.s + √(1 - D) := by
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith [g.tight, g.height, mul_nonneg (sub_nonneg.mpr hst) hη]
  have h₂ : D - g.s ≤ r D :=
    le_of_sq_le_sq (le_trans (le_add_of_nonneg_right g.hV)
      (g.lower D (right_mem_Icc.mpr (hc.1.trans hc.2)))) (m.nonneg D)
  have h₃ : r c ≤ r t := hm (show t ∈ Icc 0 D from ⟨hc.1.trans ht.1.le, ht.2.le⟩)
  linarith

lemma minimum (m : Profile D r) (hd : D ≤ 1) (hc : c ∈ Icc 0 D)
    (hm : IsMinOn r (Icc 0 D) c) : r c ≤ 2 * √(1 - D) := by
  have h₁ := m.right_lower hd hc hm
  have h₂ := m.rev.right_lower hd (c := D - c)
    ⟨by linarith [hc.2], by linarith [hc.1]⟩ (rev_min hm)
  simp only [sub_sub_cancel, sub_self] at h₂
  have ha : 1 - D ≤ √(1 - D) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (sub_nonneg.mpr hd)]
    nlinarith [hc.1.trans hc.2]
  linarith [m.tripod]

lemma right_cost (m : Profile D r) (hd : D ∈ Icc (1 - 1 / 121) 1)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c)
    (hct : c ≤ t) (ht : t ≤ D) (hw : 4 * √(1 - D) ≤ t) :
    r t ≤ t + (1 - D) / 3 := by
  rcases ht.eq_or_lt with e|e
  · rw [e]
    linarith [hd.2, m.right]
  refine dense_right m.models e m.lip.continuous (g := fun u => u + (1 - D) / 3)
    (by fun_prop) ?_
  intro u hu h
  have hu' : u ∈ Ioo 0 D := ⟨(hc.1.trans hct).trans_lt hu.1, hu.2⟩
  obtain ⟨g⟩ := h hu'
  exact g.near_focus m hd hu' (g.right_of_min m hc hm ⟨hct.trans_lt hu.1, hu.2⟩)
    (hw.trans hu.1.le)

lemma left_cost (m : Profile D r) (hd : D ∈ Icc (1 - 1 / 121) 1)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c)
    (htc : t ≤ c) (ht : 0 ≤ t) (hw : 4 * √(1 - D) ≤ D - t) :
    r t ≤ D - t + (1 - D) / 3 := by
  simpa only [sub_sub_cancel] using m.rev.right_cost hd (c := D - c)
    ⟨by linarith [hc.2], by linarith [hc.1]⟩ (rev_min hm)
    (show D - c ≤ D - t by linarith) (by linarith) hw

end Profile

end TruthMines.OddTensorRank
