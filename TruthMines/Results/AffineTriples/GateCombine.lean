/-
Adapted from Green24/SharpGateCombine.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import TruthMines.Results.AffineTriples.GateDefs

/-!
# Reducing three clipping corrections to one

At an interior maximum, two nonzero cuts would give too much positive
second difference for the concave quadratic to offset. We use a small
symmetric step, with no differentiability or ordering of the cut endpoints
required.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.GateClip

noncomputable section

/-- Symmetric second difference with step `h`. -/
private def secondDiff (f : ℝ → ℝ) (z h : ℝ) : ℝ :=
  f (z+h) + f (z-h) - 2*f z

/-- The squared positive part. -/
private def hinge (a : ℝ) : ℝ := (max a 0)^2

/-- An active hinge stays quadratic for small steps. At an inactive hinge
both neighbors are at least the center value, zero. -/
private lemma hinge_step (a : ℝ) :
    ∃ r > 0, ∀ h > 0, h < r →
      0 ≤ secondDiff hinge a h ∧ (hinge a = 0 ∨ 2*h^2 ≤ secondDiff hinge a h) := by
  rcases lt_or_ge 0 a with ha | ha
  · refine ⟨a, ha, ?_⟩
    intro h hh hs
    have hd : secondDiff hinge a h = 2*h^2 := by
      unfold secondDiff hinge
      rw [max_eq_left (add_nonneg ha.le hh.le), max_eq_left (sub_nonneg.mpr hs.le),
        max_eq_left ha.le]
      ring
    rw [hd]
    exact ⟨mul_nonneg (by norm_num) (sq_nonneg _), Or.inr le_rfl⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro h _ _
    have hzero : hinge a = 0 := by simp [hinge, max_eq_right ha]
    refine ⟨?_, Or.inl hzero⟩
    rw [secondDiff, hzero, mul_zero, sub_zero]
    unfold hinge
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A cut inherits the contribution of either active hinge. -/
private lemma cut_step (l u z : ℝ) :
    ∃ r > 0, ∀ h > 0, h < r →
      0 ≤ secondDiff (cut l u) z h ∧ (cut l u z = 0 ∨ 2*h^2 ≤ secondDiff (cut l u) z h) := by
  obtain ⟨r, hr, hLeft⟩ := hinge_step (l-z)
  obtain ⟨s, hs, hRight⟩ := hinge_step (z-u)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro h hh hsmall
  have hd : secondDiff (cut l u) z h =
      secondDiff hinge (l-z) h + secondDiff hinge (z-u) h := by
    unfold secondDiff cut hinge
    rw [show l - (z+h) = l-z-h by ring, show l - (z-h) = l-z+h by ring,
      show z+h-u = z-u+h by ring, show z-h-u = z-u-h by ring]
    ring
  rw [hd]
  obtain ⟨hl, el⟩ := hLeft h hh (lt_min_iff.mp hsmall).1
  obtain ⟨hu, eu⟩ := hRight h hh (lt_min_iff.mp hsmall).2
  refine ⟨add_nonneg hl hu, ?_⟩
  rcases el with zl | dl
  · rcases eu with zu | du
    · left
      change hinge (l-z) + hinge (z-u) = 0
      rw [zl, zu, add_zero]
    · exact Or.inr (du.trans (le_add_of_nonneg_left hl))
  · exact Or.inr (dl.trans (le_add_of_nonneg_right hu))

/-- If every pair has positive sum, at least two cuts contribute `2*t`. -/
private lemma two_active {a b c da db dc t : ℝ}
    (hab : 0 < a+b) (hac : 0 < a+c) (hbc : 0 < b+c)
    (ha : 0 ≤ da ∧ (a = 0 ∨ 2*t ≤ da)) (hb : 0 ≤ db ∧ (b = 0 ∨ 2*t ≤ db))
    (hc : 0 ≤ dc ∧ (c = 0 ∨ 2*t ≤ dc)) : 4*t ≤ da + db + dc := by
  rcases ha with ⟨ha₀, ea | ea⟩ <;> rcases hb with ⟨hb₀, eb | eb⟩ <;>
    rcases hc with ⟨hc₀, ec | ec⟩ <;> linarith

private lemma continuous_excess (k q l₀ u₀ l₁ u₁ l₂ u₂ : ℝ) :
    Continuous (fun z => excess k q l₀ u₀ l₁ u₁ l₂ u₂ z) := by
  unfold excess base cut
  fun_prop

/-- The endpoint and single-cut bounds control the entire excess. -/
theorem combine : Combine := by
  intro k q l₀ u₀ l₁ u₁ l₂ u₂ W C s₀ s₁ s₂ e₀ eW x hx hxW
  have hne : (Set.Icc 0 W).Nonempty := ⟨x, hx, hxW⟩
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_excess k q l₀ u₀ l₁ u₁ l₂ u₂).continuousOn
  have hmax := isMaxOn_iff.mp hzmax
  refine (hmax x ⟨hx, hxW⟩).trans ?_
  rcases hz.1.eq_or_lt with he | hz₀
  · rw [← he]
    exact e₀
  rcases hz.2.eq_or_lt with he | hzW
  · rw [he]
    exact eW
  -- A violation exceeds each single-cut bound, so every omitted pair has positive sum.
  refine le_of_not_gt ?_
  intro hbad
  unfold excess at hbad
  have h₀₁ : 0 < cut l₀ u₀ z + cut l₁ u₁ z := by linarith only [hbad, s₂ hz.1 hz.2]
  have h₀₂ : 0 < cut l₀ u₀ z + cut l₂ u₂ z := by linarith only [hbad, s₁ hz.1 hz.2]
  have h₁₂ : 0 < cut l₁ u₁ z + cut l₂ u₂ z := by linarith only [hbad, s₀ hz.1 hz.2]
  -- Take one step small enough for all three cuts and both endpoints.
  obtain ⟨r₀, hr₀, p₀⟩ := cut_step l₀ u₀ z
  obtain ⟨r₁, hr₁, p₁⟩ := cut_step l₁ u₁ z
  obtain ⟨r₂, hr₂, p₂⟩ := cut_step l₂ u₂ z
  obtain ⟨h, hp, hs⟩ := exists_between
    (lt_min hz₀ (lt_min (sub_pos.mpr hzW) (lt_min hr₀ (lt_min hr₁ hr₂))))
  simp only [lt_min_iff] at hs
  obtain ⟨hl, hu, h₀, h₁, h₂⟩ := hs
  have hsum := two_active (t := h^2) h₀₁ h₀₂ h₁₂ (p₀ h hp h₀) (p₁ h hp h₁) (p₂ h hp h₂)
  have hplus := hmax (z+h) ⟨add_nonneg hz.1 hp.le, by linarith only [hu]⟩
  have hminus := hmax (z-h) ⟨sub_nonneg.mpr hl.le, by linarith only [hzW, hp]⟩
  -- The cuts add at least 3h², while the quadratic loses just 5h²/2.
  unfold secondDiff at hsum
  unfold excess base at hplus hminus
  linarith only [hsum, hplus, hminus, sq_pos_of_pos hp]

end

end TruthMines.Results.AffineTriples.GateClip
