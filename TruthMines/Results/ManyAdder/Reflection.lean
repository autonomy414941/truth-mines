module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.LinearCombination

/-!
# A reflected moment inequality for laws heavier on the upper half
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

/-!
With support in [0,H] and mean m ≥ H/2, compare the fractional moments
of X/m and (H−X)/(H−m). The difference of their powers is convex on
the upper half. A symmetric pair averages to at least the midpoint value.
-/

namespace Reflection

def gap (a H m x : ℝ) : ℝ :=
  x ^ a / m ^ a - (H - x) ^ a / (H - m) ^ a

def grad (a H m x : ℝ) : ℝ :=
  a * (x ^ (a - 1) / m ^ a + (H - x) ^ (a - 1) / (H - m) ^ a)

variable {a H m x : ℝ}

private theorem diff (a m : ℝ) (hx : 0 < x) (hu : x < H) :
    HasDerivAt (gap a H m) (grad a H m x) x := by
  convert (((hasDerivAt_id' x).rpow_const (p := a) (.inl hx.ne')).div_const (m^a)).sub
    ((((hasDerivAt_id' x).const_sub H).rpow_const (p := a)
      (.inl (sub_pos.mpr hu).ne')).div_const ((H-m)^a)) using 1
  · rfl
  unfold grad
  ring

private theorem diff_grad (a m : ℝ) (hx : 0 < x) (hu : x < H) :
    HasDerivAt (grad a H m) (a * (1-a) *
      ((H-x) ^ (a-2) / (H-m) ^ a - x ^ (a-2) / m ^ a)) x := by
  convert ((((hasDerivAt_id' x).rpow_const (p := a-1) (.inl hx.ne')).div_const (m^a)).add
    ((((hasDerivAt_id' x).const_sub H).rpow_const (p := a-1)
      (.inl (sub_pos.mpr hu).ne')).div_const ((H-m)^a))).const_mul a using 1
  · rfl
  rw [show a-1-1 = a-2 by ring]
  ring

private theorem convex_gap (ha : 0 < a) (hu : a < 1) (hH : 0 < H)
    (hm : H/2 ≤ m) (ht : m < H) : ConvexOn ℝ (Set.Icc (H/2) H) (gap a H m) := by
  have hp : 0 < m := (half_pos hH).trans_le hm
  have hq := sub_pos.mpr ht
  have hi {x : ℝ} (hx : x ∈ interior (Set.Icc (H/2) H)) : H/2 < x ∧ x < H := by
    rwa [interior_Icc, Set.mem_Ioo] at hx
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := grad a H m)
    (f'' := fun x ↦ a * (1-a) * ((H-x) ^ (a-2) / (H-m) ^ a - x ^ (a-2) / m ^ a))
  · have hc := continuous_rpow_const ha.le
    exact ((hc.div_const _).sub ((hc.comp (continuous_const.sub continuous_id')).div_const _)).continuousOn
  · intro x hx
    obtain ⟨hl, hr⟩ := hi hx
    exact (diff a m (by linarith) hr).hasDerivWithinAt
  · intro x hx
    obtain ⟨hl, hr⟩ := hi hx
    exact (diff_grad a m (by linarith) hr).hasDerivWithinAt
  · intro x hx
    obtain ⟨hl, hr⟩ := hi hx
    have hc := sub_pos.mpr hr
    apply mul_nonneg (mul_nonneg ha.le (sub_pos.mpr hu).le)
    apply sub_nonneg.mpr
    have h1 : x ^ (a-2) ≤ (H-x) ^ (a-2) :=
      rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
    have h2 : (H-m)^a ≤ m^a := rpow_le_rpow hq.le (by linarith) ha.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem tangent (ha : 0 < a) (hu : a < 1) (hH : 0 < H)
    (hm : H/2 ≤ m) (ht : m < H) (hx : H/2 ≤ x) (hr : x ≤ H) :
    grad a H m m * (x - m) ≤ gap a H m x := by
  have hp : 0 < m := (half_pos hH).trans_le hm
  have hq := sub_pos.mpr ht
  have hg : gap a H m m = 0 := by
    rw [gap, div_self (by positivity), div_self (by positivity), sub_self]
  have hc := convex_gap ha hu hH hm ht
  have hd := diff a m hp ht
  have hs : m ∈ Set.Icc (H/2) H := ⟨hm, ht.le⟩
  have hy : x ∈ Set.Icc (H/2) H := ⟨hx, hr⟩
  rcases lt_trichotomy m x with hl|he|hl
  · have h := hc.le_slope_of_hasDerivAt hs hy hl hd
    rwa [slope_def_field, hg, sub_zero, le_div_iff₀ (sub_pos.mpr hl)] at h
  · simp [← he, hg]
  · have h := hc.slope_le_of_hasDerivAt hy hs hl hd
    rw [slope_def_field, hg, div_le_iff₀ (sub_pos.mpr hl)] at h
    linarith

theorem pair (ha : 0 < a) (hu : a < 1) (hH : 0 < H)
    (hm : H/2 ≤ m) (ht : m < H) (hx : 0 ≤ x) (hr : x ≤ H) :
    2 * gap a H m (H/2) ≤ gap a H m x + gap a H m (H-x) := by
  have hp : 0 < m := (half_pos hH).trans_le hm
  have hq := sub_pos.mpr ht
  have h := (concaveOn_rpow ha.le hu.le).2 (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr (sub_nonneg.mpr hr)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1/2*x + 1/2*(H-x) = H/2 by ring] at h
  have hv : (m ^ a)⁻¹ ≤ ((H-m)^a)⁻¹ :=
    inv_anti₀ (rpow_pos_of_pos hq a) (rpow_le_rpow hq.le (by linarith) ha.le)
  simp only [gap, sub_sub_cancel, show H-H/2 = H/2 by ring]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)]

end Reflection

end TruthMines.Results.ManyAdder
