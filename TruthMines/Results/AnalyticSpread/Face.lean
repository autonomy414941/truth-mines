module

public import TruthMines.Results.AnalyticSpread.Newton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The face through a coordinatewise minimal point

A point x belongs to the face through u when one can continue the segment
from x to u a positive distance past u. This description gives both
convexity and the segment property without a supporting hyperplane choice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AnalyticSpread

variable {W : Type} {P : Set (W → ℝ)} {u x y : W → ℝ} {a b t : ℝ}

def through (P : Set (W → ℝ)) (u : W → ℝ) :=
  {x ∈ P | ∃ t : ℝ, 0 < t ∧ (1 + t) • u - t • x ∈ P}

theorem mem_through (hu : u ∈ P) : u ∈ through P u :=
  ⟨hu, 1, by norm_num, by simpa [add_smul]⟩

private theorem shorten (hP : Convex ℝ P) (hu : u ∈ P) (ha : 0 < a)
    (hx : (1 + a) • u - a • x ∈ P) (ht : 0 < t) (hle : t ≤ a) :
    (1 + t) • u - t • x ∈ P := by
  have h := hP hx hu (div_pos ht ha).le (sub_nonneg.mpr ((div_le_one ha).mpr hle))
    (show t / a + (1 - t / a) = 1 by ring)
  convert h using 1
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

theorem convex_through (hP : Convex ℝ P) (hu : u ∈ P) :
    Convex ℝ (through P u) := by
  rintro x ⟨hx, s, hs, hv⟩ y ⟨hy, r, hr, hw⟩ a b ha hb he
  have hp := lt_min hs hr
  refine ⟨hP hx hy ha hb he, min s r, hp, ?_⟩
  have h := hP (shorten hP hu hs hv hp (min_le_left _ _))
    (shorten hP hu hr hw hp (min_le_right _ _)) ha hb he
  convert h using 1
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show b = 1 - a by linarith]
  ring

theorem extreme_through (hP : Convex ℝ P) (u : W → ℝ) :
    IsExtreme ℝ P (through P u) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x hx y hy z ⟨_, t, ht, hv⟩ ⟨a, b, ha, hb, he, rfl⟩
  have hd : 0 < 1 + t * b := by positivity
  refine ⟨hx, t * a / (1 + t * b), by positivity, ?_⟩
  have h := hP hv hy (one_div_pos.mpr hd).le (div_pos (mul_pos ht hb) hd).le
    (by rw [← add_div, div_self hd.ne'])
  convert h using 1
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  rw [show a = 1 - b by linarith]
  ring

theorem minimal_through (hP : Convex ℝ P)
    (hm : ∀ v ∈ P, v ≤ u → v = u) (hx : x ∈ through P u) (hy : y ∈ P) (hl : y ≤ x) :
    y = x := by
  obtain ⟨_, t, ht, hv⟩ := hx
  have hd : 0 < 1 + t := by positivity
  have h := hP hv hy (one_div_pos.mpr hd).le (div_pos ht hd).le
    (by rw [← add_div, div_self hd.ne'])
  have he := hm _ h (by
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (hl i) ht.le])
  ext i
  have hi := congrFun he i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  field_simp at hi
  apply mul_left_cancel₀ ht.ne'
  linarith

end TruthMines.Results.AnalyticSpread
