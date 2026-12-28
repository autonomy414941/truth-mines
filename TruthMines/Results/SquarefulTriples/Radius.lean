module

public import TruthMines.Results.SquarefulTriples.Points

/-!
# Height as an ellipse in the parameters
-/

open Real

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Seed

variable {f : Form} (s : Seed f) {u v : Dir}

def radius (u : Dir) : ℝ := √((s.raw u).content / (√f.c * s.p.z))

lemma root_one : 1 ≤ √(f.c : ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast f.hc)

lemma scale_one : 1 ≤ √(f.c : ℝ)*s.p.z :=
  one_le_mul_of_one_le_of_one_le root_one (by exact_mod_cast (show (1 : ℤ) ≤ s.p.z from s.pos))

lemma radius_pos (hu : Canonical u) : 0 < s.radius u := by
  have hc : (0 : ℝ) < (s.raw u).content :=
    by exact_mod_cast Coord.content_pos (s.raw_pos hu.nonzero)
  exact Real.sqrt_pos_of_pos (div_pos hc (zero_lt_one.trans_le s.scale_one))

lemma radius_bound (hu : Canonical u) : (s.radius u)^2 ≤ s.bound := by
  have hm := zero_lt_one.trans_le s.scale_one
  rw [radius,Real.sq_sqrt (by positivity)]
  exact le_trans (div_le_self (by positivity) s.scale_one)
    (Nat.cast_le.mpr (Nat.le_of_dvd s.bound_pos (s.content_dvd_bound hu)))

lemma same_radius (hu : Canonical u) (hv : Canonical v) (h : s.classOf u = s.classOf v) :
    s.radius u = s.radius v := by
  rw [radius,radius,s.same_content hu hv h]

theorem height_le (hu : Canonical u) (X : ℝ) :
    f.height (s.point u) ≤ X^4 ↔ (f.sqDir u : ℝ) ≤ (s.radius u*X)^2 := by
  have hm := zero_lt_one.trans_le s.scale_one
  have hc : (0 : ℝ) < (s.raw u).content :=
    by exact_mod_cast Coord.content_pos (s.raw_pos hu.nonzero)
  have hz : (0 : ℝ) < (s.point u).z := by exact_mod_cast s.point_pos hu
  have e : ((s.raw u).content : ℝ) * (s.point u).z = (f.sqDir u : ℝ) * s.p.z :=
    by exact_mod_cast (s.project u).2.2
  have h : f.height (s.point u) = (√(f.c : ℝ) * (s.point u).z)^2 := by
    rw [height,mul_pow,Real.sq_sqrt (by positivity)]
  rw [h,show X^4 = (X^2)^2 by ring,sq_le_sq₀ (by positivity) (sq_nonneg _),
    mul_pow,radius,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ hm]
  rw [← mul_le_mul_iff_right₀ hc]
  have e' : ((s.raw u).content : ℝ) * (√(f.c : ℝ) * (s.point u).z) =
      (f.sqDir u : ℝ) * (√(f.c : ℝ) * s.p.z) := by
    linear_combination √(f.c : ℝ) * e
  rw [e']

end SquarefulTriples.Form.Seed
