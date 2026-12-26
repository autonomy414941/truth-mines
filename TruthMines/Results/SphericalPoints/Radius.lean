module

public import TruthMines.Results.SphericalPoints.AffineRadius

/-!
# Polynomially bounded real regions
-/

@[expose] public section

noncomputable section

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f : Chart s e} {k : ℕ}

theorem BoundedBezout.horizontal (h : BoundedBezout f k) {X x y : ℝ} (hX : 0 < X)
    (hy : |y| ≤ |x|) (hh : height s e (coords s (f.over ℝ) (x,y)) ≤ X^s.m) :
    |x| ≤ radiusFactor s e k * X := by
  rcases le_or_gt |x| X with hx|hx
  · exact hx.trans (le_mul_of_one_le_left hX.le (factor_ge ..))
  have hp := hX.trans hx
  have hn := abs_pos.mp hp
  have ht : |y/x| ≤ 1 := by rw [abs_div, div_le_one hp]; exact hy
  have hr : height s e (coords s (f.over ℝ) (1,y/x)) ≤ (X/|x|)^s.m := by
    rw [div_pow, le_div_iff₀ (pow_pos hp _), mul_comm, ← height_smul]
    simpa only [mul_one, mul_div_cancel₀ _ hn] using hh
  have he := h.separation ht (div_nonneg hX.le hp.le) ((div_le_one hp).mpr hx.le) hr
  rwa [← mul_div_assoc, le_div_iff₀ hp, one_mul] at he

namespace Small

def radius (s : Signature) (e : Equation) := radiusFactor s e (resExp s)

lemma radius_ge (s : Signature) (e : Equation) : 1 ≤ radius s e := factor_ge ..

lemma radius_mem (s : Signature) : radius s ∈ (budget id).growth := by
  let c := 2 * (denom s : ℝ) * (s.m + 1 : ℝ)
  let w := budget (id : Equation → Equation)
  have hc : (fun _ : Equation => c) ∈ w.growth := w.bounded |c| (fun _ => le_rfl)
  exact w.growth.mul_mem hc (w.growth.pow_mem w.size_mem _)

theorem inside (f : Small s e) {u : ℝ × ℝ} {X : ℝ} (hX : 0 < X)
    (hh : height s e (coords s (f.val.over ℝ) u) ≤ X^s.m) :
    |u.1| ≤ radius s e * X ∧ |u.2| ≤ radius s e * X := by
  rcases le_total |u.2| |u.1| with hl|hl
  · have hx := f.bounds.1.horizontal hX hl hh
    exact ⟨hx,hl.trans hx⟩
  have hy : |-u.1| ≤ |u.2| := (abs_neg _).le.trans hl
  have hx := f.bounds.2.horizontal hX hy
  have he : act (liftVec ℝ quarter.u) (liftVec ℝ quarter.v) (u.2,-u.1) = u := by
    simp [quarter, act, liftVec]
  rw [Chart.over_move, coords_act, he] at hx
  exact ⟨hl.trans (hx hh),hx hh⟩

end Small

end SphericalPoints
