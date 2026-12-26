module

public import TruthMines.Results.CancellativeDensity.Matrix

/-!
# Extending the inequality in a single coordinate

The admissible weights obey w+x+y=2, with 0≤w≤1 and x,y≥0.
For fixed weights elsewhere the expression is (wA+xB)(wC+yD).
It suffices to control the two parallel edges w=0 and w=1.
Use a weighted arithmetic-geometric mean at the appropriate
point of one of these edges.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open scoped Classical

variable {A B C D w x y : ℝ}

private theorem tangent {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) (he : b*p+a*q ≤ 2*a*b) :
    p*q ≤ a*b := by
  rcases ha.eq_or_lt with rfl|ha
  · have hh : p ≤ 0 := le_of_mul_le_mul_left (by linarith) (show 0 < b by linarith)
    simp [hh.antisymm hp]
  rcases hb.eq_or_lt with rfl|hb
  · have hh : q ≤ 0 := le_of_mul_le_mul_left (by linarith) ha
    simp [hh.antisymm hq]
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have hl := pow_le_pow_left₀ (by positivity) he 2
  linarith only [hl,sq_nonneg (b*p-a*q)]

private theorem endpoint (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : w+x+y=2)
    (h : B*C+B*D ≤ A*D) :
    (w*A+x*B)*(w*C+y*D) ≤ A*(C+D) := by
  rcases eq_or_lt_of_le (show 0 ≤ A+(C+D) by positivity) with hz|hz
  · rw [show C=0 by linarith,show D=0 by linarith]
    simp
  refine tangent (by positivity) (by positivity) hA (by positivity) hz ?_
  have h₁ := mul_le_mul_of_nonneg_left h hx
  have h₂ := mul_le_mul_of_nonneg_left hw' (mul_nonneg hA hC)
  linear_combination h₁ + 2*h₂ + A*D*hs

theorem interpolate (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : w+x+y=2)
    (h₀ : B*D ≤ 1) (h₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (A+t*B)*(C+(1-t)*D) ≤ 1) :
    (w*A+x*B)*(w*C+y*D) ≤ 1 := by
  by_cases ha : B*C+B*D ≤ A*D
  · exact (endpoint hA hB hC hD hw hw' hx hy hs ha).trans (by simpa using h₁ 0 le_rfl zero_le_one)
  by_cases hc : D*A+D*B ≤ C*B
  · rw [mul_comm]
    exact (endpoint hC hD hA hB hw hw' hy hx (by linarith) hc).trans
      (by simpa [mul_comm C] using h₁ 1 zero_le_one le_rfl)
  have hbd : 0 < B*D := by linarith
  let p := w*A+x*B
  let q := w*C+y*D
  have he : D*p+B*q = 2*B*D + w*(A*D+B*C-B*D) := by
    unfold p q
    linear_combination B*D*hs
  rcases le_total (A*D+B*C) (B*D) with h|h
  · refine le_trans (tangent (by positivity) (by positivity) hB hD ?_ ?_) h₀
    · nlinarith
    change D*p+B*q ≤ _
    rw [he]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h)]
  let t := (B*C+B*D-A*D)/(2*(B*D))
  have ht : t*(2*(B*D)) = B*C+B*D-A*D := div_mul_cancel₀ _ (by positivity)
  have ht₀ : 0 ≤ t := le_of_mul_le_mul_right (by rw [ht,zero_mul]; linarith) (by positivity)
  have ht₁ : t ≤ 1 := le_of_mul_le_mul_right (by rw [ht,one_mul]; linarith) (by positivity)
  have htop : 4*B*D*((A+t*B)*(C+(1-t)*D)) = (B*C+A*D+B*D)^2 := by
    linear_combination -(2*t*(B*D)-(B*C+B*D-A*D))*ht
  have hb : D*p+B*q ≤ B*C+A*D+B*D := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr h)]
  refine le_trans ?_ (h₁ t ht₀ ht₁)
  change p*q ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 4*B*D by linarith)
  rw [htop]
  have hl := pow_le_pow_left₀ (by unfold p q; positivity) hb 2
  linarith only [hl,sq_nonneg (D*p-B*q)]


end TruthMines.Cancellative.Density
