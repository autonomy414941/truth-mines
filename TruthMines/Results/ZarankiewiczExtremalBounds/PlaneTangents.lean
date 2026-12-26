module

public import TruthMines.Results.ZarankiewiczExtremalBounds.PlaneConcentration

/-!
# Three tangents for the high-row incidence count

Write `b = q+1-t`. For a column of degree `d` meeting `x` high rows, use
the discrete tangent to `x(x-1)` at `b+m`, `b`, or `b-m` according as
`d ≤ q`, `d = q+1`, or `d = q+2`. The cost of the last step will control
the difference between the excess and the high count.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeficit

open Finset

private theorem column {q b m d x : ℕ} (hm : m ≤ b) (hd : d ≤ q+2) (hx : x ≤ d) :
    (2*(b+m)+2*m*q)*x + m*(2*b+m+1)*(if q < d then 1 else 0) +
      m*(2*b-m+1)*(d-(q+1)) ≤
    x*(x-1) + (b+m)*(b+m+1) + 2*m*(q-1)*(q-d) + 2*m*(x*d) := by
  split
  next h =>
    rw [Nat.sub_eq_zero_of_le h.le]
    rcases (show d = q+1 ∨ d = q+2 by omega) with rfl | rfl
    · rw [Nat.sub_self]
      linarith only [two_mul_tangent_le x b]
    · rw [show q+2-(q+1) = 1 by omega]
      have ht := two_mul_tangent_le x (b-m)
      zify [hm, show m ≤ 2*b by omega] at ht ⊢
      linarith only [ht]
  next h =>
    rw [Nat.sub_eq_zero_of_le (show d ≤ q+1 by omega)]
    have hu : x*(q-d) ≤ (q-1)*(q-d) := by
      by_cases he : q = d
      · simp [he]
      exact Nat.mul_le_mul_right _ (by omega)
    have hv := Nat.mul_le_mul_left (2*m) hu
    zify [show d ≤ q by omega] at hv ⊢
    linarith only [hv, two_mul_tangent_le x (b+m)]

variable {n q t b m : ℕ} {M : BinaryMatrix n}

private theorem next_excess (M : BinaryMatrix n) (q : ℕ) :
    highCount M q + excess M (q+1) = excess M q := by
  unfold highCount highRows excess
  rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by split <;> omega

/-- After summing, the linear terms in the column counts and deficits
can be compared directly to the same terms for the rows. -/
private theorem mixed (hM : RectangleFree M) (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hn : n+t = q^2+q+1) (hw : (q+1)*n + 2*t ≤ totalOnes M + t*(q+1)) (hm : m ≤ b) :
    let h := highCount M q
    let P := excess M q
    let j := highCount (transposeMatrix M) q
    let G := excess (transposeMatrix M) (q+1)
    let D := deficit (transposeMatrix M) q
    (2*(b+m)+2*m*q)*(q*h+P) + m*(2*b+m+1)*j + m*(2*b-m+1)*G ≤
      h*(h-1) + (b+m)*(b+m+1)*n + 2*m*(q-1)*D + 2*m*((n-1)*h+(q*h+P)) := by
  have hw' := hw
  rw [← totalOnes_transposeMatrix M] at hw'
  have cap : ∀ c, colDeg M c ≤ q+2 := degree_cap (transposeMatrix_rectangleFree hM) ht hq hn hw'
  have hs := sum_le_sum (s := univ) (fun c _ => column hm (cap c) (highInc_le M q c))
  simp only [sum_add_distrib, ← mul_sum, sum_highInc, sum_high_columns, sum_const,
    card_univ, Fintype.card_fin] at hs
  simp at hs
  have hd : (∑ c, (q - colDeg M c)) = deficit (transposeMatrix M) q := rfl
  have hg : (∑ c, (colDeg M c - (q+1))) = excess (transposeMatrix M) (q+1) := rfl
  rw [hd, hg] at hs
  dsimp only
  linarith only [hs, highInc_pairs q hM, Nat.mul_le_mul_left (2*m) (highInc_load q hM)]

/-- Use the side on which replacing the opposite column statistics by
the row statistics weakens the inequality. -/
theorem one_side (hM : RectangleFree M) (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hn : n+t = q^2+q+1) (hw : (q+1)*n + 2*t ≤ totalOnes M + t*(q+1)) (hm : m ≤ b) :
    ∃ h P G D : ℕ, h + G = P ∧ q*n + P = totalOnes M + D ∧
      P + t*(q+1) ≤ n + t^2 ∧ G ≤ t^2 ∧
      (2*(b+m)+2*m*q)*(q*h+P) + m*(2*b+m+1)*h + m*(2*b-m+1)*G ≤
        h*(h-1) + (b+m)*(b+m+1)*n + 2*m*(q-1)*D + 2*m*((n-1)*h+(q*h+P)) := by
  let score (A : BinaryMatrix n) :=
    m*(2*b+m+1)*highCount A q + m*(2*b-m+1)*excess A (q+1) +
      2*m*(q-1)*deficit (transposeMatrix A) q
  suffices ∃ A : BinaryMatrix n, RectangleFree A ∧ totalOnes A = totalOnes M ∧
      score A ≤ score (transposeMatrix A) by
    obtain ⟨A, hA, ha, hs⟩ := this
    rw [← ha] at hw ⊢
    have hc := concentration hA ht hq hn hw
    have he := next_excess A q
    refine ⟨_, _, _, _, he, excess_balance A q, hc.1, by omega, ?_⟩
    have hu := mixed hA ht hq hn hw hm
    dsimp only [score] at hs hu
    rw [show transposeMatrix (transposeMatrix A) = A from rfl] at hs
    linarith only [hu, hs]
  rcases le_total (score M) (score (transposeMatrix M)) with h | h
  · exact ⟨M, hM, rfl, h⟩
  · exact ⟨_, transposeMatrix_rectangleFree hM, totalOnes_transposeMatrix M, h⟩

end TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeficit
