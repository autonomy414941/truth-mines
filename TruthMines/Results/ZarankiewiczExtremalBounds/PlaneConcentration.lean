module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import TruthMines.Results.ZarankiewiczExtremalBounds.HighRows

/-!
# Concentration below the projective-plane order

Put `n = q² + q + 1 - t`. Near the deletion bound, the excess over degree
`q` on either side is at most `n - t(q+1) + t²`. At most `t²` of this
excess is contributed by degrees above `q+1`, counting only their excess
over `q+1`. Every degree is at most `q+2`.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeficit

open Finset

private theorem excess_le {q n t h P : ℤ} (hq : 1 ≤ q) (ht : 0 ≤ t)
    (hn : n = q^2 + q + 1 - t) (hh : 0 ≤ h) (hh' : h ≤ n)
    (hm : (q*h+P)^2 ≤ n*(h^2+(q-1)*h+P)) : P ≤ n := by
  by_contra! hgt
  have ha : 0 ≤ (q+1)*(n-h) + t*h := by
    exact add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg ht hh)
  have hb : 0 < 2*q*h+P := by nlinarith
  have hc := mul_pos (sub_pos.mpr hgt) hb
  have hd := mul_nonneg hh ha
  rw [hn] at hm hc hd
  linarith only [hm, hc, hd]

/-- The load bound first puts at least a quarter of the rows above `q`.
This lets us absorb the linear term in the second moment inequality. -/
private theorem locate {q n t h P Q E : ℤ} (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hn : n = q^2 + q + 1 - t) (he : n - t*(q+1) + 2*t ≤ E)
    (hh : 0 ≤ h) (hp : h ≤ P) (hw : E ≤ P) (hq' : Q ≤ n)
    (hm : (q*h+P)^2 ≤ n*(h^2+(q-1)*h+P))
    (hl : q*(q*h+P) + (q-1)*E ≤ (n-1)*h + (q*h+P) + (q-1)*Q) :
    P + t*(q+1) ≤ n + t^2 ∧ P ≤ h + t^2 := by
  have hqt : 4*t ≤ q := by nlinarith
  have hn' : 4*t*(q-1) < n := by nlinarith
  have hh' : n < 4*h := by
    have hu := congrArg (· * h) hn
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ q-1 by omega)
    linarith only [hl, hu, mul_nonneg (show 0 ≤ t-2 by omega) hh,
      mul_pos (show 0 < q-1 by omega) (show 0 < 2*(P+E-Q)-n by linarith only [hn', he, hw, hq'])]
  have hs : (q+t)*P + (q-t-2)*(P-h) ≤ n*q := by
    apply le_of_mul_le_mul_left _ (show 0 < h by nlinarith)
    have hu := mul_nonneg (show 0 ≤ 4*h-n by omega) (show 0 ≤ P-h by omega)
    rw [hn] at hm hu ⊢
    linarith only [hm, hu, sq_nonneg (P-h)]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < q+t by omega)
    have hu := mul_nonneg (show 0 ≤ q-t-2 by omega) (show 0 ≤ P-h by omega)
    rw [hn] at hs ⊢
    linarith only [hs, hu, mul_nonneg (show 0 ≤ t-2 by omega) (sq_nonneg t), ht]
  · apply le_of_mul_le_mul_left _ (show 0 < q-t-2 by omega)
    have hu := mul_le_mul_of_nonneg_left (he.trans hw) (show 0 ≤ q+t by omega)
    rw [hn] at hu hs
    linarith only [hs, hu, mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*t by omega),
      mul_nonneg (show 0 ≤ t-2 by omega) (sq_nonneg t), ht]

variable {n q t : ℕ} {M : BinaryMatrix n}

private theorem moment (hM : RectangleFree M) (q : ℕ) :
    let h := highCount M q
    let P := excess M q
    (q*h+P)^2 ≤ n*(h^2+(q-1)*h+P) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => 1) (highInc M q)
  simp [sum_highInc] at hc
  exact hc.trans (Nat.mul_le_mul_left n (highInc_squares q hM))

/-- The loss in the mixed moment due to columns of degree below q is
at most q-1 per unit of column deficit. -/
private theorem load (hM : RectangleFree M) {E : ℕ} (he : q*n+E = totalOnes M) :
    let h := highCount M q
    let P := excess M q
    let Q := excess (transposeMatrix M) q
    q*(q*h+P)+(q-1)*E ≤ (n-1)*h+(q*h+P)+(q-1)*Q := by
  have pointwise (c : Fin n) : q * highInc M q c ≤
      highInc M q c * colDeg M c + (q-1)*(q-colDeg M c) := by
    have hx := highInc_le M q c
    rcases le_or_gt q (colDeg M c) with h | h
    · rw [mul_comm q]
      exact le_add_right (Nat.mul_le_mul_left _ h)
    have hu := Nat.mul_le_mul_right (q-colDeg M c) (show highInc M q c ≤ q-1 by omega)
    zify [h.le] at hu ⊢
    linarith only [hu]
  have hs := sum_le_sum (s := univ) (fun c _ => pointwise c)
  rw [← mul_sum, sum_highInc, sum_add_distrib, ← mul_sum] at hs
  have hb := excess_balance (transposeMatrix M) q
  rw [totalOnes_transposeMatrix, ← he, add_assoc, Nat.add_left_cancel_iff] at hb
  dsimp only
  rw [hb, mul_add]
  change q * _ ≤ _ + (q-1) * deficit (transposeMatrix M) q at hs
  linarith only [hs, highInc_load q hM]

/-- Bounds on the excess and the part of it above degree `q+1`. -/
theorem concentration (hM : RectangleFree M) (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hn : n+t = q^2+q+1) (hw : (q+1)*n + 2*t ≤ totalOnes M + t*(q+1)) :
    excess M q + t*(q+1) ≤ n + t^2 ∧ excess M q ≤ highCount M q + t^2 := by
  let E := totalOnes M - q*n
  have hqt : 4*t ≤ q := by nlinarith
  have hn' : 1 ≤ n := by omega
  have hb : q*n ≤ totalOnes M := by nlinarith
  have he : q*n + E = totalOnes M := Nat.add_sub_of_le hb
  have hp : E ≤ excess M q := by have := excess_balance M q; omega
  have hm := moment hM q
  have hm' := moment (transposeMatrix_rectangleFree hM) q
  have hl := load hM he
  have hh := Nat.zero_le (highCount M q)
  have hh' := highCount_le_excess M q
  have hj := Nat.zero_le (highCount (transposeMatrix M) q)
  have hj' := highCount_le (transposeMatrix M) q
  dsimp only at hm hm' hl
  zify [hn', show 1 ≤ q by omega] at hm hm' hl hh hh' hj hj' hn hq ht hw he hp ⊢
  have hnz : (n : ℤ) = q^2 + (q : ℤ) + 1 - t := by linarith only [hn]
  have hc := excess_le (by omega) (by omega) hnz hj hj' hm'
  exact locate ht hq hnz (by linarith only [hw, he]) hh hh' hp hc hm hl

/-- A row of degree at least `q+3` would need more deficit than all columns
together can supply. -/
theorem degree_cap (hM : RectangleFree M) (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hn : n+t = q^2+q+1) (hw : (q+1)*n + 2*t ≤ totalOnes M + t*(q+1)) (r : Fin n) :
    rowDeg M r ≤ q+2 := by
  have hw' := hw
  rw [← totalOnes_transposeMatrix M] at hw'
  have hu := (concentration (transposeMatrix_rectangleFree hM) ht hq hn hw').1
  have hb := excess_balance (transposeMatrix M) q
  have hd : deficit (transposeMatrix M) q + 2*t ≤ t^2 := by linarith only [hu, hb, hw']
  have hs : rowDeg M r * q ≤ (n-1) + rowDeg M r + deficit (transposeMatrix M) q := by
    calc
      _ = ∑ _c ∈ rowSupport M r, q := by simp [rowDeg]
      _ ≤ ∑ c ∈ rowSupport M r, (colDeg M c + (q - colDeg M c)) :=
        sum_le_sum fun c _ => by omega
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact Nat.add_le_add (row_neighborhood_degree_sum_le hM r)
          (sum_le_sum_of_subset (subset_univ _))
  by_contra! h
  have hqt : 4*t ≤ q := by nlinarith
  have hh := Nat.mul_le_mul_right (q-1) (show q+3 ≤ rowDeg M r by omega)
  zify [show 1 ≤ q by omega, show 1 ≤ n by omega] at hh hs hn hd ht hq
  linarith only [hh, hs, hn, hd, ht, hq]

end TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeficit
