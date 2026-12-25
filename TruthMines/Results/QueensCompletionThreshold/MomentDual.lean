module

public import Mathlib.Basic.Real.Basic
public import TruthMines.Results.QueensCompletionThreshold.ProductMoment


/-!
# A dual lower bound on the centered moment

Row and column potentials are paid for by the moment and by nonnegative
diagonal potentials. All four potentials are linear combinations of tents.
The grid spacing is 24, so all calculations are integral. We first allow
an absolute rounding error in each tent sum, then reduce their combined
error using a Pólya product.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.QueensCompletionThreshold

open Finset

namespace MomentDual

private def ramp (n : ℕ) (u : ℤ) := ∑ i ∈ range n, max (u - 24 * (i : ℤ)) 0

private theorem ramp_bounds (n : ℕ) (u : ℤ) (hl : -12 ≤ u) (hu : u ≤ 24 * n - 12) :
    (u + 12) ^ 2 - 144 ≤ 48 * ramp n u ∧ 48 * ramp n u ≤ (u + 12) ^ 2 := by
  let k := ((u + 23) / 24).toNat
  have hk : k ≤ n := by omega
  have hr : ramp n u = ∑ i ∈ range k, (u - 24 * (i : ℤ)) := by
    unfold ramp
    rw [← sum_subset (range_mono hk) (by
      intro i _ hi
      simp only [mem_range] at hi
      omega : ∀ i ∈ range n, i ∉ range k → max (u - 24 * (i : ℤ)) 0 = 0)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    omega
  have he : 48 * ramp n u = (u + 12) ^ 2 - (u + 12 - 24 * k) ^ 2 := by
    rw [hr, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    linarith only [two_mul_sum_range_int k]
  have hb : (u + 12 - 24 * k) ^ 2 ≤ 144 := by
    nlinarith only [mul_nonneg (show 0 ≤ u + 24 - 24 * k by omega)
      (show 0 ≤ 24 * (k : ℤ) - u by omega)]
  constructor <;> linarith only [he, hb, sq_nonneg (u + 12 - 24 * (k : ℤ))]

private def axis (n i : ℕ) : ℤ := 24 * (i : ℤ) - 12 * (n - 1 : ℤ)
private def tent (h x : ℤ) := max (h - |x|) 0

private theorem tent_bounds (n : ℕ) (h : ℤ) (hl : 0 ≤ h) (hu : h ≤ 12 * n) :
    2 * h ^ 2 - 288 ≤ 48 * ∑ i ∈ range n, tent h (axis n i) ∧
    48 * ∑ i ∈ range n, tent h (axis n i) ≤ 2 * h ^ 2 + 288 := by
  let c := 12 * (n - 1 : ℤ)
  have he : ∑ i ∈ range n, tent h (axis n i) =
      ramp n (c + h) + ramp n (c - h) - 2 * ramp n c := by
    unfold ramp
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [tent, axis, c, abs_eq_max_neg]
    omega
  rw [he]
  have h₁ := ramp_bounds n (c + h) (by omega) (by omega)
  have h₂ := ramp_bounds n (c - h) (by omega) (by omega)
  have h₃ := ramp_bounds n c (by omega) (by omega)
  constructor <;> linarith

private def row (m x : ℤ) : ℤ :=
  377 * m - 25 * tent (12*m) x + 12 * tent (2*m) x +
    12 * tent (6*m) x - 5 * tent (8*m) x

private def diag (m x : ℤ) : ℤ :=
  6 * tent (3*m) x + 6 * tent (5*m) x + 6 * tent (7*m) x +
    6 * tent (9*m) x + tent (10*m) x

private theorem row_total (m : ℕ) :
    11216 * (m : ℤ) ^ 2 - 15552 ≤ 48 * ∑ i ∈ range m, row m (axis m i) := by
  simp only [row, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum]
  linarith only [(tent_bounds m (12*m) (by omega) (by omega)).2,
    (tent_bounds m (2*m) (by omega) (by omega)).1,
    (tent_bounds m (6*m) (by omega) (by omega)).1,
    (tent_bounds m (8*m) (by omega) (by omega)).2]

private theorem diag_total (m : ℕ) :
    48 * ∑ i ∈ range (2*m+1), diag m (axis (2*m+1) i) ≤ 2168 * (m : ℤ) ^ 2 + 7200 := by
  simp only [diag, sum_add_distrib, ← mul_sum]
  linarith only [(tent_bounds (2*m+1) (3*m) (by omega) (by omega)).2,
    (tent_bounds (2*m+1) (5*m) (by omega) (by omega)).2,
    (tent_bounds (2*m+1) (7*m) (by omega) (by omega)).2,
    (tent_bounds (2*m+1) (9*m) (by omega) (by omega)).2,
    (tent_bounds (2*m+1) (10*m) (by omega) (by omega)).2]

-- The supporting lines of the convex diagonal potential on the positive half-axis.
private theorem diag_lines (m x : ℤ) (hx : 0 ≤ x) :
    154*m - 25*x ≤ diag m x ∧ 136*m - 19*x ≤ diag m x ∧
    106*m - 13*x ≤ diag m x ∧ 64*m - 7*x ≤ diag m x ∧
    10*m - x ≤ diag m x ∧ 0 ≤ diag m x := by
  simp only [diag, tent, abs_of_nonneg hx]
  omega

private theorem row_pieces (m x : ℤ) (hx : 0 ≤ x) (hb : x ≤ 12*m) :
    (x ≤ 2*m ∧ row m x = 133*m + 6*x) ∨
    (2*m ≤ x ∧ x ≤ 6*m ∧ row m x = 109*m + 18*x) ∨
    (6*m ≤ x ∧ x ≤ 8*m ∧ row m x = 37*m + 30*x) ∨
    (8*m ≤ x ∧ row m x = 77*m + 25*x) := by
  simp only [row, tent, abs_of_nonneg hx]
  omega

set_option maxHeartbeats 1000000 in
private theorem ordered_bound (m x y : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 12*m) :
    row m x + row m y ≤ 50*y + diag m (y-x) + diag m (x+y) := by
  obtain ⟨hd₁, hd₂, hd₃, hd₄, hd₅, hd₆⟩ := diag_lines m (y-x) (by omega)
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅, ha₆⟩ := diag_lines m (x+y) (by omega)
  rcases row_pieces m x hx (by omega) with h | h | h | h <;>
    rcases row_pieces m y (by omega) hy with g | g | g | g <;> omega

private theorem diag_flip (m z : ℤ) : diag m (-z) = diag m z := by
  simp only [diag, tent, abs_neg]

private theorem unsigned (m x y : ℤ) (hx : |x| ≤ 12*m) (hy : |y| ≤ 12*m) :
    row m x + row m y ≤ 50 * max |x| |y| + diag m (y-x) + diag m (x+y) := by
  have hd : diag m (|y|-|x|) + diag m (|x|+|y|) = diag m (y-x) + diag m (x+y) := by
    rcases le_total 0 x with xp | xn <;> rcases le_total 0 y with yp | yn
    · rw [abs_of_nonneg xp, abs_of_nonneg yp]
    · rw [abs_of_nonneg xp, abs_of_nonpos yn, show -y-x = -(x+y) by ring,
        show x + -y = -(y-x) by ring, diag_flip, diag_flip, add_comm]
    · rw [abs_of_nonpos xn, abs_of_nonneg yp, show y - -x = x+y by ring,
        show -x+y = y-x by ring, add_comm]
    · rw [abs_of_nonpos xn, abs_of_nonpos yn, show -y - -x = -(y-x) by ring,
        show -x + -y = -(x+y) by ring, diag_flip, diag_flip]
  have hr (z : ℤ) : row m |z| = row m z := by simp only [row, tent, abs_abs]
  rcases le_total |x| |y| with h | h
  · have hb := ordered_bound m _ _ (abs_nonneg x) h hy
    rw [hr, hr] at hb
    rw [max_eq_right h]
    linarith
  · have hb := ordered_bound m _ _ (abs_nonneg y) h hx
    rw [hr, hr, show |x| - |y| = -(|y|-|x|) by ring, diag_flip,
      add_comm |y| |x|] at hb
    rw [max_eq_left h]
    linarith

private def down (m : ℕ) (p : ℕ × ℕ) := p.2 + m - p.1
private def up (p : ℕ × ℕ) := p.1 + p.2 + 1

private theorem cell (m : ℕ) (p : ℕ × ℕ) (hp : p.1 < m ∧ p.2 < m) :
    row m (axis m p.1) + row m (axis m p.2) ≤
      600 * max |2 * (p.1 : ℤ) - (m - 1 : ℤ)| |2 * (p.2 : ℤ) - (m - 1 : ℤ)| +
        diag m (axis (2*m+1) (down m p)) + diag m (axis (2*m+1) (up p)) := by
  have he (i : ℕ) : |axis m i| = 12 * |2 * (i : ℤ) - (m - 1 : ℤ)| := by
    simp only [axis, abs_eq_max_neg]
    omega
  have hb (i : ℕ) (hi : i < m) : |axis m i| ≤ 12 * (m : ℤ) := by
    simp only [axis, abs_eq_max_neg]
    omega
  have h := unsigned m _ _ (hb _ hp.1) (hb _ hp.2)
  rw [show axis (2*m+1) (down m p) = axis m p.2 - axis m p.1 by
        dsimp only [axis, down]; omega,
      show axis (2*m+1) (up p) = axis m p.1 + axis m p.2 by
        dsimp only [axis, up]; omega]
  rw [he, he] at h
  omega

private theorem grid_sum {m : ℕ} {Q : Finset (ℕ × ℕ)} (hQ : IsFullQueensConfig m Q)
    (f : ℕ × ℕ → ℕ) (hbound : ∀ p ∈ Q, f p < m) (hi : Set.InjOn f (↑Q : Set (ℕ × ℕ))) :
    11216 * (m : ℤ) ^ 2 - 15552 ≤ 48 * ∑ p ∈ Q, row m (axis m (f p)) := by
  have him : Q.image f = range m := by
    apply eq_of_subset_of_card_le
    · intro i hi'
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
      exact mem_range.mpr (hbound _ hp)
    · rw [card_image_of_injOn hi, hQ.2, card_range]
  rw [← sum_image (f := fun i => row m (axis m i)) hi, him]
  exact row_total m

private theorem diagonal_sum {m : ℕ} {Q : Finset (ℕ × ℕ)} (f : ℕ × ℕ → ℕ)
    (hbound : ∀ p ∈ Q, f p < 2*m+1) (hi : Set.InjOn f (↑Q : Set (ℕ × ℕ))) :
    48 * ∑ p ∈ Q, diag m (axis (2*m+1) (f p)) ≤ 2168 * (m : ℤ) ^ 2 + 7200 := by
  rw [← sum_image (f := fun i => diag m (axis (2*m+1) i)) hi]
  apply le_trans _ (diag_total m)
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (hbound _ hp)
  · intro i _ _
    dsimp only [diag, tent]
    omega

private theorem raw_bound {m : ℕ} {Q : Finset (ℕ × ℕ)} (hQ : IsFullQueensConfig m Q) :
    377 * (m : ℤ) ^ 2 ≤ 600 * queensLinfMoment m Q + 948 := by
  have hr := grid_sum hQ Prod.fst (fun p hp => (hQ.1.1 p hp).1) (by
    intro x hx y hy he
    by_contra hn
    exact hQ.1.2 x hx y hy hn (.inl he))
  have hc := grid_sum hQ Prod.snd (fun p hp => (hQ.1.1 p hp).2) (by
    intro x hx y hy he
    by_contra hn
    exact hQ.1.2 x hx y hy hn (.inr (.inl he)))
  have hd := diagonal_sum (m := m) (Q := Q) (down m) (by
    intro p hp
    have := hQ.1.1 p hp
    unfold down
    omega) (by
    intro x hx y hy he
    have h₁ := hQ.1.1 x hx
    have h₂ := hQ.1.1 y hy
    unfold down at he
    by_contra hn
    exact hQ.1.2 x hx y hy hn (.inr (.inr (.inl (by omega)))))
  have ha := diagonal_sum (m := m) (Q := Q) up (by
    intro p hp
    have := hQ.1.1 p hp
    unfold up
    omega) (by
    intro x hx y hy he
    unfold up at he
    by_contra hn
    exact hQ.1.2 x hx y hy hn (.inr (.inr (.inr (by omega)))))
  have hs := sum_le_sum (s := Q) fun p hp => cell m p (hQ.1.1 _ hp)
  simp only [sum_add_distrib, ← mul_sum] at hs
  unfold queensLinfMoment
  linarith only [hr, hc, hd, ha, hs]

end MomentDual

/-- Uniform moment lower bound. Applying the dual to a product of scale 25
makes the remaining grid error less than one unit in this integer inequality. -/
theorem queensLinfMoment_dual_lower_bound_proof {m : ℕ} {Q : Finset (ℕ × ℕ)}
    (hQ : IsFullQueensConfig m Q) :
    377 * (m : ℤ) ^ 2 ≤ 600 * queensLinfMoment m Q + 400 := by
  have h := MomentDual.raw_bound (isFullQueensConfig_polyaProduct_proof hQ 4)
  have hu := queensLinfMoment_polyaProduct_le_proof hQ.1 4
  change 377 * ((↑(m * 25) : ℤ) ^ 2) ≤ 600 * queensLinfMoment (m*25)
    (polyaProductQueens 25 Q) + 948 at h
  change 3 * queensLinfMoment (m*25) (polyaProductQueens 25 Q) ≤
    (3 * queensLinfMoment m Q + 2) * (25 : ℤ) ^ 2 - 2 at hu
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h, hu]

/-- A necessary condition for the central moment test, even after dropping its
rounding cost and allowing an arbitrary real slope. This constrains certificates
of this form only. The completion threshold itself may be much smaller. -/
theorem central_moment_test_barrier_proof {n m s : ℕ} {Q : Finset (ℕ × ℕ)}
    (hQ : IsFullQueensConfig m Q) (hm : 1 ≤ m) (hn : 3 ≤ n)
    (hfit : n = 2 * s + m ∨ n = 2 * s + m + 1)
    (α : ℝ)
    (hgap : let D := ((2 * s + m - 1 : ℕ) : ℝ)
            α ^ 2 * ((s : ℝ) ^ 2 + queensLinfMoment m Q) + 2 * D ^ 2 <
              α * D * (D + m)) :
    75 * ((n : ℤ) - 3 * m) ^ 2 < 223 * (m : ℤ) ^ 2 := by
  let D := 2 * s + m - 1
  have hd : 8 * ((s : ℤ) ^ 2 + queensLinfMoment m Q) < ((D : ℤ) + m) ^ 2 := by
    suffices h : 8 * ((s : ℝ) ^ 2 + queensLinfMoment m Q) < ((D : ℝ) + m) ^ 2 by
      exact_mod_cast h
    by_contra! h
    linarith only [hgap, mul_le_mul_of_nonneg_left h (sq_nonneg α),
      sq_nonneg (4 * (D : ℝ) - α * (D + (m : ℝ)))]
  have he : 2 * (s : ℤ) = D + 1 - (m : ℤ) := by omega
  have hs : 4 * (s : ℤ) ^ 2 = ((D : ℤ) + 1 - m) ^ 2 := by rw [← he]; ring
  have hd' : 75 * ((D : ℤ) - 3 * m) ^ 2 + 300 * ((D : ℤ) - m) <
      223 * (m : ℤ) ^ 2 + 250 := by
    linarith only [hd, hs, queensLinfMoment_dual_lower_bound_proof hQ]
  have hm' : (1 : ℤ) ≤ m := by omega
  rcases hfit with h | h
  · rw [show (n : ℤ) = D + (1 : ℤ) by omega]
    linarith only [hd', hm', show (2 : ℤ) ≤ D by omega]
  · rw [show (n : ℤ) = D + (2 : ℤ) by omega]
    linarith only [hd', hm']

end TruthMines.Results.QueensCompletionThreshold
