module

public import TruthMines.Results.GeometricFractions.Conjugates

/-!
# A sharp bound from the quadratic norm

In particular the bound for a power of the ratio of eigenvalues
is the reciprocal of its absolute value, with no exponential loss.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

variable {a : ℤ} {K : Type} [Field K] {r : Root a K} {x y : K} {M N : ℝ}

def Box (r : Root a K) (N : ℝ) (x : K) :=
  ∃ y, Conj r x y ∧ |r.σ x| ≤ N ∧ |r.σ y| ≤ N

namespace Box

theorem upper (h : Box r N x) : |r.σ x| ≤ N := by
  obtain ⟨_,_,hx,_⟩ := h
  exact hx

theorem nonneg (h : Box r N x) : 0 ≤ N := (abs_nonneg _).trans h.upper

theorem mono (h : Box r M x) (hne : M ≤ N) : Box r N x := by
  obtain ⟨u,hu,hx,hy⟩ := h
  exact ⟨u,hu,hx.trans hne,hy.trans hne⟩

theorem int (r : Root a K) (m : ℤ) : Box r |(m : ℝ)| m :=
  ⟨m,Conj.int r m,by simp⟩

theorem one (r : Root a K) : Box r 1 1 := by simpa using int r 1

theorem neg (h : Box r N x) : Box r N (-x) := by
  obtain ⟨u,hu,hx,hy⟩ := h
  exact ⟨-u,hu.neg,by simp [hx,hy]⟩

theorem add (h : Box r M x) (g : Box r N y) : Box r (M+N) (x+y) := by
  obtain ⟨u,hu,hx,hu'⟩ := h
  obtain ⟨v,hv,hy,hv'⟩ := g
  exact ⟨u+v,hu.add hv,by rw [map_add]; exact (abs_add_le ..).trans (add_le_add hx hy),
    by rw [map_add]; exact (abs_add_le ..).trans (add_le_add hu' hv')⟩

theorem mul (h : Box r M x) (g : Box r N y) : Box r (M*N) (x*y) := by
  obtain ⟨u,hu,hx,hu'⟩ := h
  obtain ⟨v,hv,hy,hv'⟩ := g
  refine ⟨u*v,hu.mul hv,?_,?_⟩ <;> rw [map_mul,abs_mul]
  · exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  · exact mul_le_mul hu' hv' (abs_nonneg _) ((abs_nonneg _).trans hu')

theorem pow (h : Box r N x) (k : ℕ) : Box r (N^k) (x^k) := by
  induction k with
  | zero => simpa using one r
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

private theorem abs_one {t : ℤ} (he : x = t) (hx : x ≠ 0) : 1 ≤ |r.σ x| := by
  have ht : t ≠ 0 := fun h => hx (by rw [he,h,Int.cast_zero])
  rw [he,map_intCast]
  exact_mod_cast Int.one_le_abs ht

theorem lower (h : Box r N x) (hx : x ≠ 0) : 1 ≤ |r.σ x| * N := by
  obtain ⟨y,hy,hu,hv⟩ := h
  by_cases he : y = 0
  · obtain ⟨t,ht⟩ := hy.trace
    rw [he,add_zero] at ht
    have hl := abs_one (r := r) ht hx
    exact one_le_mul_of_one_le_of_one_le hl (hl.trans hu)
  obtain ⟨t,ht⟩ := hy.norm
  have hl := abs_one (r := r) ht (mul_ne_zero hx he)
  rw [map_mul,abs_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

end Box

def size (r : Root a K) := r.σ r.leading

theorem size_gt (r : Root a K) : 1 < size r := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast r.positive
  rw [size, Root.leading,map_add,map_intCast]
  linarith [r.pos]

theorem theta_box (r : Root a K) : Box r (size r) r.θ := by
  refine ⟨_,Conj.theta r,?_,?_⟩
  · rw [abs_of_pos r.pos]
    exact r.lt_one.le.trans (size_gt r).le
  · rw [map_neg,abs_neg,abs_of_pos (show 0 < r.σ r.leading from zero_lt_one.trans (size_gt r))]
    exact le_rfl

theorem ratio_box (r : Root a K) : Box r (size r ^ 2) r.ratio := ((theta_box r).pow 2).neg

end TruthMines.GeometricFractions
