module

public import TruthMines.Results.CrossPolytopePacking.Polynomial

/-!
# A finite spherical test using consecutive harmonic degrees

On the unit sphere, multiplication by the inner product acts on monic
Gegenbauer polynomials by one forward and one weighted backward shift.
The resulting test works inside higher-dimensional Gram matrices as well.
-/

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {α ι : Type} [Fintype α] [Fintype ι] {m n L : ℕ} {r t : ℝ}

private lemma shift (f : ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ range (L+1), f (i+1)) + f 0 = (∑ i ∈ range (L+1), f i) + f (L+1) :=
  (sum_range_succ' f (L+1)).symm.trans (sum_range_succ _ _)

private lemma decompose (a b v : ℕ → ℝ) (u : ℝ)
    (ha : a 0 = 0) (ha' : a (L+2) = 0)
    (h : ∀ i, u * v (i+1) = v (i+2) + b (i+1) * v i) :
    (u - t) * (∑ i ∈ range (L+1), a (i+1) * v (i+1)) =
      a (L+1) * v (L+2) + a 1 * b 1 * v 0 +
        ∑ i ∈ range (L+1), (a i + b (i+2) * a (i+2) - t * a (i+1)) * v (i+1) := by
  have h₁ := shift (fun i => a i * v (i+1)) L
  have h₂ := shift (fun i => b (i+1) * a (i+1) * v i) L
  simp only [ha, ha', zero_mul, mul_zero, add_zero, zero_add] at h₁ h₂
  rw [mul_sum]
  have e (i : ℕ) : (u - t) * (a (i+1) * v (i+1)) =
      a (i+1) * v (i+2) + b (i+1) * a (i+1) * v i - t * a (i+1) * v (i+1) := by
    linear_combination a (i+1) * h i
  simp only [e, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib]
  linarith only [h₁, h₂]

private lemma band_shift (n m L : ℕ) (u r t : ℝ) :
    (u - t) * (band n m L r).eval u =
      weight r L (L+1) * (poly n (m+(L+2))).eval u +
      weight r L 1 * beta n (m+1) * (poly n m).eval u +
        ∑ i ∈ range (L+1), (weight r L i + beta n (m+(i+2)) * weight r L (i+2) -
          t * weight r L (i+1)) * (poly n (m+i+1)).eval u := by
  rw [band_val]
  refine decompose (weight r L) (fun i => beta n (m+i)) (fun i => (poly n (m+i)).eval u) u
    (by simp [weight]) (by simp [weight]) ?_
  intro i
  rw [show m + (i+2) = (m+i)+2 by omega, poly.eq_3, eval_sub, eval_mul, eval_mul, eval_X, eval_C,
    ← Nat.add_assoc]
  ring

variable (v : α → ι → ℝ) (hv : ∀ x, inner (v x) (v x) = 1) (hn : 5 ≤ Fintype.card ι)

include hv hn in
lemma positive_poly (k : ℕ) :
    Positive (fun x y => (poly (Fintype.card ι) k).eval (inner (v x) (v y))) :=
  (Positive.zonal v hn k).congr fun x y => (poly_val (hv x) (hv y) k).symm

include hv hn in
lemma spherical_test (hr : 0 < r) (ht : t * ((L : ℝ) + 1) ≤ 2 * r * L)
    (hβ : ∀ i ≤ L, r^2 ≤ beta (Fintype.card ι) (m + (i+2))) :
    Test (fun x y => inner (v x) (v y)) t
      ((Fintype.card ι + (m+L+1)).choose (m+L+1)) := by
  let n := Fintype.card ι
  refine ⟨_, (band n m L r).eval 1, ?_, factors_poly v (by omega) _ (band_deg n m L r),
    band_one_pos hn hr m L, ?_, ?_⟩
  · simp_rw [band_val]
    refine Positive.sum _ (fun i x y => weight r L (i+1) *
        (poly n (m+i+1)).eval (inner (v x) (v y))) fun i hi => ?_
    have := mem_range.mp hi
    exact (positive_poly v hv hn _).scale (weight_nonneg hr (by omega))
  · intro x
    simp only [hv]
  · simp_rw [band_shift]
    refine Positive.add (Positive.add
      ((positive_poly v hv hn _).scale (weight_nonneg hr (by omega)))
      ((positive_poly v hv hn _).scale (mul_nonneg (weight_one_pos hr _).le (beta_nonneg hn _))))
      (Positive.sum _ (fun i x y => (weight r L i + beta n (m+(i+2)) * weight r L (i+2) -
        t * weight r L (i+1)) * (poly n (m+i+1)).eval (inner (v x) (v y))) ?_)
    intro i hi
    have hij := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact (positive_poly v hv hn _).scale (weight_step hr ht hij (hβ _ hij))

end TruthMines.Results.CrossPolytopePacking
