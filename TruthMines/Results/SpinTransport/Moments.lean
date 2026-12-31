module

public import TruthMines.Results.SpinTransport.Blocks

/-!
# A uniform high moment for a single spin block

The next spin is an independent symmetric sign in the product trace. We use the
binomial expansion, bounding all even moments up to a variable cutoff.
-/

open Matrix Finset Complex
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {n p l i : ℕ}

private lemma block_comm (n : ℕ) (a b : Axis) (p l : ℕ) :
    Commute (block n a p l) (spin n b (p+l+1)) := by
  refine Commute.sum_left _ _ _ fun j hj => ?_
  have := mem_range.mp hj
  exact spin_comm n a b (by omega)

private lemma next_zero (a : Axis) (h : p+l+1 < n) (k : ℕ) :
    pair 1 ((block n a p l)^k * spin n a (p+l+1)) = 0 := by
  let A := block n a p l ^ k
  let U := spin n a (p+l+1)
  let W := spin n a.succ (p+l+1)
  have hc : A * W = W * A := ((block_comm n a a.succ p l).pow_left k).eq
  have ha : W * U = -(U * W) := by
    unfold W U
    rw [spin_reverse a h, spin_cycle a h]
  have hw : W * W = 1 := spin_sq ..
  have he : (A*U).trace = -(A*U).trace := by
    calc
      _ = (W*W*(A*U)).trace := by rw [hw, one_mul]
      _ = (W*(A*U)*W).trace := by rw [Matrix.mul_assoc, trace_mul_comm W]
      _ = _ := by
        rw [← Matrix.mul_assoc W A U, ← hc, Matrix.mul_assoc A W U, ha,
          mul_neg, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw, mul_one, trace_neg]
  have hz : (A*U).trace = 0 := by
    apply Complex.ext
    · have h₁ := congrArg Complex.re he
      rw [Complex.neg_re] at h₁
      rw [Complex.zero_re]
      linarith
    · have h₂ := congrArg Complex.im he
      rw [Complex.neg_im] at h₂
      rw [Complex.zero_im]
      linarith
  change pair 1 (A*U) = _
  simp [pair, TruthMines.Core.LinearAlgebra.hsInner, hz]

private lemma term_eq (a : Axis) (h : p+l+1 < n) (k r : ℕ) :
    pair 1 (block n a p l ^ k * spin n a (p+l+1) ^ r) =
      if Even r then pair 1 (block n a p l ^ k) else 0 := by
  rcases Nat.even_or_odd r with hr | hr
  · rw [ite_eq_left hr]
    obtain ⟨j,hj⟩ := hr
    rw [hj, ← two_mul, pow_mul, sq, spin_sq, one_pow, mul_one]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)]
    obtain ⟨j,hj⟩ := hr
    rw [hj, pow_succ, pow_mul, sq, spin_sq, one_pow, one_mul, next_zero a h]

private lemma nat_pair {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Op ι) (m : ℕ) : pair 1 (A*(m : Op ι)) = (m:ℝ) * pair 1 A := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, mul_add, mul_one, pair_add_r, ih]; ring

private lemma even_sum (f : ℕ → ℝ) (k : ℕ) (h : ∀ i < k, f (2*i+1) = 0) :
    ∑ i ∈ range (2*k+1), f i = ∑ i ∈ range (k+1), f (2*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_succ, sum_range_succ, h k (by omega), add_zero,
      ih (fun i hi => h i (by omega)), sum_range_succ _ (k+1), Nat.mul_succ]

private lemma even_formula (a : Axis) (h : p+i+1 < n) (k : ℕ) :
    pair 1 (block n a p (i+1) ^ (2*k)) =
    ∑ j ∈ range (k+1), ((2*k).choose (2*j) : ℝ) * pair 1 (block n a p i ^ (2*j)) := by
  let A := block n a p i
  let U := spin n a (p+i+1)
  have hA : block n a p (i+1) = A + U := sum_range_succ _ _
  rw [hA, (block_comm n a a p i).add_pow, pair_sum_r, even_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [nat_pair, term_eq a h, ite_eq_left (by rw [← Nat.mul_sub]; exact even_two_mul _)]
  · intro j hj
    rw [nat_pair, term_eq a h, ite_eq_right (by rw [Nat.even_iff]; omega), mul_zero]

private lemma coeff {j k : ℕ} (hj : j ≤ k) {D : ℝ} (hd : (2:ℝ)*k ≤ D) :
    ((2*k).choose (2*j) : ℝ) ≤ (D^2)^(k-j) * (k.choose j : ℝ) := by
  have he : (2*k).choose (2*j) ≤ (2*k)^(2*(k-j)) := by
    rw [Nat.mul_sub, ← Nat.choose_symm (by omega : 2*j ≤ 2*k)]
    exact Nat.choose_le_pow _ _
  refine (Nat.cast_le (α := ℝ) |>.mpr he).trans ?_
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
  have hc : (1:ℝ) ≤ k.choose j := by exact_mod_cast Nat.choose_pos hj
  exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd _) _).trans
    (le_mul_of_one_le_right (by positivity) hc)

private lemma even_moment (a : Axis) (h : p+l < n) (k : ℕ) {D : ℝ}
    (hd : (2:ℝ)*k ≤ D) :
    pair 1 (block n a p l ^ (2*k)) ≤ ((l:ℝ) * D^2)^k := by
  induction l generalizing k with
  | zero =>
    cases k with
    | zero => simp [pair_one]
    | succ k => simp [block]
  | succ l ih =>
    rw [even_formula a h, Nat.cast_succ, add_mul, one_mul, add_pow]
    apply sum_le_sum
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hd' : 2*(j:ℝ) ≤ D := le_trans (by gcongr) hd
    refine (mul_le_mul_of_nonneg_left (ih (by omega) j hd') (Nat.cast_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right (coeff hj' hd) (by positivity :
      0 ≤ ((l:ℝ)*D^2)^j)).trans_eq (by ring)

/-- High moments of an actual spin block. The order can grow with the scale. -/
theorem block_moment (a : Axis) (h : p+l < n) (k : ℕ) {D : ℝ}
    (hd : 2*(k:ℝ) ≤ D) :
    size (block n a p l ^ k) ≤ (D * Real.sqrt l)^k := by
  have hd0 : 0 ≤ D := le_trans (by positivity) hd
  apply le_of_sq_le_sq _ (by positivity)
  have he : pair (block n a p l ^ k) (block n a p l ^ k) =
      pair 1 (block n a p l ^ (2*k)) := by
    simp [pair, TruthMines.Core.LinearAlgebra.hsInner, conjTranspose_pow, block_adj, ← pow_add, two_mul]
  rw [size_sq, he, ← pow_mul _ k 2, Nat.mul_comm k 2, pow_mul (D * Real.sqrt l),
    mul_pow, Real.sq_sqrt (by positivity),
    mul_comm (D^2)]
  exact even_moment a h k hd

end TruthMines.Results.SpinTransport
