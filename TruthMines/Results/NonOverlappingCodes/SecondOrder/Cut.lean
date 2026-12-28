/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Scaling

/-!
# The half-horizon upper bound at the chosen scale

At this scale the product of the two truncated polynomials
has known total mass above the cutoff. Only the degree-n layer
gets the exceptional weight one. Its contribution to the error
is at most the square of that total mass, also at even lengths.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {A B W : ℕ → ℝ} {c d t : ℝ} {q n h : ℕ}

/-- Part of the convolution at m from indices at most the cutoff. -/
def layer (n : ℕ) (A B : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Icc (m-n/2) (min (n/2) (m-1)), A i * B (m-i)

lemma layers (hn : 4 ≤ n) (f : Segment (n/2) A B d)
    (he : rest A (n/2) * rest B (n/2) = 0) :
    ∑ m ∈ Icc (n/2+1) n, layer n A B m = d := by
  refine Eq.trans ?_ (f.beyond (by omega) he)
  unfold layer
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun v _ => ⟨v.1-v.2, v.2⟩) ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_Icc, le_min_iff]; intros; omega
  · intro i hi j hj hij
    obtain ⟨u,v⟩ := i
    obtain ⟨x,y⟩ := j
    simp only [mem_sigma, mem_Icc, le_min_iff, Sigma.mk.injEq, heq_eq_eq] at hi hj hij ⊢
    omega
  · intro i hi
    simp only [mem_sigma, mem_Icc] at hi
    refine ⟨⟨i.1+i.2,i.2⟩, by simp only [mem_sigma, mem_Icc, le_min_iff]; omega, ?_⟩
    simp
  · exact fun _ _ => mul_comm _ _

private lemma middle_one (hh : 2 ≤ h) (f : Capped h A B c d) (he : rest A h = 0) :
    c * (A h * B h) ≤ d^2 := by
  have hr : rest B (h-1) ≤ 1-c :=
    (rest_anti f.right (by omega : 1 ≤ h-1)).trans (by rw [rest_one]; linarith [f.right_one])
  have ha : rest A (h-1) = A h := by
    have := rest_step A (h-1)
    rw [Nat.sub_add_cancel (by omega), he] at this
    linarith
  have hu := f.available hh le_rfl
  rw [ha] at hu
  have hb : c*A h + B h ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hr (f.left h)]
  rw [← mul_assoc, sq]
  exact mul_le_mul (by linarith [f.right h]) (by linarith [mul_nonneg f.lo (f.left h)])
    (f.right _) f.positive

private lemma middle (hn : 4 ≤ n) (f : Capped (n/2) A B c d)
    (he : rest A (n/2) * rest B (n/2) = 0) :
    c * layer n A B n ≤ d^2 := by
  by_cases hn' : n = n/2 + n/2
  · rw [layer, show n-n/2 = n/2 by omega, min_eq_left (by omega), Icc_self, sum_singleton,
      show n-n/2 = n/2 by omega]
    rcases mul_eq_zero.mp he with ha | hb
    · exact middle_one (by omega) f ha
    · rw [mul_comm (A _)]
      exact middle_one (by omega) f.flip hb
  · rw [layer, Icc_eq_empty_of_lt (by omega), sum_empty, mul_zero]
    exact sq_nonneg _

lemma layer_nonneg (f : Segment (n/2) A B d) (m : ℕ) :
    0 ≤ layer n A B m :=
  sum_nonneg fun _ _ => mul_nonneg (f.left _) (f.right _)

private lemma total_bound (hn : 4 ≤ n) (f : Capped (n/2) A B c d)
    (he : rest A (n/2) * rest B (n/2) = 0) (w : Weights (n/2) A B W)
    {U : ℝ} (hu : 1-c ≤ U) (hw : ∀ i, 1 ≤ i → i ≤ n/2 → W i ≤ U) :
    ∑ m ∈ Icc (n/2+1) n, W (n-m) * layer n A B m ≤ U*d + d^2 := by
  have hsplit : Icc (n/2+1) n = insert n (Icc (n/2+1) (n-1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have htot := layers hn f.toSegment he
  rw [hsplit, sum_insert (by simp; omega)] at htot ⊢
  rw [Nat.sub_self, w.start, one_mul]
  conv_rhs => lhs; rw [← htot, mul_add, mul_sum]
  have hmain : ∑ m ∈ Icc (n/2+1) (n-1), W (n-m) * layer n A B m ≤
      ∑ m ∈ Icc (n/2+1) (n-1), U * layer n A B m := by
    refine sum_le_sum fun m hm => ?_
    have := mem_Icc.mp hm
    exact mul_le_mul_of_nonneg_right (hw _ (by omega) (by omega)) (layer_nonneg f.toSegment m)
  linarith only [hmain, middle hn f he,
    mul_le_mul_of_nonneg_right hu (layer_nonneg f.toSegment n)]

lemma dp_identity (F : FeasibleProfile q n) (t : ℝ) :
    (halfHorizonDP n F.l F.r : ℝ) * t^n =
      ∑ m ∈ Icc (n/2+1) n,
        scaled (halfHorizonWeight F.l F.r) t (n-m) * layer n (scaled F.l t) (scaled F.r t) m := by
  unfold halfHorizonDP
  rw [Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have hl : layer n (scaled F.l t) (scaled F.r t) m =
      (halfHorizonBase n F.l F.r m : ℝ) * t^m := by
    rw [layer, halfHorizonBase, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [Nat.cast_mul]
    exact scaled_product _ _ _ (by omega)
  rw [hl, scaled, Nat.cast_mul, mul_mul_mul_comm (_:ℝ) (t^(n-m)), ← pow_add,
    Nat.sub_add_cancel (mem_Icc.mp hm).2]

theorem cut_bound (hn : 4 ≤ n) (F : FeasibleProfile q n) (ht : 0 ≤ t)
    (f : Capped (n/2) (scaled F.l t) (scaled F.r t) c d)
    (he : rest (scaled F.l t) (n/2) * rest (scaled F.r t) (n/2) = 0) (k : ℕ) :
    let E := (k+10:ℝ)*d + c^k
    (F.size:ℝ) * t^n ≤ (1-c + d + (1-c+E)*E)*d + d^2 := by
  let E := (k+10:ℝ)*d + c^k
  have w := scaled_weights F.l F.r ht (n/2)
  have he0 : 0 ≤ E := add_nonneg (mul_nonneg (by positivity) f.positive) (pow_nonneg f.lo _)
  have hp := (Nat.cast_le (α := ℝ)).mpr (profile_size_le_halfHorizonDP hn F)
  refine (mul_le_mul_of_nonneg_right hp (pow_nonneg ht n)).trans ?_
  rw [dp_identity]
  exact total_bound hn f he w (le_trans (le_add_of_nonneg_right f.positive)
    (le_add_of_nonneg_right (mul_nonneg (by linarith [f.hi] : 0 ≤ 1-c+E) he0)))
    (fun _ => w.bound f (f.cost_total (by omega) k))

end

end TruthMines.NonOverlappingCodes.SecondOrder
