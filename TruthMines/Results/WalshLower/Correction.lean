module

public import TruthMines.Results.WalshLower.Products

/-!
# Sign completion with a limited number of corrections
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Cub ι}

def correction (f : Cub ι) : Cub ι :=
  fun x => if 0 ≤ f x then 1 - f x else -1 - f x

omit [Fintype ι] [DecidableEq ι] in
theorem completes (f : Cub ι) (x : ι → Bool) : |f x + correction f x| = 1 := by
  unfold correction
  split <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem abs_correction (h : ∀ x, |f x| ≤ 1) (x : ι → Bool) :
    |correction f x| = 1 - |f x| := by
  have hh := abs_le.mp (h x)
  unfold correction
  split
  · rename_i he
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-f x), abs_of_nonneg he]
  · rename_i he
    rw [abs_of_nonpos (by linarith : -1-f x ≤ 0), abs_of_neg (not_le.mp he)]
    ring

theorem mean_cost (h : ∀ x, |f x| ≤ 1) :
    (𝔼 x, |correction f x|) ≤ 1 - energy f := by
  simp only [abs_correction h, expect_sub_distrib, Fintype.expect_const]
  apply sub_le_sub_left
  apply expect_le_expect
  intro x _
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (h x)

omit [Fintype ι] [DecidableEq ι] in
theorem all_pieces (f q : Cub ι) {N : ℕ} (x : Fin N × ι → Bool) :
    (∑ b : Word N, productFn (piece f q b) x) =
      ∏ i, (f (fun j => x (i,j)) + q (fun j => x (i,j))) := by
  let g (i : Fin N) (t : Bool) := (if t then q else f) (fun j => x (i,j))
  change (∑ b : Word N, ∏ i, g i (b i)) = _
  rw [← Fintype.prod_sum g]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [g, add_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem piece_abs (f q : Cub ι) {N : ℕ} (b : Word N) (x : Fin N × ι → Bool) :
    |productFn (piece f q b) x| =
    productFn (piece (fun y => |f y|) (fun y => |q y|) b) x := by
  unfold productFn piece
  rw [Finset.abs_prod]
  refine prod_congr rfl fun i _ => ?_
  split <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem trimmed_sup (h : ∀ x, |f x| ≤ 1) (N t : ℕ) (x : Fin N × ι → Bool) :
    |trimmed f (correction f) N t x| ≤ 1 := by
  unfold trimmed
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
  simp only [piece_abs, all_pieces, abs_correction h, add_sub_cancel, prod_const_one, le_refl]

omit [Fintype ι] [DecidableEq ι] in
/-- Every omitted term has more than t corrections. Exponential weighting
controls the total loss, with no union bound over cube points. -/
theorem point_loss (f : Cub ι) (N t : ℕ) (x : Fin N × ι → Bool) :
    (2:ℝ)^t * (1 - trimmed f (correction f) N t x ^ 2) ≤
      2 * ∑ b : Word N, 2^(wt b) * |productFn (piece f (correction f) b) x| := by
  let v (b : Word N) := productFn (piece f (correction f) b) x
  have hh : |∑ b, v b| = 1 := by
    unfold v
    rw [all_pieces, Finset.abs_prod]
    simp only [completes, prod_const_one]
  let S := low N t
  have ht : 1 - |∑ b ∈ S, v b| ≤ ∑ b ∈ Sᶜ, |v b| := by
    rw [← sum_add_sum_compl S v] at hh
    have hu := abs_add_le (∑ b ∈ S, v b) (∑ b ∈ Sᶜ, v b)
    have hv := abs_sum_le_sum_abs v Sᶜ
    linarith
  have hw : 1 - (∑ b ∈ S, v b)^2 ≤ 2 * ∑ b ∈ Sᶜ, |v b| := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (1 - |∑ b ∈ S, v b|)]
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2:ℝ)^t)).trans
  rw [mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ) (fun _ _ _ => by positivity))
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have he : ¬ wt b ≤ t := fun h => mem_compl.mp hb (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact pow_le_pow_right₀ (by norm_num) (le_of_not_ge he)

theorem average_loss (h : ∀ x, |f x| ≤ 1) {e : ℝ} (he : 1 - energy f ≤ e)
    (N t : ℕ) :
    (2:ℝ)^t * (1 - energy (trimmed f (correction f) N t)) ≤ 2 * (1 + e)^N := by
  let a := 𝔼 x, |f x|
  let c := 𝔼 x, |correction f x|
  have hc : c ≤ e := (mean_cost h).trans he
  have ha : c = 1 - a := by
    unfold c a
    simp only [abs_correction h, expect_sub_distrib, Fintype.expect_const]
  have hb (b : Word N) :
      (𝔼 x, |productFn (piece f (correction f) b) x|) =
        ∏ i, if b i then c else a := by
    simp only [piece_abs, product_mean]
    refine prod_congr rfl fun i _ => ?_
    unfold piece
    split <;> rfl
  have hh := expect_le_expect (s := univ) (fun x _ => point_loss f N t x)
  simp only [← mul_expect, expect_sub_distrib, Fintype.expect_const,
    expect_sum_comm, hb] at hh
  rw [mask_series] at hh
  apply hh.trans
  have h₁ : 0 ≤ a := expect_nonneg fun _ _ => abs_nonneg _
  have h₂ : 0 ≤ c := expect_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N)
    (by norm_num)

end TruthMines.Results.WalshLower
