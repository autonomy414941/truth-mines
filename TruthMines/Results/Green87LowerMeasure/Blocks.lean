module

public import TruthMines.Results.Green87LowerMeasure.Distinct
public import Mathlib.Data.Nat.Choose.Cast

/-! Retain exactly 630 entries in each group of 1000 blocks. The exponential
cost of this restriction, including distinctness, is less than 120 bits per group. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset Real

def gain (b r : ℕ) : ℝ := keep^r * (b:ℝ)^r / (exp 1 ^ b * r.factorial)

lemma gain_nonneg (b r : ℕ) : 0 ≤ gain b r := by
  unfold gain keep
  positivity

lemma gain_succ (b r : ℕ) (v : ℝ) :
    gain (b+1) r * v =
      (∑ j ∈ range (r+1), keep^j * (gain b (r-j) * v) / j.factorial) / exp 1 := by
  unfold gain
  rw [Nat.cast_succ, add_comm (b:ℝ), add_pow, Finset.mul_sum, Finset.sum_div,
    Finset.sum_mul, Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [one_pow, Nat.cast_choose ℝ hj', pow_succ (exp 1),
    show keep^r = keep^j * keep^(r-j) by rw [← pow_add, Nat.add_sub_of_le hj']]
  field_simp

set_option exponentiation.threshold 1100 in
lemma gain_bound : ((1/2:ℝ)^120) ≤ gain 1000 630 := by
  have h : exp 1 ≤ 271829/100000 := by linarith [exp_one_lt_d9]
  unfold gain
  rw [le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (exp_pos 1).le h 1000
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (Nat.factorial 630:ℝ))) (by positivity)) ?_
  norm_num [keep]

lemma block_lower {f : ℕ → List ℤ → ℝ} (hf : ∀ i a, 0 ≤ f i a)
    (l b i r : ℕ) {a : List ℤ} (ha : Full a)
    (hcap : a.length+r ≤ i) (hs : (3:ℝ)^(a.length+r) * (8/2^i) ≤ 1/10000)
    {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ a' : List ℤ, a'.length = a.length+r → Full a' → v ≤ walk f l (i+b) a') :
    gain b r * v ≤ walk f (b+l) i a := by
  induction b generalizing i r a with
  | zero =>
    cases r with
    | zero => simpa [gain] using h a rfl ha
    | succ r => simpa [gain] using walk_nonneg hf l i a
  | succ b ih =>
    rw [gain_succ, Nat.succ_add, walk_succ]
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show r+1 ≤ i+2-a.length by omega))
      (fun j _ _ => div_nonneg (draws_nonneg i (walk_nonneg hf _ _) _ _) (by positivity)))
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply draws_full i j (walk_nonneg hf _ _) ha _ (mul_nonneg (gain_nonneg ..) hv)
    · intro a' h' ha'
      apply ih (i+1) (r-j) ha' (by omega)
      · rw [show a'.length + (r-j) = a.length+r by omega]
        exact le_trans (by gcongr <;> norm_num) hs
      · intro a'' h'' ha''
        rw [show i+1+b = i+(b+1) by omega]
        exact h a'' (by omega) ha''
    · exact le_trans (by gcongr; norm_num) hs

set_option exponentiation.threshold 1100 in
lemma sparse_cost (k : ℕ) :
    (3:ℝ)^(630*k+630) * (8 / 2^(1060+1000*k)) ≤ 1/10000 := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_add, pow_add, pow_mul, pow_mul]
  have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3^630)
    (by norm_num : (3:ℝ)^630 ≤ 2^1000) k
  calc
    _ ≤ ((2:ℝ)^1000)^k * 3^630 * 8 := by gcongr
    _ = (3^630 * 8 : ℝ) * (2^1000)^k := by ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma sparse_prefix {f : ℕ → List ℤ → ℝ} (hf : ∀ i a, 0 ≤ f i a)
    (n l k : ℕ) {a : List ℤ} (ha : Full a) (hlen : a.length = 630*k)
    (h : ∀ a' : List ℤ, a'.length = 630*(k+n) → Full a' →
      1 ≤ walk f l (1060 + 1000*(k+n)) a') :
    ((1/2:ℝ)^120)^n ≤ walk f (1000*n+l) (1060+1000*k) a := by
  induction n generalizing k a with
  | zero => simpa using h a hlen ha
  | succ n ih =>
    rw [pow_succ', show 1000*(n+1)+l = 1000+(1000*n+l) by omega]
    refine le_trans (mul_le_mul_of_nonneg_right gain_bound (by positivity))
      (block_lower hf _ 1000 _ 630 ha (by omega) (by rw [hlen]; exact sparse_cost k)
      (by positivity) ?_)
    intro a' h' ha'
    rw [show 1060+1000*k+1000 = 1060+1000*(k+1) by omega]
    exact ih (k+1) ha' (by omega) (by rw [show k+1+n = k+(n+1) by omega]; exact h)

lemma empty_blocks {f : ℕ → List ℤ → ℝ} (hf : ∀ i a, 0 ≤ f i a)
    (b l i : ℕ) :
    (1/3:ℝ)^b * walk f l (i+b) [] ≤ walk f (b+l) i [] := by
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, show i+(b+1) = i+1+b by omega, Nat.succ_add b l, walk_succ]
    refine le_trans (mul_le_mul_of_nonneg_left (ih (i+1)) (by norm_num)) ?_
    have h := single_le_sum
      (f := fun j : ℕ => draws i (walk f (l+b) (i+1)) j [] / j.factorial)
      (fun j _ => div_nonneg (draws_nonneg i (walk_nonneg hf _ _) _ _) (by positivity))
      (show 0 ∈ range (i+2-([] : List ℤ).length) by simp)
    rw [draws, Nat.factorial_zero, Nat.cast_one, div_one, add_comm l b] at h
    refine le_trans ?_ (div_le_div_of_nonneg_right h (exp_pos _).le)
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (walk_nonneg hf _ _ _) (exp_pos _) exp_one_lt_three.le

end TruthMines.Results.Green87LowerMeasure
