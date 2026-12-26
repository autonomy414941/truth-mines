module

public import TruthMines.Results.ZarankiewiczExtremalBounds.HighRows

/-!
# Signed column weights for rectangle-free matrices

An unjoined pair is a pair of different rows having no common column.
For a zero-sum vector of column weights in the interval `[-1,a]`,
the only unjoined column pairs that can increase the squared norm
of the image have opposite signs. We charge them to the negative
columns. The unjoined row counts occur with the opposite sign in
the lower estimate.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds.SignedIncidence

open Finset

variable {n : ℕ} (M : BinaryMatrix n)

def degree (i : Fin n) : ℤ := rowDeg M i

def bit (i j : Fin n) : ℤ := if M i j then 1 else 0

def imageVec (w : Fin n → ℤ) (i : Fin n) : ℤ := ∑ j, bit M i j * w j

def missing (i j : Fin n) : ℤ :=
  1 + (if i = j then degree M i - 1 else 0) - ∑ c, bit M i c * bit M j c

def holes (i : Fin n) : ℤ := ∑ j, missing M i j

theorem bit_sum (i : Fin n) : ∑ j, bit M i j = degree M i := by
  simp [bit, degree, rowDeg, rowSupport, sum_boole]

private theorem missing_symm (i j : Fin n) : missing M i j = missing M j i := by
  have he : (if i = j then degree M i - 1 else 0) =
      (if j = i then degree M j - 1 else 0) := by
    by_cases h : i = j <;> simp [h, Ne.symm]
  unfold missing
  rw [he]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem missing_nonneg {M : BinaryMatrix n} (hM : RectangleFree M) (i j : Fin n) :
    0 ≤ missing M i j := by
  unfold missing
  by_cases h : i = j
  · subst j
    have same (c) : bit M i c * bit M i c = bit M i c := by simp [bit]
    simp only [ite_true, same, bit_sum]
    omega
  have hc : (univ.filter (fun c => M i c = true ∧ M j c = true)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro c d hc hd
    exact of_not_not fun hcd => hM i j h c d hcd
      ⟨(mem_filter.mp hc).2.1, (mem_filter.mp hd).2.1,
        (mem_filter.mp hc).2.2, (mem_filter.mp hd).2.2⟩
  have eq (c) : bit M i c * bit M j c =
      if M i c = true ∧ M j c = true then (1 : ℤ) else 0 := by
    by_cases ht : M i c = true <;> simp [bit, ht]
  simp only [ite_eq_right h, eq, sum_boole]
  omega

/-- Summing a weighted image counts each column with its degree. -/
theorem sum_imageVec (w : Fin n → ℤ) :
    ∑ i, imageVec M w i = ∑ j, degree (transposeMatrix M) j * w j := by
  unfold imageVec
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul, ← bit_sum]; rfl

/-- The signed deficit on neighbours of a row is determined exactly by
its degree and the number of unjoined rows. -/
theorem deficit_image {q s : ℤ} (hn : (n : ℤ) = q^2 + q + 1 + s) (i : Fin n) :
    imageVec M (fun j => q + 1 - degree (transposeMatrix M) j) i =
      q * (degree M i - (q + 1)) - s + holes M i := by
  have h : (∑ j, ∑ c, bit M i c * bit M j c) =
      ∑ c, bit M i c * degree (transposeMatrix M) c := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by rw [← mul_sum, ← bit_sum]; rfl
  unfold imageVec holes missing
  simp only [mul_sub, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, h, ← sum_mul, bit_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hn]
  ring

private theorem norm_identity (w : Fin n → ℤ) (hw : ∑ j, w j = 0) :
    (∑ i, imageVec M w i ^ 2) =
      (∑ j, (degree (transposeMatrix M) j - 1) * w j ^ 2) -
      ∑ j, ∑ k, missing (transposeMatrix M) j k * (w j * w k) := by
  have expand (i) : imageVec M w i ^ 2 =
      ∑ j, ∑ k, bit M i j * bit M i k * (w j * w k) := by
    rw [imageVec, sq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have entry (j k) : (∑ i, bit M i j * bit M i k * (w j * w k)) =
      (1 + (if j = k then degree (transposeMatrix M) j - 1 else 0) -
        missing (transposeMatrix M) j k) * (w j * w k) := by
    rw [← sum_mul, missing, sub_sub_cancel]
    rfl
  simp only [expand]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  simp only [entry, sub_mul, add_mul, one_mul, ite_mul, zero_mul,
    sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hw, mul_zero,
    zero_add, sq]

variable {M} {a : ℤ}

/-- The flags `f` may include more columns than the negative ones. -/
theorem norm_le (hM : RectangleFree M) (ha : 0 ≤ a)
    (w f : Fin n → ℤ) (hw : ∑ j, w j = 0)
    (hf : ∀ j, 0 ≤ f j) (hb : ∀ j, -f j ≤ w j ∧ w j ≤ a) :
    (∑ i, imageVec M w i ^ 2) ≤
      (∑ j, (degree (transposeMatrix M) j - 1) * w j ^ 2) +
      2*a * ∑ j, holes (transposeMatrix M) j * f j := by
  let T := transposeMatrix M
  have pair (j k) : -(w j * w k) ≤ a*f j + a*f k := by
    have aux (u v : Fin n) (hu : 0 ≤ w u) : -(w u * w v) ≤ a*f v := by
      linarith only [mul_le_mul_of_nonneg_left (hb v).1 hu,
        mul_le_mul_of_nonneg_right (hb u).2 (hf v)]
    rcases le_or_gt 0 (w j) with hj | hj
    · linarith only [aux j k hj, mul_nonneg ha (hf j)]
    rcases le_or_gt 0 (w k) with hk | hk
    · linarith only [aux k j hk, mul_nonneg ha (hf k)]
    linarith only [mul_nonneg_of_nonpos_of_nonpos hj.le hk.le, mul_nonneg ha (hf j),
      mul_nonneg ha (hf k)]
  have he : (∑ j, ∑ k, missing T j k * (a*f k)) =
      ∑ j, ∑ k, missing T j k * (a*f j) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [missing_symm T k j]
  have hs : (∑ j, ∑ k, missing T j k * (a*f j)) =
      a * ∑ j, holes T j * f j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, holes]; ring
  have ht := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (pair j k) (missing_nonneg (transposeMatrix_rectangleFree hM) j k))
  change (∑ j, ∑ k, missing T j k * _) ≤ ∑ j, ∑ k, missing T j k * _ at ht
  simp only [mul_neg, sum_neg_distrib, mul_add, sum_add_distrib, he, hs] at ht
  rw [norm_identity M w hw]
  unfold T at ht
  linarith only [ht]

end TruthMines.Results.ZarankiewiczExtremalBounds.SignedIncidence
