module

public import TruthMines.Results.PermutationArrays.CharacterMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneously passing two directed character tests

For s nonzero elements of a field of size q, with s³ ≥ 512 m⁴ q² and m ≥ 1,
some element a has at least (2m−1)s/(8m) distinct neighbours x satisfying both
χ(x − 4a) = −1 and χ(a − 4x) = −1. We will apply this inside the squares.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.PermutationArrays.Reciprocal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F
local notation "q" => (Fintype.card F : ℤ)

private lemma single_bound (ho : ringChar F ≠ 2) (h4 : (4 : F) ≠ 0) (s : Finset F) :
    (∑ a ∈ s, ∑ x ∈ s, χ (x - 4 * a)) ^ 2 ≤ q * (s.card : ℤ) ^ 2 := by
  let f (t : F) := ∑ x ∈ s, χ (-1) * χ (t - x)
  have he (a : F) : ∑ x ∈ s, χ (x - 4 * a) = f (4 * a) := by
    refine sum_congr rfl fun x _ => ?_
    rw [← map_mul, neg_one_mul, neg_sub]
  have hm : ∑ a ∈ s, f (4 * a) ^ 2 ≤ q * s.card := by
    rw [← sum_image (f := fun t => f t ^ 2) (g := fun a => 4 * a)
      (fun _ _ _ _ h => mul_left_cancel₀ h4 h)]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    exact char_moment ho s _ (fun _ _ => char_sq_le _)
  simp_rw [he]
  apply (cs_card s _).trans
  exact (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℤ) ≤ s.card)).trans_eq (by ring)

private lemma symmetric (a b : F) : kernel a b = kernel b a := by
  unfold kernel
  congr 1
  ring

private lemma gram (s : Finset F) :
    ∑ t : F, (∑ x ∈ s, kernel t x) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, corr x y := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl fun t _ => by rw [symmetric t x, symmetric t y]

private lemma paired (ho : ringChar F ≠ 2) (h4 : (4 : F) ≠ 0) (s : Finset F)
    (hs : ∀ a ∈ s, 15 * a ≠ 0) :
    (∑ a ∈ s, ∑ x ∈ s, kernel a x) ^ 4 ≤ 8 * (s.card : ℤ) ^ 5 * q ^ 2 := by
  have hh (x : F) (hx : x ∈ s) :
      (∑ y ∈ s, corr x y) ^ 2 ≤ (s.card : ℤ) * (8 * q ^ 2) := by
    apply (cs_card s _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (corr_moment ho h4 (hs x hx))
  have hg : (∑ t : F, (∑ x ∈ s, kernel t x) ^ 2) ^ 2 ≤
      (s.card : ℤ) * (s.card * (s.card * (8 * q ^ 2))) := by
    rw [gram]
    apply (cs_card s _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using sum_le_sum hh
  have hc := (cs_card s (fun t => ∑ x ∈ s, kernel t x)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by positivity))
  rw [show 4 = 2 * 2 by decide, pow_mul]
  apply ((sq_le_sq₀ (by positivity) (by positivity)).mpr hc).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq (by ring)

private lemma paired_lower (ho : ringChar F ≠ 2) (h4 : (4 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (s : Finset F) (hs : ∀ a ∈ s, a ≠ 0)
    (m : ℤ) (hm : 1 ≤ m)
    (hsize : 512 * m ^ 4 * q ^ 2 ≤ (s.card : ℤ) ^ 3) :
    -(3 * (s.card : ℤ) ^ 2) ≤ 8 * m * ∑ a ∈ s, ∑ x ∈ s, χ (x - 4 * a) * χ (a - 4 * x) := by
  by_cases h5 : (5 : F) = 0
  · have he (a x : F) : a - 4 * x = x - 4 * a := by
      linear_combination (a - x) * h5
    apply le_trans (neg_nonpos.mpr (by positivity))
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun a _ => sum_nonneg fun x _ => by rw [he a x]; exact mul_self_nonneg _
  have hn : (15 : F) ≠ 0 := by
    rw [show (15 : F) = 3 * 5 by ring]
    exact mul_ne_zero h3 h5
  have hh := paired ho h4 s (fun a ha => mul_ne_zero hn (hs a ha))
  have he (a x : F) : χ (x - 4 * a) * χ (a - 4 * x) = χ (-1) * kernel a x := by
    rw [kernel, ← map_mul, ← map_mul]
    congr 1
    ring
  simp_rw [he, ← mul_sum]
  let B := ∑ a ∈ s, ∑ x ∈ s, kernel a x
  have hb : (8 * m * (χ (-1) * B)) ^ 4 ≤ (3 * (s.card : ℤ) ^ 2) ^ 4 := by
    rw [mul_pow, mul_pow (χ (-1)) B, show χ (-1) ^ 4 = 1 by
      rw [show 4 = 2 * 2 by decide, pow_mul, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero),
        one_pow], one_mul]
    calc
      _ ≤ (8 * m) ^ 4 * (8 * (s.card : ℤ) ^ 5 * q ^ 2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ 81 * (s.card : ℤ) ^ 5 * (512 * m ^ 4 * q ^ 2) := by
        nlinarith only [show 0 ≤ m ^ 4 * (s.card : ℤ) ^ 5 * q ^ 2 by positivity]
      _ ≤ 81 * (s.card : ℤ) ^ 5 * (s.card : ℤ) ^ 3 :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by ring
  by_contra! h
  have ht := pow_lt_pow_left₀ (show 3 * (s.card : ℤ) ^ 2 < -(8 * m * (χ (-1) * B)) by
    exact lt_neg.mpr h) (by positivity) (by decide : 4 ≠ 0)
  rw [Even.neg_pow (by decide : Even 4)] at ht
  exact (not_lt_of_ge hb) ht

def adjacent (a x : F) : Prop :=
  a ≠ x ∧ χ (x - 4 * a) = -1 ∧ χ (a - 4 * x) = -1

instance (a x : F) : Decidable (adjacent a x) := by unfold adjacent; infer_instance

private lemma row_count (h4 : (4 : F) ≠ 0) (s : Finset F) (a : F) :
    ∑ x ∈ s, (1 - χ (x - 4 * a) - χ (a - 4 * x) + χ (x - 4 * a) * χ (a - 4 * x)) ≤
      4 * (#{x ∈ s | adjacent a x} : ℤ) + 12 := by
  let δ (b x : F) : ℤ := if b = x then 4 else 0
  have hd (b : F) : ∑ x ∈ s, δ b x ≤ 4 := by
    simp [δ, sum_ite_eq]
    split <;> decide
  have hi (x : F) (_ : x ∈ s) :
      1 - χ (x - 4 * a) - χ (a - 4 * x) + χ (x - 4 * a) * χ (a - 4 * x) ≤
        (if adjacent a x then (4 : ℤ) else 0) + δ a x + δ (4 * a) x + δ (a / 4) x := by
    have e₁ : χ (x - 4 * a) = 0 ↔ 4 * a = x := by
      rw [quadraticChar_eq_zero_iff, sub_eq_zero, eq_comm]
    have e₂ : χ (a - 4 * x) = 0 ↔ a / 4 = x := by
      rw [quadraticChar_eq_zero_iff, sub_eq_zero, div_eq_iff h4, mul_comm x]
    have h₁ := quadraticChar_isQuadratic F (x - 4 * a)
    have h₂ := quadraticChar_isQuadratic F (a - 4 * x)
    unfold adjacent δ
    grind
  apply (sum_le_sum hi).trans
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  linarith [hd a, hd (4 * a), hd (a / 4)]

theorem density (ho : ringChar F ≠ 2) (h4 : (4 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (s : Finset F) (hs : ∀ a ∈ s, a ≠ 0) (m : ℤ) (hm : 1 ≤ m)
    (hsize : 512 * m ^ 4 * q ^ 2 ≤ (s.card : ℤ) ^ 3) :
    ∃ a ∈ s, (2 * m - 1) * s.card ≤ 8 * m * (#{x ∈ s | adjacent a x} : ℤ) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hn : (s.card : ℤ) ≤ q := by exact_mod_cast card_le_univ s
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hn
  have hm2 : 1 ≤ m ^ 2 := one_le_pow₀ hm
  have hm4 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hmin : 512 * m ^ 4 ≤ (s.card : ℤ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < q ^ 2)
    exact hsize.trans (by nlinarith [mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg s.card)])
  have hsmall : 480 * m ≤ (s.card : ℤ) := by
    nlinarith [pow_le_pow_right₀ hm (by decide : 1 ≤ 4)]
  have hlin : 400 * m ^ 2 * q ≤ (s.card : ℤ) ^ 2 := by
    apply le_of_mul_le_mul_right _ hq
    have := mul_le_mul_of_nonneg_left hn (sq_nonneg (s.card : ℤ))
    nlinarith only [this, hsize,
      mul_le_mul_of_nonneg_right (show 400 * m ^ 2 ≤ 512 * m ^ 4 by linarith) (sq_nonneg q)]
  have hu : 20 * m * (∑ a ∈ s, ∑ x ∈ s, χ (x - 4 * a)) ≤ (s.card : ℤ) ^ 2 := by
    by_contra! h
    have ht := (sq_lt_sq₀ (sq_nonneg _) ((sq_nonneg _).trans h.le)).mpr h
    rw [mul_pow] at ht
    nlinarith only [ht, mul_le_mul_of_nonneg_left (single_bound ho h4 s) (sq_nonneg (20 * m)),
      mul_le_mul_of_nonneg_right hlin (sq_nonneg (s.card : ℤ))]
  have hl := paired_lower ho h4 h3 s hs m hm hsize
  have hc := sum_le_sum (s := s) (fun a _ => row_count h4 s a)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at hc
  rw [sum_comm (f := fun a x => χ (a - 4 * x))] at hc
  have he : ∑ _a ∈ s, (2 * m - 1) * s.card ≤ ∑ a ∈ s, 8 * m * (#{x ∈ s | adjacent a x} : ℤ) := by
    rw [sum_const, nsmul_eq_mul, ← mul_sum]
    nlinarith only [hu, hl, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ m),
      mul_le_mul_of_nonneg_right hsmall (Int.natCast_nonneg s.card)]
  obtain ⟨a, ha, he'⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) he
  exact ⟨a, ha, he'⟩

/-- In characteristic five both tests reduce to χ(x + a) = −1. With u² ≤ q,
the error q/u in the single character estimate suffices. -/
theorem char5_density (ho : ringChar F ≠ 2) (h5 : (5 : F) = 0)
    (s : Finset F) (hs : s.Nonempty) {u : ℤ} (hu : 0 < u) (huq : u ^ 2 ≤ q) :
    ∃ a ∈ s, u * s.card ≤ 2 * u * (#{x ∈ s | adjacent a x} : ℤ) + q + 3 * u := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = -1 by linear_combination h5]
    exact neg_ne_zero.mpr one_ne_zero
  have he (a x : F) : a - 4 * x = x - 4 * a := by linear_combination (a - x) * h5
  have hi (a x : F) : 1 - χ (x - 4 * a) ≤ (if adjacent a x then (2 : ℤ) else 0) +
      (if a = x then 2 else 0) + (if 4 * a = x then 1 else 0) := by
    have e : χ (x - 4 * a) = 0 ↔ 4 * a = x := by
      rw [quadraticChar_eq_zero_iff, sub_eq_zero, eq_comm]
    have h := quadraticChar_isQuadratic F (x - 4 * a)
    unfold adjacent
    have := he a x
    grind
  have hc (a : F) (ha : a ∈ s) :
      s.card - ∑ x ∈ s, χ (x - 4 * a) ≤ 2 * (#{x ∈ s | adjacent a x} : ℤ) + 3 := by
    have h := sum_le_sum (s := s) (fun x _ => hi a x)
    simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left ha,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    split at h <;> linarith
  have hh : u * (∑ a ∈ s, ∑ x ∈ s, χ (x - 4 * a)) ≤ q * s.card := by
    by_contra! h
    have ht := (sq_lt_sq₀ (by positivity) (le_trans (by positivity) h.le)).mpr h
    rw [mul_pow, mul_pow] at ht
    nlinarith only [ht, mul_le_mul huq (single_bound ho h4 s) (sq_nonneg _) (by positivity)]
  apply exists_le_of_sum_le hs
  have h := sum_le_sum hc
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h ⊢
  nlinarith only [hh, mul_le_mul_of_nonneg_left h hu.le]

end TruthMines.Results.PermutationArrays.Reciprocal
