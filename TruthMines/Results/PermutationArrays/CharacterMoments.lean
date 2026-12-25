module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An elementary second moment for paired quadratic characters

The character matrix for the two directed tests has entries involving two
linear factors. Its row correlations involve four. A fractional linear
substitution converts these to the Legendre family plus one missing term.
Only a second moment of this family is needed.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.PermutationArrays.Reciprocal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F
local notation "q" => (Fintype.card F : ℤ)

lemma char_sq_le (a : F) : χ a ^ 2 ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  exact (quadraticChar_sq_one ha).le

lemma cs_card {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℤ)) f

private lemma square_sum_bound {α : Type*} (s : Finset α) (f : α → ℤ)
    (h : ∀ i ∈ s, f i ^ 2 ≤ 1) : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) ^ 2 := by
  apply (cs_card s f).trans
  rw [sq (s.card : ℤ)]
  exact mul_le_mul_of_nonneg_left (by simpa using sum_le_sum h) (by positivity)

private lemma char_ratio (x y : F) : χ (x * y) = χ (x / y) := by
  by_cases hy : y = 0
  · simp [hy]
  rw [show x * y = x / y * y ^ 2 by field_simp, map_mul, quadraticChar_sq_one' hy, mul_one]

/-- Distinct translates of the character have inner product minus one. -/
private lemma char_inner (ho : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, χ (x - a) * χ (x - b) = -1 := by
  have he : ∑ x ∈ univ.erase b, χ (x - a) * χ (x - b) =
      ∑ y ∈ univ.erase (1 : F), χ y := by
    refine sum_bij' (fun x _ => (x - a) / (x - b))
      (fun y _ => (y * b - a) / (y - 1)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have h := (mem_erase.mp hx).1
      simp only [mem_erase, mem_univ, and_true]
      rw [Ne, div_eq_iff (sub_ne_zero.mpr h), one_mul]
      exact fun he => hab (sub_right_injective he)
    · intro y hy
      have h := (mem_erase.mp hy).1
      simp only [mem_erase, mem_univ, and_true]
      rw [Ne, div_eq_iff (sub_ne_zero.mpr h)]
      intro he
      apply hab
      linear_combination -he
    · intro x hx
      have hn := sub_ne_zero.mpr (mem_erase.mp hx).1
      have h : (x - a) / (x - b) - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, div_eq_iff hn, one_mul]
        exact fun he => hab (sub_right_injective he)
      rw [div_eq_iff h]
      field_simp
      ring
    · intro y hy
      have hn := sub_ne_zero.mpr (mem_erase.mp hy).1
      have h : (y * b - a) / (y - 1) - b ≠ 0 := by
        rw [sub_ne_zero, Ne, div_eq_iff hn]
        intro he
        apply hab
        linear_combination -he
      rw [div_eq_iff h]
      field_simp
      ring
    · intro x _
      rw [← map_mul, char_ratio]
  have h₁ := sum_erase_add _ (fun x => χ (x - a) * χ (x - b)) (mem_univ b)
  have h₂ := sum_erase_add _ (fun x => χ x) (mem_univ (1 : F))
  rw [he, sub_self, quadraticChar_zero, mul_zero, add_zero] at h₁
  rw [map_one, quadraticChar_sum_zero ho] at h₂
  omega

/-- Operator norm estimate for a single character, by expanding the Gram matrix. -/
lemma char_moment (ho : ringChar F ≠ 2) (s : Finset F) (w : F → ℤ)
    (hw : ∀ x ∈ s, w x ^ 2 ≤ 1) :
    ∑ t : F, (∑ x ∈ s, w x * χ (t - x)) ^ 2 ≤ q * s.card := by
  have hh (x y : F) :
      ∑ t : F, χ (t - x) * χ (t - y) = (if x = y then q else 0) - 1 := by
    split
    · rename_i h
      subst y
      have aux : ∀ t : F, χ (t - x) * χ (t - x) = 1 - (if x = t then 1 else 0) := by
        intro t
        split
        · rename_i e; simp [e]
        · rename_i e; rw [sub_zero, ← sq, quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm e))]
      simp_rw [aux, sum_sub_distrib]
      simp
    · exact char_inner ho (by assumption)
  have eq : ∑ t : F, (∑ x ∈ s, w x * χ (t - x)) ^ 2 =
      (∑ x ∈ s, w x ^ 2) * q - (∑ x ∈ s, w x) ^ 2 := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset F)) (t := s)]
    simp_rw [mul_mul_mul_comm (w _) (χ _) (w _) (χ _), ← mul_sum, hh]
    simp only [mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib,
      sum_ite_eq, sum_mul]
    simp only [mul_sum]
    congr 1
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [eq, mul_comm q]
  exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
    (by simpa using sum_le_sum hw) (by positivity))

def legendre (t : F) : ℤ := ∑ x : F, χ (x * (x - 1) * (t - x))

private lemma legendre_moment (ho : ringChar F ≠ 2) :
    ∑ t : F, legendre t ^ 2 ≤ q ^ 2 := by
  have h := char_moment ho univ (fun x : F => χ (x * (x - 1)))
    (fun _ _ => char_sq_le _)
  simpa only [legendre, map_mul, sq q, card_univ] using h

/-- Product of the two linear factors, up to the change of sign on the second. -/
def kernel (a x : F) : ℤ := χ ((x - 4 * a) * (4 * x - a))

def corr (a b : F) : ℤ := ∑ x : F, kernel a x * kernel b x

private def parameter (a b : F) : F := (16 * a - b) * (a - 16 * b) / (4 * (a - b)) ^ 2

private def coord (a b x : F) : F :=
  (a - 16 * b) * (x - 4 * a) / (4 * (a - b) * (4 * x - a))

private lemma coord_eval {a b x : F} (hu : 4 * (a - b) ≠ 0) (hv : a - 16 * b ≠ 0)
    (ha : 15 * a ≠ 0) (hd : 4 * x - a ≠ 0) :
    kernel a x * kernel b x =
      χ (-1) * χ (coord a b x * (coord a b x - 1) * (parameter a b - coord a b x)) := by
  let u := 4 * (a - b)
  let v := a - 16 * b
  let D := u * (4 * x - a)
  have dn : D ≠ 0 := mul_ne_zero hu hd
  have hn : u ≠ 0 := hu
  have e₁ : coord a b x - 1 = -(15 * a) * (x - 4 * b) / D := by
    change v * (x - 4 * a) / D - 1 = _
    field_simp
    dsimp [v, D, u]
    ring
  have e₂ : parameter a b - coord a b x = 15 * a * v * (4 * x - b) / (u * D) := by
    change (16 * a - b) * v / u ^ 2 - v * (x - 4 * a) / D = _
    field_simp
    dsimp [v, D, u]
    ring
  have e₃ : coord a b x * (coord a b x - 1) * (parameter a b - coord a b x) =
      (-1) * ((15 * a * v) / D ^ 2) ^ 2 * (((x - 4 * a) * (4 * x - a)) *
        ((x - 4 * b) * (4 * x - b))) := by
    rw [e₂, e₁]
    change v * (x - 4 * a) / D * _ * _ = _
    field_simp
    dsimp only [D]
    ring
  have nz : 15 * a * v / D ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero ha hv) (pow_ne_zero _ dn)
  rw [e₃, map_mul, map_mul, quadraticChar_sq_one' nz, mul_one, ← mul_assoc, ← sq,
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_mul, map_mul]
  rfl

private lemma corr_bound {a b : F} (h4 : (4 : F) ≠ 0) (ha : 15 * a ≠ 0)
    (hab : a ≠ b) (h₁ : a ≠ 16 * b) :
    corr a b ^ 2 ≤ 2 * legendre (parameter a b) ^ 2 + 2 := by
  let p := a / 4
  let r := (a - 16 * b) / (4 * (a - b) * 4)
  have hu := mul_ne_zero h4 (sub_ne_zero.mpr hab)
  have hv := sub_ne_zero.mpr h₁
  have hn (x : F) (hx : x ∈ univ.erase p) : 4 * x - a ≠ 0 := by
    rw [sub_ne_zero, Ne, mul_comm, ← eq_div_iff h4]
    exact (mem_erase.mp hx).1
  have maps : Set.MapsTo (coord a b) ↑(univ.erase p) ↑(univ.erase r) := by
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    unfold coord r
    rw [Ne, div_eq_div_iff (mul_ne_zero hu (hn _ hx)) (mul_ne_zero hu h4)]
    intro he
    apply mul_ne_zero (mul_ne_zero hv hu) ha
    linear_combination -he
  have inj : Set.InjOn (coord a b) ↑(univ.erase p) := by
    intro x hx y hy he
    unfold coord at he
    rw [div_eq_div_iff (mul_ne_zero hu (hn _ hx)) (mul_ne_zero hu (hn _ hy))] at he
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hv hu) ha)
    linear_combination he
  have surj := surjOn_of_injOn_of_card_le _ maps inj (by simp [card_erase_of_mem])
  let f (z : F) := χ (z * (z - 1) * (parameter a b - z))
  have eq : ∑ x ∈ univ.erase p, kernel a x * kernel b x =
      χ (-1) * ∑ z ∈ univ.erase r, f z := by
    rw [mul_sum]
    refine sum_bij (fun x _ => coord a b x) (fun _ hx => maps hx)
      (fun _ hx _ hy e => inj hx hy e) ?_ (fun _ hx => coord_eval hu hv ha (hn _ hx))
    intro z hz
    obtain ⟨x, hx, e⟩ := surj hz
    exact ⟨x, hx, e⟩
  have ep : kernel a p = 0 := by
    simp [kernel, p, mul_div_cancel₀ _ h4]
  have e := sum_erase_add _ (fun x => kernel a x * kernel b x) (mem_univ p)
  rw [eq, ep, zero_mul, add_zero] at e
  have ee : ∑ z ∈ univ.erase r, f z = legendre (parameter a b) - f r :=
    eq_sub_of_add_eq (sum_erase_add _ f (mem_univ r))
  rw [corr, ← e, ee, mul_pow, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_mul]
  have hf : f r ^ 2 ≤ 1 := char_sq_le _
  nlinarith only [hf, sq_nonneg (legendre (parameter a b) + f r)]

omit [Fintype F] in
private lemma param_fibers {a : F} (h4 : (4 : F) ≠ 0) (ha : 15 * a ≠ 0)
    (s : Finset F) (hs : ∀ b ∈ s, a ≠ b) (t : F) :
    #{b ∈ s | parameter a b = t} ≤ 2 := by
  have coll (x y : F) (hx : a ≠ x) (hy : a ≠ y) (hne : x ≠ y)
      (he : parameter a x = parameter a y) : a ^ 2 = x * y := by
    unfold parameter at he
    rw [div_eq_div_iff (pow_ne_zero _ (mul_ne_zero h4 (sub_ne_zero.mpr hx)))
      (pow_ne_zero _ (mul_ne_zero h4 (sub_ne_zero.mpr hy)))] at he
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h4)
      (mul_ne_zero (left_ne_zero_of_mul ha) ha)) (sub_ne_zero.mpr hne))
    linear_combination -he
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp h
  obtain ⟨xs, xt⟩ := mem_filter.mp hx
  obtain ⟨ys, yt⟩ := mem_filter.mp hy
  obtain ⟨zs, zt⟩ := mem_filter.mp hz
  have h₁ := coll _ _ (hs _ xs) (hs _ ys) hxy (xt.trans yt.symm)
  have h₂ := coll _ _ (hs _ xs) (hs _ zs) hxz (xt.trans zt.symm)
  have nz : x * y ≠ 0 := h₁ ▸ pow_ne_zero 2 (right_ne_zero_of_mul ha)
  exact hyz (mul_left_cancel₀ (left_ne_zero_of_mul nz) (h₁.symm.trans h₂))

/-- Uniform second moment for correlations against any nonzero row. -/
theorem corr_moment (ho : ringChar F ≠ 2) (h4 : (4 : F) ≠ 0) {a : F} (ha : 15 * a ≠ 0) :
    ∑ b : F, corr a b ^ 2 ≤ 8 * q ^ 2 := by
  let good (b : F) := a ≠ b ∧ a ≠ 16 * b
  let : DecidablePred good := fun b => inferInstanceAs (Decidable (a ≠ b ∧ a ≠ 16 * b))
  let s := univ.filter good
  let e := univ.filter fun b => ¬good b
  have hs (b) (hb : b ∈ s) : good b := (mem_filter.mp hb).2
  have hc : e.card ≤ 2 := by
    have h16 : (16 : F) ≠ 0 := by
      rw [show (16 : F) = 4 ^ 2 by ring]
      exact pow_ne_zero _ h4
    apply le_trans _ (card_le_two (a := a) (b := a / 16))
    apply card_le_card
    intro b hb
    have he := (mem_filter.mp hb).2
    rw [mem_insert, mem_singleton, eq_div_iff h16, mul_comm b]
    unfold good at he
    tauto
  have he : ∑ b ∈ e, corr a b ^ 2 ≤ 2 * q ^ 2 := by
    apply (sum_le_card_nsmul e _ (q ^ 2) ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    intro b _
    rw [corr, ← card_univ]
    apply square_sum_bound
    intro x _
    rw [kernel, kernel, ← map_mul]
    exact char_sq_le _
  have hl : ∑ b ∈ s, legendre (parameter a b) ^ 2 ≤ 2 * q ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (legendre_moment ho) (by decide : (0 : ℤ) ≤ 2))
    rw [← sum_fiberwise s (parameter a), mul_sum]
    apply sum_le_sum
    intro t _
    have ht := param_fibers h4 ha s (fun b hb => (hs b hb).1) t
    apply (sum_le_card_nsmul _ _ (legendre t ^ 2) ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)
    intro b hb
    rw [(mem_filter.mp hb).2]
  have hg : ∑ b ∈ s, corr a b ^ 2 ≤ 6 * q ^ 2 := by
    apply (sum_le_sum (s := s) (fun b hb => corr_bound h4 ha (hs b hb).1 (hs b hb).2)).trans
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hn : (s.card : ℤ) ≤ q := by exact_mod_cast card_le_univ s
    nlinarith [show (1 : ℤ) ≤ q by exact_mod_cast Fintype.card_pos (α := F)]
  rw [← sum_filter_add_sum_filter_not univ good]
  change ∑ b ∈ s, corr a b ^ 2 + ∑ b ∈ e, corr a b ^ 2 ≤ _
  linarith

end TruthMines.Results.PermutationArrays.Reciprocal
