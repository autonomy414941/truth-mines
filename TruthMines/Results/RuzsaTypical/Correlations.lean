module

public import TruthMines.Results.RuzsaTypical.Squares
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Correlations of products of centered indicators

For a prime set `U`, the product of the centered functions at those primes
has mean square at most the product of class densities. Two different prime
sets give orthogonal functions over the period of their union.
-/

open Finset

@[expose] public noncomputable section

namespace TruthMines.Results.RuzsaTypical

abbrev Classes := ℕ → Finset (ℕ × ℕ)

def density (G : Classes) (p : ℕ) : ℝ := ((G p).card : ℝ) / (p : ℝ) ^ 2

def center (G : Classes) (p : ℕ) (x : ℕ × ℕ) : ℝ :=
  density G p - if reduce p x ∈ G p then 1 else 0

def test (G : Classes) (U : Finset ℕ) (x : ℕ × ℕ) := ∏ p ∈ U, center G p x

abbrev modulus (U : Finset ℕ) := ∏ p ∈ U, p

variable {G : Classes} {P U V : Finset ℕ} {p : ℕ}

theorem density_nonneg (G : Classes) (p : ℕ) : 0 ≤ density G p := by
  unfold density
  positivity

theorem modulus_pos (hP : ∀ p ∈ P, Nat.Prime p) : 0 < modulus P :=
  prod_pos fun p hp ↦ (hP p hp).pos

private theorem abs_center (hp : Nat.Prime p) (hG : G p ⊆ square p) (x) :
    |center G p x| ≤ 1 := by
  have hc := card_le_card hG
  rw [card_square] at hc
  have hpos := hp.pos
  have hm : density G p ≤ 1 := (div_le_one (by positivity : 0 < (p : ℝ) ^ 2)).mpr
    (by exact_mod_cast hc)
  have := density_nonneg G p
  unfold center
  split <;> rw [abs_le] <;> constructor <;> linarith

private theorem period_center (G : Classes) (p : ℕ) : Period p (center G p) := by
  intro x
  unfold center
  rw [show reduce p (reduce p x) = reduce p x by simp only [reduce, Nat.mod_mod]]

private theorem mean_center (hp : Nat.Prime p) (hG : G p ⊆ square p) :
    ∑ x ∈ square p, center G p x = 0 := by
  have he : (square p).filter (fun x ↦ reduce p x ∈ G p) = G p := by
    ext x
    have hr (h : x ∈ square p) : reduce p x = x := Prod.ext
      (Nat.mod_eq_of_lt (mem_square.mp h).1) (Nat.mod_eq_of_lt (mem_square.mp h).2)
    exact ⟨fun h ↦ by
      obtain ⟨hs, hx⟩ := mem_filter.mp h
      rwa [hr hs] at hx, fun h ↦ mem_filter.mpr ⟨hG h, by rwa [hr (hG h)]⟩⟩
  have hpos := hp.pos
  simp only [center, sum_sub_distrib, ← sum_filter, he, sum_const, nsmul_eq_mul, card_square,
    Nat.cast_pow, mul_one, density]
  field_simp
  ring

private theorem square_center (hp : Nat.Prime p) (hG : G p ⊆ square p) :
    ∑ x ∈ square p, center G p x ^ 2 ≤ (p : ℝ) ^ 2 * density G p := by
  calc
    _ = ∑ x ∈ square p, ((2 * density G p - 1) * center G p x +
        (density G p - density G p ^ 2)) := by
      apply sum_congr rfl
      intro x _
      unfold center
      split <;> ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, mean_center hp hG, mul_zero, zero_add,
        sum_const, nsmul_eq_mul, card_square, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

private theorem period_product (F : ℕ → ℕ × ℕ → ℝ)
    (hF : ∀ p ∈ P, Period p (F p)) :
    Period (modulus P) (fun x ↦ ∏ p ∈ P, F p x) := by
  intro x
  exact prod_congr rfl fun p hp ↦ (hF p hp).dvd (dvd_prod_of_mem id hp) x

private theorem sum_factors (hP : ∀ p ∈ P, Nat.Prime p)
    (F : ℕ → ℕ × ℕ → ℝ) (hF : ∀ p ∈ P, Period p (F p)) :
    ∑ x ∈ square (modulus P), ∏ p ∈ P, F p x =
      ∏ p ∈ P, ∑ x ∈ square p, F p x := by
  induction P using Finset.induction_on with
  | empty => simp [modulus, square]
  | @insert p P hnot ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    have hF' : ∀ q ∈ P, Period q (F q) := fun q hq ↦ hF q (mem_insert_of_mem hq)
    have hcop : p.Coprime (modulus P) :=
      Nat.Coprime.prod_right (fun q hq ↦ (Nat.coprime_primes hp (hP' q hq)).mpr
        (ne_of_mem_of_not_mem hq hnot).symm)
    simp only [modulus, prod_insert hnot]
    rw [sum_coprime hp.pos (modulus_pos hP') hcop (hF p (mem_insert_self _ _))
      (period_product F hF'), ih hP' hF']

private theorem sum_diagonal (hP : ∀ p ∈ P, Nat.Prime p) (hG : ∀ p ∈ P, G p ⊆ square p) :
    ∑ x ∈ square (modulus P), test G P x * test G P x ≤
      (modulus P : ℝ) ^ 2 * ∏ p ∈ P, density G p := by
  simp only [test, ← sq, ← prod_pow]
  rw [sum_factors hP (fun p x ↦ center G p x ^ 2) (fun p _ x ↦
    congrArg (· ^ 2) (period_center G p x))]
  simp only [modulus, Nat.cast_prod, ← prod_pow, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun p _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    fun p hp ↦ square_center (hP p hp) (hG p hp)

private theorem sum_cross (hP : ∀ p ∈ U ∪ V, Nat.Prime p)
    (hG : ∀ p ∈ U ∪ V, G p ⊆ square p) (hne : U ≠ V) :
    ∑ x ∈ square (modulus (U ∪ V)), test G U x * test G V x = 0 := by
  let F (p : ℕ) (x : ℕ × ℕ) :=
    (if p ∈ U then center G p x else 1) * (if p ∈ V then center G p x else 1)
  have hf (p) (_ : p ∈ U ∪ V) : Period p (F p) := by
    intro x
    simp only [F, period_center G p x]
  have he (x) : test G U x * test G V x = ∏ p ∈ U ∪ V, F p x := by
    simp only [F, prod_mul_distrib, ← prod_filter]
    rw [filter_mem_eq_inter, filter_mem_eq_inter, union_inter_cancel_left, union_inter_cancel_right]
    rfl
  simp_rw [he]
  rw [sum_factors hP F hf]
  obtain ⟨p, hp⟩ := not_forall.mp (fun h ↦ hne (Finset.ext h))
  have hpm : p ∈ U ∪ V := mem_union.mpr (by tauto)
  apply prod_eq_zero hpm
  have h := mean_center (hP p hpm) (hG p hpm)
  by_cases hu : p ∈ U
  · have hv : p ∉ V := by tauto
    simpa [F, hu, hv] using h
  · have hv : p ∈ V := by tauto
    simpa [F, hu, hv] using h

private theorem test_bound (hP : ∀ p ∈ P, Nat.Prime p)
    (hG : ∀ p ∈ P, G p ⊆ square p) (x) : |test G P x| ≤ 1 := by
  rw [test, abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦ abs_center (hP p hp) (hG p hp) x

/-- Summing over a side length unrelated to the moduli introduces a uniform
boundary error. Only equal prime sets contribute to the main term. -/
theorem correlation_bound {Z : ℕ} (hP : ∀ p ∈ U ∪ V, Nat.Prime p)
    (hG : ∀ p ∈ U ∪ V, G p ⊆ square p) (hU : modulus U ≤ Z) (hV : modulus V ≤ Z)
    (N : ℕ) :
    ∑ x ∈ square N, test G U x * test G V x ≤
      (N : ℝ) ^ 2 * (if U = V then ∏ p ∈ U, density G p else 0) +
        2 * N * (Z : ℝ) ^ 2 := by
  have hpU := fun p (hp : p ∈ U) ↦ hP p (mem_union_left _ hp)
  have hpV := fun p (hp : p ∈ V) ↦ hP p (mem_union_right _ hp)
  have hper (W : Finset ℕ) (hw : W ⊆ U ∪ V) :
      Period (modulus (U ∪ V)) (test G W) :=
    (period_product (P := W) (center G) (fun p _ ↦ period_center G p)).dvd
      (prod_dvd_prod_of_subset _ _ id hw)
  have hm : modulus (U ∪ V) ≤ Z ^ 2 := by
    have hi : 0 < modulus (U ∩ V) := modulus_pos fun p hp ↦ hpU p (mem_inter.mp hp).1
    calc
      _ ≤ modulus (U ∪ V) * modulus (U ∩ V) := Nat.le_mul_of_pos_right _ hi
      _ = modulus U * modulus V := prod_union_inter
      _ ≤ _ := (Nat.mul_le_mul hU hV).trans_eq (sq Z).symm
  refine le_trans (incomplete_square (μ := if U = V then ∏ p ∈ U, density G p else 0)
    (modulus_pos hP)
    ((hper U subset_union_left).mul (hper V subset_union_right)) ?_ ?_ ?_ N) ?_
  · intro x
    have hu := test_bound hpU (fun p hp ↦ hG p (mem_union_left _ hp)) x
    have hv := test_bound hpV (fun p hp ↦ hG p (mem_union_right _ hp)) x
    exact (le_abs_self _).trans (by rw [abs_mul]
                                    exact (mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans_eq
                                      (mul_one _))
  · split
    · exact prod_nonneg fun p _ ↦ density_nonneg G p
    · exact le_rfl
  · split
    · subst V
      rw [union_idempotent] at hP hG ⊢
      exact sum_diagonal hP hG
    · next hn => rw [sum_cross hP hG hn, mul_zero]
  · have hm' : (modulus (U ∪ V) : ℝ) ≤ (Z : ℝ) ^ 2 := by exact_mod_cast hm
    gcongr

end TruthMines.Results.RuzsaTypical
