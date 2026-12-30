module

public import TruthMines.Results.MahlerPeriods.SampleRank
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.LinearHeight

/-!
# Rational coordinates of exponential height

The monomials in a box of partial degree at most `D` have a single common
denominator, with logarithmic height bounded linearly in `D`. The bound does
not require any independence between the coordinates.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods

open Filter

variable {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ}

/-- Exponents in the closed box of side length `D`. -/
abbrev Box (ι : Type) (D : ℕ) := ι → Fin (D + 1)

/-- Evaluate a monomial pointwise on the given rational sequences. -/
def monomial (x : ι → ℕ → ℚ) {D : ℕ} (a : Box ι D) : ℕ → ℚ :=
  ∏ i, x i ^ (a i).val

@[simp] theorem monomial_zero (x : ι → ℕ → ℚ) (D : ℕ) :
    monomial x (0 : Box ι D) = 1 := by simp [monomial]

theorem scale_sum {κ : Type} (s : Finset κ) (f : κ → ℝ) (n : ℕ) :
    scale (∑ i ∈ s, f i) n = ∏ i ∈ s, scale (f i) n := by
  simp only [scale, Finset.sum_mul, Real.exp_sum]

theorem scale_box {B : ι → ℝ} (n D : ℕ) :
    (∏ i, scale (B i) n ^ D) ≤ scale (D * (1 + ∑ i, B i)) n := by
  simp_rw [scale_pow, ← scale_sum, ← Finset.mul_sum]
  exact scale_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (Nat.cast_nonneg _)) _

private theorem clear_monomial {D : ℕ} (a : Box ι D) (y : ι → ℚ) (p d : ι → ℤ)
    (h : ∀ i, (p i : ℚ) = d i * y i) :
    ((∏ i, p i ^ (a i).val * d i ^ (D - (a i).val) : ℤ) : ℚ) =
      ((∏ i, d i ^ D : ℤ) : ℚ) * ∏ i, y i ^ (a i).val := by
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (a i).isLt)]

private theorem bound_monomial {D : ℕ} (a : Box ι D) (p d : ι → ℤ) (m : ι → ℝ)
    (h : ∀ i, ‖p i‖ ≤ m i ∧ ‖d i‖ ≤ m i) :
    ‖∏ i, p i ^ (a i).val * d i ^ (D - (a i).val)‖ ≤ ∏ i, m i ^ D := by
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul, norm_pow, norm_pow]
  have hm := (norm_nonneg _).trans (h i).1
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h i).1 _)
    (pow_le_pow_left₀ (norm_nonneg _) (h i).2 _) (by positivity)
    (pow_nonneg hm _)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (a i).isLt)]

variable [Sampling]

theorem height_monomials (hx : ∀ i, LinearHeight (x i)) :
    ∃ H : ℝ, 0 < H ∧ ∀ D : ℕ, HeightBound (fun a : Box ι D => monomial x a) (D * H) := by
  have hx' (i : ι) : ∃ (B : ℝ), 0 ≤ B ∧ ∃ (p d : ℕ → ℤ), ∀ᶠ n in atTop,
      d n ≠ 0 ∧ (p n : ℚ) = d n * x i n ∧ ‖p n‖ ≤ scale B n ∧ ‖d n‖ ≤ scale B n :=
    linearHeight_iff_representatives.mp (hx i)
  choose B hB p d h using hx'
  refine ⟨1 + ∑ i, B i, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hB i), fun D => ?_⟩
  refine ⟨fun n => ∏ i, d i n ^ D,
    fun n a => ∏ i, p i n ^ (a i).val * d i n ^ (D - (a i).val), ?_⟩
  filter_upwards [(eventually_all.mpr h).filter_mono along_le] with n hn
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero D (hn i).1, ?_, ?_⟩
  · rw [norm_prod]
    refine le_trans ?_ (scale_box (B := B) n D)
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hn i).2.2.2 _
  · intro a
    refine ⟨?_, (bound_monomial a (fun i => p i n) (fun i => d i n)
      (fun i => scale (B i) n) (fun i => (hn i).2.2)).trans (scale_box (B := B) n D)⟩
    simp only [monomial, Finset.prod_apply, Pi.pow_apply]
    exact clear_monomial a (fun i => x i n) (fun i => p i n) (fun i => d i n)
      (fun i => (hn i).2.1)

omit [Fintype ι] in
theorem HeightBound.growth {H : ℝ} (h : HeightBound x H) (i : ι) :
    complexify (x i) ∈ growth H := by
  obtain ⟨d, p, hp⟩ := h
  apply mem_growth
  filter_upwards [hp] with n hn
  have hd : (1 : ℝ) ≤ ‖(d n : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn.1
  have he : (d n : ℂ) * complexify (x i) n = p n i := by
    rw [complexify_apply]
    exact_mod_cast (hn.2.2 i).1.symm
  refine (le_mul_of_one_le_left (norm_nonneg _) hd).trans ?_
  rw [← norm_mul, he, Complex.norm_intCast, ← Int.norm_eq_abs]
  exact (hn.2.2 i).2

end TruthMines.MahlerPeriods
