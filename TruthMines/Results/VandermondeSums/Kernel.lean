module

public import TruthMines.Core.InformationTheory.SubsetSumFourier

/-!
# Multi-band binomial suffix kernels on a discrete phase grid

For `s` and `m`, weighting the `(2(s + m) + 1)`-point root-of-unity grid by
`‖ζ j + 1‖^(2m)` produces the compactly supported positive-definite binomial
kernel `binomKernel s m` of half-width `m`, whose central `(2s)`-th bit-flip
moment reduces directly to `EvenSums.central (s + m)` (Vandermonde's identity).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.VandermondeSums

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum

/-- Nonnegative discrete phase weights of order `m` on `Grid (s + m)`. -/
def vProb (s m : ℕ) (j : Grid (s + m)) : ℝ :=
  ‖ζ j + 1‖ ^ (2 * m) / (((2 * (s + m) + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ))

theorem vProb_nonneg (s m : ℕ) (j : Grid (s + m)) : 0 ≤ vProb s m j := by
  unfold vProb
  positivity

/-- Shifted binomial kernel on `n = row_+ + s - row_-`, centered at `n = s`. -/
def binomKernel (s m n : ℕ) : ℝ :=
  if s ≤ n + m ∧ n ≤ s + m then
    ((2 * m).choose (n + m - s) : ℝ) / ((2 * m).choose m : ℝ)
  else 0

theorem binomKernel_nonneg (s m n : ℕ) : 0 ≤ binomKernel s m n := by
  unfold binomKernel
  split_ifs
  · positivity
  · exact le_refl 0

theorem binomKernel_center (s m : ℕ) : binomKernel s m s = 1 := by
  have hc : (((2 * m).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  unfold binomKernel
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, div_self hc]

theorem binomKernel_flip {s m n : ℕ} (hn : n ≤ 2 * s) :
    binomKernel s m (2 * s - n) = binomKernel s m n := by
  unfold binomKernel
  by_cases h : s ≤ n + m ∧ n ≤ s + m
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    have hidx : 2 * s - n + m - s = 2 * m - (n + m - s) := by omega
    rw [hidx, Nat.choose_symm (by omega : n + m - s ≤ 2 * m)]
  · rw [ite_eq_right (by omega), ite_eq_right h]

private theorem norm_zeta_add_one_pow (s m : ℕ) (j : Grid (s + m)) :
    (‖ζ j + 1‖ : ℂ) ^ (2 * m) =
      ∑ r ∈ range (2 * m + 1), (ζ j ^ r * conj (ζ j ^ m)) * ((2 * m).choose r : ℂ) := by
  have hh : (‖ζ j + 1‖ : ℂ) ^ 2 = (ζ j + 1) ^ 2 * conj (ζ j) := by
    rw [← conj_pair, map_add, map_one, sq (ζ j + 1), mul_assoc]
    congr 1
    rw [add_mul, ζ_conj, one_mul, add_comm 1]
  rw [pow_mul, hh, mul_pow, ← pow_mul, add_pow, sum_mul]
  apply sum_congr rfl
  intro r _
  rw [one_pow, mul_one, map_pow]
  ring

/-- Discrete Fourier transform of `vProb s m` at exponent pair `(a, c)` with `a, c ≤ s`. -/
theorem fourier_kernel {s m a c : ℕ} (ha : a ≤ s) (hc : c ≤ s) :
    ∑ j : Grid (s + m), (vProb s m j : ℂ) * (ζ j ^ a * conj (ζ j ^ c)) =
      (binomKernel s m (a + s - c) : ℂ) := by
  have hgrid : ((2 * (s + m) + 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : Grid (s + m)) :
      (‖ζ j + 1‖ : ℂ) ^ (2 * m) * (ζ j ^ a * conj (ζ j ^ c)) =
        ∑ r ∈ range (2 * m + 1),
          (ζ j ^ (a + r) * conj (ζ j ^ (c + m))) * ((2 * m).choose r : ℂ) := by
    rw [norm_zeta_add_one_pow, sum_mul]
    apply sum_congr rfl
    intro r _
    rw [pow_add, pow_add, map_mul]
    ring
  have hrew (j : Grid (s + m)) :
      (vProb s m j : ℂ) * (ζ j ^ a * conj (ζ j ^ c)) =
        (∑ r ∈ range (2 * m + 1),
          (ζ j ^ (a + r) * conj (ζ j ^ (c + m))) * ((2 * m).choose r : ℂ)) *
          (((2 * (s + m) + 1 : ℕ) : ℂ) * ((2 * m).choose m : ℂ))⁻¹ := by
    unfold vProb
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_natCast, div_mul_eq_mul_div, hterm, div_eq_mul_inv]
  simp_rw [hrew, ← sum_mul]
  rw [sum_comm]
  have horth (r : ℕ) (hr : r ∈ range (2 * m + 1)) :
      ∑ j : Grid (s + m),
          (ζ j ^ (a + r) * conj (ζ j ^ (c + m))) * ((2 * m).choose r : ℂ) =
        if a + r = c + m then
          ((2 * (s + m) + 1 : ℕ) : ℂ) * ((2 * m).choose r : ℂ)
        else 0 := by
    have hr' : r ≤ 2 * m := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [← sum_mul, orthogonal (s := s + m) (by omega) (by omega)]
    split_ifs <;> ring
  rw [sum_congr rfl horth]
  unfold binomKernel
  by_cases hwin : s ≤ (a + s - c) + m ∧ a + s - c ≤ s + m
  · rw [ite_eq_left hwin]
    let r₀ : ℕ := s + m - (a + s - c)
    have hr₀_mem : r₀ ∈ range (2 * m + 1) := mem_range.mpr (by dsimp [r₀]; omega)
    have hr₀_eq : a + r₀ = c + m := by dsimp [r₀]; omega
    have hsymm : (2 * m).choose r₀ = (2 * m).choose (a + s - c + m - s) := by
      have hsub : 2 * m - (a + s - c + m - s) = r₀ := by dsimp [r₀]; omega
      rw [← hsub, Nat.choose_symm (by omega : a + s - c + m - s ≤ 2 * m)]
    rw [sum_eq_single_of_mem r₀ hr₀_mem]
    · rw [ite_eq_left hr₀_eq, hsymm, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_natCast, ← div_eq_mul_inv]
      rw [mul_div_mul_left _ _ hgrid]
    · intro r _ hne
      rw [ite_eq_right (by dsimp [r₀] at hne; omega)]
  · rw [ite_eq_right hwin, Complex.ofReal_zero]
    have hzero : ∀ r ∈ range (2 * m + 1),
        (if a + r = c + m then
          ((2 * (s + m) + 1 : ℕ) : ℂ) * ((2 * m).choose r : ℂ)
        else 0) = 0 := by
      intro r hr
      have hr' : r ≤ 2 * m := Nat.le_of_lt_succ (mem_range.mp hr)
      rw [ite_eq_right (by omega)]
    rw [sum_eq_zero hzero, zero_mul]

theorem vProb_sum (s m : ℕ) : ∑ j : Grid (s + m), vProb s m j = 1 := by
  apply Complex.ofReal_injective
  have h := fourier_kernel (s := s) (m := m) (a := 0) (c := 0) (Nat.zero_le s) (Nat.zero_le s)
  simpa [binomKernel_center] using h

/-- Any injective family of indices sums to at most `base m = 2^(2m) / choose(2m, m)`
under `binomKernel s m`. -/
theorem sum_binomKernel_le {α : Type*} [Fintype α] (s m : ℕ) (ι : α → ℕ)
    (hι : Injective ι) :
    ∑ z : α, binomKernel s m (ι z) ≤ base m := by
  let S : Finset α := univ.filter (fun z ↦ s ≤ ι z + m ∧ ι z ≤ s + m)
  let φ : α → ℕ := fun z ↦ ι z + m - s
  have hφ_inj : Set.InjOn φ ↑S := by
    intro x hx y hy hxy
    simp only [S, φ, mem_coe, mem_filter, mem_univ, true_and] at hx hy hxy
    exact hι (by omega)
  have hφ_sub : S.image φ ⊆ range (2 * m + 1) := by
    intro r hr
    rcases mem_image.mp hr with ⟨z, hz, rfl⟩
    simp only [S, mem_filter, mem_univ, true_and] at hz
    exact mem_range.mpr (by dsimp [φ]; omega)
  have hrew : ∑ z : α, binomKernel s m (ι z) =
      (∑ z ∈ S, ((2 * m).choose (φ z) : ℝ)) / ((2 * m).choose m : ℝ) := by
    unfold binomKernel
    simp only [div_eq_mul_inv]
    rw [← sum_filter, ← sum_mul]
  rw [hrew, base]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_image (f := fun r ↦ ((2 * m).choose r : ℝ)) hφ_inj]
  refine (sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq ?_
  exact_mod_cast Nat.sum_range_choose (2 * m)

/-- Exact `(2s)`-th bit-flip moment of the binomial phase distribution via `central (s + m)`. -/
theorem vandermonde_moment (s m : ℕ) :
    ∑ j : Grid (s + m), vProb s m j * ‖ζ j + 1‖ ^ (2 * s) =
      (2 : ℝ) ^ (2 * s) * base m / base (s + m) := by
  have hgrid : ((2 * (s + m) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcm : (((2 * m).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcsm : (((2 * (s + m)).choose (s + m) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hterm (j : Grid (s + m)) :
      vProb s m j * ‖ζ j + 1‖ ^ (2 * s) =
        ‖ζ j + 1‖ ^ (2 * (s + m)) *
          (((2 * (s + m) + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ))⁻¹ := by
    unfold vProb
    rw [div_mul_eq_mul_div, div_eq_mul_inv, ← pow_add,
      show 2 * m + 2 * s = 2 * (s + m) by omega]
  simp_rw [hterm]
  rw [← sum_mul, ← div_eq_mul_inv, central (s + m), mul_div_mul_left _ _ hgrid]
  unfold base
  rw [show 2 * (s + m) = 2 * s + 2 * m by omega, pow_add (2 : ℝ) (2 * s) (2 * m)]
  field_simp [hcm, hcsm]

end TruthMines.Results.VandermondeSums
