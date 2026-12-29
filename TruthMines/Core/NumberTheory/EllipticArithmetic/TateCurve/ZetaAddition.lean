module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ShortModel

/-!
# Roquette–Tate addition identity for the bilateral Tate series

The finite telescoping argument establishes the short-model zeta
addition identity before extracting the cubic and group law.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

section ShortTateAndZetaQuadratic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_sq {v : K} (hv1 : v ≠ 1) :
    tateZetaKernel v ^ 2 = tateXKernel v - tateZetaKernel v := by
  have hd : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  unfold tateZetaKernel tateXKernel
  field_simp [hd]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_mul_shift {v a : K} (hv1 : v ≠ 1) (ha1 : a ≠ 1) (hav1 : a * v ≠ 1) :
    tateZetaKernel v * tateZetaKernel (a * v) =
      tateZetaKernel a * (tateZetaKernel v - tateZetaKernel (a * v)) -
        tateZetaKernel (a * v) := by
  have hdv : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hda : (1 : K) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hdav : (1 : K) - a * v ≠ 0 := sub_ne_zero.mpr hav1.symm
  have hdva : (1 : K) - v * a ≠ 0 := by rwa [mul_comm]
  unfold tateZetaKernel
  field_simp [hdv, hda, hdav, hdva]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_mul_div {v c : K} (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hc1 : c ≠ 1)
    (hcv1 : c * v⁻¹ ≠ 1) :
    tateZetaKernel v * tateZetaKernel (c * v⁻¹) =
      tateZetaKernel c * (tateZetaKernel v + tateZetaKernel (c * v⁻¹) + 1) := by
  have hdv : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hdc : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hdcv : (1 : K) - c * v⁻¹ ≠ 0 := sub_ne_zero.mpr hcv1.symm
  have hvc : v - c ≠ 0 := by
    intro h
    apply hcv1
    rw [(sub_eq_zero.mp h).symm, mul_inv_cancel₀ hv0]
  unfold tateZetaKernel
  field_simp [hv0, hdv, hdc, hdcv, hvc]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_three_prod_eq_one {v₁ v₂ v₃ : K} (hprod : v₁ * v₂ * v₃ = 1)
    (h₁ : v₁ ≠ 1) (h₂ : v₂ ≠ 1) (h₃ : v₃ ≠ 1) :
    tateZetaKernel v₁ * tateZetaKernel v₂ + tateZetaKernel v₂ * tateZetaKernel v₃ +
        tateZetaKernel v₃ * tateZetaKernel v₁ =
      -(tateZetaKernel v₁ + tateZetaKernel v₂ + tateZetaKernel v₃ + 1) := by
  have hd₁ : (1 : K) - v₁ ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hd₂ : (1 : K) - v₂ ≠ 0 := sub_ne_zero.mpr h₂.symm
  have hd₃ : (1 : K) - v₃ ≠ 0 := sub_ne_zero.mpr h₃.symm
  unfold tateZetaKernel
  field_simp [hd₁, hd₂, hd₃]
  linear_combination -hprod

/-- Finite-`N` partial sum of `tateZeta u q`. -/
def tateZetaPartial (N : ℕ) (u q : K) : K :=
  1 / 2 + tateZetaKernel u +
    ∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) - tateZetaKernel (q ^ (i + 1) * u⁻¹))

/-- Finite-`N` partial sum of `bilateralTateSum tateXKernel u q`. -/
def tateXPartial (N : ℕ) (u q : K) : K :=
  tateXKernel u +
    ∑ i ∈ Finset.range N,
      (tateXKernel (q ^ (i + 1) * u) + tateXKernel (q ^ (i + 1) * u⁻¹))

/-- Triangular finite-`N` approximation `∑_{d=1}^N d g(q^d) + ∑_{d=N+1}^{2N} (2N + 1 - d) g(q^d)`
to `tateS 1 q`. -/
def tateS1Triangular (N : ℕ) (q : K) : K :=
  ∑ i ∈ Finset.range N,
    (((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1)) +
      ((N - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + i)))

/-- Linear cancelling sum `∑_{i < N} (i + 1) (g(q^{i+1} u) + g(q^{i+1} u⁻¹))`. -/
def tateZetaLinPartial (N : ℕ) (u q : K) : K :=
  ∑ i ∈ Finset.range N,
    ((i + 1 : ℕ) : K) * (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹))

/-- Self-remainder `-2 ∑_{i < N} P(i+1, u) ∑_{j < 2(i+1)} g(q^{N - i + j})` in `tateZetaPartial_sq`. -/
def tateZetaSelfRem (N : ℕ) (u q : K) : K :=
  -2 * ∑ i ∈ Finset.range N,
    (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
      ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))

/-- Pairwise product `g(q^a u₁) g(q^b u₂) + g(q^a u₁⁻¹) g(q^b u₂⁻¹) + cyc` for `tateZetaCrossRem`. -/
def tateZetaCrossPair (a b : ℕ) (u₁ u₂ u₃ q : K) : K :=
  tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
    tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
    tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃) +
    tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹) +
    tateZetaKernel (q ^ a * u₃) * tateZetaKernel (q ^ b * u₁) +
    tateZetaKernel (q ^ a * u₃⁻¹) * tateZetaKernel (q ^ b * u₁⁻¹)

/-- Cross-remainder `∑_{i < N} ∑_{j < i + 1} tateZetaCrossPair (i + 1) (N - i + j)` in
`tateZetaPartial_cross`. -/
def tateZetaCrossRem (N : ℕ) (u₁ u₂ u₃ q : K) : K :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
    tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateS1Triangular_succ (N : ℕ) (q : K) :
    tateS1Triangular (N + 1) q =
      tateS1Triangular N q + tateZetaKernel (q ^ (N + 1)) +
        tateZetaKernel (q ^ (2 * (N + 1))) +
        2 * ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
  unfold tateS1Triangular
  rw [Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsub1 : N + 1 - N = 1 := by omega
  have h2M : N + 1 + 1 + N = 2 * (N + 1) := by omega
  rw [hsub1, h2M]
  have hold : (∑ i ∈ Finset.range N, ((N - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + i))) =
      ((N : ℕ) : K) * tateZetaKernel (q ^ (N + 1)) +
        ∑ i ∈ Finset.range N, ((N - (i + 1) : ℕ) : K) * tateZetaKernel (q ^ (N + 2 + i)) := by
    rcases N with _ | m
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, add_zero, Nat.sub_self, Nat.cast_zero, zero_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 3
      omega
  have hdiff_mid : (∑ i ∈ Finset.range N,
        ((N + 1 - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + 1 + i))) -
      (∑ i ∈ Finset.range N,
        ((N - (i + 1) : ℕ) : K) * tateZetaKernel (q ^ (N + 2 + i))) =
      2 * ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < N := Finset.mem_range.mp hi
    have hnat : ((N + 1 - i : ℕ) : K) - ((N - (i + 1) : ℕ) : K) = 2 := by
      have h1 : N + 1 - i = (N - (i + 1)) + 2 := by omega
      rw [h1, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hexp : N + 1 + 1 + i = N + 2 + i := by omega
    rw [hexp, ← sub_mul, hnat]
  rw [hold]
  push_cast
  linear_combination hdiff_mid

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaSelfRem_succ (N : ℕ) (u q : K) :
    tateZetaSelfRem (N + 1) u q - tateZetaSelfRem N u q =
      -2 * (∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
            (tateZetaKernel (q ^ (N + 1 + (i + 1))) - tateZetaKernel (q ^ (N + 1 - (i + 1))))) -
        2 * (tateZetaKernel (q ^ (N + 1) * u) + tateZetaKernel (q ^ (N + 1) * u⁻¹)) *
          (tateZetaKernel (q ^ (N + 1)) + tateZetaKernel (q ^ (2 * (N + 1))) +
            ∑ i ∈ Finset.range N,
              (tateZetaKernel (q ^ (N + 1 - (i + 1))) + tateZetaKernel (q ^ (N + 1 + (i + 1))))) := by
  unfold tateZetaSelfRem
  rw [Finset.sum_range_succ]
  have hwindow_diff : (∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N + 1 - i + j))) -
      (∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))) =
      ∑ i ∈ Finset.range N,
        (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
          (tateZetaKernel (q ^ (N + 1 + (i + 1))) - tateZetaKernel (q ^ (N + 1 - (i + 1)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← mul_sub]
    congr 1
    have hlt : i < N := Finset.mem_range.mp hi
    have hshift : (∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N + 1 - i + j))) =
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : N + 1 - i + j = N - i + j + 1 := by omega
      rw [he]
    rw [hshift]
    have h1 := Finset.sum_range_succ (fun j ↦ tateZetaKernel (q ^ (N - i + j))) (2 * (i + 1))
    have h2 := Finset.sum_range_succ' (fun j ↦ tateZetaKernel (q ^ (N - i + j))) (2 * (i + 1))
    simp only [← add_assoc] at h2
    have ha : N - i + 2 * (i + 1) = N + 1 + (i + 1) := by omega
    have hb : N - i + 0 = N + 1 - (i + 1) := by omega
    rw [ha] at h1
    rw [hb] at h2
    linear_combination h1 - h2
  have hlast_window : (∑ j ∈ Finset.range (2 * (N + 1)), tateZetaKernel (q ^ (N + 1 - N + j))) =
      tateZetaKernel (q ^ (N + 1)) + tateZetaKernel (q ^ (2 * (N + 1))) +
        ∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (N + 1 - (i + 1))) + tateZetaKernel (q ^ (N + 1 + (i + 1)))) := by
    have h2 : 2 * (N + 1) = (N + 1) + (N + 1) := two_mul (N + 1)
    rw [h2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : N + 1 - N + N = N + 1 := by omega
    have h3 : N + 1 - N + (N + 1 + N) = 2 * (N + 1) := by omega
    rw [h1, h3]
    have href : (∑ x ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 - N + x))) =
        ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 - (i + 1))) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < N := Finset.mem_range.mp hi
      congr 2; omega
    have hright : (∑ x ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 - N + (N + 1 + x)))) =
        ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 + (i + 1))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; omega
    rw [href, hright, Finset.sum_add_distrib, ← h2]
    have hcomm : ∀ x₁ x₂ x₃ x₄ : K, (x₁ + x₂) + (x₃ + x₄) = x₂ + x₄ + (x₁ + x₃) :=
      fun _ _ _ _ ↦ by ring
    exact hcomm _ _ _ _
  rw [hlast_window]
  linear_combination -2 * hwindow_diff

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaCrossRem_succ (N : ℕ) (u₁ u₂ u₃ q : K) :
    tateZetaCrossRem (N + 1) u₁ u₂ u₃ q - tateZetaCrossRem N u₁ u₂ u₃ q =
      (∑ i ∈ Finset.range N,
        (tateZetaCrossPair (i + 1) (N + 1) u₁ u₂ u₃ q -
          tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q)) +
      (∑ j ∈ Finset.range N, tateZetaCrossPair (N + 1) (j + 1) u₁ u₂ u₃ q) +
      tateZetaCrossPair (N + 1) (N + 1) u₁ u₂ u₃ q := by
  unfold tateZetaCrossRem
  rw [Finset.sum_range_succ]
  have hmid : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        tateZetaCrossPair (i + 1) (N + 1 - i + j) u₁ u₂ u₃ q) -
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q) =
      ∑ i ∈ Finset.range N,
        (tateZetaCrossPair (i + 1) (N + 1) u₁ u₂ u₃ q -
          tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < N := Finset.mem_range.mp hi
    have hshift : (∑ j ∈ Finset.range (i + 1),
          tateZetaCrossPair (i + 1) (N + 1 - i + j) u₁ u₂ u₃ q) =
        ∑ j ∈ Finset.range (i + 1),
          tateZetaCrossPair (i + 1) (N - i + j + 1) u₁ u₂ u₃ q := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : N + 1 - i + j = N - i + j + 1 := by omega
      rw [he]
    rw [hshift]
    have h1 := Finset.sum_range_succ
      (fun j ↦ tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q) (i + 1)
    have h2 := Finset.sum_range_succ'
      (fun j ↦ tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q) (i + 1)
    simp only [← add_assoc] at h2
    have ha : N - i + (i + 1) = N + 1 := by omega
    have hb : N - i + 0 = N - i := by omega
    rw [ha] at h1
    rw [hb] at h2
    linear_combination h1 - h2
  have hlast : (∑ j ∈ Finset.range (N + 1),
        tateZetaCrossPair (N + 1) (N + 1 - N + j) u₁ u₂ u₃ q) =
      (∑ j ∈ Finset.range N, tateZetaCrossPair (N + 1) (j + 1) u₁ u₂ u₃ q) +
        tateZetaCrossPair (N + 1) (N + 1) u₁ u₂ u₃ q := by
    rw [Finset.sum_range_succ]
    have htop : N + 1 - N + N = N + 1 := by omega
    rw [htop]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he : N + 1 - N + j = j + 1 := by omega
    rw [he]
  rw [hlast]
  linear_combination hmid

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Finite-`N` One-Variable Quadratic Identity for `tateZetaPartial`**:
`Z_N(u)² = X_N(u) - 2 s_{1,N}(q) + 1/4 - 2 L_N(u) + R_{self, N}(u)`. -/
theorem tateZetaPartial_sq {u q : K} (hq0 : q ≠ 0) (hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) (N : ℕ) :
    tateZetaPartial N u q ^ 2 =
      tateXPartial N u q - 2 * tateS1Triangular N q + 1 / 4 -
        2 * tateZetaLinPartial N u q + tateZetaSelfRem N u q := by
  have hu_pos : ∀ k : ℕ, q ^ k * u ≠ 1 := fun k ↦ by
    simpa only [zpow_natCast] using hu_not_pow (k : ℤ)
  have hu_neg : ∀ k : ℕ, q ^ k * u⁻¹ ≠ 1 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp hk
    rw [h1, inv_mul_cancel₀ hu0]
  induction N with
  | zero =>
    simp only [tateZetaPartial, tateXPartial, tateS1Triangular, tateZetaLinPartial,
      tateZetaSelfRem, Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, sub_zero]
    have hsq := tateZetaKernel_sq (by simpa using hu_pos 0)
    linear_combination hsq
  | succ N ih =>
    set M := N + 1
    have hZ_step : tateZetaPartial M u q = tateZetaPartial N u q +
        (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) := by
      unfold tateZetaPartial
      rw [Finset.sum_range_succ, ← add_assoc]
    have hX_step : tateXPartial M u q = tateXPartial N u q +
        (tateXKernel (q ^ M * u) + tateXKernel (q ^ M * u⁻¹)) := by
      unfold tateXPartial
      rw [Finset.sum_range_succ, ← add_assoc]
    have hL_step : tateZetaLinPartial M u q = tateZetaLinPartial N u q +
        ((M : ℕ) : K) * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) := by
      unfold tateZetaLinPartial
      rw [Finset.sum_range_succ]
    have hqM0 : q ^ M ≠ 0 := pow_ne_zero M hq0
    have hDM_sq : (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) ^ 2 =
        (tateXKernel (q ^ M * u) + tateXKernel (q ^ M * u⁻¹)) -
          (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
          2 * tateZetaKernel (q ^ (2 * M)) *
            (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹) + 1) := by
      have h1 := tateZetaKernel_sq (hu_pos M)
      have h2 := tateZetaKernel_sq (hu_neg M)
      have hprod : q ^ (2 * M) * (q ^ M * u)⁻¹ = q ^ M * u⁻¹ := by
        rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel_right₀ hqM0]
      have h3 := tateZetaKernel_mul_div (mul_ne_zero hqM0 hu0) (hu_pos M)
        (hq_pow1 (2 * M) (by omega)) (by rw [hprod]; exact hu_neg M)
      rw [hprod] at h3
      linear_combination h1 + h2 - 2 * h3
    have hlead_cross : 2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
        (1 / 2 + tateZetaKernel u) =
        -(tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
          2 * tateZetaKernel (q ^ M) -
          2 * tateZetaKernel (q ^ M) *
            (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) := by
      have h1 := tateZetaKernel_mul_shift (by simpa using hu_pos 0)
        (hq_pow1 M (by omega)) (hu_pos M)
      have h2 := tateZetaKernel_mul_div hu0 (by simpa using hu_pos 0)
        (hq_pow1 M (by omega)) (hu_neg M)
      linear_combination 2 * h1 - 2 * h2
    have hmid_cross : 2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
        (∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) - tateZetaKernel (q ^ (i + 1) * u⁻¹))) =
        ∑ i ∈ Finset.range N,
          2 * (tateZetaKernel (q ^ (M - (i + 1))) *
              ((tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) -
                (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) -
            (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
            tateZetaKernel (q ^ (M + (i + 1))) *
              ((tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < N := Finset.mem_range.mp hi
      have hsub_pos : 1 ≤ M - (i + 1) := by omega
      have hpow_sub : q ^ (M - (i + 1)) * (q ^ (i + 1) * u) = q ^ M * u := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow_sub_inv : q ^ (M - (i + 1)) * (q ^ (i + 1) * u⁻¹) = q ^ M * u⁻¹ := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have h1 := tateZetaKernel_mul_shift (hu_pos (i + 1))
        (hq_pow1 (M - (i + 1)) hsub_pos) (by rw [hpow_sub]; exact hu_pos M)
      rw [hpow_sub] at h1
      have h2 := tateZetaKernel_mul_shift (hu_neg (i + 1))
        (hq_pow1 (M - (i + 1)) hsub_pos) (by rw [hpow_sub_inv]; exact hu_neg M)
      rw [hpow_sub_inv] at h2
      have hpow_add1 : q ^ (M + (i + 1)) * (q ^ M * u)⁻¹ = q ^ (i + 1) * u⁻¹ := by
        rw [pow_add, mul_inv]
        calc q ^ M * q ^ (i + 1) * ((q ^ M)⁻¹ * u⁻¹)
            = (q ^ M * (q ^ M)⁻¹) * (q ^ (i + 1) * u⁻¹) := by ring
          _ = q ^ (i + 1) * u⁻¹ := by rw [mul_inv_cancel₀ hqM0, one_mul]
      have h3 := tateZetaKernel_mul_div (mul_ne_zero hqM0 hu0) (hu_pos M)
        (hq_pow1 (M + (i + 1)) (by omega)) (by rw [hpow_add1]; exact hu_neg (i + 1))
      rw [hpow_add1] at h3
      have hpow_add2 : q ^ (M + (i + 1)) * (q ^ M * u⁻¹)⁻¹ = q ^ (i + 1) * u := by
        rw [pow_add, mul_inv, inv_inv]
        calc q ^ M * q ^ (i + 1) * ((q ^ M)⁻¹ * u)
            = (q ^ M * (q ^ M)⁻¹) * (q ^ (i + 1) * u) := by ring
          _ = q ^ (i + 1) * u := by rw [mul_inv_cancel₀ hqM0, one_mul]
      have h4 := tateZetaKernel_mul_div (mul_ne_zero hqM0 (inv_ne_zero hu0)) (hu_neg M)
        (hq_pow1 (M + (i + 1)) (by omega)) (by rw [hpow_add2]; exact hu_pos (i + 1))
      rw [hpow_add2] at h4
      linear_combination 2 * h1 + 2 * h2 - 2 * h3 - 2 * h4
    have hZ_expand : tateZetaPartial M u q ^ 2 =
        tateZetaPartial N u q ^ 2 +
          (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) ^ 2 +
          2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
            (1 / 2 + tateZetaKernel u) +
          2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
            (∑ i ∈ Finset.range N,
              (tateZetaKernel (q ^ (i + 1) * u) - tateZetaKernel (q ^ (i + 1) * u⁻¹))) := by
      rw [hZ_step]
      unfold tateZetaPartial
      ring
    have hsum_const : (∑ _i ∈ Finset.range N,
        (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) =
        (N : K) * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrem_step := tateZetaSelfRem_succ N u q
    have hs1_step := tateS1Triangular_succ N q
    have hmid_split : (∑ i ∈ Finset.range N,
        2 * (tateZetaKernel (q ^ (M - (i + 1))) *
            ((tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) -
              (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) -
          (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
          tateZetaKernel (q ^ (M + (i + 1))) *
            ((tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) + 2))) =
        -2 * (∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
            (tateZetaKernel (q ^ (M + (i + 1))) - tateZetaKernel (q ^ (M - (i + 1))))) -
        2 * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) *
          (∑ i ∈ Finset.range N,
            (tateZetaKernel (q ^ (M - (i + 1))) + tateZetaKernel (q ^ (M + (i + 1))))) -
        2 * ((N : K) * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) -
        4 * ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
      have h1 : (∑ i ∈ Finset.range N, tateZetaKernel (q ^ (M + (i + 1)))) =
          ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he : M + (i + 1) = N + 2 + i := by omega
        rw [he]
      rw [← h1, ← hsum_const, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hZ_expand, ih, hDM_sq, hlead_cross, hmid_cross, hmid_split, hX_step, hs1_step, hL_step]
    dsimp only [M] at hrem_step ⊢
    simp only [Nat.succ_sub_succ_eq_sub] at hrem_step ⊢
    push_cast
    linear_combination -hrem_step

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Finite-`N` Three-Variable Cross Identity for `tateZetaPartial`** (`u₁ u₂ u₃ = 1`):
`Z_N(u₁) Z_N(u₂) + Z_N(u₂) Z_N(u₃) + Z_N(u₃) Z_N(u₁) = -1/4 + L_N(u₁) + L_N(u₂) + L_N(u₃) + R_{cross, N}`. -/
theorem tateZetaPartial_cross {u₁ u₂ u₃ q : K} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : q ≠ 0) (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1)
    (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1) (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) (N : ℕ) :
    tateZetaPartial N u₁ q * tateZetaPartial N u₂ q +
        tateZetaPartial N u₂ q * tateZetaPartial N u₃ q +
        tateZetaPartial N u₃ q * tateZetaPartial N u₁ q =
      -1 / 4 + tateZetaLinPartial N u₁ q + tateZetaLinPartial N u₂ q +
        tateZetaLinPartial N u₃ q + tateZetaCrossRem N u₁ u₂ u₃ q := by
  have hu₁0 : u₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₃0 : u₃ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have hinv_prod : u₁⁻¹ * u₂⁻¹ * u₃⁻¹ = 1 := by
    rw [← mul_inv, ← mul_inv, hprod, inv_one]
  have hpos : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → ∀ k : ℕ, q ^ k * w ≠ 1 :=
    fun _ hw k ↦ by simpa only [zpow_natCast] using hw (k : ℤ)
  have hneg : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → ∀ k : ℕ, q ^ k * w⁻¹ ≠ 1 := by
    intro w hw0 hw k hk
    apply hw (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = w := (mul_inv_eq_one₀ hw0).mp hk
    rw [h1, inv_mul_cancel₀ hw0]
  have hne_inv : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → w⁻¹ ≠ 1 := fun hw0 hw ↦ by
    simpa using hneg hw0 hw 0
  induction N with
  | zero =>
    simp only [tateZetaPartial, tateZetaLinPartial, tateZetaCrossRem, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have h3 := tateZetaKernel_three_prod_eq_one hprod
      (by simpa using hpos hu₁0 hu₁ 0)
      (by simpa using hpos hu₂0 hu₂ 0)
      (by simpa using hpos hu₃0 hu₃ 0)
    linear_combination h3
  | succ N ih =>
    set M := N + 1
    have hZ1 : tateZetaPartial M u₁ q = tateZetaPartial N u₁ q +
        (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) := by
      unfold tateZetaPartial; rw [Finset.sum_range_succ, ← add_assoc]
    have hZ2 : tateZetaPartial M u₂ q = tateZetaPartial N u₂ q +
        (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) := by
      unfold tateZetaPartial; rw [Finset.sum_range_succ, ← add_assoc]
    have hZ3 : tateZetaPartial M u₃ q = tateZetaPartial N u₃ q +
        (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) := by
      unfold tateZetaPartial; rw [Finset.sum_range_succ, ← add_assoc]
    have hL : ∀ w : K, tateZetaLinPartial M w q = tateZetaLinPartial N w q +
        ((M : ℕ) : K) * (tateZetaKernel (q ^ M * w) + tateZetaKernel (q ^ M * w⁻¹)) := by
      intro w; unfold tateZetaLinPartial; rw [Finset.sum_range_succ]
    have hqM0 : q ^ M ≠ 0 := pow_ne_zero M hq0
    -- Family (A): the 6 permutations of `(q^M w_a, (q^M w_c⁻¹)⁻¹, w_b)` (`= 1`):
    have hpA : ∀ {x y z : K}, x * y * z = 1 → (q ^ M * x) * (q ^ M * z⁻¹)⁻¹ * y = 1 := by
      intro x y z hxyz
      rw [mul_inv, inv_inv]
      calc (q ^ M * x) * ((q ^ M)⁻¹ * z) * y
          = (q ^ M * (q ^ M)⁻¹) * (x * y * z) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hqM0, hxyz, one_mul]
    have hinv_qM : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
        tateZetaKernel (q ^ M * w⁻¹) + tateZetaKernel ((q ^ M * w⁻¹)⁻¹) = -1 :=
      fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqM0 (inv_ne_zero hw0)) (hneg hw0 hw M)
    have hne_qMinv : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ M * w⁻¹)⁻¹ ≠ 1 :=
      fun hw0 hw h1 ↦ hneg hw0 hw M (inv_eq_one.mp h1)
    have hu1_ne1 : u₁ ≠ 1 := by simpa using hpos hu₁0 hu₁ 0
    have hu2_ne1 : u₂ ≠ 1 := by simpa using hpos hu₂0 hu₂ 0
    have hu3_ne1 : u₃ ≠ 1 := by simpa using hpos hu₃0 hu₃ 0
    have hA1 := tateZetaKernel_three_prod_eq_one (hpA hprod)
      (hpos hu₁0 hu₁ M) (hne_qMinv hu₃0 hu₃) hu2_ne1
    have hA2 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₂ * u₃ * u₁ = 1 by linear_combination hprod))
      (hpos hu₂0 hu₂ M) (hne_qMinv hu₁0 hu₁) hu3_ne1
    have hA3 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₃ * u₁ * u₂ = 1 by linear_combination hprod))
      (hpos hu₃0 hu₃ M) (hne_qMinv hu₂0 hu₂) hu1_ne1
    have hA4 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₁ * u₃ * u₂ = 1 by linear_combination hprod))
      (hpos hu₁0 hu₁ M) (hne_qMinv hu₂0 hu₂) hu3_ne1
    have hA5 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₂ * u₁ * u₃ = 1 by linear_combination hprod))
      (hpos hu₂0 hu₂ M) (hne_qMinv hu₃0 hu₃) hu1_ne1
    have hA6 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₃ * u₂ * u₁ = 1 by linear_combination hprod))
      (hpos hu₃0 hu₃ M) (hne_qMinv hu₁0 hu₁) hu2_ne1
    have hcorner :
        (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * (1 / 2 + tateZetaKernel u₂) +
        (1 / 2 + tateZetaKernel u₁) * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
        (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * (1 / 2 + tateZetaKernel u₃) +
        (1 / 2 + tateZetaKernel u₂) * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
        (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * (1 / 2 + tateZetaKernel u₁) +
        (1 / 2 + tateZetaKernel u₃) * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) +
        (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
        (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
        (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
          (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) =
        (tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₁⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₃⁻¹)) +
          tateZetaCrossPair M M u₁ u₂ u₃ q := by
      unfold tateZetaCrossPair
      have hq1m := hinv_qM hu₁0 hu₁
      have hq2m := hinv_qM hu₂0 hu₂
      have hq3m := hinv_qM hu₃0 hu₃
      linear_combination
        hA1 + hA2 + hA3 + hA4 + hA5 + hA6 -
        (tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₂) +
          tateZetaKernel u₁ + tateZetaKernel u₂ + 2) * hq3m -
        (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₃) +
          tateZetaKernel u₂ + tateZetaKernel u₃ + 2) * hq1m -
        (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₁) +
          tateZetaKernel u₃ + tateZetaKernel u₁ + 2) * hq2m
    -- Families (B) & (C): `1 ≤ a ≤ N` (`i ∈ Finset.range N`, `a = i + 1`, `b = N - i`):
    have hmid_step :
        (∑ i ∈ Finset.range N,
          ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
              (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) =
        (N : K) * ((tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₁⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₃⁻¹))) +
          (∑ i ∈ Finset.range N,
            (tateZetaCrossPair (i + 1) M u₁ u₂ u₃ q -
              tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q)) +
          (∑ i ∈ Finset.range N, tateZetaCrossPair M (i + 1) u₁ u₂ u₃ q) := by
      have hpt : ∀ i ∈ Finset.range N,
          (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
            tateZetaKernel (q ^ (N - i) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
            tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
            tateZetaKernel (q ^ (N - i) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
            tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
            tateZetaKernel (q ^ (N - i) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
            tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
            tateZetaKernel (q ^ (N - i) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
            tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
            tateZetaKernel (q ^ (N - i) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
            tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
            tateZetaKernel (q ^ (N - i) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹) +
            tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q) =
          (tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₁⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₃⁻¹)) := by
        intro i hi
        have hlt : i < N := Finset.mem_range.mp hi
        set a := i + 1
        set b := N - i
        have hab : a + b = M := by omega
        have hqa : q ^ a ≠ 0 := pow_ne_zero a hq0
        have hqb : q ^ b ≠ 0 := pow_ne_zero b hq0
        have hpB : ∀ {x y z : K}, x * y * z = 1 →
            (q ^ M * x) * (q ^ a * y⁻¹)⁻¹ * (q ^ b * z⁻¹)⁻¹ = 1 := by
          intro x y z hxyz
          rw [mul_inv, mul_inv, inv_inv, inv_inv, ← hab, pow_add]
          calc (q ^ a * q ^ b * x) * ((q ^ a)⁻¹ * y) * ((q ^ b)⁻¹ * z)
              = (q ^ a * (q ^ a)⁻¹) * (q ^ b * (q ^ b)⁻¹) * (x * y * z) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hqa, mul_inv_cancel₀ hqb, hxyz]; ring
        have hinv_qa : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ a * w⁻¹) + tateZetaKernel ((q ^ a * w⁻¹)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqa (inv_ne_zero hw0)) (hneg hw0 hw a)
        have hinv_qb : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ b * w⁻¹) + tateZetaKernel ((q ^ b * w⁻¹)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqb (inv_ne_zero hw0)) (hneg hw0 hw b)
        have hinv_qap : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ a * w) + tateZetaKernel ((q ^ a * w)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqa hw0) (hpos hw0 hw a)
        have hinv_qbp : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ b * w) + tateZetaKernel ((q ^ b * w)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqb hw0) (hpos hw0 hw b)
        have hne_qa : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ a * w⁻¹)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hneg hw0 hw a (inv_eq_one.mp h1)
        have hne_qb : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ b * w⁻¹)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hneg hw0 hw b (inv_eq_one.mp h1)
        have hne_qap : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ a * w)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hpos hw0 hw a (inv_eq_one.mp h1)
        have hne_qbp : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ b * w)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hpos hw0 hw b (inv_eq_one.mp h1)
        have hB1 := tateZetaKernel_three_prod_eq_one (hpB hprod)
          (hpos hu₁0 hu₁ M) (hne_qa hu₂0 hu₂) (hne_qb hu₃0 hu₃)
        have hB2 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₂ * u₃ * u₁ = 1 by linear_combination hprod))
          (hpos hu₂0 hu₂ M) (hne_qa hu₃0 hu₃) (hne_qb hu₁0 hu₁)
        have hB3 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₃ * u₁ * u₂ = 1 by linear_combination hprod))
          (hpos hu₃0 hu₃ M) (hne_qa hu₁0 hu₁) (hne_qb hu₂0 hu₂)
        have hC1 := tateZetaKernel_three_prod_eq_one (hpB hinv_prod)
          (hneg hu₁0 hu₁ M) (by simpa only [inv_inv] using hne_qap hu₂0 hu₂)
          (by simpa only [inv_inv] using hne_qbp hu₃0 hu₃)
        have hC2 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₂⁻¹ * u₃⁻¹ * u₁⁻¹ = 1 by linear_combination hinv_prod))
          (hneg hu₂0 hu₂ M) (by simpa only [inv_inv] using hne_qap hu₃0 hu₃)
          (by simpa only [inv_inv] using hne_qbp hu₁0 hu₁)
        have hC3 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₃⁻¹ * u₁⁻¹ * u₂⁻¹ = 1 by linear_combination hinv_prod))
          (hneg hu₃0 hu₃ M) (by simpa only [inv_inv] using hne_qap hu₁0 hu₁)
          (by simpa only [inv_inv] using hne_qbp hu₂0 hu₂)
        simp only [inv_inv] at hC1 hC2 hC3
        have ia2 := hinv_qa hu₂0 hu₂
        have ia3 := hinv_qa hu₃0 hu₃
        have ia1 := hinv_qa hu₁0 hu₁
        have ib3 := hinv_qb hu₃0 hu₃
        have ib1 := hinv_qb hu₁0 hu₁
        have ib2 := hinv_qb hu₂0 hu₂
        have iap2 := hinv_qap hu₂0 hu₂
        have iap3 := hinv_qap hu₃0 hu₃
        have iap1 := hinv_qap hu₁0 hu₁
        have ibp3 := hinv_qbp hu₃0 hu₃
        have ibp1 := hinv_qbp hu₁0 hu₁
        have ibp2 := hinv_qbp hu₂0 hu₂
        unfold tateZetaCrossPair
        dsimp only [a, b] at *
        linear_combination
          hB1 + hB2 + hB3 + hC1 + hC2 + hC3 +
          (tateZetaKernel (q ^ (N - i) * u₃⁻¹) - tateZetaKernel (q ^ M * u₁)) * ia2 -
          (tateZetaKernel (q ^ M * u₁) + tateZetaKernel ((q ^ (i + 1) * u₂⁻¹)⁻¹) + 1) * ib3 +
          (tateZetaKernel (q ^ (N - i) * u₁⁻¹) - tateZetaKernel (q ^ M * u₂)) * ia3 -
          (tateZetaKernel (q ^ M * u₂) + tateZetaKernel ((q ^ (i + 1) * u₃⁻¹)⁻¹) + 1) * ib1 +
          (tateZetaKernel (q ^ (N - i) * u₂⁻¹) - tateZetaKernel (q ^ M * u₃)) * ia1 -
          (tateZetaKernel (q ^ M * u₃) + tateZetaKernel ((q ^ (i + 1) * u₁⁻¹)⁻¹) + 1) * ib2 +
          (tateZetaKernel (q ^ (N - i) * u₃) - tateZetaKernel (q ^ M * u₁⁻¹)) * iap2 -
          (tateZetaKernel (q ^ M * u₁⁻¹) + tateZetaKernel ((q ^ (i + 1) * u₂)⁻¹) + 1) * ibp3 +
          (tateZetaKernel (q ^ (N - i) * u₁) - tateZetaKernel (q ^ M * u₂⁻¹)) * iap3 -
          (tateZetaKernel (q ^ M * u₂⁻¹) + tateZetaKernel ((q ^ (i + 1) * u₃)⁻¹) + 1) * ibp1 +
          (tateZetaKernel (q ^ (N - i) * u₂) - tateZetaKernel (q ^ M * u₃⁻¹)) * iap1 -
          (tateZetaKernel (q ^ M * u₃⁻¹) + tateZetaKernel ((q ^ (i + 1) * u₁)⁻¹) + 1) * ibp2
      have hsum_pt := Finset.sum_congr rfl hpt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_pt
      have href_b : ∀ (w₁ w₂ : K),
          (∑ i ∈ Finset.range N,
            tateZetaKernel (q ^ (N - i) * w₁) * tateZetaKernel (q ^ M * w₂)) =
          ∑ i ∈ Finset.range N,
            tateZetaKernel (q ^ (i + 1) * w₁) * tateZetaKernel (q ^ M * w₂) := by
        intro w₁ w₂
        rw [← Finset.sum_range_reflect
          (fun k ↦ tateZetaKernel (q ^ (k + 1) * w₁) * tateZetaKernel (q ^ M * w₂)) N]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < N := Finset.mem_range.mp hi
        have he : N - 1 - i + 1 = N - i := by omega
        rw [he]
      have hsum_lhs_pt :
          (∑ i ∈ Finset.range N,
            (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
              tateZetaKernel (q ^ (N - i) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
              tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
              tateZetaKernel (q ^ (N - i) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
              tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
              tateZetaKernel (q ^ (N - i) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
              tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
              tateZetaKernel (q ^ (N - i) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
              tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
              tateZetaKernel (q ^ (N - i) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
              tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
              tateZetaKernel (q ^ (N - i) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹) +
              tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q)) =
          (∑ i ∈ Finset.range N,
            ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
                (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
                (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
                (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) -
          (∑ i ∈ Finset.range N, tateZetaCrossPair (i + 1) M u₁ u₂ u₃ q) -
          (∑ i ∈ Finset.range N, tateZetaCrossPair M (i + 1) u₁ u₂ u₃ q) +
          (∑ i ∈ Finset.range N, tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q) := by
        have hstep1 :
            (∑ i ∈ Finset.range N,
              (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
                tateZetaKernel (q ^ (N - i) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
                tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
                tateZetaKernel (q ^ (N - i) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
                tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
                tateZetaKernel (q ^ (N - i) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
                tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
                tateZetaKernel (q ^ (N - i) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
                tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
                tateZetaKernel (q ^ (N - i) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
                tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
                tateZetaKernel (q ^ (N - i) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹))) =
            ∑ i ∈ Finset.range N,
              (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
                tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
                tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
                tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
                tateZetaKernel (q ^ (i + 1) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
                tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
                tateZetaKernel (q ^ (i + 1) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
                tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
                tateZetaKernel (q ^ (i + 1) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul,
            href_b u₁⁻¹ u₂, href_b u₂⁻¹ u₃, href_b u₃⁻¹ u₁,
            href_b u₁ u₂⁻¹, href_b u₂ u₃⁻¹, href_b u₃ u₁⁻¹]
        rw [Finset.sum_add_distrib, hstep1]
        have hstep2 :
            (∑ i ∈ Finset.range N,
              (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
                tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
                tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
                tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
                tateZetaKernel (q ^ (i + 1) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
                tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
                tateZetaKernel (q ^ (i + 1) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
                tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
                tateZetaKernel (q ^ (i + 1) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹))) =
            (∑ i ∈ Finset.range N,
              ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
                  (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
                  (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
                (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
                  (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
                  (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
                (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
                  (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
                  (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) -
            (∑ i ∈ Finset.range N, tateZetaCrossPair (i + 1) M u₁ u₂ u₃ q) -
            (∑ i ∈ Finset.range N, tateZetaCrossPair M (i + 1) u₁ u₂ u₃ q) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold tateZetaCrossPair
          ring
        rw [hstep2]
      rw [hsum_lhs_pt] at hsum_pt
      rw [Finset.sum_sub_distrib]
      linear_combination hsum_pt
    have hexpand_cross :
        tateZetaPartial M u₁ q * tateZetaPartial M u₂ q +
          tateZetaPartial M u₂ q * tateZetaPartial M u₃ q +
          tateZetaPartial M u₃ q * tateZetaPartial M u₁ q =
        (tateZetaPartial N u₁ q * tateZetaPartial N u₂ q +
          tateZetaPartial N u₂ q * tateZetaPartial N u₃ q +
          tateZetaPartial N u₃ q * tateZetaPartial N u₁ q) +
        ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * (1 / 2 + tateZetaKernel u₂) +
          (1 / 2 + tateZetaKernel u₁) * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * (1 / 2 + tateZetaKernel u₃) +
          (1 / 2 + tateZetaKernel u₂) * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * (1 / 2 + tateZetaKernel u₁) +
          (1 / 2 + tateZetaKernel u₃) * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) +
          (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
            (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹))) +
        (∑ i ∈ Finset.range N,
          ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
              (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) := by
      have hlin_Z :
          (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * tateZetaPartial N u₂ q +
          tateZetaPartial N u₁ q * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * tateZetaPartial N u₃ q +
          tateZetaPartial N u₂ q * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * tateZetaPartial N u₁ q +
          tateZetaPartial N u₃ q * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) =
          ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * (1 / 2 + tateZetaKernel u₂) +
            (1 / 2 + tateZetaKernel u₁) * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * (1 / 2 + tateZetaKernel u₃) +
            (1 / 2 + tateZetaKernel u₂) * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * (1 / 2 + tateZetaKernel u₁) +
            (1 / 2 + tateZetaKernel u₃) * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹))) +
          (∑ i ∈ Finset.range N,
            ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
                (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
                (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
                (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) := by
        unfold tateZetaPartial
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        ring
      rw [hZ1, hZ2, hZ3]
      linear_combination hlin_Z
    have hrem_c := tateZetaCrossRem_succ N u₁ u₂ u₃ q
    rw [hexpand_cross, ih, hcorner, hmid_step, hL u₁, hL u₂, hL u₃]
    dsimp only [M] at hrem_c ⊢
    push_cast
    linear_combination -hrem_c

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Finite-`N` Total Telescoping Identity** (`u₁ u₂ u₃ = 1`):
`(Z_N(u₁) + Z_N(u₂) + Z_N(u₃))² = X_N(u₁) + X_N(u₂) + X_N(u₃) - 6 s_{1,N}(q) + 1/4 + R_N`. -/
theorem tateZetaPartial_sum_three_sq {u₁ u₂ u₃ q : K} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : q ≠ 0) (hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) (N : ℕ) :
    (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2 =
      (tateXPartial N u₁ q + tateXPartial N u₂ q + tateXPartial N u₃ q) -
        6 * tateS1Triangular N q + 1 / 4 +
        (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q) := by
  have hu₁0 : u₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₃0 : u₃ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have h1 := tateZetaPartial_sq hq0 hq_pow1 hu₁0 hu₁ N
  have h2 := tateZetaPartial_sq hq0 hq_pow1 hu₂0 hu₂ N
  have h3 := tateZetaPartial_sq hq0 hq_pow1 hu₃0 hu₃ N
  have hc := tateZetaPartial_cross hprod hq0 hu₁ hu₂ hu₃ N
  linear_combination h1 + h2 + h3 + 2 * hc

omit [CharZero K] in
theorem tendsto_tateZetaPartial {u q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaPartial N u q) atTop (𝓝 (tateZeta u q)) := by
  unfold tateZetaPartial tateZeta
  have hs := ((summable_tateZetaKernel_shift hq1 u).sub
    (summable_tateZetaKernel_shift hq1 u⁻¹)).hasSum
  exact tendsto_const_nhds.add (hs.tendsto_sum_nat)

omit [CharZero K] in
theorem tendsto_tateXPartial {u q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateXPartial N u q - 2 * tateS 1 q + 1 / 12) atTop
      (𝓝 (tateShortX u q)) := by
  unfold tateXPartial tateShortX
  rw [tateX_eq_series]
  have hs := ((summable_tateXKernel_shift hq1 u).add
    (summable_tateXKernel_shift hq1 u⁻¹)).hasSum
  exact ((tendsto_const_nhds.add hs.tendsto_sum_nat).sub tendsto_const_nhds).add tendsto_const_nhds

omit [CharZero K] in
theorem tendsto_tateS1Triangular {q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateS1Triangular N q) atTop (𝓝 (tateS 1 q)) := by
  have hmain : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1)))
      atTop (𝓝 (tateS 1 q)) := by
    unfold tateS lambertSeries
    have hshift : (∑' n : ℕ, lambertTerm (fun n ↦ (n : ℤ) ^ 1) q n) =
        ∑' i : ℕ, ((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1)) := by
      have hs : Summable (fun i : ℕ ↦ lambertTerm (fun n ↦ (n : ℤ) ^ 1) q (i + 1)) :=
        (summable_lambertTerm (fun n ↦ (n : ℤ) ^ 1) hq1).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)
      rw [tsum_eq_zero_add' hs, lambertTerm_zero, zero_add]
      refine tsum_congr fun i ↦ ?_
      simp [lambertTerm, tateZetaKernel, mul_div_assoc]
    rw [hshift]
    have hs : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1))) := by
      have hs0 : Summable (fun i : ℕ ↦ lambertTerm (fun n ↦ (n : ℤ) ^ 1) q (i + 1)) :=
        (summable_lambertTerm (fun n ↦ (n : ℤ) ^ 1) hq1).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)
      refine hs0.congr fun i ↦ ?_
      simp [lambertTerm, tateZetaKernel, mul_div_assoc]
    exact hs.hasSum.tendsto_sum_nat
  have hrem : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
        ((N - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp (tendsto_add_atTop_nat 1))
    intro N
    dsimp only [Function.comp_def]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg q) _) fun i _ ↦ ?_
    have hpow_lt : ‖q ^ (N + 1 + i)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [norm_mul, norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hpow_lt),
      norm_pow]
    calc ‖((N - i : ℕ) : K)‖ * ‖q‖ ^ (N + 1 + i)
        ≤ 1 * ‖q‖ ^ (N + 1) := mul_le_mul (IsUltrametricDist.norm_natCast_le_one K _)
          (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)) (pow_nonneg (norm_nonneg q) _)
          zero_le_one
      _ = ‖q‖ ^ (N + 1) := one_mul _
  simpa only [tateS1Triangular, Finset.sum_add_distrib, add_zero] using hmain.add hrem

omit [CompleteSpace K] [CharZero K] in
theorem eventually_norm_tateZetaKernel_shift_le {w q : K} (hq1 : ‖q‖ < 1) :
    ∃ (K₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖tateZetaKernel (q ^ n * w)‖ ≤ C * ‖q‖ ^ n ∧
      (K₀ ≤ n → ‖tateZetaKernel (q ^ n * w)‖ ≤ ‖q‖ ^ n * max 1 ‖w‖) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (eventually_norm_q_pow_mul_lt_one hq1 w)
  let B : ℝ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ if hq0 : ‖q‖ = 0 then 1 else ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1))
  let C : ℝ := max (max 1 ‖w‖) B
  refine ⟨K₀ + 1, C, (le_max_left 1 ‖w‖).trans (le_max_left _ _), fun n hn ↦ ?_⟩
  constructor
  · by_cases hge : K₀ + 1 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : K₀ ≤ m := by omega
      rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hK₀ m hm)),
        norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((le_max_right 1 ‖w‖).trans (le_max_left _ B)) (pow_nonneg (norm_nonneg q) _)
    · by_cases hq0 : ‖q‖ = 0
      · have hqn : q ^ n = 0 := norm_eq_zero.mp (by rw [norm_pow, hq0, zero_pow (by omega)])
        have hC0 : 0 ≤ C := zero_le_one.trans ((le_max_left 1 ‖w‖).trans (le_max_left _ B))
        simp [hqn, tateZetaKernel, mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n)]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (by omega)
        have hpos : 0 < ‖q‖ ^ (k + 1) :=
          pow_pos (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)) _
        have hle_B : ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1) ≤ B := by
          dsimp only [B]
          have hs := Finset.le_sup'
            (f := fun j ↦ if ‖q‖ = 0 then (1 : ℝ) else
              ‖tateZetaKernel (q ^ (j + 1) * w)‖ / ‖q‖ ^ (j + 1)) hk
          simpa [hq0] using hs
        have hle_C : ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1) ≤ C :=
          hle_B.trans (le_max_right _ _)
        exact (div_le_iff₀ hpos).mp hle_C
  · intro hge
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : K₀ ≤ m := by omega
    rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hK₀ m hm)),
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (le_max_right 1 ‖w‖) (pow_nonneg (norm_nonneg q) _)

omit [CompleteSpace K] [CharZero K] in
theorem tendsto_tateZetaSelfRem_zero {u q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaSelfRem N u q) atTop (𝓝 0) := by
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨_, C₂, _, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let C : ℝ := max C₁ C₂
  have hC0 : 0 ≤ C := zero_le_one.trans (hC₁.trans (le_max_left _ _))
  refine squeeze_zero_norm ?_
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (tendsto_add_atTop_nat 1)).const_mul C |> fun h ↦ by simpa only [mul_zero] using h)
  intro N
  dsimp only [Function.comp_def, tateZetaSelfRem]
  rw [norm_mul, norm_neg]
  have h2 : ‖(2 : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 2
  calc ‖(2 : K)‖ * ‖∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
            ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖
      ≤ 1 * (C * ‖q‖ ^ (N + 1)) := by
        refine mul_le_mul h2 ?_ (norm_nonneg _) zero_le_one
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _)) fun i hi ↦ ?_
        have hlt : i < N := Finset.mem_range.mp hi
        rw [norm_mul]
        have hp_le : ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ ≤
            C * ‖q‖ ^ (i + 1) := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact ((hb₁ (i + 1) (by omega)).1).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg q) _))
          · exact ((hb₂ (i + 1) (by omega)).1).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg q) _))
        have hw_le : ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
            ‖q‖ ^ (N - i) := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (pow_nonneg (norm_nonneg q) _) fun j _ ↦ ?_
          have hq_lt : ‖q ^ (N - i + j)‖ < 1 := by
            rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
          rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hq_lt), norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
        calc ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ *
                ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖
            ≤ (C * ‖q‖ ^ (i + 1)) * ‖q‖ ^ (N - i) :=
              mul_le_mul hp_le hw_le (norm_nonneg _)
                (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
          _ = C * ‖q‖ ^ (i + 1 + (N - i)) := by rw [mul_assoc, ← pow_add]
          _ = C * ‖q‖ ^ (N + 1) := by congr 2; omega
    _ = C * ‖q‖ ^ (N + 1) := one_mul _

omit [CompleteSpace K] [CharZero K] in
theorem tendsto_tateZetaCrossRem_zero {u₁ u₂ u₃ q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₁) hq1
  obtain ⟨_, C₁', _, hb₁'⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₁⁻¹) hq1
  obtain ⟨_, C₂, _, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₂) hq1
  obtain ⟨_, C₂', _, hb₂'⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₂⁻¹) hq1
  obtain ⟨_, C₃, _, hb₃⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₃) hq1
  obtain ⟨_, C₃', _, hb₃'⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₃⁻¹) hq1
  let C : ℝ := max (max (max C₁ C₁') (max C₂ C₂')) (max C₃ C₃')
  have hC1 : 1 ≤ C := hC₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hC_sq0 : 0 ≤ C * C := mul_nonneg hC0 hC0
  refine squeeze_zero_norm ?_
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (tendsto_add_atTop_nat 1)).const_mul (C * C) |> fun h ↦ by simpa only [mul_zero] using h)
  intro N
  dsimp only [Function.comp_def, tateZetaCrossRem]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hC_sq0 (pow_nonneg (norm_nonneg q) _)) fun i hi ↦ ?_
  have hlt : i < N := Finset.mem_range.mp hi
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hC_sq0 (pow_nonneg (norm_nonneg q) _)) fun j _ ↦ ?_
  set a := i + 1
  set b := N - i + j
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hab : N + 1 ≤ a + b := by omega
  have hterm : ∀ {w₁ w₂ : K},
      (‖tateZetaKernel (q ^ a * w₁)‖ ≤ C * ‖q‖ ^ a) →
      (‖tateZetaKernel (q ^ b * w₂)‖ ≤ C * ‖q‖ ^ b) →
      ‖tateZetaKernel (q ^ a * w₁) * tateZetaKernel (q ^ b * w₂)‖ ≤ C * C * ‖q‖ ^ (N + 1) := by
    intro w₁ w₂ h₁ h₂
    rw [norm_mul]
    calc ‖tateZetaKernel (q ^ a * w₁)‖ * ‖tateZetaKernel (q ^ b * w₂)‖
        ≤ (C * ‖q‖ ^ a) * (C * ‖q‖ ^ b) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
      _ = C * C * ‖q‖ ^ (a + b) := by rw [pow_add]; ring
      _ ≤ C * C * ‖q‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hab) hC_sq0
  have hleC : ∀ {x : ℝ}, x ≤ C → ∀ {r : ℝ}, 0 ≤ r → x * r ≤ C * r :=
    fun {_} hx {_} hr ↦ mul_le_mul_of_nonneg_right hx hr
  have hqa0 : 0 ≤ ‖q‖ ^ a := pow_nonneg (norm_nonneg q) a
  have hqb0 : 0 ≤ ‖q‖ ^ b := pow_nonneg (norm_nonneg q) b
  have t1 := hterm (((hb₁ a ha).1).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
    (((hb₂ b hb).1).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
  have t2 := hterm (((hb₁' a ha).1).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
    (((hb₂' b hb).1).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
  have t3 := hterm (((hb₂ a ha).1).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
    (((hb₃ b hb).1).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqb0))
  have t4 := hterm (((hb₂' a ha).1).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
    (((hb₃' b hb).1).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqb0))
  have t5 := hterm (((hb₃ a ha).1).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqa0))
    (((hb₁ b hb).1).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
  have t6 := hterm (((hb₃' a ha).1).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqa0))
    (((hb₁' b hb).1).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
  unfold tateZetaCrossPair
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t6)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t5)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t4)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t3)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le t1 t2)

/-- **Global Ultrametric Tate Quasi-Period Quadratic Identity**:
For `0 < ‖q‖ < 1` and any `u₁ u₂ u₃ : K` with `u₁ * u₂ * u₃ = 1` and `u₁, u₂, u₃ ∉ q^ℤ`,
`(tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q)² = tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q`. -/
theorem tateZeta_sum_three_sq {u₁ u₂ u₃ q : K} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1 := by
    intro d hd h1
    have hn : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [h1, norm_one] at hn
    exact lt_irrefl 1 hn
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2)
      atTop (𝓝 ((tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2)) :=
    (((tendsto_tateZetaPartial hq1).add (tendsto_tateZetaPartial hq1)).add
      (tendsto_tateZetaPartial hq1)).pow 2
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦
        (tateXPartial N u₁ q + tateXPartial N u₂ q + tateXPartial N u₃ q) -
          6 * tateS1Triangular N q + 1 / 4 +
          (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
            2 * tateZetaCrossRem N u₁ u₂ u₃ q))
      atTop (𝓝 (tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q)) := by
    have hX1 := tendsto_tateXPartial (u := u₁) hq1
    have hX2 := tendsto_tateXPartial (u := u₂) hq1
    have hX3 := tendsto_tateXPartial (u := u₃) hq1
    have hs1 := tendsto_tateS1Triangular hq1
    have hr1 := tendsto_tateZetaSelfRem_zero (u := u₁) hq1
    have hr2 := tendsto_tateZetaSelfRem_zero (u := u₂) hq1
    have hr3 := tendsto_tateZetaSelfRem_zero (u := u₃) hq1
    have hrc := tendsto_tateZetaCrossRem_zero (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) hq1
    have hcomb := (((hX1.add hX2).add hX3).add
      (((tendsto_const_nhds (x := tateS 1 q)).sub hs1).const_mul (6 : K))).add
      (((hr1.add hr2).add hr3).add (hrc.const_mul (2 : K)))
    have hgoal : tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q +
        6 * (tateS 1 q - tateS 1 q) + (0 + 0 + 0 + 2 * 0) =
        tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q := by ring
    rw [hgoal] at hcomb
    refine hcomb.congr fun N ↦ ?_
    ring
  have hfun_eq : (fun N : ℕ ↦
      (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2) =
      (fun N : ℕ ↦
        (tateXPartial N u₁ q + tateXPartial N u₂ q + tateXPartial N u₃ q) -
          6 * tateS1Triangular N q + 1 / 4 +
          (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
            2 * tateZetaCrossRem N u₁ u₂ u₃ q)) :=
    funext fun N ↦ tateZetaPartial_sum_three_sq hprod hq_ne0 hq_pow1 hu₁ hu₂ hu₃ N
  rw [hfun_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Global Tate Quasi-Period Difference-Square Identity**:
For `0 < ‖q‖ < 1` and `u₁, u₂, u₁ * u₂ ∉ q^ℤ` (`u₁, u₂ ≠ 0`),
`(tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q)² =
  tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q`. -/
theorem tateZeta_add_sub_sq {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q := by
  have hu₃ : ∀ m : ℤ, q ^ m * (u₁ * u₂)⁻¹ ≠ 1 := by
    intro m hm
    apply hu₁₂ (-m)
    rw [zpow_neg]
    have h1 : q ^ m = u₁ * u₂ := (mul_inv_eq_one₀ (mul_ne_zero hu₁0 hu₂0)).mp hm
    rw [h1, inv_mul_cancel₀ (mul_ne_zero hu₁0 hu₂0)]
  have hprod : u₁ * u₂ * (u₁ * u₂)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hu₁0 hu₂0)
  have h3 := tateZeta_sum_three_sq hprod hq0 hq1 hu₁ hu₂ hu₃
  have hu12_ne1 : u₁ * u₂ ≠ 1 := by
    have h0 := hu₁₂ 0
    rwa [zpow_zero, one_mul] at h0
  rw [tateZeta_inv hq1 (mul_ne_zero hu₁0 hu₂0) hu12_ne1, tateShortX_inv] at h3
  simpa only [sub_eq_add_neg] using h3

end ShortTateAndZetaQuadratic

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
