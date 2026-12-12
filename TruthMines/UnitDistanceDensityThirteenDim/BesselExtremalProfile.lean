import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.UnitDistanceDensityThirteenDim.SphericalProfiles
import TruthMines.UnitDistanceDensityThirteenDim.SpectralDual

/-!
# Exact Thirteen-Dimensional Non-Consecutive `(z₁, z₂, z₅)` Bessel Extremal Dual Profile `H₁₃*`

Constructs and certifies the exact closed-form radial-derivative extremal dual profile
`extremalProfile` (`H₁₃*`) in `ℝ¹³`, governed by the **non-consecutive** Bessel root triple
`(firstBesselRoot, secondBesselRoot, fifthBesselRoot)` (`(z₁, z₂, z₅)`, skipping `z₃, z₄`) of the
fifteen-dimensional spherical Fourier profile `omegaFifteen`:

* `firstBesselRoot ∈ (105128354080 / 10¹⁰, 105128354081 / 10¹⁰)` (`z₁ ∈ (3π, 7π/2)`),
* `secondBesselRoot ∈ (142073924588 / 10¹⁰, 142073924589 / 10¹⁰)` (`z₂ ∈ (9π/2, 5π)`),
* `thirdBesselRoot ∈ (176479748701 / 10¹⁰, 176479748702 / 10¹⁰)` (`z₃ ∈ (11π/2, 6π)`),
* `fourthBesselRoot ∈ (209834630689 / 10¹⁰, 209834630690 / 10¹⁰)` (`z₄ ∈ (13π/2, 7π)`),
* `fifthBesselRoot ∈ (242627680423 / 10¹⁰, 242627680424 / 10¹⁰)` (`z₅ ∈ (15π/2, 8π)`),
* `besselDualOpt` (`B₁₃* = 0.0001780847125519510278...`), enclosed strictly inside
  `(1780847 / 10¹⁰, 890424 / 5000000000)`, strictly improving James Davies's October 8, 2026
  world-record upper bound `178119 / 1000178119 ≈ 0.00017808727927` (`arXiv:2610.12301v1`, Table 1),
* exact factored derivative
  `H₁₃*'(t) = -t * extremalCubicFactor t * omegaFifteen t`,
* global nonnegativity `0 ≤ extremalProfile t` on `[0, ∞)` proved analytically via the three
  double zeros at `z₁, z₂, z₅`, the strictly positive local minimum at `z₃` (`H₁₃*(z₃) > 0`),
  and Lagrange's two-square Cauchy–Schwarz envelope on `[26, ∞)` (with zero numerical meshes).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

noncomputable section

open Set

/-! ## High-Order Alternating Taylor Envelopes for `sin` and `cos` -/

theorem sin_ge_degThree {z : ℝ} (hz : 0 ≤ z) :
    (z - z ^ 3 / 6) ≤ Real.sin z := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => Real.sin r - (r - r ^ 3 / 6)) (Real.cos s - (1 - s ^ 2 / 2)) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have hd := (Real.hasDerivAt_sin s).sub c3
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => Real.sin r - (r - r ^ 3 / 6)) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (one_sub_sq_div_two_le_cos s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_le_degFour (z : ℝ) :
    Real.cos z ≤ ((1 - z ^ 2 / 2) + z ^ 4 / 24) := by
  have key : ∀ w : ℝ, 0 ≤ w → Real.cos w ≤ ((1 - w ^ 2 / 2) + w ^ 4 / 24) := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => ((1 - r ^ 2 / 2) + r ^ 4 / 24) - Real.cos r) (Real.sin s - (s - s ^ 3 / 6)) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have hd := c4.sub (Real.hasDerivAt_cos s)
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => ((1 - r ^ 2 / 2) + r ^ 4 / 24) - Real.cos r) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_ge_degThree (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  rwa [h2, h4, Real.cos_abs] at habs
theorem sin_le_degFive {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ ((z - z ^ 3 / 6) + z ^ 5 / 120) := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => ((r - r ^ 3 / 6) + r ^ 5 / 120) - Real.sin r) (((1 - s ^ 2 / 2) + s ^ 4 / 24) - Real.cos s) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have h5 := (hasDerivAt_pow 5 s).div_const 120
    have c5 := c3.add h5
    have hd := c5.sub (Real.hasDerivAt_sin s)
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => ((r - r ^ 3 / 6) + r ^ 5 / 120) - Real.sin r) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (cos_le_one_sub_sq_add_pow_four s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_ge_degSix (z : ℝ) :
    (((1 - z ^ 2 / 2) + z ^ 4 / 24) - z ^ 6 / 720) ≤ Real.cos z := by
  have key : ∀ w : ℝ, 0 ≤ w → (((1 - w ^ 2 / 2) + w ^ 4 / 24) - w ^ 6 / 720) ≤ Real.cos w := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => Real.cos r - (((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720)) (((s - s ^ 3 / 6) + s ^ 5 / 120) - Real.sin s) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have c6 := c4.sub h6
      have hd := (Real.hasDerivAt_cos s).sub c6
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => Real.cos r - (((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720)) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_le_degFive (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  have h6 : |z| ^ 6 = z ^ 6 := by calc |z| ^ 6 = (|z| ^ 2) ^ 3 := by ring
    _ = (z ^ 2) ^ 3 := by rw [h2]
    _ = z ^ 6 := by ring
  rwa [h2, h4, h6, Real.cos_abs] at habs
theorem sin_ge_degSeven {z : ℝ} (hz : 0 ≤ z) :
    (((z - z ^ 3 / 6) + z ^ 5 / 120) - z ^ 7 / 5040) ≤ Real.sin z := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => Real.sin r - (((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040)) (Real.cos s - (((1 - s ^ 2 / 2) + s ^ 4 / 24) - s ^ 6 / 720)) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have h5 := (hasDerivAt_pow 5 s).div_const 120
    have c5 := c3.add h5
    have h7 := (hasDerivAt_pow 7 s).div_const 5040
    have c7 := c5.sub h7
    have hd := (Real.hasDerivAt_sin s).sub c7
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => Real.sin r - (((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040)) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (cos_ge_degSix s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_le_degEight (z : ℝ) :
    Real.cos z ≤ ((((1 - z ^ 2 / 2) + z ^ 4 / 24) - z ^ 6 / 720) + z ^ 8 / 40320) := by
  have key : ∀ w : ℝ, 0 ≤ w → Real.cos w ≤ ((((1 - w ^ 2 / 2) + w ^ 4 / 24) - w ^ 6 / 720) + w ^ 8 / 40320) := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => ((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - Real.cos r) (Real.sin s - (((s - s ^ 3 / 6) + s ^ 5 / 120) - s ^ 7 / 5040)) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have c6 := c4.sub h6
      have h8 := (hasDerivAt_pow 8 s).div_const 40320
      have c8 := c6.add h8
      have hd := c8.sub (Real.hasDerivAt_cos s)
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => ((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - Real.cos r) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_ge_degSeven (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  have h6 : |z| ^ 6 = z ^ 6 := by calc |z| ^ 6 = (|z| ^ 2) ^ 3 := by ring
    _ = (z ^ 2) ^ 3 := by rw [h2]
    _ = z ^ 6 := by ring
  have h8 : |z| ^ 8 = z ^ 8 := by calc |z| ^ 8 = (|z| ^ 2) ^ 4 := by ring
    _ = (z ^ 2) ^ 4 := by rw [h2]
    _ = z ^ 8 := by ring
  rwa [h2, h4, h6, h8, Real.cos_abs] at habs
theorem sin_le_degNine {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ ((((z - z ^ 3 / 6) + z ^ 5 / 120) - z ^ 7 / 5040) + z ^ 9 / 362880) := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => ((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - Real.sin r) (((((1 - s ^ 2 / 2) + s ^ 4 / 24) - s ^ 6 / 720) + s ^ 8 / 40320) - Real.cos s) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have h5 := (hasDerivAt_pow 5 s).div_const 120
    have c5 := c3.add h5
    have h7 := (hasDerivAt_pow 7 s).div_const 5040
    have c7 := c5.sub h7
    have h9 := (hasDerivAt_pow 9 s).div_const 362880
    have c9 := c7.add h9
    have hd := c9.sub (Real.hasDerivAt_sin s)
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => ((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - Real.sin r) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (cos_le_degEight s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_ge_degTen (z : ℝ) :
    (((((1 - z ^ 2 / 2) + z ^ 4 / 24) - z ^ 6 / 720) + z ^ 8 / 40320) - z ^ 10 / 3628800) ≤ Real.cos z := by
  have key : ∀ w : ℝ, 0 ≤ w → (((((1 - w ^ 2 / 2) + w ^ 4 / 24) - w ^ 6 / 720) + w ^ 8 / 40320) - w ^ 10 / 3628800) ≤ Real.cos w := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => Real.cos r - (((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800)) (((((s - s ^ 3 / 6) + s ^ 5 / 120) - s ^ 7 / 5040) + s ^ 9 / 362880) - Real.sin s) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have c6 := c4.sub h6
      have h8 := (hasDerivAt_pow 8 s).div_const 40320
      have c8 := c6.add h8
      have h10 := (hasDerivAt_pow 10 s).div_const 3628800
      have c10 := c8.sub h10
      have hd := (Real.hasDerivAt_cos s).sub c10
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => Real.cos r - (((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800)) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_le_degNine (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  have h6 : |z| ^ 6 = z ^ 6 := by calc |z| ^ 6 = (|z| ^ 2) ^ 3 := by ring
    _ = (z ^ 2) ^ 3 := by rw [h2]
    _ = z ^ 6 := by ring
  have h8 : |z| ^ 8 = z ^ 8 := by calc |z| ^ 8 = (|z| ^ 2) ^ 4 := by ring
    _ = (z ^ 2) ^ 4 := by rw [h2]
    _ = z ^ 8 := by ring
  have h10 : |z| ^ 10 = z ^ 10 := by calc |z| ^ 10 = (|z| ^ 2) ^ 5 := by ring
    _ = (z ^ 2) ^ 5 := by rw [h2]
    _ = z ^ 10 := by ring
  rwa [h2, h4, h6, h8, h10, Real.cos_abs] at habs
theorem sin_ge_degEleven {z : ℝ} (hz : 0 ≤ z) :
    (((((z - z ^ 3 / 6) + z ^ 5 / 120) - z ^ 7 / 5040) + z ^ 9 / 362880) - z ^ 11 / 39916800) ≤ Real.sin z := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => Real.sin r - (((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - r ^ 11 / 39916800)) (Real.cos s - (((((1 - s ^ 2 / 2) + s ^ 4 / 24) - s ^ 6 / 720) + s ^ 8 / 40320) - s ^ 10 / 3628800)) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have h5 := (hasDerivAt_pow 5 s).div_const 120
    have c5 := c3.add h5
    have h7 := (hasDerivAt_pow 7 s).div_const 5040
    have c7 := c5.sub h7
    have h9 := (hasDerivAt_pow 9 s).div_const 362880
    have c9 := c7.add h9
    have h11 := (hasDerivAt_pow 11 s).div_const 39916800
    have c11 := c9.sub h11
    have hd := (Real.hasDerivAt_sin s).sub c11
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => Real.sin r - (((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - r ^ 11 / 39916800)) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (cos_ge_degTen s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_le_degTwelve (z : ℝ) :
    Real.cos z ≤ ((((((1 - z ^ 2 / 2) + z ^ 4 / 24) - z ^ 6 / 720) + z ^ 8 / 40320) - z ^ 10 / 3628800) + z ^ 12 / 479001600) := by
  have key : ∀ w : ℝ, 0 ≤ w → Real.cos w ≤ ((((((1 - w ^ 2 / 2) + w ^ 4 / 24) - w ^ 6 / 720) + w ^ 8 / 40320) - w ^ 10 / 3628800) + w ^ 12 / 479001600) := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => ((((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800) + r ^ 12 / 479001600) - Real.cos r) (Real.sin s - (((((s - s ^ 3 / 6) + s ^ 5 / 120) - s ^ 7 / 5040) + s ^ 9 / 362880) - s ^ 11 / 39916800)) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have c6 := c4.sub h6
      have h8 := (hasDerivAt_pow 8 s).div_const 40320
      have c8 := c6.add h8
      have h10 := (hasDerivAt_pow 10 s).div_const 3628800
      have c10 := c8.sub h10
      have h12 := (hasDerivAt_pow 12 s).div_const 479001600
      have c12 := c10.add h12
      have hd := c12.sub (Real.hasDerivAt_cos s)
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => ((((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800) + r ^ 12 / 479001600) - Real.cos r) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_ge_degEleven (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  have h6 : |z| ^ 6 = z ^ 6 := by calc |z| ^ 6 = (|z| ^ 2) ^ 3 := by ring
    _ = (z ^ 2) ^ 3 := by rw [h2]
    _ = z ^ 6 := by ring
  have h8 : |z| ^ 8 = z ^ 8 := by calc |z| ^ 8 = (|z| ^ 2) ^ 4 := by ring
    _ = (z ^ 2) ^ 4 := by rw [h2]
    _ = z ^ 8 := by ring
  have h10 : |z| ^ 10 = z ^ 10 := by calc |z| ^ 10 = (|z| ^ 2) ^ 5 := by ring
    _ = (z ^ 2) ^ 5 := by rw [h2]
    _ = z ^ 10 := by ring
  have h12 : |z| ^ 12 = z ^ 12 := by calc |z| ^ 12 = (|z| ^ 2) ^ 6 := by ring
    _ = (z ^ 2) ^ 6 := by rw [h2]
    _ = z ^ 12 := by ring
  rwa [h2, h4, h6, h8, h10, h12, Real.cos_abs] at habs
theorem sin_le_degThirteen {z : ℝ} (hz : 0 ≤ z) :
    Real.sin z ≤ ((((((z - z ^ 3 / 6) + z ^ 5 / 120) - z ^ 7 / 5040) + z ^ 9 / 362880) - z ^ 11 / 39916800) + z ^ 13 / 6227020800) := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => ((((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - r ^ 11 / 39916800) + r ^ 13 / 6227020800) - Real.sin r) (((((((1 - s ^ 2 / 2) + s ^ 4 / 24) - s ^ 6 / 720) + s ^ 8 / 40320) - s ^ 10 / 3628800) + s ^ 12 / 479001600) - Real.cos s) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have h5 := (hasDerivAt_pow 5 s).div_const 120
    have c5 := c3.add h5
    have h7 := (hasDerivAt_pow 7 s).div_const 5040
    have c7 := c5.sub h7
    have h9 := (hasDerivAt_pow 9 s).div_const 362880
    have c9 := c7.add h9
    have h11 := (hasDerivAt_pow 11 s).div_const 39916800
    have c11 := c9.sub h11
    have h13 := (hasDerivAt_pow 13 s).div_const 6227020800
    have c13 := c11.add h13
    have hd := c13.sub (Real.hasDerivAt_sin s)
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => ((((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - r ^ 11 / 39916800) + r ^ 13 / 6227020800) - Real.sin r) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (cos_le_degTwelve s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_ge_degFourteen (z : ℝ) :
    (((((((1 - z ^ 2 / 2) + z ^ 4 / 24) - z ^ 6 / 720) + z ^ 8 / 40320) - z ^ 10 / 3628800) + z ^ 12 / 479001600) - z ^ 14 / 87178291200) ≤ Real.cos z := by
  have key : ∀ w : ℝ, 0 ≤ w → (((((((1 - w ^ 2 / 2) + w ^ 4 / 24) - w ^ 6 / 720) + w ^ 8 / 40320) - w ^ 10 / 3628800) + w ^ 12 / 479001600) - w ^ 14 / 87178291200) ≤ Real.cos w := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => Real.cos r - (((((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800) + r ^ 12 / 479001600) - r ^ 14 / 87178291200)) (((((((s - s ^ 3 / 6) + s ^ 5 / 120) - s ^ 7 / 5040) + s ^ 9 / 362880) - s ^ 11 / 39916800) + s ^ 13 / 6227020800) - Real.sin s) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have c6 := c4.sub h6
      have h8 := (hasDerivAt_pow 8 s).div_const 40320
      have c8 := c6.add h8
      have h10 := (hasDerivAt_pow 10 s).div_const 3628800
      have c10 := c8.sub h10
      have h12 := (hasDerivAt_pow 12 s).div_const 479001600
      have c12 := c10.add h12
      have h14 := (hasDerivAt_pow 14 s).div_const 87178291200
      have c14 := c12.sub h14
      have hd := (Real.hasDerivAt_cos s).sub c14
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => Real.cos r - (((((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800) + r ^ 12 / 479001600) - r ^ 14 / 87178291200)) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_le_degThirteen (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  have h6 : |z| ^ 6 = z ^ 6 := by calc |z| ^ 6 = (|z| ^ 2) ^ 3 := by ring
    _ = (z ^ 2) ^ 3 := by rw [h2]
    _ = z ^ 6 := by ring
  have h8 : |z| ^ 8 = z ^ 8 := by calc |z| ^ 8 = (|z| ^ 2) ^ 4 := by ring
    _ = (z ^ 2) ^ 4 := by rw [h2]
    _ = z ^ 8 := by ring
  have h10 : |z| ^ 10 = z ^ 10 := by calc |z| ^ 10 = (|z| ^ 2) ^ 5 := by ring
    _ = (z ^ 2) ^ 5 := by rw [h2]
    _ = z ^ 10 := by ring
  have h12 : |z| ^ 12 = z ^ 12 := by calc |z| ^ 12 = (|z| ^ 2) ^ 6 := by ring
    _ = (z ^ 2) ^ 6 := by rw [h2]
    _ = z ^ 12 := by ring
  have h14 : |z| ^ 14 = z ^ 14 := by calc |z| ^ 14 = (|z| ^ 2) ^ 7 := by ring
    _ = (z ^ 2) ^ 7 := by rw [h2]
    _ = z ^ 14 := by ring
  rwa [h2, h4, h6, h8, h10, h12, h14, Real.cos_abs] at habs
theorem sin_ge_degFifteen {z : ℝ} (hz : 0 ≤ z) :
    (((((((z - z ^ 3 / 6) + z ^ 5 / 120) - z ^ 7 / 5040) + z ^ 9 / 362880) - z ^ 11 / 39916800) + z ^ 13 / 6227020800) - z ^ 15 / 1307674368000) ≤ Real.sin z := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun r => Real.sin r - (((((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - r ^ 11 / 39916800) + r ^ 13 / 6227020800) - r ^ 15 / 1307674368000)) (Real.cos s - (((((((1 - s ^ 2 / 2) + s ^ 4 / 24) - s ^ 6 / 720) + s ^ 8 / 40320) - s ^ 10 / 3628800) + s ^ 12 / 479001600) - s ^ 14 / 87178291200)) s := by
    intro s _
    have h1 := hasDerivAt_id' s
    have h3 := (hasDerivAt_pow 3 s).div_const 6
    have c3 := h1.sub h3
    have h5 := (hasDerivAt_pow 5 s).div_const 120
    have c5 := c3.add h5
    have h7 := (hasDerivAt_pow 7 s).div_const 5040
    have c7 := c5.sub h7
    have h9 := (hasDerivAt_pow 9 s).div_const 362880
    have c9 := c7.add h9
    have h11 := (hasDerivAt_pow 11 s).div_const 39916800
    have c11 := c9.sub h11
    have h13 := (hasDerivAt_pow 13 s).div_const 6227020800
    have c13 := c11.add h13
    have h15 := (hasDerivAt_pow 15 s).div_const 1307674368000
    have c15 := c13.sub h15
    have hd := (Real.hasDerivAt_sin s).sub c15
    convert hd using 1; push_cast; ring
  have hmono : MonotoneOn (fun r => Real.sin r - (((((((r - r ^ 3 / 6) + r ^ 5 / 120) - r ^ 7 / 5040) + r ^ 9 / 362880) - r ^ 11 / 39916800) + r ^ 13 / 6227020800) - r ^ 15 / 1307674368000)) (Set.Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) (by fun_prop)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => sub_nonneg.mpr (cos_ge_degFourteen s))
  have h0 := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at h0; linarith
theorem cos_le_degSixteen (z : ℝ) :
    Real.cos z ≤ ((((((((1 - z ^ 2 / 2) + z ^ 4 / 24) - z ^ 6 / 720) + z ^ 8 / 40320) - z ^ 10 / 3628800) + z ^ 12 / 479001600) - z ^ 14 / 87178291200) + z ^ 16 / 20922789888000) := by
  have key : ∀ w : ℝ, 0 ≤ w → Real.cos w ≤ ((((((((1 - w ^ 2 / 2) + w ^ 4 / 24) - w ^ 6 / 720) + w ^ 8 / 40320) - w ^ 10 / 3628800) + w ^ 12 / 479001600) - w ^ 14 / 87178291200) + w ^ 16 / 20922789888000) := by
    intro w hw
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt (fun r => ((((((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800) + r ^ 12 / 479001600) - r ^ 14 / 87178291200) + r ^ 16 / 20922789888000) - Real.cos r) (Real.sin s - (((((((s - s ^ 3 / 6) + s ^ 5 / 120) - s ^ 7 / 5040) + s ^ 9 / 362880) - s ^ 11 / 39916800) + s ^ 13 / 6227020800) - s ^ 15 / 1307674368000)) s := by
      intro s _
      have h0 := hasDerivAt_const s (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).div_const 2
      have c2 := h0.sub h2
      have h4 := (hasDerivAt_pow 4 s).div_const 24
      have c4 := c2.add h4
      have h6 := (hasDerivAt_pow 6 s).div_const 720
      have c6 := c4.sub h6
      have h8 := (hasDerivAt_pow 8 s).div_const 40320
      have c8 := c6.add h8
      have h10 := (hasDerivAt_pow 10 s).div_const 3628800
      have c10 := c8.sub h10
      have h12 := (hasDerivAt_pow 12 s).div_const 479001600
      have c12 := c10.add h12
      have h14 := (hasDerivAt_pow 14 s).div_const 87178291200
      have c14 := c12.sub h14
      have h16 := (hasDerivAt_pow 16 s).div_const 20922789888000
      have c16 := c14.add h16
      have hd := c16.sub (Real.hasDerivAt_cos s)
      convert hd using 1; push_cast; ring
    have hmono : MonotoneOn (fun r => ((((((((1 - r ^ 2 / 2) + r ^ 4 / 24) - r ^ 6 / 720) + r ^ 8 / 40320) - r ^ 10 / 3628800) + r ^ 12 / 479001600) - r ^ 14 / 87178291200) + r ^ 16 / 20922789888000) - Real.cos r) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (sin_ge_degFifteen (interior_subset hs).1))
    have h0 := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
    simp at h0; linarith
  have habs := key |z| (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = (z ^ 2) ^ 2 := by rw [h2]
    _ = z ^ 4 := by ring
  have h6 : |z| ^ 6 = z ^ 6 := by calc |z| ^ 6 = (|z| ^ 2) ^ 3 := by ring
    _ = (z ^ 2) ^ 3 := by rw [h2]
    _ = z ^ 6 := by ring
  have h8 : |z| ^ 8 = z ^ 8 := by calc |z| ^ 8 = (|z| ^ 2) ^ 4 := by ring
    _ = (z ^ 2) ^ 4 := by rw [h2]
    _ = z ^ 8 := by ring
  have h10 : |z| ^ 10 = z ^ 10 := by calc |z| ^ 10 = (|z| ^ 2) ^ 5 := by ring
    _ = (z ^ 2) ^ 5 := by rw [h2]
    _ = z ^ 10 := by ring
  have h12 : |z| ^ 12 = z ^ 12 := by calc |z| ^ 12 = (|z| ^ 2) ^ 6 := by ring
    _ = (z ^ 2) ^ 6 := by rw [h2]
    _ = z ^ 12 := by ring
  have h14 : |z| ^ 14 = z ^ 14 := by calc |z| ^ 14 = (|z| ^ 2) ^ 7 := by ring
    _ = (z ^ 2) ^ 7 := by rw [h2]
    _ = z ^ 14 := by ring
  have h16 : |z| ^ 16 = z ^ 16 := by calc |z| ^ 16 = (|z| ^ 2) ^ 8 := by ring
    _ = (z ^ 2) ^ 8 := by rw [h2]
    _ = z ^ 16 := by ring
  rwa [h2, h4, h6, h8, h10, h12, h14, h16, Real.cos_abs] at habs


/-! ## Polynomial Numerator of `Ω₁₅` and Positive-Coefficient Dodecic Radicand -/

/-- Even sextic coefficient `P₆(z) = -z⁶ + 210 z⁴ - 4725 z² + 10395` of `sin z` in `z¹³ Ω₁₅(z) / 135135`. -/
def besselSextic (z : ℝ) : ℝ :=
  -z ^ 6 + 210 * z ^ 4 - 4725 * z ^ 2 + 10395

/-- Odd quintic coefficient `Q₅(z) = -21 z⁵ + 1260 z³ - 10395 z` of `cos z` in `z¹³ Ω₁₅(z) / 135135`. -/
def besselQuintic (z : ℝ) : ℝ :=
  -21 * z ^ 5 + 1260 * z ^ 3 - 10395 * z

/-- Positive-coefficient dodecic radicand
`R₁₂(z) = P₆(z)² + Q₅(z)² = z¹² + 21 z¹⁰ + 630 z⁸ + 18900 z⁶ + 496125 z⁴ + 9823275 z² + 108056025`. -/
def besselRadicand (z : ℝ) : ℝ :=
  z ^ 12 + 21 * z ^ 10 + 630 * z ^ 8 + 18900 * z ^ 6 + 496125 * z ^ 4 +
    9823275 * z ^ 2 + 108056025

theorem besselSextic_sq_add_besselQuintic_sq (z : ℝ) :
    besselSextic z ^ 2 + besselQuintic z ^ 2 = besselRadicand z := by
  unfold besselSextic besselQuintic besselRadicand
  ring

theorem besselRadicand_pos (z : ℝ) : 0 < besselRadicand z := by
  unfold besselRadicand
  have h2 : 0 ≤ z ^ 2 := sq_nonneg z
  have h4 : 0 ≤ z ^ 4 := by positivity
  have h6 : 0 ≤ z ^ 6 := by positivity
  have h8 : 0 ≤ z ^ 8 := by positivity
  have h10 : 0 ≤ z ^ 10 := by positivity
  have h12 : 0 ≤ z ^ 12 := by positivity
  linarith

theorem besselRadicand_strictMonoOn : StrictMonoOn besselRadicand (Set.Ici 0) := by
  intro a ha b hb hab
  unfold besselRadicand
  have ha0 : 0 ≤ a := ha
  have h2 : a ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg ha0, abs_of_nonneg hb])
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha0 (by decide : 4 ≠ 0)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha0 (by decide : 6 ≠ 0)
  have h8 : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha0 (by decide : 8 ≠ 0)
  have h10 : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha0 (by decide : 10 ≠ 0)
  have h12 : a ^ 12 < b ^ 12 := pow_lt_pow_left₀ hab ha0 (by decide : 12 ≠ 0)
  linarith

theorem besselSextic_pos_on_band {z : ℝ} (hz0 : 9 ≤ z) (hz1 : z ≤ (67 : ℝ) / 5) :
    0 < besselSextic z := by
  unfold besselSextic
  let s : ℝ := z ^ 2
  have hs0 : 81 ≤ s := by dsimp [s]; nlinarith
  have hs1 : s ≤ (67 / 5 : ℝ) ^ 2 := by dsimp [s]; nlinarith
  have hrew : -z ^ 6 + 210 * z ^ 4 - 4725 * z ^ 2 + 10395 =
      (180 - s) * ((s - 15) ^ 2 + 150) + 1050 * (s - 81) + 27945 := by
    dsimp [s]; ring
  rw [hrew]
  have t1 : 0 ≤ (180 - s) * ((s - 15) ^ 2 + 150) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

theorem besselSextic_neg_of_ge {z : ℝ} (hz : (136 : ℝ) / 10 ≤ z) :
    besselSextic z < 0 := by
  unfold besselSextic
  let s : ℝ := z ^ 2
  have hs : (136 / 10 : ℝ) ^ 2 ≤ s := by dsimp [s]; nlinarith
  let d : ℝ := s - (136 / 10 : ℝ) ^ 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hrew : -z ^ 6 + 210 * z ^ 4 - 4725 * z ^ 2 + 10395 =
      -d ^ 3 - (8622/25 : ℝ) * d ^ 2 - (18545253/625 : ℝ) * d - (108086749/15625 : ℝ) := by
    dsimp [d, s]; ring
  rw [hrew]
  have h3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
  have h2 : 0 ≤ d ^ 2 := sq_nonneg d
  linarith

theorem besselQuintic_neg_of_ge {z : ℝ} (hz : 8 ≤ z) :
    besselQuintic z < 0 := by
  unfold besselQuintic
  let s : ℝ := z ^ 2
  have hs : 64 ≤ s := by dsimp [s]; nlinarith
  have hquad : 0 < 21 * s ^ 2 - 1260 * s + 10395 := by
    have : 21 * s ^ 2 - 1260 * s + 10395 = 21 * (s - 30) ^ 2 - 8505 := by ring
    rw [this]
    have h34 : (34 : ℝ) ^ 2 ≤ (s - 30) ^ 2 := by nlinarith
    linarith
  have hrew : -21 * z ^ 5 + 1260 * z ^ 3 - 10395 * z = -z * (21 * s ^ 2 - 1260 * s + 10395) := by
    dsimp [s]; ring
  rw [hrew]
  nlinarith

/-- Trigonometric numerator `g₁₅(z) = P₆(z) sin z + Q₅(z) cos z` satisfying
`omegaFifteen z = 135135 * omegaFifteenNum z / z¹³` for `z ≠ 0`. -/
def omegaFifteenNum (z : ℝ) : ℝ :=
  besselSextic z * Real.sin z + besselQuintic z * Real.cos z

theorem continuous_omegaFifteenNum : Continuous omegaFifteenNum := by
  unfold omegaFifteenNum besselSextic besselQuintic
  fun_prop

theorem omegaFifteen_eq_omegaFifteenNum {z : ℝ} (hz : z ≠ 0) :
    omegaFifteen z = 135135 * omegaFifteenNum z / z ^ 13 := by
  rw [omegaFifteen_of_ne_zero hz]
  unfold omegaFifteenNum besselSextic besselQuintic
  ring

theorem omegaFifteen_eq_zero_iff_omegaFifteenNum {z : ℝ} (hz : z ≠ 0) :
    omegaFifteen z = 0 ↔ omegaFifteenNum z = 0 := by
  rw [omegaFifteen_eq_omegaFifteenNum hz, div_eq_zero_iff]
  have h13 : z ^ 13 ≠ 0 := pow_ne_zero 13 hz
  simp [h13]

theorem hasDerivAt_omegaFifteenNum (z : ℝ) :
    HasDerivAt omegaFifteenNum
      (15 * z * (z ^ 4 - 28 * z ^ 2 + 63) * Real.sin z -
        z ^ 2 * (z ^ 4 - 105 * z ^ 2 + 945) * Real.cos z) z := by
  unfold omegaFifteenNum besselSextic besselQuintic
  have hp : HasDerivAt (fun u : ℝ => -u ^ 6 + 210 * u ^ 4 - 4725 * u ^ 2 + 10395)
      (-6 * z ^ 5 + 840 * z ^ 3 - 9450 * z) z := by
    have h := ((((hasDerivAt_pow 6 z).neg).add ((hasDerivAt_pow 4 z).const_mul 210)).sub
      ((hasDerivAt_pow 2 z).const_mul 4725)).add (hasDerivAt_const z 10395)
    convert h using 1; push_cast; ring
  have hq : HasDerivAt (fun u : ℝ => -21 * u ^ 5 + 1260 * u ^ 3 - 10395 * u)
      (-105 * z ^ 4 + 3780 * z ^ 2 - 10395) z := by
    have h := (((hasDerivAt_pow 5 z).const_mul (-21)).add
      ((hasDerivAt_pow 3 z).const_mul 1260)).sub ((hasDerivAt_id' z).const_mul 10395)
    convert h using 1; push_cast; ring
  have htot := (hp.mul (Real.hasDerivAt_sin z)).add (hq.mul (Real.hasDerivAt_cos z))
  convert htot using 1
  ring

private theorem derivSinCoeff_pos_of_ge {z : ℝ} (hz : 6 ≤ z) :
    0 < 15 * z * (z ^ 4 - 28 * z ^ 2 + 63) := by
  have hs : 36 ≤ z ^ 2 := by nlinarith
  have hq : 0 < z ^ 4 - 28 * z ^ 2 + 63 := by
    have : z ^ 4 - 28 * z ^ 2 + 63 = (z ^ 2 - 14) ^ 2 - 133 := by ring
    rw [this]
    have : (22 : ℝ) ^ 2 ≤ (z ^ 2 - 14) ^ 2 := by nlinarith
    linarith
  nlinarith

private theorem derivCosCoeff_pos_of_ge {z : ℝ} (hz : 10 ≤ z) :
    0 < z ^ 2 * (z ^ 4 - 105 * z ^ 2 + 945) := by
  have hs : 100 ≤ z ^ 2 := by nlinarith
  have hq : 0 < z ^ 4 - 105 * z ^ 2 + 945 := by
    have : z ^ 4 - 105 * z ^ 2 + 945 = (z ^ 2 - 105 / 2) ^ 2 - 7245 / 4 := by ring
    rw [this]
    have : (95 / 2 : ℝ) ^ 2 ≤ (z ^ 2 - 105 / 2) ^ 2 := by nlinarith
    linarith
  nlinarith

/-! ## Global Degree-14 Lower Envelope and Complete Root Isolation of `Ω₁₅` on `(0, 17π/2]` -/

private theorem hasDerivAt_poly_oddTwentySeven
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => c0 * v + c1 * v ^ 3 + c2 * v ^ 5 + c3 * v ^ 7 + c4 * v ^ 9 + c5 * v ^ 11 + c6 * v ^ 13 + c7 * v ^ 15 + c8 * v ^ 17 + c9 * v ^ 19 + c10 * v ^ 21 + c11 * v ^ 23 + c12 * v ^ 25 + c13 * v ^ 27)
      (c0 + 3 * c1 * u ^ 2 + 5 * c2 * u ^ 4 + 7 * c3 * u ^ 6 + 9 * c4 * u ^ 8 + 11 * c5 * u ^ 10 + 13 * c6 * u ^ 12 + 15 * c7 * u ^ 14 + 17 * c8 * u ^ 16 + 19 * c9 * u ^ 18 + 21 * c10 * u ^ 20 + 23 * c11 * u ^ 22 + 25 * c12 * u ^ 24 + 27 * c13 * u ^ 26) u := by
  have h0 := (hasDerivAt_id' u).const_mul c0
  have h1 := (hasDerivAt_pow 3 u).const_mul c1
  have s1 := h0.add h1
  have h2 := (hasDerivAt_pow 5 u).const_mul c2
  have s2 := s1.add h2
  have h3 := (hasDerivAt_pow 7 u).const_mul c3
  have s3 := s2.add h3
  have h4 := (hasDerivAt_pow 9 u).const_mul c4
  have s4 := s3.add h4
  have h5 := (hasDerivAt_pow 11 u).const_mul c5
  have s5 := s4.add h5
  have h6 := (hasDerivAt_pow 13 u).const_mul c6
  have s6 := s5.add h6
  have h7 := (hasDerivAt_pow 15 u).const_mul c7
  have s7 := s6.add h7
  have h8 := (hasDerivAt_pow 17 u).const_mul c8
  have s8 := s7.add h8
  have h9 := (hasDerivAt_pow 19 u).const_mul c9
  have s9 := s8.add h9
  have h10 := (hasDerivAt_pow 21 u).const_mul c10
  have s10 := s9.add h10
  have h11 := (hasDerivAt_pow 23 u).const_mul c11
  have s11 := s10.add h11
  have h12 := (hasDerivAt_pow 25 u).const_mul c12
  have s12 := s11.add h12
  have h13 := (hasDerivAt_pow 27 u).const_mul c13
  have s13 := s12.add h13
  convert s13 using 1
  push_cast; ring

/-- Universal degree-14 lower bound on `omegaFifteen x` for all `x ∈ ℝ`, obtained by integrating
`cos_ge_degFourteen` against the ultraspherical weight `(3003 / 2048) (1 - u²)⁶`. -/
theorem omegaFifteen_ge_degFourteen (x : ℝ) :
    1 - x ^ 2 / 30 + x ^ 4 / 2040 - x ^ 6 / 232560 + x ^ 8 / 39070080 -
      x ^ 10 / 8986118400 + x ^ 12 / 2695835520000 - x ^ 14 / 1019025826560000 ≤
      omegaFifteen x := by
  rw [omegaFifteen_eq_integral]
  let P14 : ℝ → ℝ := fun z =>
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 -
      z ^ 10 / 3628800 + z ^ 12 / 479001600 - z ^ 14 / 87178291200
  have hint_eq :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 6 * P14 (x * u)) =
        (2048 / 3003 : ℝ) *
          (1 - x ^ 2 / 30 + x ^ 4 / 2040 - x ^ 6 / 232560 + x ^ 8 / 39070080 -
            x ^ 10 / 8986118400 + x ^ 12 / 2695835520000 - x ^ 14 / 1019025826560000) := by
    let F : ℝ → ℝ := fun v =>
      ((1 : ℝ)) * v +
      ((-2 : ℝ) + (-1 / 6 : ℝ) * x ^ 2) * v ^ 3 +
      ((3 : ℝ) + (1 / 120 : ℝ) * x ^ 4 + (3 / 5 : ℝ) * x ^ 2) * v ^ 5 +
      ((-20 / 7 : ℝ) + (-15 / 14 : ℝ) * x ^ 2 + (-1 / 28 : ℝ) * x ^ 4 + (-1 / 5040 : ℝ) * x ^ 6) * v ^ 7 +
      ((5 / 3 : ℝ) + (1 / 1080 : ℝ) * x ^ 6 + (1 / 362880 : ℝ) * x ^ 8 + (5 / 72 : ℝ) * x ^ 4 + (10 / 9 : ℝ) * x ^ 2) * v ^ 9 +
      ((-6 / 11 : ℝ) + (-15 / 22 : ℝ) * x ^ 2 + (-5 / 66 : ℝ) * x ^ 4 + (-1 / 528 : ℝ) * x ^ 6 + (-1 / 73920 : ℝ) * x ^ 8 + (-1 / 39916800 : ℝ) * x ^ 10) * v ^ 11 +
      ((1 / 13 : ℝ) + (1 / 468 : ℝ) * x ^ 6 + (1 / 34944 : ℝ) * x ^ 8 + (1 / 7862400 : ℝ) * x ^ 10 + (1 / 6227020800 : ℝ) * x ^ 12 + (3 / 13 : ℝ) * x ^ 2 + (5 / 104 : ℝ) * x ^ 4) * v ^ 13 +
      ((-1 / 30 : ℝ) * x ^ 2 + (-1 / 60 : ℝ) * x ^ 4 + (-1 / 720 : ℝ) * x ^ 6 + (-1 / 30240 : ℝ) * x ^ 8 + (-1 / 3628800 : ℝ) * x ^ 10 + (-1 / 1197504000 : ℝ) * x ^ 12 + (-1 / 1307674368000 : ℝ) * x ^ 14) * v ^ 15 +
      ((1 / 408 : ℝ) * x ^ 4 + (1 / 2040 : ℝ) * x ^ 6 + (1 / 45696 : ℝ) * x ^ 8 + (1 / 3084480 : ℝ) * x ^ 10 + (1 / 542868480 : ℝ) * x ^ 12 + (1 / 247005158400 : ℝ) * x ^ 14) * v ^ 17 +
      ((-1 / 13680 : ℝ) * x ^ 6 + (-1 / 127680 : ℝ) * x ^ 8 + (-1 / 4596480 : ℝ) * x ^ 10 + (-1 / 455051520 : ℝ) * x ^ 12 + (-1 / 110425835520 : ℝ) * x ^ 14) * v ^ 19 +
      ((1 / 846720 : ℝ) * x ^ 8 + (1 / 12700800 : ℝ) * x ^ 10 + (1 / 670602240 : ℝ) * x ^ 12 + (1 / 91537205760 : ℝ) * x ^ 14) * v ^ 21 +
      ((-1 / 83462400 : ℝ) * x ^ 10 + (-1 / 1836172800 : ℝ) * x ^ 12 + (-1 / 133673379840 : ℝ) * x ^ 14) * v ^ 23 +
      ((1 / 11975040000 : ℝ) * x ^ 12 + (1 / 363242880000 : ℝ) * x ^ 14) * v ^ 25 +
      ((-1 / 2353813862400 : ℝ) * x ^ 14) * v ^ 27
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 6 * P14 (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_oddTwentySeven
        ((1 : ℝ))
        ((-2 : ℝ) + (-1 / 6 : ℝ) * x ^ 2)
        ((3 : ℝ) + (1 / 120 : ℝ) * x ^ 4 + (3 / 5 : ℝ) * x ^ 2)
        ((-20 / 7 : ℝ) + (-15 / 14 : ℝ) * x ^ 2 + (-1 / 28 : ℝ) * x ^ 4 + (-1 / 5040 : ℝ) * x ^ 6)
        ((5 / 3 : ℝ) + (1 / 1080 : ℝ) * x ^ 6 + (1 / 362880 : ℝ) * x ^ 8 + (5 / 72 : ℝ) * x ^ 4 + (10 / 9 : ℝ) * x ^ 2)
        ((-6 / 11 : ℝ) + (-15 / 22 : ℝ) * x ^ 2 + (-5 / 66 : ℝ) * x ^ 4 + (-1 / 528 : ℝ) * x ^ 6 + (-1 / 73920 : ℝ) * x ^ 8 + (-1 / 39916800 : ℝ) * x ^ 10)
        ((1 / 13 : ℝ) + (1 / 468 : ℝ) * x ^ 6 + (1 / 34944 : ℝ) * x ^ 8 + (1 / 7862400 : ℝ) * x ^ 10 + (1 / 6227020800 : ℝ) * x ^ 12 + (3 / 13 : ℝ) * x ^ 2 + (5 / 104 : ℝ) * x ^ 4)
        ((-1 / 30 : ℝ) * x ^ 2 + (-1 / 60 : ℝ) * x ^ 4 + (-1 / 720 : ℝ) * x ^ 6 + (-1 / 30240 : ℝ) * x ^ 8 + (-1 / 3628800 : ℝ) * x ^ 10 + (-1 / 1197504000 : ℝ) * x ^ 12 + (-1 / 1307674368000 : ℝ) * x ^ 14)
        ((1 / 408 : ℝ) * x ^ 4 + (1 / 2040 : ℝ) * x ^ 6 + (1 / 45696 : ℝ) * x ^ 8 + (1 / 3084480 : ℝ) * x ^ 10 + (1 / 542868480 : ℝ) * x ^ 12 + (1 / 247005158400 : ℝ) * x ^ 14)
        ((-1 / 13680 : ℝ) * x ^ 6 + (-1 / 127680 : ℝ) * x ^ 8 + (-1 / 4596480 : ℝ) * x ^ 10 + (-1 / 455051520 : ℝ) * x ^ 12 + (-1 / 110425835520 : ℝ) * x ^ 14)
        ((1 / 846720 : ℝ) * x ^ 8 + (1 / 12700800 : ℝ) * x ^ 10 + (1 / 670602240 : ℝ) * x ^ 12 + (1 / 91537205760 : ℝ) * x ^ 14)
        ((-1 / 83462400 : ℝ) * x ^ 10 + (-1 / 1836172800 : ℝ) * x ^ 12 + (-1 / 133673379840 : ℝ) * x ^ 14)
        ((1 / 11975040000 : ℝ) * x ^ 12 + (1 / 363242880000 : ℝ) * x ^ 14)
        ((-1 / 2353813862400 : ℝ) * x ^ 14) u
      change HasDerivAt F _ u at h
      convert h using 1
      dsimp only [P14]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 6 * P14 (x * u)).intervalIntegrable _ _)]
    dsimp only [F]
    ring
  have hint_le :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 6 * P14 (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 6 * Real.cos (x * u) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 6 * P14 (x * u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 6 * Real.cos (x * u)).intervalIntegrable _ _) ?_
    intro u _
    exact mul_le_mul_of_nonneg_left (cos_ge_degFourteen (x * u)) (by positivity)
  linarith

theorem omegaFifteen_pos_of_le_three_pi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 * Real.pi) :
    0 < omegaFifteen x := by
  have hpi : Real.pi < (315 : ℝ) / 100 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hx_lt : x < (946 : ℝ) / 100 := by linarith
  have hdec := omegaFifteen_ge_degFourteen x
  let s : ℝ := x ^ 2
  have hs0 : 0 ≤ s := sq_nonneg x
  have hs1 : 0 < 90 - s := by dsimp [s]; nlinarith
  have hbern :
      1 - x ^ 2 / 30 + x ^ 4 / 2040 - x ^ 6 / 232560 + x ^ 8 / 39070080 -
          x ^ 10 / 8986118400 + x ^ 12 / 2695835520000 - x ^ 14 / 1019025826560000 =
        (1 / 47829690000000 : ℝ) * (90 - s) ^ 7 +
          (1 / 11957422500000 : ℝ) * s * (90 - s) ^ 6 +
          (79 / 542069820000000 : ℝ) * s ^ 2 * (90 - s) ^ 5 +
          (217 / 1544898987000000 : ℝ) * s ^ 3 * (90 - s) ^ 4 +
          (2783 / 34605737308800000 : ℝ) * s ^ 4 * (90 - s) ^ 3 +
          (2333 / 87273241020000000 : ℝ) * s ^ 5 * (90 - s) ^ 2 +
          (195547 / 39796597905120000000 : ℝ) * s ^ 6 * (90 - s) +
          (12067 / 69644046333960000000 : ℝ) * s ^ 7 := by
    dsimp only [s]; ring
  have hpos :
      0 < 1 - x ^ 2 / 30 + x ^ 4 / 2040 - x ^ 6 / 232560 + x ^ 8 / 39070080 -
        x ^ 10 / 8986118400 + x ^ 12 / 2695835520000 - x ^ 14 / 1019025826560000 := by
    rw [hbern]
    have t0 : 0 < (1 / 47829690000000 : ℝ) * (90 - s) ^ 7 := by positivity
    have t1 : 0 ≤ (1 / 11957422500000 : ℝ) * s * (90 - s) ^ 6 := by positivity
    have t2 : 0 ≤ (79 / 542069820000000 : ℝ) * s ^ 2 * (90 - s) ^ 5 := by positivity
    have t3 : 0 ≤ (217 / 1544898987000000 : ℝ) * s ^ 3 * (90 - s) ^ 4 := by positivity
    have t4 : 0 ≤ (2783 / 34605737308800000 : ℝ) * s ^ 4 * (90 - s) ^ 3 := by positivity
    have t5 : 0 ≤ (2333 / 87273241020000000 : ℝ) * s ^ 5 * (90 - s) ^ 2 := by positivity
    have t6 : 0 ≤ (195547 / 39796597905120000000 : ℝ) * s ^ 6 * (90 - s) := by positivity
    have t7 : 0 ≤ (12067 / 69644046333960000000 : ℝ) * s ^ 7 := by positivity
    linarith
  linarith

theorem omegaFifteenNum_pos_Ioc_three_pi {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 3 * Real.pi) :
    0 < omegaFifteenNum x := by
  have hom := omegaFifteen_pos_of_le_three_pi hx0.le hx1
  rw [omegaFifteen_eq_omegaFifteenNum hx0.ne'] at hom
  have hx13 : 0 < x ^ 13 := pow_pos hx0 13
  have hnum := (div_pos_iff_of_pos_right hx13).mp hom
  linarith

private theorem sin_cos_not_both_zero (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ Real.sin u) (hc : 0 ≤ Real.cos u) :
    0 < a * Real.sin u + b * Real.cos u := by
  by_cases hsin : Real.sin u = 0
  · have hcos_ne : Real.cos u ≠ 0 := by
      intro hcos
      have h1 := Real.sin_sq_add_cos_sq u
      rw [hsin, hcos] at h1; norm_num at h1
    have hcos_pos : 0 < Real.cos u := lt_of_le_of_ne hc hcos_ne.symm
    rw [hsin, mul_zero, zero_add]
    exact mul_pos hb hcos_pos
  · have hsin_pos : 0 < Real.sin u := lt_of_le_of_ne hs (Ne.symm hsin)
    have h2 : 0 ≤ b * Real.cos u := mul_nonneg hb.le hc
    linarith [mul_pos ha hsin_pos]

theorem strictAntiOn_omegaFifteenNum_first :
    StrictAntiOn omegaFifteenNum (Set.Icc (3 * Real.pi) (7 * Real.pi / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    continuous_omegaFifteenNum.continuousOn
    (fun z _ => (hasDerivAt_omegaFifteenNum z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  let u : ℝ := z - 3 * Real.pi
  have hu0 : 0 < u := by dsimp [u]; linarith [hz.1]
  have hu1 : u < Real.pi / 2 := by dsimp [u]; linarith [hz.2]
  have hz_rew : z = (u + Real.pi) + (1 : ℕ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
  have hsin : Real.sin z = -Real.sin u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hcos : Real.cos z = -Real.cos u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hs_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩
  have hz_gt9 : 9 < z := by linarith [hz.1]
  have hz_lt11 : z < 11 := by linarith [hz.2]
  have hsc : 0 < 15 * z * (z ^ 4 - 28 * z ^ 2 + 63) := derivSinCoeff_pos_of_ge (by linarith)
  rw [hsin, hcos]
  by_cases hcc : z ^ 4 - 105 * z ^ 2 + 945 ≤ 0
  · have h1 : 15 * z * (z ^ 4 - 28 * z ^ 2 + 63) * (-Real.sin u) < 0 := by nlinarith
    have h2 : 0 ≤ z ^ 2 * (z ^ 4 - 105 * z ^ 2 + 945) * (-Real.cos u) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hcc) (by linarith)
    linarith
  · push Not at hcc
    have hz2_gt95 : 95 < z ^ 2 := by
      have hfac : (z ^ 2 - 95) * (z ^ 2 - 10) = (z ^ 4 - 105 * z ^ 2 + 945) + 5 := by ring
      have hz2_10 : 0 < z ^ 2 - 10 := by nlinarith
      nlinarith
    have hz_gt974 : (974 : ℝ) / 100 < z := by nlinarith
    have hu_gt : (315 : ℝ) / 1000 < u := by dsimp [u]; linarith
    have hu_lt85 : u < (8 : ℝ) / 5 := by linarith
    have hsin_lb : u / 2 ≤ Real.sin u := by
      have h3 := sin_ge_degThree hu0.le
      have hu2 : u ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hsc_lb : (800000 : ℝ) < 15 * z * (z ^ 4 - 28 * z ^ 2 + 63) := by
      have hq_lb : (5600 : ℝ) < z ^ 4 - 28 * z ^ 2 + 63 := by
        have h4 : (974 / 100 : ℝ) ^ 4 < z ^ 4 := pow_lt_pow_left₀ hz_gt974 (by norm_num) (by decide : 4 ≠ 0)
        have h2 : z ^ 2 < 121 := by nlinarith
        linarith
      nlinarith
    have hcc_ub : z ^ 2 * (z ^ 4 - 105 * z ^ 2 + 945) * Real.cos u ≤ 282051 * u := by
      have hcos_le1 : Real.cos u ≤ 1 := Real.cos_le_one u
      have hz2_le : z ^ 2 ≤ 121 := by nlinarith
      have hfac2 : z ^ 4 - 105 * z ^ 2 + 945 ≤ 111 * (z ^ 2 - 95) := by
        have : z ^ 4 - 105 * z ^ 2 + 945 = (z ^ 2 - 95) * (z ^ 2 - 10) - 5 := by ring
        rw [this]; nlinarith
      have hdiff_z : z ^ 2 - 95 ≤ 21 * u := by
        have hz_ub : z < (9425 : ℝ) / 1000 + u := by dsimp [u]; linarith
        have : z ^ 2 - (974 / 100 : ℝ) ^ 2 = (z + 974 / 100) * (z - 974 / 100) := by ring
        nlinarith
      have hprod1 : z ^ 2 * (z ^ 4 - 105 * z ^ 2 + 945) ≤ 282051 * u := by nlinarith
      have hnn : 0 ≤ z ^ 2 * (z ^ 4 - 105 * z ^ 2 + 945) := by positivity
      nlinarith
    nlinarith

theorem omegaFifteenNum_neg_Icc_second {x : ℝ}
    (hx : x ∈ Set.Icc (7 * Real.pi / 2) (9 * Real.pi / 2)) :
    omegaFifteenNum x < 0 := by
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  by_cases h4pi : x ≤ 4 * Real.pi
  · let u : ℝ := 4 * Real.pi - x
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith [hx.1]
    have hx_rew : x = (-u) + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
    have hsin : Real.sin x = -Real.sin u := by
      rw [hx_rew, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have hcos : Real.cos x = Real.cos u := by
      rw [hx_rew, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    have hs_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
    have hc_nn : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
    have hp_pos : 0 < besselSextic x := besselSextic_pos_on_band (by linarith [hx.1]) (by linarith)
    have hq_neg : 0 < -besselQuintic x := neg_pos.mpr (besselQuintic_neg_of_ge (by linarith [hx.1]))
    have hpos := sin_cos_not_both_zero u hp_pos hq_neg hs_nn hc_nn
    unfold omegaFifteenNum
    rw [hsin, hcos]; linarith
  · push Not at h4pi
    let u : ℝ := x - 4 * Real.pi
    have hu0 : 0 < u := by dsimp [u]; linarith
    have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith [hx.2]
    have hx_rew : x = u + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
    have hsin : Real.sin x = Real.sin u := by rw [hx_rew, Real.sin_add_nat_mul_two_pi]
    have hcos : Real.cos x = Real.cos u := by rw [hx_rew, Real.cos_add_nat_mul_two_pi]
    have hs_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (by linarith [Real.pi_pos])
    have hc_nn : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
    by_cases h136 : (136 : ℝ) / 10 ≤ x
    · have hp_neg : 0 < -besselSextic x := neg_pos.mpr (besselSextic_neg_of_ge h136)
      have hq_neg : 0 < -besselQuintic x := neg_pos.mpr (besselQuintic_neg_of_ge (by linarith))
      have hpos := sin_cos_not_both_zero u hp_neg hq_neg hs_nn hc_nn
      unfold omegaFifteenNum
      rw [hsin, hcos]; linarith
    · push Not at h136
      have hu_ub : u < (1034 : ℝ) / 1000 := by dsimp [u]; linarith
      have hsin_ub : Real.sin u ≤ (1034 : ℝ) / 1000 := (Real.sin_le hu0.le).trans hu_ub.le
      have hcos_lb : (46 : ℝ) / 100 ≤ Real.cos u := by
        have hc2 := one_sub_sq_div_two_le_cos u
        have hu2 : u ^ 2 < (1034 / 1000 : ℝ) ^ 2 := by nlinarith
        linarith
      have hp_ub : besselSextic x ≤ 600000 := by
        unfold besselSextic
        let s : ℝ := x ^ 2
        have hs_lo : (12566 / 1000 : ℝ) ^ 2 ≤ s := by dsimp [s]; nlinarith
        have hs_hi : s < (136 / 10 : ℝ) ^ 2 := by dsimp [s]; nlinarith
        let d : ℝ := s - (12566 / 1000 : ℝ) ^ 2
        have hd0 : 0 ≤ d := by dsimp [d]; linarith
        have hrew : -x ^ 6 + 210 * x ^ 4 - 4725 * x ^ 2 + 10395 =
            -d ^ 3 - (65928267/250000 : ℝ) * d ^ 2 - (825407963207763/62500000000 : ℝ) * d + (8800602162037491607031/15625000000000000 : ℝ) := by
          dsimp [d, s]; ring
        rw [hrew]
        have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd0 3
        have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
        linarith
      have hq_ub : besselQuintic x ≤ -4000000 := by
        unfold besselQuintic
        let s : ℝ := x ^ 2
        have hx_lo : (12566 : ℝ) / 1000 < x := by linarith
        have hs_lo : (12566 / 1000 : ℝ) ^ 2 < s := by dsimp [s]; nlinarith
        have hquad : (330000 : ℝ) ≤ 21 * (s - 30) ^ 2 - 8505 := by
          have : (127 : ℝ) ^ 2 ≤ (s - 30) ^ 2 := by nlinarith
          linarith
        have hrew : -21 * x ^ 5 + 1260 * x ^ 3 - 10395 * x =
            -x * (21 * (s - 30) ^ 2 - 8505) := by dsimp [s]; ring
        rw [hrew]; nlinarith
      unfold omegaFifteenNum
      rw [hsin, hcos]
      nlinarith

private theorem strictMonoOn_omegaFifteenNum_qTwo (k : ℕ) (hk : 2 ≤ k) :
    StrictMonoOn omegaFifteenNum
      (Set.Icc ((4 * (k : ℝ) + 1) * Real.pi / 2) ((2 * (k : ℝ) + 1) * Real.pi)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    continuous_omegaFifteenNum.continuousOn
    (fun z _ => (hasDerivAt_omegaFifteenNum z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz_ge10 : 10 ≤ z := by nlinarith [hz.1, hk_r, Real.pi_gt_three]
  let u : ℝ := z - (4 * (k : ℝ) + 1) * Real.pi / 2
  have hu0 : 0 < u := by dsimp [u]; linarith [hz.1]
  have hu1 : u < Real.pi / 2 := by dsimp [u]; linarith [hz.2]
  have hz_rew : z = (Real.pi / 2 + u) + k * (2 * Real.pi) := by dsimp [u]; ring
  have hsin : Real.sin z = Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two]
  have hc_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩
  have hs_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hsc := derivSinCoeff_pos_of_ge (by linarith : (6 : ℝ) ≤ z)
  have hcc := derivCosCoeff_pos_of_ge hz_ge10
  rw [hsin, hcos]
  nlinarith

private theorem strictAntiOn_omegaFifteenNum_qFour (k : ℕ) (hk : 2 ≤ k) :
    StrictAntiOn omegaFifteenNum
      (Set.Icc ((4 * (k : ℝ) + 3) * Real.pi / 2) ((2 * (k : ℝ) + 2) * Real.pi)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    continuous_omegaFifteenNum.continuousOn
    (fun z _ => (hasDerivAt_omegaFifteenNum z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz_ge10 : 10 ≤ z := by nlinarith [hz.1, hk_r, Real.pi_gt_three]
  let u : ℝ := z - (4 * (k : ℝ) + 3) * Real.pi / 2
  have hu0 : 0 < u := by dsimp [u]; linarith [hz.1]
  have hu1 : u < Real.pi / 2 := by dsimp [u]; linarith [hz.2]
  have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + k * (2 * Real.pi) := by dsimp [u]; ring
  have hsin : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos : Real.cos z = Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
  have hc_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩
  have hs_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hsc := derivSinCoeff_pos_of_ge (by linarith : (6 : ℝ) ≤ z)
  have hcc := derivCosCoeff_pos_of_ge hz_ge10
  rw [hsin, hcos]
  nlinarith

private theorem omegaFifteenNum_pos_qThree (k : ℕ) (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 * (k : ℝ) + 1) * Real.pi) ((4 * (k : ℝ) + 3) * Real.pi / 2)) :
    0 < omegaFifteenNum x := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi : (314 : ℝ) / 100 < Real.pi := by have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  let u : ℝ := x - (2 * (k : ℝ) + 1) * Real.pi
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx.1]
  have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith [hx.2]
  have hx_rew : x = (u + Real.pi) + k * (2 * Real.pi) := by dsimp [u]; ring
  have hsin : Real.sin x = -Real.sin u := by rw [hx_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hcos : Real.cos x = -Real.cos u := by rw [hx_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hs_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hc_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have hp_neg : 0 < -besselSextic x := neg_pos.mpr (besselSextic_neg_of_ge (by nlinarith [hx.1, hk_r, hpi]))
  have hq_neg : 0 < -besselQuintic x := neg_pos.mpr (besselQuintic_neg_of_ge (by nlinarith [hx.1, hk_r, hpi]))
  have hpos := sin_cos_not_both_zero u hp_neg hq_neg hs_nn hc_nn
  unfold omegaFifteenNum
  rw [hsin, hcos]; linarith

private theorem omegaFifteenNum_neg_qOne (k : ℕ) (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 * (k : ℝ)) * Real.pi) ((4 * (k : ℝ) + 1) * Real.pi / 2)) :
    omegaFifteenNum x < 0 := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi : (314 : ℝ) / 100 < Real.pi := by have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  let u : ℝ := x - (2 * (k : ℝ)) * Real.pi
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx.1]
  have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith [hx.2]
  have hx_rew : x = u + k * (2 * Real.pi) := by dsimp [u]; ring
  have hsin : Real.sin x = Real.sin u := by rw [hx_rew, Real.sin_add_nat_mul_two_pi]
  have hcos : Real.cos x = Real.cos u := by rw [hx_rew, Real.cos_add_nat_mul_two_pi]
  have hs_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hc_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have hp_neg : 0 < -besselSextic x := neg_pos.mpr (besselSextic_neg_of_ge (by nlinarith [hx.1, hk_r, hpi]))
  have hq_neg : 0 < -besselQuintic x := neg_pos.mpr (besselQuintic_neg_of_ge (by nlinarith [hx.1, hk_r, hpi]))
  have hpos := sin_cos_not_both_zero u hp_neg hq_neg hs_nn hc_nn
  unfold omegaFifteenNum
  rw [hsin, hcos]; linarith

theorem strictMonoOn_omegaFifteenNum_second :
    StrictMonoOn omegaFifteenNum (Set.Icc (9 * Real.pi / 2) (5 * Real.pi)) := by
  simpa [ (by norm_num : (4 * (2 : ℝ) + 1) = 9), (by norm_num : (2 * (2 : ℝ) + 1) = 5) ]
    using strictMonoOn_omegaFifteenNum_qTwo 2 (by decide)

theorem strictAntiOn_omegaFifteenNum_third :
    StrictAntiOn omegaFifteenNum (Set.Icc (11 * Real.pi / 2) (6 * Real.pi)) := by
  simpa [ (by norm_num : (4 * (2 : ℝ) + 3) = 11), (by norm_num : (2 * (2 : ℝ) + 2) = 6) ]
    using strictAntiOn_omegaFifteenNum_qFour 2 (by decide)

theorem strictMonoOn_omegaFifteenNum_fourth :
    StrictMonoOn omegaFifteenNum (Set.Icc (13 * Real.pi / 2) (7 * Real.pi)) := by
  simpa [ (by norm_num : (4 * (3 : ℝ) + 1) = 13), (by norm_num : (2 * (3 : ℝ) + 1) = 7) ]
    using strictMonoOn_omegaFifteenNum_qTwo 3 (by decide)

theorem strictAntiOn_omegaFifteenNum_fifth :
    StrictAntiOn omegaFifteenNum (Set.Icc (15 * Real.pi / 2) (8 * Real.pi)) := by
  simpa [ (by norm_num : (4 * (3 : ℝ) + 3) = 15), (by norm_num : (2 * (3 : ℝ) + 2) = 8) ]
    using strictAntiOn_omegaFifteenNum_qFour 3 (by decide)

/-! ## Existence, Uniqueness, and `10⁻¹⁰` Rational Enclosures of `z₁, z₂, z₃, z₄, z₅` -/

private theorem existsUnique_root_of_anti {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfa : 0 < omegaFifteenNum a) (hfb : omegaFifteenNum b < 0)
    (hanti : StrictAntiOn omegaFifteenNum (Set.Icc a b)) :
    ∃! z : ℝ, z ∈ Set.Ioo a b ∧ omegaFifteen z = 0 := by
  have hivt : (0 : ℝ) ∈ omegaFifteenNum '' Set.Icc a b :=
    intermediate_value_Icc' hab.le continuous_omegaFifteenNum.continuousOn ⟨hfb.le, hfa.le⟩
  rcases hivt with ⟨z, hz_mem, hz_zero⟩
  have hz_ne_a : z ≠ a := by rintro rfl; linarith
  have hz_ne_b : z ≠ b := by rintro rfl; linarith
  have hz_ioo : z ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hz_mem.1 hz_ne_a.symm, lt_of_le_of_ne hz_mem.2 hz_ne_b⟩
  have hz_pos : 0 < z := ha.trans hz_ioo.1
  refine ⟨z, ⟨hz_ioo, (omegaFifteen_eq_zero_iff_omegaFifteenNum hz_pos.ne').mpr hz_zero⟩, ?_⟩
  rintro w ⟨hw_ioo, hw_om⟩
  have hw_pos : 0 < w := ha.trans hw_ioo.1
  have hw_zero := (omegaFifteen_eq_zero_iff_omegaFifteenNum hw_pos.ne').mp hw_om
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti (Ioo_subset_Icc_self hw_ioo) (Ioo_subset_Icc_self hz_ioo) hlt; linarith
  · have := hanti (Ioo_subset_Icc_self hz_ioo) (Ioo_subset_Icc_self hw_ioo) hgt; linarith

private theorem existsUnique_root_of_mono {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfa : omegaFifteenNum a < 0) (hfb : 0 < omegaFifteenNum b)
    (hmono : StrictMonoOn omegaFifteenNum (Set.Icc a b)) :
    ∃! z : ℝ, z ∈ Set.Ioo a b ∧ omegaFifteen z = 0 := by
  have hivt : (0 : ℝ) ∈ omegaFifteenNum '' Set.Icc a b :=
    intermediate_value_Icc hab.le continuous_omegaFifteenNum.continuousOn ⟨hfa.le, hfb.le⟩
  rcases hivt with ⟨z, hz_mem, hz_zero⟩
  have hz_ne_a : z ≠ a := by rintro rfl; linarith
  have hz_ne_b : z ≠ b := by rintro rfl; linarith
  have hz_ioo : z ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hz_mem.1 hz_ne_a.symm, lt_of_le_of_ne hz_mem.2 hz_ne_b⟩
  have hz_pos : 0 < z := ha.trans hz_ioo.1
  refine ⟨z, ⟨hz_ioo, (omegaFifteen_eq_zero_iff_omegaFifteenNum hz_pos.ne').mpr hz_zero⟩, ?_⟩
  rintro w ⟨hw_ioo, hw_om⟩
  have hw_pos : 0 < w := ha.trans hw_ioo.1
  have hw_zero := (omegaFifteen_eq_zero_iff_omegaFifteenNum hw_pos.ne').mp hw_om
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono (Ioo_subset_Icc_self hw_ioo) (Ioo_subset_Icc_self hz_ioo) hlt; linarith
  · have := hmono (Ioo_subset_Icc_self hz_ioo) (Ioo_subset_Icc_self hw_ioo) hgt; linarith

theorem existsUnique_firstBesselRoot :
    ∃! z : ℝ, z ∈ Set.Ioo (3 * Real.pi) (7 * Real.pi / 2) ∧ omegaFifteen z = 0 :=
  existsUnique_root_of_anti (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (omegaFifteenNum_pos_Ioc_three_pi (by linarith [Real.pi_pos]) le_rfl)
    (omegaFifteenNum_neg_Icc_second ⟨le_rfl, by linarith [Real.pi_pos]⟩)
    strictAntiOn_omegaFifteenNum_first

/-- First positive root `z₁ ≈ 10.5128354081` of `Ω₁₅(z) = 0`. -/
def firstBesselRoot : ℝ := Classical.choose existsUnique_firstBesselRoot.exists

theorem firstBesselRoot_mem : firstBesselRoot ∈ Set.Ioo (3 * Real.pi) (7 * Real.pi / 2) :=
  (Classical.choose_spec existsUnique_firstBesselRoot.exists).1

theorem omegaFifteen_firstBesselRoot : omegaFifteen firstBesselRoot = 0 :=
  (Classical.choose_spec existsUnique_firstBesselRoot.exists).2

theorem firstBesselRoot_pos : 0 < firstBesselRoot := by linarith [firstBesselRoot_mem.1, Real.pi_pos]

theorem omegaFifteenNum_firstBesselRoot : omegaFifteenNum firstBesselRoot = 0 :=
  (omegaFifteen_eq_zero_iff_omegaFifteenNum firstBesselRoot_pos.ne').mp omegaFifteen_firstBesselRoot

theorem existsUnique_secondBesselRoot :
    ∃! z : ℝ, z ∈ Set.Ioo (9 * Real.pi / 2) (5 * Real.pi) ∧ omegaFifteen z = 0 :=
  existsUnique_root_of_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (omegaFifteenNum_neg_Icc_second ⟨by linarith [Real.pi_pos], le_rfl⟩)
    (by
      have := omegaFifteenNum_pos_qThree 2 (by decide)
        (x := 5 * Real.pi) ⟨by norm_num, by linarith [Real.pi_pos]⟩
      simpa [(by norm_num : (2 * (2 : ℝ) + 1) = 5)] using this)
    strictMonoOn_omegaFifteenNum_second

/-- Second positive root `z₂ ≈ 14.2073924588` of `Ω₁₅(z) = 0`. -/
def secondBesselRoot : ℝ := Classical.choose existsUnique_secondBesselRoot.exists

theorem secondBesselRoot_mem : secondBesselRoot ∈ Set.Ioo (9 * Real.pi / 2) (5 * Real.pi) :=
  (Classical.choose_spec existsUnique_secondBesselRoot.exists).1

theorem omegaFifteen_secondBesselRoot : omegaFifteen secondBesselRoot = 0 :=
  (Classical.choose_spec existsUnique_secondBesselRoot.exists).2

theorem secondBesselRoot_pos : 0 < secondBesselRoot := by linarith [secondBesselRoot_mem.1, Real.pi_pos]

theorem omegaFifteenNum_secondBesselRoot : omegaFifteenNum secondBesselRoot = 0 :=
  (omegaFifteen_eq_zero_iff_omegaFifteenNum secondBesselRoot_pos.ne').mp omegaFifteen_secondBesselRoot

theorem existsUnique_thirdBesselRoot :
    ∃! z : ℝ, z ∈ Set.Ioo (11 * Real.pi / 2) (6 * Real.pi) ∧ omegaFifteen z = 0 :=
  existsUnique_root_of_anti (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by
      have := omegaFifteenNum_pos_qThree 2 (by decide)
        (x := 11 * Real.pi / 2) ⟨by linarith [Real.pi_pos], by norm_num⟩
      simpa [(by norm_num : (4 * (2 : ℝ) + 3) = 11)] using this)
    (by
      have := omegaFifteenNum_neg_qOne 3 (by decide)
        (x := 6 * Real.pi) ⟨by norm_num, by linarith [Real.pi_pos]⟩
      simpa [(by norm_num : (2 * (3 : ℝ)) = 6)] using this)
    strictAntiOn_omegaFifteenNum_third

/-- Third positive root `z₃ ≈ 17.6479748702` of `Ω₁₅(z) = 0`. -/
def thirdBesselRoot : ℝ := Classical.choose existsUnique_thirdBesselRoot.exists

theorem thirdBesselRoot_mem : thirdBesselRoot ∈ Set.Ioo (11 * Real.pi / 2) (6 * Real.pi) :=
  (Classical.choose_spec existsUnique_thirdBesselRoot.exists).1

theorem omegaFifteen_thirdBesselRoot : omegaFifteen thirdBesselRoot = 0 :=
  (Classical.choose_spec existsUnique_thirdBesselRoot.exists).2

theorem thirdBesselRoot_pos : 0 < thirdBesselRoot := by linarith [thirdBesselRoot_mem.1, Real.pi_pos]

theorem omegaFifteenNum_thirdBesselRoot : omegaFifteenNum thirdBesselRoot = 0 :=
  (omegaFifteen_eq_zero_iff_omegaFifteenNum thirdBesselRoot_pos.ne').mp omegaFifteen_thirdBesselRoot

theorem existsUnique_fourthBesselRoot :
    ∃! z : ℝ, z ∈ Set.Ioo (13 * Real.pi / 2) (7 * Real.pi) ∧ omegaFifteen z = 0 :=
  existsUnique_root_of_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by
      have := omegaFifteenNum_neg_qOne 3 (by decide)
        (x := 13 * Real.pi / 2) ⟨by linarith [Real.pi_pos], by norm_num⟩
      simpa [(by norm_num : (4 * (3 : ℝ) + 1) = 13)] using this)
    (by
      have := omegaFifteenNum_pos_qThree 3 (by decide)
        (x := 7 * Real.pi) ⟨by norm_num, by linarith [Real.pi_pos]⟩
      simpa [(by norm_num : (2 * (3 : ℝ) + 1) = 7)] using this)
    strictMonoOn_omegaFifteenNum_fourth

/-- Fourth positive root `z₄ ≈ 20.9834630689` of `Ω₁₅(z) = 0`. -/
def fourthBesselRoot : ℝ := Classical.choose existsUnique_fourthBesselRoot.exists

theorem fourthBesselRoot_mem : fourthBesselRoot ∈ Set.Ioo (13 * Real.pi / 2) (7 * Real.pi) :=
  (Classical.choose_spec existsUnique_fourthBesselRoot.exists).1

theorem omegaFifteen_fourthBesselRoot : omegaFifteen fourthBesselRoot = 0 :=
  (Classical.choose_spec existsUnique_fourthBesselRoot.exists).2

theorem fourthBesselRoot_pos : 0 < fourthBesselRoot := by linarith [fourthBesselRoot_mem.1, Real.pi_pos]

theorem omegaFifteenNum_fourthBesselRoot : omegaFifteenNum fourthBesselRoot = 0 :=
  (omegaFifteen_eq_zero_iff_omegaFifteenNum fourthBesselRoot_pos.ne').mp omegaFifteen_fourthBesselRoot

theorem existsUnique_fifthBesselRoot :
    ∃! z : ℝ, z ∈ Set.Ioo (15 * Real.pi / 2) (8 * Real.pi) ∧ omegaFifteen z = 0 :=
  existsUnique_root_of_anti (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by
      have := omegaFifteenNum_pos_qThree 3 (by decide)
        (x := 15 * Real.pi / 2) ⟨by linarith [Real.pi_pos], by norm_num⟩
      simpa [(by norm_num : (4 * (3 : ℝ) + 3) = 15)] using this)
    (by
      have := omegaFifteenNum_neg_qOne 4 (by decide)
        (x := 8 * Real.pi) ⟨by norm_num, by linarith [Real.pi_pos]⟩
      simpa [(by norm_num : (2 * (4 : ℝ)) = 8)] using this)
    strictAntiOn_omegaFifteenNum_fifth

/-- Fifth positive root `z₅ ≈ 24.2627680424` of `Ω₁₅(z) = 0`. -/
def fifthBesselRoot : ℝ := Classical.choose existsUnique_fifthBesselRoot.exists

theorem fifthBesselRoot_mem : fifthBesselRoot ∈ Set.Ioo (15 * Real.pi / 2) (8 * Real.pi) :=
  (Classical.choose_spec existsUnique_fifthBesselRoot.exists).1

theorem omegaFifteen_fifthBesselRoot : omegaFifteen fifthBesselRoot = 0 :=
  (Classical.choose_spec existsUnique_fifthBesselRoot.exists).2

theorem fifthBesselRoot_pos : 0 < fifthBesselRoot := by linarith [fifthBesselRoot_mem.1, Real.pi_pos]

theorem omegaFifteenNum_fifthBesselRoot : omegaFifteenNum fifthBesselRoot = 0 :=
  (omegaFifteen_eq_zero_iff_omegaFifteenNum fifthBesselRoot_pos.ne').mp omegaFifteen_fifthBesselRoot

theorem firstBesselRoot_gt : (105128354080 : ℝ) / 10 ^ 10 < firstBesselRoot := by
  let z : ℝ := (105128354080 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (3 * Real.pi) (7 * Real.pi / 2) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := 7 * Real.pi / 2 - z
  let u_a : ℝ := (120684719891 : ℝ) / 250000000000
  have hua_pos : 0 < u_a := by dsimp [u_a]; norm_num
  have hua_le : u_a ≤ u := by dsimp [u_a, u, z]; linarith
  have hu_le_half : u ≤ Real.pi / 2 := by dsimp [u, z]; linarith
  have hz_rew : z = (Real.pi / 2 - u + Real.pi) + (1 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; push_cast; ring
  have hsin_eq : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcos_eq : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hsin_mono : Real.sin u_a ≤ Real.sin u :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le_half hua_le
  have hcos_anti : Real.cos u ≤ Real.cos u_a :=
    Real.cos_le_cos_of_nonneg_of_le_pi hua_pos.le (by linarith [Real.pi_pos]) hua_le
  have hp_pos : 0 < besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : 0 < omegaFifteenNum z := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) ≤ (-besselQuintic z) * Real.sin u :=
      mul_le_mul_of_nonneg_left ((sin_ge_degFifteen hua_pos.le).trans hsin_mono) hq_neg.le
    have h2 : besselSextic z * Real.cos u ≤ besselSextic z * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans (cos_le_degSixteen u_a)) hp_pos.le
    have hnum : (0 : ℝ) < (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) - besselSextic z * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) := by
      unfold besselSextic besselQuintic; dsimp [z, u_a]; norm_num
    have hrew : besselSextic z * -Real.cos u + besselQuintic z * -Real.sin u =
        (-besselQuintic z) * Real.sin u - besselSextic z * Real.cos u := by ring
    rw [hrew]; exact lt_of_lt_of_le hnum (sub_le_sub h1 h2)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change firstBesselRoot = z at heq; rw [← heq] at hgz; linarith [omegaFifteenNum_firstBesselRoot]
  · have := strictAntiOn_omegaFifteenNum_first (Ioo_subset_Icc_self firstBesselRoot_mem) hz_mem hlt
    linarith [omegaFifteenNum_firstBesselRoot]
theorem firstBesselRoot_lt : firstBesselRoot < (105128354081 : ℝ) / 10 ^ 10 := by
  let z : ℝ := (105128354081 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (3 * Real.pi) (7 * Real.pi / 2) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := 7 * Real.pi / 2 - z
  let u_b : ℝ := (96547775893 : ℝ) / 200000000000
  have hu_pos : 0 < u := by dsimp [u, z]; linarith
  have hu_le : u ≤ u_b := by dsimp [u_b, u, z]; linarith
  have hub_le_half : u_b ≤ Real.pi / 2 := by dsimp [u_b]; linarith
  have hz_rew : z = (Real.pi / 2 - u + Real.pi) + (1 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; push_cast; ring
  have hsin_eq : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcos_eq : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hsin_mono : Real.sin u ≤ Real.sin u_b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hub_le_half hu_le
  have hcos_anti : Real.cos u_b ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (hub_le_half.trans (by linarith [Real.pi_pos])) hu_le
  have hp_pos : 0 < besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : omegaFifteenNum z < 0 := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselQuintic z) * Real.sin u ≤ (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans (sin_le_degThirteen (hu_pos.le.trans hu_le))) hq_neg.le
    have h2 : besselSextic z * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) ≤ besselSextic z * Real.cos u :=
      mul_le_mul_of_nonneg_left ((cos_ge_degFourteen u_b).trans hcos_anti) hp_pos.le
    have hnum : (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) - besselSextic z * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) < (0 : ℝ) := by
      unfold besselSextic besselQuintic; dsimp [z, u_b]; norm_num
    have hrew : besselSextic z * -Real.cos u + besselQuintic z * -Real.sin u =
        (-besselQuintic z) * Real.sin u - besselSextic z * Real.cos u := by ring
    rw [hrew]; exact lt_of_le_of_lt (sub_le_sub h1 h2) hnum
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = firstBesselRoot at heq; rw [heq] at hgz; linarith [omegaFifteenNum_firstBesselRoot]
  · have := strictAntiOn_omegaFifteenNum_first hz_mem (Ioo_subset_Icc_self firstBesselRoot_mem) hlt
    linarith [omegaFifteenNum_firstBesselRoot]
theorem secondBesselRoot_gt : (142073924588 : ℝ) / 10 ^ 10 < secondBesselRoot := by
  let z : ℝ := (142073924588 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (9 * Real.pi / 2) (5 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 9 * Real.pi / 2
  let u_b : ℝ := (35112758823 : ℝ) / 500000000000
  have hu_pos : 0 < u := by dsimp [u, z]; linarith
  have hu_le : u ≤ u_b := by dsimp [u_b, u, z]; linarith
  have hub_le_half : u_b ≤ Real.pi / 2 := by dsimp [u_b]; linarith
  have hz_rew : z = (Real.pi / 2 + u) + (2 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two]
  have hsin_mono : Real.sin u ≤ Real.sin u_b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hub_le_half hu_le
  have hcos_anti : Real.cos u_b ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (hub_le_half.trans (by linarith [Real.pi_pos])) hu_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : omegaFifteenNum z < 0 := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselQuintic z) * Real.sin u ≤ (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans (sin_le_degThirteen (hu_pos.le.trans hu_le))) hq_neg.le
    have h2 : (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) ≤ (-besselSextic z) * Real.cos u :=
      mul_le_mul_of_nonneg_left ((cos_ge_degFourteen u_b).trans hcos_anti) hp_neg.le
    have hnum : (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) - (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) < (0 : ℝ) := by
      unfold besselSextic besselQuintic; dsimp [z, u_b]; norm_num
    have hrew : besselSextic z * Real.cos u + besselQuintic z * -Real.sin u =
        (-besselQuintic z) * Real.sin u - (-besselSextic z) * Real.cos u := by ring
    rw [hrew]; exact lt_of_le_of_lt (sub_le_sub h1 h2) hnum
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change secondBesselRoot = z at heq; rw [← heq] at hgz; linarith [omegaFifteenNum_secondBesselRoot]
  · have := strictMonoOn_omegaFifteenNum_second (Ioo_subset_Icc_self secondBesselRoot_mem) hz_mem hlt
    linarith [omegaFifteenNum_secondBesselRoot]
theorem secondBesselRoot_lt : secondBesselRoot < (142073924589 : ℝ) / 10 ^ 10 := by
  let z : ℝ := (142073924589 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (9 * Real.pi / 2) (5 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 9 * Real.pi / 2
  let u_a : ℝ := (14045103549 : ℝ) / 200000000000
  have hua_pos : 0 < u_a := by dsimp [u_a]; norm_num
  have hua_le : u_a ≤ u := by dsimp [u_a, u, z]; linarith
  have hu_le_half : u ≤ Real.pi / 2 := by dsimp [u, z]; linarith
  have hz_rew : z = (Real.pi / 2 + u) + (2 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two]
  have hsin_mono : Real.sin u_a ≤ Real.sin u :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le_half hua_le
  have hcos_anti : Real.cos u ≤ Real.cos u_a :=
    Real.cos_le_cos_of_nonneg_of_le_pi hua_pos.le (by linarith [Real.pi_pos]) hua_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : 0 < omegaFifteenNum z := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) ≤ (-besselQuintic z) * Real.sin u :=
      mul_le_mul_of_nonneg_left ((sin_ge_degFifteen hua_pos.le).trans hsin_mono) hq_neg.le
    have h2 : (-besselSextic z) * Real.cos u ≤ (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans (cos_le_degSixteen u_a)) hp_neg.le
    have hnum : (0 : ℝ) < (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) - (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) := by
      unfold besselSextic besselQuintic; dsimp [z, u_a]; norm_num
    have hrew : besselSextic z * Real.cos u + besselQuintic z * -Real.sin u =
        (-besselQuintic z) * Real.sin u - (-besselSextic z) * Real.cos u := by ring
    rw [hrew]; exact lt_of_lt_of_le hnum (sub_le_sub h1 h2)
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = secondBesselRoot at heq; rw [heq] at hgz; linarith [omegaFifteenNum_secondBesselRoot]
  · have := strictMonoOn_omegaFifteenNum_second hz_mem (Ioo_subset_Icc_self secondBesselRoot_mem) hlt
    linarith [omegaFifteenNum_secondBesselRoot]
theorem thirdBesselRoot_gt : (176479748701 : ℝ) / 10 ^ 10 < thirdBesselRoot := by
  let z : ℝ := (176479748701 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (11 * Real.pi / 2) (6 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 11 * Real.pi / 2
  let u_b : ℝ := (369215275357 : ℝ) / 1000000000000
  have hu_pos : 0 < u := by dsimp [u, z]; linarith
  have hu_le : u ≤ u_b := by dsimp [u_b, u, z]; linarith
  have hub_le_half : u_b ≤ Real.pi / 2 := by dsimp [u_b]; linarith
  have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + (2 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
  have hsin_mono : Real.sin u ≤ Real.sin u_b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hub_le_half hu_le
  have hcos_anti : Real.cos u_b ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (hub_le_half.trans (by linarith [Real.pi_pos])) hu_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : 0 < omegaFifteenNum z := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) ≤ (-besselSextic z) * Real.cos u :=
      mul_le_mul_of_nonneg_left ((cos_ge_degFourteen u_b).trans hcos_anti) hp_neg.le
    have h2 : (-besselQuintic z) * Real.sin u ≤ (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans (sin_le_degThirteen (hu_pos.le.trans hu_le))) hq_neg.le
    have hnum : (0 : ℝ) < (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) - (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) := by
      unfold besselSextic besselQuintic; dsimp [z, u_b]; norm_num
    have hrew : besselSextic z * -Real.cos u + besselQuintic z * Real.sin u =
        (-besselSextic z) * Real.cos u - (-besselQuintic z) * Real.sin u := by ring
    rw [hrew]; exact lt_of_lt_of_le hnum (sub_le_sub h1 h2)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change thirdBesselRoot = z at heq; rw [← heq] at hgz; linarith [omegaFifteenNum_thirdBesselRoot]
  · have := strictAntiOn_omegaFifteenNum_third (Ioo_subset_Icc_self thirdBesselRoot_mem) hz_mem hlt
    linarith [omegaFifteenNum_thirdBesselRoot]
theorem thirdBesselRoot_lt : thirdBesselRoot < (176479748702 : ℝ) / 10 ^ 10 := by
  let z : ℝ := (176479748702 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (11 * Real.pi / 2) (6 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 11 * Real.pi / 2
  let u_a : ℝ := (5768988679 : ℝ) / 15625000000
  have hua_pos : 0 < u_a := by dsimp [u_a]; norm_num
  have hua_le : u_a ≤ u := by dsimp [u_a, u, z]; linarith
  have hu_le_half : u ≤ Real.pi / 2 := by dsimp [u, z]; linarith
  have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + (2 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
  have hsin_mono : Real.sin u_a ≤ Real.sin u :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le_half hua_le
  have hcos_anti : Real.cos u ≤ Real.cos u_a :=
    Real.cos_le_cos_of_nonneg_of_le_pi hua_pos.le (by linarith [Real.pi_pos]) hua_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : omegaFifteenNum z < 0 := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselSextic z) * Real.cos u ≤ (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans (cos_le_degSixteen u_a)) hp_neg.le
    have h2 : (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) ≤ (-besselQuintic z) * Real.sin u :=
      mul_le_mul_of_nonneg_left ((sin_ge_degFifteen hua_pos.le).trans hsin_mono) hq_neg.le
    have hnum : (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) - (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) < (0 : ℝ) := by
      unfold besselSextic besselQuintic; dsimp [z, u_a]; norm_num
    have hrew : besselSextic z * -Real.cos u + besselQuintic z * Real.sin u =
        (-besselSextic z) * Real.cos u - (-besselQuintic z) * Real.sin u := by ring
    rw [hrew]; exact lt_of_le_of_lt (sub_le_sub h1 h2) hnum
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = thirdBesselRoot at heq; rw [heq] at hgz; linarith [omegaFifteenNum_thirdBesselRoot]
  · have := strictAntiOn_omegaFifteenNum_third hz_mem (Ioo_subset_Icc_self thirdBesselRoot_mem) hlt
    linarith [omegaFifteenNum_thirdBesselRoot]
theorem fourthBesselRoot_gt : (209834630689 : ℝ) / 10 ^ 10 < fourthBesselRoot := by
  let z : ℝ := (209834630689 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (13 * Real.pi / 2) (7 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 13 * Real.pi / 2
  let u_b : ℝ := (563110820567 : ℝ) / 1000000000000
  have hu_pos : 0 < u := by dsimp [u, z]; linarith
  have hu_le : u ≤ u_b := by dsimp [u_b, u, z]; linarith
  have hub_le_half : u_b ≤ Real.pi / 2 := by dsimp [u_b]; linarith
  have hz_rew : z = (Real.pi / 2 + u) + (3 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two]
  have hsin_mono : Real.sin u ≤ Real.sin u_b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hub_le_half hu_le
  have hcos_anti : Real.cos u_b ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (hub_le_half.trans (by linarith [Real.pi_pos])) hu_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : omegaFifteenNum z < 0 := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselQuintic z) * Real.sin u ≤ (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans (sin_le_degThirteen (hu_pos.le.trans hu_le))) hq_neg.le
    have h2 : (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) ≤ (-besselSextic z) * Real.cos u :=
      mul_le_mul_of_nonneg_left ((cos_ge_degFourteen u_b).trans hcos_anti) hp_neg.le
    have hnum : (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) - (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) < (0 : ℝ) := by
      unfold besselSextic besselQuintic; dsimp [z, u_b]; norm_num
    have hrew : besselSextic z * Real.cos u + besselQuintic z * -Real.sin u =
        (-besselQuintic z) * Real.sin u - (-besselSextic z) * Real.cos u := by ring
    rw [hrew]; exact lt_of_le_of_lt (sub_le_sub h1 h2) hnum
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change fourthBesselRoot = z at heq; rw [← heq] at hgz; linarith [omegaFifteenNum_fourthBesselRoot]
  · have := strictMonoOn_omegaFifteenNum_fourth (Ioo_subset_Icc_self fourthBesselRoot_mem) hz_mem hlt
    linarith [omegaFifteenNum_fourthBesselRoot]
theorem fourthBesselRoot_lt : fourthBesselRoot < (209834630690 : ℝ) / 10 ^ 10 := by
  let z : ℝ := (209834630690 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (13 * Real.pi / 2) (7 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 13 * Real.pi / 2
  let u_a : ℝ := (281555410333 : ℝ) / 500000000000
  have hua_pos : 0 < u_a := by dsimp [u_a]; norm_num
  have hua_le : u_a ≤ u := by dsimp [u_a, u, z]; linarith
  have hu_le_half : u ≤ Real.pi / 2 := by dsimp [u, z]; linarith
  have hz_rew : z = (Real.pi / 2 + u) + (3 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = -Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two]
  have hsin_mono : Real.sin u_a ≤ Real.sin u :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le_half hua_le
  have hcos_anti : Real.cos u ≤ Real.cos u_a :=
    Real.cos_le_cos_of_nonneg_of_le_pi hua_pos.le (by linarith [Real.pi_pos]) hua_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : 0 < omegaFifteenNum z := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) ≤ (-besselQuintic z) * Real.sin u :=
      mul_le_mul_of_nonneg_left ((sin_ge_degFifteen hua_pos.le).trans hsin_mono) hq_neg.le
    have h2 : (-besselSextic z) * Real.cos u ≤ (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans (cos_le_degSixteen u_a)) hp_neg.le
    have hnum : (0 : ℝ) < (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) - (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) := by
      unfold besselSextic besselQuintic; dsimp [z, u_a]; norm_num
    have hrew : besselSextic z * Real.cos u + besselQuintic z * -Real.sin u =
        (-besselQuintic z) * Real.sin u - (-besselSextic z) * Real.cos u := by ring
    rw [hrew]; exact lt_of_lt_of_le hnum (sub_le_sub h1 h2)
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = fourthBesselRoot at heq; rw [heq] at hgz; linarith [omegaFifteenNum_fourthBesselRoot]
  · have := strictMonoOn_omegaFifteenNum_fourth hz_mem (Ioo_subset_Icc_self fourthBesselRoot_mem) hlt
    linarith [omegaFifteenNum_fourthBesselRoot]
theorem fifthBesselRoot_gt : (242627680423 : ℝ) / 10 ^ 10 < fifthBesselRoot := by
  let z : ℝ := (242627680423 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (15 * Real.pi / 2) (8 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 15 * Real.pi / 2
  let u_b : ℝ := (700823140377 : ℝ) / 1000000000000
  have hu_pos : 0 < u := by dsimp [u, z]; linarith
  have hu_le : u ≤ u_b := by dsimp [u_b, u, z]; linarith
  have hub_le_half : u_b ≤ Real.pi / 2 := by dsimp [u_b]; linarith
  have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + (3 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
  have hsin_mono : Real.sin u ≤ Real.sin u_b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hub_le_half hu_le
  have hcos_anti : Real.cos u_b ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le (hub_le_half.trans (by linarith [Real.pi_pos])) hu_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : 0 < omegaFifteenNum z := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) ≤ (-besselSextic z) * Real.cos u :=
      mul_le_mul_of_nonneg_left ((cos_ge_degFourteen u_b).trans hcos_anti) hp_neg.le
    have h2 : (-besselQuintic z) * Real.sin u ≤ (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans (sin_le_degThirteen (hu_pos.le.trans hu_le))) hq_neg.le
    have hnum : (0 : ℝ) < (-besselSextic z) * (1 - u_b ^ 2 / 2 + u_b ^ 4 / 24 - u_b ^ 6 / 720 + u_b ^ 8 / 40320 - u_b ^ 10 / 3628800 + u_b ^ 12 / 479001600 - u_b ^ 14 / 87178291200) - (-besselQuintic z) * (u_b - u_b ^ 3 / 6 + u_b ^ 5 / 120 - u_b ^ 7 / 5040 + u_b ^ 9 / 362880 - u_b ^ 11 / 39916800 + u_b ^ 13 / 6227020800) := by
      unfold besselSextic besselQuintic; dsimp [z, u_b]; norm_num
    have hrew : besselSextic z * -Real.cos u + besselQuintic z * Real.sin u =
        (-besselSextic z) * Real.cos u - (-besselQuintic z) * Real.sin u := by ring
    rw [hrew]; exact lt_of_lt_of_le hnum (sub_le_sub h1 h2)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change fifthBesselRoot = z at heq; rw [← heq] at hgz; linarith [omegaFifteenNum_fifthBesselRoot]
  · have := strictAntiOn_omegaFifteenNum_fifth (Ioo_subset_Icc_self fifthBesselRoot_mem) hz_mem hlt
    linarith [omegaFifteenNum_fifthBesselRoot]
theorem fifthBesselRoot_lt : fifthBesselRoot < (242627680424 : ℝ) / 10 ^ 10 := by
  let z : ℝ := (242627680424 : ℝ) / 10 ^ 10
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (15 * Real.pi / 2) (8 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let u : ℝ := z - 15 * Real.pi / 2
  let u_a : ℝ := (175205785119 : ℝ) / 250000000000
  have hua_pos : 0 < u_a := by dsimp [u_a]; norm_num
  have hua_le : u_a ≤ u := by dsimp [u_a, u, z]; linarith
  have hu_le_half : u ≤ Real.pi / 2 := by dsimp [u, z]; linarith
  have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + (3 : ℕ) * (2 * Real.pi) := by
    dsimp [u]; ring
  have hsin_eq : Real.sin z = -Real.cos u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, add_comm (Real.pi / 2) u, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos z = Real.sin u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
  have hsin_mono : Real.sin u_a ≤ Real.sin u :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le_half hua_le
  have hcos_anti : Real.cos u ≤ Real.cos u_a :=
    Real.cos_le_cos_of_nonneg_of_le_pi hua_pos.le (by linarith [Real.pi_pos]) hua_le
  have hp_neg : 0 < -besselSextic z := by unfold besselSextic; dsimp [z]; norm_num
  have hq_neg : 0 < -besselQuintic z := by unfold besselQuintic; dsimp [z]; norm_num
  have hgz : omegaFifteenNum z < 0 := by
    unfold omegaFifteenNum
    rw [hsin_eq, hcos_eq]
    have h1 : (-besselSextic z) * Real.cos u ≤ (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans (cos_le_degSixteen u_a)) hp_neg.le
    have h2 : (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) ≤ (-besselQuintic z) * Real.sin u :=
      mul_le_mul_of_nonneg_left ((sin_ge_degFifteen hua_pos.le).trans hsin_mono) hq_neg.le
    have hnum : (-besselSextic z) * (1 - u_a ^ 2 / 2 + u_a ^ 4 / 24 - u_a ^ 6 / 720 + u_a ^ 8 / 40320 - u_a ^ 10 / 3628800 + u_a ^ 12 / 479001600 - u_a ^ 14 / 87178291200 + u_a ^ 16 / 20922789888000) - (-besselQuintic z) * (u_a - u_a ^ 3 / 6 + u_a ^ 5 / 120 - u_a ^ 7 / 5040 + u_a ^ 9 / 362880 - u_a ^ 11 / 39916800 + u_a ^ 13 / 6227020800 - u_a ^ 15 / 1307674368000) < (0 : ℝ) := by
      unfold besselSextic besselQuintic; dsimp [z, u_a]; norm_num
    have hrew : besselSextic z * -Real.cos u + besselQuintic z * Real.sin u =
        (-besselSextic z) * Real.cos u - (-besselQuintic z) * Real.sin u := by ring
    rw [hrew]; exact lt_of_le_of_lt (sub_le_sub h1 h2) hnum
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = fifthBesselRoot at heq; rw [heq] at hgz; linarith [omegaFifteenNum_fifthBesselRoot]
  · have := strictAntiOn_omegaFifteenNum_fifth hz_mem (Ioo_subset_Icc_self fifthBesselRoot_mem) hlt
    linarith [omegaFifteenNum_fifthBesselRoot]


theorem firstBesselRoot_lt_secondBesselRoot : firstBesselRoot < secondBesselRoot := by
  linarith [firstBesselRoot_mem.2, secondBesselRoot_mem.1, Real.pi_pos]

theorem secondBesselRoot_lt_thirdBesselRoot : secondBesselRoot < thirdBesselRoot := by
  linarith [secondBesselRoot_mem.2, thirdBesselRoot_mem.1, Real.pi_pos]

theorem thirdBesselRoot_lt_fourthBesselRoot : thirdBesselRoot < fourthBesselRoot := by
  linarith [thirdBesselRoot_mem.2, fourthBesselRoot_mem.1, Real.pi_pos]

theorem fourthBesselRoot_lt_fifthBesselRoot : fourthBesselRoot < fifthBesselRoot := by
  linarith [fourthBesselRoot_mem.2, fifthBesselRoot_mem.1, Real.pi_pos]

theorem firstBesselRoot_lt_fifthBesselRoot : firstBesselRoot < fifthBesselRoot :=
  (firstBesselRoot_lt_secondBesselRoot.trans secondBesselRoot_lt_thirdBesselRoot).trans
    (thirdBesselRoot_lt_fourthBesselRoot.trans fourthBesselRoot_lt_fifthBesselRoot)

theorem secondBesselRoot_lt_fifthBesselRoot : secondBesselRoot < fifthBesselRoot :=
  secondBesselRoot_lt_thirdBesselRoot.trans
    (thirdBesselRoot_lt_fourthBesselRoot.trans fourthBesselRoot_lt_fifthBesselRoot)

/-! ## Complete Sign Table of `Ω₁₅` on `[0, 26]` -/

private theorem omegaFifteen_pos_of_num_pos {x : ℝ} (hx : 0 < x) (h : 0 < omegaFifteenNum x) :
    0 < omegaFifteen x := by
  rw [omegaFifteen_eq_omegaFifteenNum hx.ne']
  exact div_pos (by linarith) (pow_pos hx 13)

private theorem omegaFifteen_neg_of_num_neg {x : ℝ} (hx : 0 < x) (h : omegaFifteenNum x < 0) :
    omegaFifteen x < 0 := by
  rw [omegaFifteen_eq_omegaFifteenNum hx.ne']
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hx 13)

theorem omegaFifteen_pos_of_lt_first {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < firstBesselRoot) :
    0 < omegaFifteen x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp [omegaFifteen]
  · by_cases h3pi : x ≤ 3 * Real.pi
    · exact omegaFifteen_pos_of_le_three_pi hx0 h3pi
    · push Not at h3pi
      refine omegaFifteen_pos_of_num_pos hpos ?_
      have := strictAntiOn_omegaFifteenNum_first
        ⟨h3pi.le, hx1.le.trans firstBesselRoot_mem.2.le⟩
        (Ioo_subset_Icc_self firstBesselRoot_mem) hx1
      linarith [omegaFifteenNum_firstBesselRoot]

theorem omegaFifteen_nonpos_Icc_first_second {x : ℝ}
    (hx0 : firstBesselRoot ≤ x) (hx1 : x ≤ secondBesselRoot) :
    omegaFifteen x ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hgt
  · exact omegaFifteen_firstBesselRoot.le
  · rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact omegaFifteen_secondBesselRoot.le
    · have hx_pos : 0 < x := firstBesselRoot_pos.trans hgt
      refine (omegaFifteen_neg_of_num_neg hx_pos ?_).le
      by_cases h7pi : x ≤ 7 * Real.pi / 2
      · have := strictAntiOn_omegaFifteenNum_first
          (Ioo_subset_Icc_self firstBesselRoot_mem) ⟨firstBesselRoot_mem.1.le.trans hgt.le, h7pi⟩ hgt
        linarith [omegaFifteenNum_firstBesselRoot]
      · push Not at h7pi
        by_cases h9pi : x ≤ 9 * Real.pi / 2
        · exact omegaFifteenNum_neg_Icc_second ⟨h7pi.le, h9pi⟩
        · push Not at h9pi
          have := strictMonoOn_omegaFifteenNum_second
            ⟨h9pi.le, hlt.le.trans secondBesselRoot_mem.2.le⟩
            (Ioo_subset_Icc_self secondBesselRoot_mem) hlt
          linarith [omegaFifteenNum_secondBesselRoot]

theorem omegaFifteen_nonneg_Icc_second_third {x : ℝ}
    (hx0 : secondBesselRoot ≤ x) (hx1 : x ≤ thirdBesselRoot) :
    0 ≤ omegaFifteen x := by
  rcases eq_or_lt_of_le hx0 with rfl | hgt
  · exact omegaFifteen_secondBesselRoot.ge
  · rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact omegaFifteen_thirdBesselRoot.ge
    · have hx_pos : 0 < x := secondBesselRoot_pos.trans hgt
      refine (omegaFifteen_pos_of_num_pos hx_pos ?_).le
      by_cases h5pi : x ≤ 5 * Real.pi
      · have := strictMonoOn_omegaFifteenNum_second
          (Ioo_subset_Icc_self secondBesselRoot_mem) ⟨secondBesselRoot_mem.1.le.trans hgt.le, h5pi⟩ hgt
        linarith [omegaFifteenNum_secondBesselRoot]
      · push Not at h5pi
        by_cases h11pi : x ≤ 11 * Real.pi / 2
        · have := omegaFifteenNum_pos_qThree 2 (by decide) (x := x)
            ⟨by push_cast; linarith, by push_cast; linarith⟩
          exact this
        · push Not at h11pi
          have := strictAntiOn_omegaFifteenNum_third
            ⟨h11pi.le, hlt.le.trans thirdBesselRoot_mem.2.le⟩
            (Ioo_subset_Icc_self thirdBesselRoot_mem) hlt
          linarith [omegaFifteenNum_thirdBesselRoot]

theorem omegaFifteen_nonpos_Icc_third_fourth {x : ℝ}
    (hx0 : thirdBesselRoot ≤ x) (hx1 : x ≤ fourthBesselRoot) :
    omegaFifteen x ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hgt
  · exact omegaFifteen_thirdBesselRoot.le
  · rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact omegaFifteen_fourthBesselRoot.le
    · have hx_pos : 0 < x := thirdBesselRoot_pos.trans hgt
      refine (omegaFifteen_neg_of_num_neg hx_pos ?_).le
      by_cases h6pi : x ≤ 6 * Real.pi
      · have := strictAntiOn_omegaFifteenNum_third
          (Ioo_subset_Icc_self thirdBesselRoot_mem) ⟨thirdBesselRoot_mem.1.le.trans hgt.le, h6pi⟩ hgt
        linarith [omegaFifteenNum_thirdBesselRoot]
      · push Not at h6pi
        by_cases h13pi : x ≤ 13 * Real.pi / 2
        · exact omegaFifteenNum_neg_qOne 3 (by decide) ⟨by push_cast; linarith, by push_cast; linarith⟩
        · push Not at h13pi
          have := strictMonoOn_omegaFifteenNum_fourth
            ⟨h13pi.le, hlt.le.trans fourthBesselRoot_mem.2.le⟩
            (Ioo_subset_Icc_self fourthBesselRoot_mem) hlt
          linarith [omegaFifteenNum_fourthBesselRoot]

theorem omegaFifteen_nonneg_Icc_fourth_fifth {x : ℝ}
    (hx0 : fourthBesselRoot ≤ x) (hx1 : x ≤ fifthBesselRoot) :
    0 ≤ omegaFifteen x := by
  rcases eq_or_lt_of_le hx0 with rfl | hgt
  · exact omegaFifteen_fourthBesselRoot.ge
  · rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact omegaFifteen_fifthBesselRoot.ge
    · have hx_pos : 0 < x := fourthBesselRoot_pos.trans hgt
      refine (omegaFifteen_pos_of_num_pos hx_pos ?_).le
      by_cases h7pi : x ≤ 7 * Real.pi
      · have := strictMonoOn_omegaFifteenNum_fourth
          (Ioo_subset_Icc_self fourthBesselRoot_mem) ⟨fourthBesselRoot_mem.1.le.trans hgt.le, h7pi⟩ hgt
        linarith [omegaFifteenNum_fourthBesselRoot]
      · push Not at h7pi
        by_cases h15pi : x ≤ 15 * Real.pi / 2
        · exact omegaFifteenNum_pos_qThree 3 (by decide) ⟨by push_cast; linarith, by push_cast; linarith⟩
        · push Not at h15pi
          have := strictAntiOn_omegaFifteenNum_fifth
            ⟨h15pi.le, hlt.le.trans fifthBesselRoot_mem.2.le⟩
            (Ioo_subset_Icc_self fifthBesselRoot_mem) hlt
          linarith [omegaFifteenNum_fifthBesselRoot]

theorem omegaFifteen_nonpos_Icc_fifth_twenty_six {x : ℝ}
    (hx0 : fifthBesselRoot ≤ x) (hx1 : x ≤ 26) :
    omegaFifteen x ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hgt
  · exact omegaFifteen_fifthBesselRoot.le
  · have hx_pos : 0 < x := fifthBesselRoot_pos.trans hgt
    refine (omegaFifteen_neg_of_num_neg hx_pos ?_).le
    by_cases h8pi : x ≤ 8 * Real.pi
    · have := strictAntiOn_omegaFifteenNum_fifth
        (Ioo_subset_Icc_self fifthBesselRoot_mem) ⟨fifthBesselRoot_mem.1.le.trans hgt.le, h8pi⟩ hgt
      linarith [omegaFifteenNum_fifthBesselRoot]
    · push Not at h8pi
      have h17pi : (26 : ℝ) ≤ 17 * Real.pi / 2 := by
        have := Real.pi_gt_d20; norm_num at this ⊢; linarith
      exact omegaFifteenNum_neg_qOne 4 (by decide) ⟨by push_cast; linarith, by push_cast; linarith⟩

/-! ## Exact Algebraic Reduction of `(Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, sinc, cos)` at Roots of `Ω₁₅` -/

theorem omegaThirteen_at_omegaFifteenNum_zero {z : ℝ} (hz : z ≠ 0) (hp6 : besselSextic z ≠ 0)
    (hroot : omegaFifteenNum z = 0) :
    omegaThirteen z = 10395 * Real.cos z / besselSextic z := by
  have hsin : besselSextic z * Real.sin z = -besselQuintic z * Real.cos z := by
    unfold omegaFifteenNum at hroot; linarith
  rw [omegaThirteen_of_ne_zero hz, div_eq_div_iff (pow_ne_zero 11 hz) hp6]
  have hkey :
      ((155925 * z ^ 4 - 4365900 * z ^ 2 + 9823275) * (besselSextic z * Real.sin z) +
        besselSextic z * (-10395 * z ^ 5 + 1091475 * z ^ 3 - 9823275 * z) * Real.cos z) =
      10395 * Real.cos z * z ^ 11 := by
    rw [hsin]
    unfold besselSextic besselQuintic
    ring
  calc ((155925 * z ^ 4 - 4365900 * z ^ 2 + 9823275) * Real.sin z +
        (-10395 * z ^ 5 + 1091475 * z ^ 3 - 9823275 * z) * Real.cos z) * besselSextic z
      = (155925 * z ^ 4 - 4365900 * z ^ 2 + 9823275) * (besselSextic z * Real.sin z) +
          besselSextic z * (-10395 * z ^ 5 + 1091475 * z ^ 3 - 9823275 * z) * Real.cos z := by ring
    _ = 10395 * Real.cos z * z ^ 11 := hkey

theorem cos_sq_at_omegaFifteenNum_zero {z : ℝ} (hroot : omegaFifteenNum z = 0) :
    Real.cos z ^ 2 = besselSextic z ^ 2 / besselRadicand z := by
  have hsin : besselSextic z * Real.sin z = -besselQuintic z * Real.cos z := by
    unfold omegaFifteenNum at hroot; linarith
  have hrad_ne : besselRadicand z ≠ 0 := (besselRadicand_pos z).ne'
  rw [eq_div_iff hrad_ne, ← besselSextic_sq_add_besselQuintic_sq z]
  calc Real.cos z ^ 2 * (besselSextic z ^ 2 + besselQuintic z ^ 2)
      = besselSextic z ^ 2 * Real.cos z ^ 2 + (-besselQuintic z * Real.cos z) ^ 2 := by ring
    _ = besselSextic z ^ 2 * Real.cos z ^ 2 + (besselSextic z * Real.sin z) ^ 2 := by rw [← hsin]
    _ = besselSextic z ^ 2 * (Real.sin z ^ 2 + Real.cos z ^ 2) := by ring
    _ = besselSextic z ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem omegaEleven_at_omegaFifteen_zero {z : ℝ} (hroot : omegaFifteen z = 0) :
    omegaEleven z = omegaThirteen z := by
  have h := omegaEleven_sub_omegaThirteen_eq_omegaFifteen z
  rw [hroot, mul_zero] at h; linarith

theorem omegaNine_at_omegaFifteen_zero {z : ℝ} (hroot : omegaFifteen z = 0) :
    omegaNine z = (1 - z ^ 2 / 99) * omegaThirteen z := by
  have h1 := omegaNine_sub_omegaEleven_eq_omegaThirteen z
  rw [omegaEleven_at_omegaFifteen_zero hroot] at h1
  linarith

theorem omegaSeven_at_omegaFifteen_zero {z : ℝ} (hroot : omegaFifteen z = 0) :
    omegaSeven z = (1 - 2 * z ^ 2 / 77) * omegaThirteen z := by
  have h1 := omegaSeven_sub_omegaNine_eq_omegaEleven z
  rw [omegaEleven_at_omegaFifteen_zero hroot, omegaNine_at_omegaFifteen_zero hroot] at h1
  linarith

theorem omegaFive_at_omegaFifteen_zero {z : ℝ} (hroot : omegaFifteen z = 0) :
    omegaFive z = (1 - 3 * z ^ 2 / 55 + z ^ 4 / 3465) * omegaThirteen z := by
  have h1 := omegaFive_sub_omegaSeven_eq_omegaNine z
  rw [omegaSeven_at_omegaFifteen_zero hroot, omegaNine_at_omegaFifteen_zero hroot] at h1
  linarith

theorem sinc_at_omegaFifteen_zero {z : ℝ} (hroot : omegaFifteen z = 0) :
    Real.sinc z = (1 - 4 * z ^ 2 / 33 + z ^ 4 / 495) * omegaThirteen z := by
  have h1 := sinc_sub_omegaFive_eq_omegaSeven z
  rw [omegaFive_at_omegaFifteen_zero hroot, omegaSeven_at_omegaFifteen_zero hroot] at h1
  linarith

theorem cos_firstBesselRoot :
    Real.cos firstBesselRoot =
      -besselSextic firstBesselRoot / Real.sqrt (besselRadicand firstBesselRoot) := by
  let z := firstBesselRoot
  have hsq := cos_sq_at_omegaFifteenNum_zero omegaFifteenNum_firstBesselRoot
  have hp6_pos : 0 < besselSextic z :=
    besselSextic_pos_on_band (by dsimp [z]; linarith [firstBesselRoot_gt])
      (by dsimp [z]; linarith [firstBesselRoot_lt])
  have hrad_pos := besselRadicand_pos z
  have hcos_neg : Real.cos z < 0 := by
    let u : ℝ := z - 3 * Real.pi
    have hu0 : 0 < u := by dsimp [u, z]; linarith [firstBesselRoot_mem.1]
    have hu1 : u < Real.pi / 2 := by dsimp [u, z]; linarith [firstBesselRoot_mem.2]
    have hz_rew : z = (u + Real.pi) + (1 : ℕ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩]
  have hrhs_sq : (-Real.cos z) ^ 2 = (besselSextic z / Real.sqrt (besselRadicand z)) ^ 2 := by
    rw [neg_sq, hsq, div_pow, Real.sq_sqrt hrad_pos.le]
  have heq := (sq_eq_sq₀ (by linarith) (div_pos hp6_pos (Real.sqrt_pos.mpr hrad_pos)).le).mp hrhs_sq
  rw [neg_div]
  exact neg_eq_iff_eq_neg.mp heq

theorem cos_secondBesselRoot :
    Real.cos secondBesselRoot =
      besselSextic secondBesselRoot / Real.sqrt (besselRadicand secondBesselRoot) := by
  let z := secondBesselRoot
  have hsq := cos_sq_at_omegaFifteenNum_zero omegaFifteenNum_secondBesselRoot
  have hp6_neg : besselSextic z < 0 :=
    besselSextic_neg_of_ge (by dsimp [z]; linarith [secondBesselRoot_gt])
  have hrad_pos := besselRadicand_pos z
  have hcos_neg : Real.cos z < 0 := by
    let u : ℝ := z - 9 * Real.pi / 2
    have hu0 : 0 < u := by dsimp [u, z]; linarith [secondBesselRoot_mem.1]
    have hu1 : u < Real.pi / 2 := by dsimp [u, z]; linarith [secondBesselRoot_mem.2]
    have hz_rew : z = (Real.pi / 2 + u) + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two]
    linarith [Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])]
  have hrhs_sq : (-Real.cos z) ^ 2 = ((-besselSextic z) / Real.sqrt (besselRadicand z)) ^ 2 := by
    rw [neg_sq, hsq, div_pow, neg_sq, Real.sq_sqrt hrad_pos.le]
  have heq := (sq_eq_sq₀ (by linarith) (div_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)).le).mp hrhs_sq
  rw [neg_div] at heq; linarith

theorem cos_thirdBesselRoot :
    Real.cos thirdBesselRoot =
      -besselSextic thirdBesselRoot / Real.sqrt (besselRadicand thirdBesselRoot) := by
  let z := thirdBesselRoot
  have hsq := cos_sq_at_omegaFifteenNum_zero omegaFifteenNum_thirdBesselRoot
  have hp6_neg : besselSextic z < 0 :=
    besselSextic_neg_of_ge (by dsimp [z]; linarith [thirdBesselRoot_gt])
  have hrad_pos := besselRadicand_pos z
  have hcos_pos : 0 < Real.cos z := by
    let u : ℝ := z - 11 * Real.pi / 2
    have hu0 : 0 < u := by dsimp [u, z]; linarith [thirdBesselRoot_mem.1]
    have hu1 : u < Real.pi / 2 := by dsimp [u, z]; linarith [thirdBesselRoot_mem.2]
    have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hrhs_sq : Real.cos z ^ 2 = ((-besselSextic z) / Real.sqrt (besselRadicand z)) ^ 2 := by
    rw [hsq, div_pow, neg_sq, Real.sq_sqrt hrad_pos.le]
  have heq := (sq_eq_sq₀ hcos_pos.le (div_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)).le).mp hrhs_sq
  exact heq

theorem cos_fifthBesselRoot :
    Real.cos fifthBesselRoot =
      -besselSextic fifthBesselRoot / Real.sqrt (besselRadicand fifthBesselRoot) := by
  let z := fifthBesselRoot
  have hsq := cos_sq_at_omegaFifteenNum_zero omegaFifteenNum_fifthBesselRoot
  have hp6_neg : besselSextic z < 0 :=
    besselSextic_neg_of_ge (by dsimp [z]; linarith [fifthBesselRoot_gt])
  have hrad_pos := besselRadicand_pos z
  have hcos_pos : 0 < Real.cos z := by
    let u : ℝ := z - 15 * Real.pi / 2
    have hu0 : 0 < u := by dsimp [u, z]; linarith [fifthBesselRoot_mem.1]
    have hu1 : u < Real.pi / 2 := by dsimp [u, z]; linarith [fifthBesselRoot_mem.2]
    have hz_rew : z = ((Real.pi / 2 + u) + Real.pi) + (3 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, add_comm (Real.pi / 2) u, Real.cos_add_pi_div_two, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hrhs_sq : Real.cos z ^ 2 = ((-besselSextic z) / Real.sqrt (besselRadicand z)) ^ 2 := by
    rw [hsq, div_pow, neg_sq, Real.sq_sqrt hrad_pos.le]
  have heq := (sq_eq_sq₀ hcos_pos.le (div_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)).le).mp hrhs_sq
  exact heq

theorem omegaThirteen_firstBesselRoot :
    omegaThirteen firstBesselRoot =
      -10395 / Real.sqrt (besselRadicand firstBesselRoot) := by
  have hp6_pos : 0 < besselSextic firstBesselRoot :=
    besselSextic_pos_on_band (by linarith [firstBesselRoot_gt]) (by linarith [firstBesselRoot_lt])
  rw [omegaThirteen_at_omegaFifteenNum_zero firstBesselRoot_pos.ne' hp6_pos.ne'
    omegaFifteenNum_firstBesselRoot, cos_firstBesselRoot]
  have hrad_ne : Real.sqrt (besselRadicand firstBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  field_simp [hp6_pos.ne', hrad_ne]

theorem omegaThirteen_secondBesselRoot :
    omegaThirteen secondBesselRoot =
      10395 / Real.sqrt (besselRadicand secondBesselRoot) := by
  have hp6_neg : besselSextic secondBesselRoot < 0 :=
    besselSextic_neg_of_ge (by linarith [secondBesselRoot_gt])
  rw [omegaThirteen_at_omegaFifteenNum_zero secondBesselRoot_pos.ne' hp6_neg.ne
    omegaFifteenNum_secondBesselRoot, cos_secondBesselRoot]
  have hrad_ne : Real.sqrt (besselRadicand secondBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  field_simp [hp6_neg.ne, hrad_ne]

theorem omegaThirteen_thirdBesselRoot :
    omegaThirteen thirdBesselRoot =
      -10395 / Real.sqrt (besselRadicand thirdBesselRoot) := by
  have hp6_neg : besselSextic thirdBesselRoot < 0 :=
    besselSextic_neg_of_ge (by linarith [thirdBesselRoot_gt])
  rw [omegaThirteen_at_omegaFifteenNum_zero thirdBesselRoot_pos.ne' hp6_neg.ne
    omegaFifteenNum_thirdBesselRoot, cos_thirdBesselRoot]
  have hrad_ne : Real.sqrt (besselRadicand thirdBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  field_simp [hp6_neg.ne, hrad_ne]

theorem omegaThirteen_fifthBesselRoot :
    omegaThirteen fifthBesselRoot =
      -10395 / Real.sqrt (besselRadicand fifthBesselRoot) := by
  have hp6_neg : besselSextic fifthBesselRoot < 0 :=
    besselSextic_neg_of_ge (by linarith [fifthBesselRoot_gt])
  rw [omegaThirteen_at_omegaFifteenNum_zero fifthBesselRoot_pos.ne' hp6_neg.ne
    omegaFifteenNum_fifthBesselRoot, cos_fifthBesselRoot]
  have hrad_ne : Real.sqrt (besselRadicand fifthBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  field_simp [hp6_neg.ne, hrad_ne]

/-! ## Closed-Form Optimal Constant `B₁₃*`, Lagrange Multipliers, and Sharp Rational Enclosures -/

theorem secondBesselRoot_sq_sub_first_pos :
    0 < secondBesselRoot ^ 2 - firstBesselRoot ^ 2 := by
  nlinarith [firstBesselRoot_lt_secondBesselRoot, firstBesselRoot_pos]

theorem fifthBesselRoot_sq_sub_first_pos :
    0 < fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 := by
  nlinarith [firstBesselRoot_lt_fifthBesselRoot, firstBesselRoot_pos]

theorem fifthBesselRoot_sq_sub_second_pos :
    0 < fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 := by
  nlinarith [secondBesselRoot_lt_fifthBesselRoot, secondBesselRoot_pos]

/-- Positive Lagrange denominator weight `c_{L,1} = √R₁₂(z₁) / ((z₂² - z₁²)(z₅² - z₁²))`. -/
def lagrangeCoeffFirst : ℝ :=
  Real.sqrt (besselRadicand firstBesselRoot) /
    ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) * (fifthBesselRoot ^ 2 - firstBesselRoot ^ 2))

/-- Positive Lagrange denominator weight `c_{L,2} = √R₁₂(z₂) / ((z₂² - z₁²)(z₅² - z₂²))`. -/
def lagrangeCoeffSecond : ℝ :=
  Real.sqrt (besselRadicand secondBesselRoot) /
    ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) * (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2))

/-- Positive Lagrange denominator weight `c_{L,5} = √R₁₂(z₅) / ((z₅² - z₁²)(z₅² - z₂²))`. -/
def lagrangeCoeffFifth : ℝ :=
  Real.sqrt (besselRadicand fifthBesselRoot) /
    ((fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) * (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2))

theorem lagrangeCoeffFirst_pos : 0 < lagrangeCoeffFirst := by
  unfold lagrangeCoeffFirst
  have hr : 0 < Real.sqrt (besselRadicand firstBesselRoot) := Real.sqrt_pos.mpr (besselRadicand_pos _)
  have h1 := secondBesselRoot_sq_sub_first_pos
  have h2 := fifthBesselRoot_sq_sub_first_pos
  positivity

theorem lagrangeCoeffSecond_pos : 0 < lagrangeCoeffSecond := by
  unfold lagrangeCoeffSecond
  have hr : 0 < Real.sqrt (besselRadicand secondBesselRoot) := Real.sqrt_pos.mpr (besselRadicand_pos _)
  have h1 := secondBesselRoot_sq_sub_first_pos
  have h2 := fifthBesselRoot_sq_sub_second_pos
  positivity

theorem lagrangeCoeffFifth_pos : 0 < lagrangeCoeffFifth := by
  unfold lagrangeCoeffFifth
  have hr : 0 < Real.sqrt (besselRadicand fifthBesselRoot) := Real.sqrt_pos.mpr (besselRadicand_pos _)
  have h1 := fifthBesselRoot_sq_sub_first_pos
  have h2 := fifthBesselRoot_sq_sub_second_pos
  positivity

/-- Closed-form optimal 13D three-root Bessel dual constant
`B₁₃* ≈ 0.00017808471255195103`, governed by the non-consecutive root triple `(z₁, z₂, z₅)`. -/
def besselDualOpt : ℝ :=
  (1 + firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 / 10395 +
    secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst / 10395 +
    firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond / 10395 +
    firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth / 10395)⁻¹

theorem besselDualOpt_pos : 0 < besselDualOpt := by
  unfold besselDualOpt
  refine inv_pos.mpr ?_
  have h1 := firstBesselRoot_pos
  have h2 := secondBesselRoot_pos
  have h5 := fifthBesselRoot_pos
  have hc1 := lagrangeCoeffFirst_pos
  have hc2 := lagrangeCoeffSecond_pos
  have hc5 := lagrangeCoeffFifth_pos
  positivity

theorem sqrt_besselRadicand_first_bounds :
    (1515061647775 : ℝ) / 10 ^ 6 < Real.sqrt (besselRadicand firstBesselRoot) ∧
      Real.sqrt (besselRadicand firstBesselRoot) < (1515061647859 : ℝ) / 10 ^ 6 := by
  have hlo := besselRadicand_strictMonoOn (by norm_num) firstBesselRoot_pos.le firstBesselRoot_gt
  have hhi := besselRadicand_strictMonoOn firstBesselRoot_pos.le (by norm_num) firstBesselRoot_lt
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1515061647775 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_trans ?_ hlo)
    unfold besselRadicand; norm_num
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1515061647859 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (besselRadicand_pos _).le (lt_trans hhi ?_)
    unfold besselRadicand; norm_num

theorem sqrt_besselRadicand_second_bounds :
    (8711792038862 : ℝ) / 10 ^ 6 < Real.sqrt (besselRadicand secondBesselRoot) ∧
      Real.sqrt (besselRadicand secondBesselRoot) < (8711792039223 : ℝ) / 10 ^ 6 := by
  have hlo := besselRadicand_strictMonoOn (by norm_num) secondBesselRoot_pos.le secondBesselRoot_gt
  have hhi := besselRadicand_strictMonoOn secondBesselRoot_pos.le (by norm_num) secondBesselRoot_lt
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8711792038862 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_trans ?_ hlo)
    unfold besselRadicand; norm_num
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8711792039223 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (besselRadicand_pos _).le (lt_trans hhi ?_)
    unfold besselRadicand; norm_num

theorem sqrt_besselRadicand_third_bounds :
    (31317944836058 : ℝ) / 10 ^ 6 < Real.sqrt (besselRadicand thirdBesselRoot) ∧
      Real.sqrt (besselRadicand thirdBesselRoot) < (31317944837110 : ℝ) / 10 ^ 6 := by
  have hlo := besselRadicand_strictMonoOn (by norm_num) thirdBesselRoot_pos.le thirdBesselRoot_gt
  have hhi := besselRadicand_strictMonoOn thirdBesselRoot_pos.le (by norm_num) thirdBesselRoot_lt
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31317944836058 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_trans ?_ hlo)
    unfold besselRadicand; norm_num
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31317944837110 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (besselRadicand_pos _).le (lt_trans hhi ?_)
    unfold besselRadicand; norm_num

theorem sqrt_besselRadicand_fifth_bounds :
    (207804285613652 : ℝ) / 10 ^ 6 < Real.sqrt (besselRadicand fifthBesselRoot) ∧
      Real.sqrt (besselRadicand fifthBesselRoot) < (207804285618759 : ℝ) / 10 ^ 6 := by
  have hlo := besselRadicand_strictMonoOn (by norm_num) fifthBesselRoot_pos.le fifthBesselRoot_gt
  have hhi := besselRadicand_strictMonoOn fifthBesselRoot_pos.le (by norm_num) fifthBesselRoot_lt
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 207804285613652 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_trans ?_ hlo)
    unfold besselRadicand; norm_num
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 207804285618759 / 10 ^ 6)]
    refine Real.sqrt_lt_sqrt (besselRadicand_pos _).le (lt_trans hhi ?_)
    unfold besselRadicand; norm_num

private theorem lagrangeCoeffFirst_bounds :
    ((1515061647775 : ℝ) / 10 ^ 6) /
      (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
        ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2)) <
      lagrangeCoeffFirst ∧
    lagrangeCoeffFirst <
      ((1515061647859 : ℝ) / 10 ^ 6) /
        (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2)) := by
  unfold lagrangeCoeffFirst
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hs1 := sqrt_besselRadicand_first_bounds
  have hd21_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2 <
      secondBesselRoot ^ 2 - firstBesselRoot ^ 2 := by nlinarith
  have hd21_hi : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 <
      (142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd51_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2 <
      fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 := by nlinarith
  have hd51_hi : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 <
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd21_pos := secondBesselRoot_sq_sub_first_pos
  have hd51_pos := fifthBesselRoot_sq_sub_first_pos
  constructor
  · refine div_lt_div₀ hs1.1 (mul_le_mul hd21_hi.le hd51_hi.le hd51_pos.le (by norm_num))
      (Real.sqrt_nonneg _) (mul_pos hd21_pos hd51_pos)
  · refine div_lt_div₀ hs1.2 (mul_le_mul hd21_lo.le hd51_lo.le (by norm_num) hd21_pos.le)
      (by norm_num) (by norm_num)

private theorem lagrangeCoeffSecond_bounds :
    ((8711792038862 : ℝ) / 10 ^ 6) /
      (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
        ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2)) <
      lagrangeCoeffSecond ∧
    lagrangeCoeffSecond <
      ((8711792039223 : ℝ) / 10 ^ 6) /
        (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2)) := by
  unfold lagrangeCoeffSecond
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hs2 := sqrt_besselRadicand_second_bounds
  have hd21_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2 <
      secondBesselRoot ^ 2 - firstBesselRoot ^ 2 := by nlinarith
  have hd21_hi : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 <
      (142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd52_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2 <
      fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 := by nlinarith
  have hd52_hi : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 <
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd21_pos := secondBesselRoot_sq_sub_first_pos
  have hd52_pos := fifthBesselRoot_sq_sub_second_pos
  constructor
  · refine div_lt_div₀ hs2.1 (mul_le_mul hd21_hi.le hd52_hi.le hd52_pos.le (by norm_num))
      (Real.sqrt_nonneg _) (mul_pos hd21_pos hd52_pos)
  · refine div_lt_div₀ hs2.2 (mul_le_mul hd21_lo.le hd52_lo.le (by norm_num) hd21_pos.le)
      (by norm_num) (by norm_num)

private theorem lagrangeCoeffFifth_bounds :
    ((207804285613652 : ℝ) / 10 ^ 6) /
      (((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
        ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2)) <
      lagrangeCoeffFifth ∧
    lagrangeCoeffFifth <
      ((207804285618759 : ℝ) / 10 ^ 6) /
        (((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2)) := by
  unfold lagrangeCoeffFifth
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hs5 := sqrt_besselRadicand_fifth_bounds
  have hd51_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2 <
      fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 := by nlinarith
  have hd51_hi : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 <
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd52_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2 <
      fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 := by nlinarith
  have hd52_hi : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 <
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd51_pos := fifthBesselRoot_sq_sub_first_pos
  have hd52_pos := fifthBesselRoot_sq_sub_second_pos
  constructor
  · refine div_lt_div₀ hs5.1 (mul_le_mul hd51_hi.le hd52_hi.le hd52_pos.le (by norm_num))
      (Real.sqrt_nonneg _) (mul_pos hd51_pos hd52_pos)
  · refine div_lt_div₀ hs5.2 (mul_le_mul hd51_lo.le hd52_lo.le (by norm_num) hd51_pos.le)
      (by norm_num) (by norm_num)

/-- Fourteen-digit rational lower bound `17808471254 / 10¹⁴ < besselDualOpt`. -/
theorem besselDualOpt_gt_tight : (17808471254 : ℝ) / 10 ^ 14 < besselDualOpt := by
  unfold besselDualOpt
  have hz1_hi := firstBesselRoot_lt; have hz2_hi := secondBesselRoot_lt; have hz5_hi := fifthBesselRoot_lt
  have hz1_pos := firstBesselRoot_pos; have hz2_pos := secondBesselRoot_pos; have hz5_pos := fifthBesselRoot_pos
  have hc1_hi := lagrangeCoeffFirst_bounds.2
  have hc2_hi := lagrangeCoeffSecond_bounds.2
  have hc5_hi := lagrangeCoeffFifth_bounds.2
  have h1sq : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h2sq : secondBesselRoot ^ 2 < (142073924589 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h5sq : fifthBesselRoot ^ 2 < (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hp12 : firstBesselRoot ^ 2 * secondBesselRoot ^ 2 <
      (105128354081 / 10 ^ 10 : ℝ) ^ 2 * (142073924589 / 10 ^ 10 : ℝ) ^ 2 :=
    mul_lt_mul'' h1sq h2sq (sq_nonneg _) (sq_nonneg _)
  have hp25 : secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 <
      (142073924589 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2 :=
    mul_lt_mul'' h2sq h5sq (sq_nonneg _) (sq_nonneg _)
  have hp15 : firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 <
      (105128354081 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2 :=
    mul_lt_mul'' h1sq h5sq (sq_nonneg _) (sq_nonneg _)
  have hp125 : firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 <
      (105128354081 / 10 ^ 10 : ℝ) ^ 2 * (142073924589 / 10 ^ 10 : ℝ) ^ 2 *
        (242627680424 / 10 ^ 10 : ℝ) ^ 2 :=
    mul_lt_mul'' hp12 h5sq (by positivity) (sq_nonneg _)
  have ht1 : secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst <
      ((142073924589 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2) *
        (((1515061647859 : ℝ) / 10 ^ 6) /
          (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
            ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2))) :=
    mul_lt_mul'' hp25 hc1_hi (by positivity) lagrangeCoeffFirst_pos.le
  have ht2 : firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond <
      ((105128354081 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2) *
        (((8711792039223 : ℝ) / 10 ^ 6) /
          (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
            ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) :=
    mul_lt_mul'' hp15 hc2_hi (by positivity) lagrangeCoeffSecond_pos.le
  have ht5 : firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth <
      ((105128354081 / 10 ^ 10 : ℝ) ^ 2 * (142073924589 / 10 ^ 10 : ℝ) ^ 2) *
        (((207804285618759 : ℝ) / 10 ^ 6) /
          (((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
            ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) :=
    mul_lt_mul'' hp12 hc5_hi (by positivity) lagrangeCoeffFifth_pos.le
  have hden_pos := inv_pos.mp besselDualOpt_pos
  rw [lt_inv_comm₀ (by norm_num) hden_pos]
  linarith

/-- Fourteen-digit rational upper bound `besselDualOpt < 17808471257 / 10¹⁴`. -/
theorem besselDualOpt_lt_tight : besselDualOpt < (17808471257 : ℝ) / 10 ^ 14 := by
  unfold besselDualOpt
  have hz1_lo := firstBesselRoot_gt; have hz2_lo := secondBesselRoot_gt; have hz5_lo := fifthBesselRoot_gt
  have hc1_lo := lagrangeCoeffFirst_bounds.1
  have hc2_lo := lagrangeCoeffSecond_bounds.1
  have hc5_lo := lagrangeCoeffFifth_bounds.1
  have h1sq : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h2sq : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < secondBesselRoot ^ 2 := by nlinarith
  have h5sq : (242627680423 / 10 ^ 10 : ℝ) ^ 2 < fifthBesselRoot ^ 2 := by nlinarith
  have hp12 : (105128354080 / 10 ^ 10 : ℝ) ^ 2 * (142073924588 / 10 ^ 10 : ℝ) ^ 2 <
      firstBesselRoot ^ 2 * secondBesselRoot ^ 2 :=
    mul_lt_mul'' h1sq h2sq (by norm_num) (by norm_num)
  have hp25 : (142073924588 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2 <
      secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 :=
    mul_lt_mul'' h2sq h5sq (by norm_num) (by norm_num)
  have hp15 : (105128354080 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2 <
      firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 :=
    mul_lt_mul'' h1sq h5sq (by norm_num) (by norm_num)
  have hp125 : (105128354080 / 10 ^ 10 : ℝ) ^ 2 * (142073924588 / 10 ^ 10 : ℝ) ^ 2 *
      (242627680423 / 10 ^ 10 : ℝ) ^ 2 <
      firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 :=
    mul_lt_mul'' hp12 h5sq (by norm_num) (by norm_num)
  have ht1 :
      ((142073924588 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2) *
        (((1515061647775 : ℝ) / 10 ^ 6) /
          (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
            ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2))) <
      secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst :=
    mul_lt_mul'' hp25 hc1_lo (by norm_num) (by norm_num)
  have ht2 :
      ((105128354080 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2) *
        (((8711792038862 : ℝ) / 10 ^ 6) /
          (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
            ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) <
      firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond :=
    mul_lt_mul'' hp15 hc2_lo (by norm_num) (by norm_num)
  have ht5 :
      ((105128354080 / 10 ^ 10 : ℝ) ^ 2 * (142073924588 / 10 ^ 10 : ℝ) ^ 2) *
        (((207804285613652 : ℝ) / 10 ^ 6) /
          (((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
            ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) <
      firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth :=
    mul_lt_mul'' hp12 hc5_lo (by norm_num) (by norm_num)
  have hden_pos := inv_pos.mp besselDualOpt_pos
  rw [inv_lt_comm₀ hden_pos (by norm_num)]
  linarith

/-- Certified rational lower bound `1780847 / 10¹⁰ < besselDualOpt` (`> 1 / 5616`). -/
theorem besselDualOpt_gt : (1780847 : ℝ) / 10 ^ 10 < besselDualOpt :=
  lt_trans (by norm_num) besselDualOpt_gt_tight

/-- Certified rational upper bound `besselDualOpt < 890424 / 5000000000 = 0.0001780848`. -/
theorem besselDualOpt_lt : besselDualOpt < (890424 : ℝ) / 5000000000 :=
  lt_trans besselDualOpt_lt_tight (by norm_num)

/-- Quadratic coefficient `q₂*` of the Lagrange root-evaluation polynomial `Q(z²)`. -/
def qTwoOpt : ℝ :=
  (besselDualOpt / 10395) *
    (firstBesselRoot ^ 2 + secondBesselRoot ^ 2 + fifthBesselRoot ^ 2 +
      lagrangeCoeffFirst + lagrangeCoeffSecond + lagrangeCoeffFifth)

/-- Linear coefficient `q₁*` of the Lagrange root-evaluation polynomial `Q(z²)`. -/
def qOneOpt : ℝ :=
  -(besselDualOpt / 10395) *
    (firstBesselRoot ^ 2 * secondBesselRoot ^ 2 +
      firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
      secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
      lagrangeCoeffFirst * (secondBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
      lagrangeCoeffSecond * (firstBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
      lagrangeCoeffFifth * (firstBesselRoot ^ 2 + secondBesselRoot ^ 2))

/-- Leading `t⁶` coefficient `a₃* = -B₁₃* / 135135` of `extremalCubicFactor`. -/
def aThreeOpt : ℝ := -besselDualOpt / 135135

/-- Quartic `t⁴` coefficient `a₂* = (q₂* + 2 B₁₃* / 495) / 13` of `extremalCubicFactor`. -/
def aTwoOpt : ℝ := (qTwoOpt + 2 * besselDualOpt / 495) / 13

/-- Quadratic `t²` coefficient `a₁* = (q₁* + 8 B₁₃* / 55 - 468 a₂*) / 13` of `extremalCubicFactor`. -/
def aOneOpt : ℝ := (qOneOpt + 8 * besselDualOpt / 55 - 468 * aTwoOpt) / 13

/-- Constant coefficient `a₀* = (1 - B₁₃*) / 13 - 22 a₁* - 792 a₂* - 33264 a₃*` of `extremalCubicFactor`. -/
def aZeroOpt : ℝ :=
  (1 - besselDualOpt) / 13 - 22 * aOneOpt - 792 * aTwoOpt - 33264 * aThreeOpt

private def dOneOpt : ℝ := 286 * aOneOpt + 10296 * aTwoOpt + 432432 * aThreeOpt
private def dTwoOpt : ℝ := -1287 * aOneOpt + 10296 * aTwoOpt + 432432 * aThreeOpt
private def dThreeOpt : ℝ := -117117 * aTwoOpt + 432432 * aThreeOpt
private def dFourOpt : ℝ := 45045 * aTwoOpt - 5810805 * aThreeOpt

/-- Optimal multiplier `c₁₃*` on `Ω₁₃(t)` in `H₁₃*`. -/
def cThirteenOpt : ℝ := (1 - besselDualOpt) - dOneOpt

/-- Optimal multiplier `c₁₁*` on `Ω₁₁(t)` in `H₁₃*`. -/
def cElevenOpt : ℝ := dOneOpt - dTwoOpt

/-- Optimal multiplier `c₉*` on `Ω₉(t)` in `H₁₃*`. -/
def cNineOpt : ℝ := dTwoOpt - dThreeOpt

/-- Optimal multiplier `c₇*` on `Ω₇(t)` in `H₁₃*`. -/
def cSevenOpt : ℝ := dThreeOpt - dFourOpt

/-- Optimal multiplier `c₅*` on `Ω₅(t)` in `H₁₃*`. -/
def cFiveOpt : ℝ := dFourOpt + 20 * besselDualOpt

/-- Optimal multiplier `c₃* = -21 B₁₃*` on `sinc(t)` in `H₁₃*`. -/
def cThreeOpt : ℝ := -21 * besselDualOpt

theorem aTwoOpt_bounds :
    (3093983715 : ℝ) / 10 ^ 15 < aTwoOpt ∧ aTwoOpt < (3093983716 : ℝ) / 10 ^ 15 := by
  unfold aTwoOpt qTwoOpt
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hz1_pos := firstBesselRoot_pos; have hz2_pos := secondBesselRoot_pos; have hz5_pos := fifthBesselRoot_pos
  have hc1 := lagrangeCoeffFirst_bounds
  have hc2 := lagrangeCoeffSecond_bounds
  have hc5 := lagrangeCoeffFifth_bounds
  have h1sq_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h1sq_hi : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h2sq_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < secondBesselRoot ^ 2 := by nlinarith
  have h2sq_hi : secondBesselRoot ^ 2 < (142073924589 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h5sq_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 < fifthBesselRoot ^ 2 := by nlinarith
  have h5sq_hi : fifthBesselRoot ^ 2 < (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  constructor
  · have hsum_lo :
        (105128354080 / 10 ^ 10 : ℝ) ^ 2 + (142073924588 / 10 ^ 10 : ℝ) ^ 2 +
          (242627680423 / 10 ^ 10 : ℝ) ^ 2 +
          (((1515061647775 : ℝ) / 10 ^ 6) /
            (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2))) +
          (((8711792038862 : ℝ) / 10 ^ 6) /
            (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) +
          (((207804285613652 : ℝ) / 10 ^ 6) /
            (((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) <
        firstBesselRoot ^ 2 + secondBesselRoot ^ 2 + fifthBesselRoot ^ 2 +
          lagrangeCoeffFirst + lagrangeCoeffSecond + lagrangeCoeffFifth := by linarith
    have hm := mul_lt_mul'' (show (17808471254 / 10 ^ 14 : ℝ) / 10395 < besselDualOpt / 10395 by linarith)
      hsum_lo (by norm_num) (by norm_num)
    linarith
  · have hsum_hi :
        firstBesselRoot ^ 2 + secondBesselRoot ^ 2 + fifthBesselRoot ^ 2 +
          lagrangeCoeffFirst + lagrangeCoeffSecond + lagrangeCoeffFifth <
        (105128354081 / 10 ^ 10 : ℝ) ^ 2 + (142073924589 / 10 ^ 10 : ℝ) ^ 2 +
          (242627680424 / 10 ^ 10 : ℝ) ^ 2 +
          (((1515061647859 : ℝ) / 10 ^ 6) /
            (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2))) +
          (((8711792039223 : ℝ) / 10 ^ 6) /
            (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) +
          (((207804285618759 : ℝ) / 10 ^ 6) /
            (((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) := by linarith
    have hnn : 0 ≤ firstBesselRoot ^ 2 + secondBesselRoot ^ 2 + fifthBesselRoot ^ 2 +
        lagrangeCoeffFirst + lagrangeCoeffSecond + lagrangeCoeffFifth := by
      have := lagrangeCoeffFirst_pos; have := lagrangeCoeffSecond_pos; have := lagrangeCoeffFifth_pos
      positivity
    have hm := mul_lt_mul'' (show besselDualOpt / 10395 < (17808471257 / 10 ^ 14 : ℝ) / 10395 by linarith)
      hsum_hi (by linarith [besselDualOpt_pos]) hnn
    linarith

theorem aOneOpt_bounds :
    -(1106946034 : ℝ) / 10 ^ 12 < aOneOpt ∧ aOneOpt < -(1106946033 : ℝ) / 10 ^ 12 := by
  unfold aOneOpt qOneOpt
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have ha2_lo := aTwoOpt_bounds.1; have ha2_hi := aTwoOpt_bounds.2
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hz1_pos := firstBesselRoot_pos; have hz2_pos := secondBesselRoot_pos; have hz5_pos := fifthBesselRoot_pos
  have hc1 := lagrangeCoeffFirst_bounds
  have hc2 := lagrangeCoeffSecond_bounds
  have hc5 := lagrangeCoeffFifth_bounds
  have h1sq_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h1sq_hi : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h2sq_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < secondBesselRoot ^ 2 := by nlinarith
  have h2sq_hi : secondBesselRoot ^ 2 < (142073924589 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h5sq_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 < fifthBesselRoot ^ 2 := by nlinarith
  have h5sq_hi : fifthBesselRoot ^ 2 < (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hp12_lo := mul_lt_mul'' h1sq_lo h2sq_lo (by norm_num) (by norm_num)
  have hp12_hi := mul_lt_mul'' h1sq_hi h2sq_hi (sq_nonneg _) (sq_nonneg _)
  have hp15_lo := mul_lt_mul'' h1sq_lo h5sq_lo (by norm_num) (by norm_num)
  have hp15_hi := mul_lt_mul'' h1sq_hi h5sq_hi (sq_nonneg _) (sq_nonneg _)
  have hp25_lo := mul_lt_mul'' h2sq_lo h5sq_lo (by norm_num) (by norm_num)
  have hp25_hi := mul_lt_mul'' h2sq_hi h5sq_hi (sq_nonneg _) (sq_nonneg _)
  have hcl1_lo := mul_lt_mul'' hc1.1 (add_lt_add h2sq_lo h5sq_lo) (by norm_num) (by norm_num)
  have hcl1_hi := mul_lt_mul'' hc1.2 (add_lt_add h2sq_hi h5sq_hi) lagrangeCoeffFirst_pos.le (by positivity)
  have hcl2_lo := mul_lt_mul'' hc2.1 (add_lt_add h1sq_lo h5sq_lo) (by norm_num) (by norm_num)
  have hcl2_hi := mul_lt_mul'' hc2.2 (add_lt_add h1sq_hi h5sq_hi) lagrangeCoeffSecond_pos.le (by positivity)
  have hcl5_lo := mul_lt_mul'' hc5.1 (add_lt_add h1sq_lo h2sq_lo) (by norm_num) (by norm_num)
  have hcl5_hi := mul_lt_mul'' hc5.2 (add_lt_add h1sq_hi h2sq_hi) lagrangeCoeffFifth_pos.le (by positivity)
  constructor
  · have hsum_hi :
        firstBesselRoot ^ 2 * secondBesselRoot ^ 2 +
          firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
          secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
          lagrangeCoeffFirst * (secondBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
          lagrangeCoeffSecond * (firstBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
          lagrangeCoeffFifth * (firstBesselRoot ^ 2 + secondBesselRoot ^ 2) <
        (105128354081 / 10 ^ 10 : ℝ) ^ 2 * (142073924589 / 10 ^ 10 : ℝ) ^ 2 +
          (105128354081 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2 +
          (142073924589 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2 +
          (((1515061647859 : ℝ) / 10 ^ 6) /
            (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2))) *
            ((142073924589 / 10 ^ 10 : ℝ) ^ 2 + (242627680424 / 10 ^ 10 : ℝ) ^ 2) +
          (((8711792039223 : ℝ) / 10 ^ 6) /
            (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) *
            ((105128354081 / 10 ^ 10 : ℝ) ^ 2 + (242627680424 / 10 ^ 10 : ℝ) ^ 2) +
          (((207804285618759 : ℝ) / 10 ^ 6) /
            (((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) *
            ((105128354081 / 10 ^ 10 : ℝ) ^ 2 + (142073924589 / 10 ^ 10 : ℝ) ^ 2) := by linarith
    have hnn : 0 ≤ firstBesselRoot ^ 2 * secondBesselRoot ^ 2 +
        firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
        secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
        lagrangeCoeffFirst * (secondBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
        lagrangeCoeffSecond * (firstBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
        lagrangeCoeffFifth * (firstBesselRoot ^ 2 + secondBesselRoot ^ 2) := by
      have := lagrangeCoeffFirst_pos; have := lagrangeCoeffSecond_pos; have := lagrangeCoeffFifth_pos
      positivity
    have hm := mul_lt_mul'' (show besselDualOpt / 10395 < (17808471257 / 10 ^ 14 : ℝ) / 10395 by linarith)
      hsum_hi (by linarith [besselDualOpt_pos]) hnn
    linarith
  · have hsum_lo :
        (105128354080 / 10 ^ 10 : ℝ) ^ 2 * (142073924588 / 10 ^ 10 : ℝ) ^ 2 +
          (105128354080 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2 +
          (142073924588 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2 +
          (((1515061647775 : ℝ) / 10 ^ 6) /
            (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2))) *
            ((142073924588 / 10 ^ 10 : ℝ) ^ 2 + (242627680423 / 10 ^ 10 : ℝ) ^ 2) +
          (((8711792038862 : ℝ) / 10 ^ 6) /
            (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) *
            ((105128354080 / 10 ^ 10 : ℝ) ^ 2 + (242627680423 / 10 ^ 10 : ℝ) ^ 2) +
          (((207804285613652 : ℝ) / 10 ^ 6) /
            (((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
              ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) *
            ((105128354080 / 10 ^ 10 : ℝ) ^ 2 + (142073924588 / 10 ^ 10 : ℝ) ^ 2) <
        firstBesselRoot ^ 2 * secondBesselRoot ^ 2 +
          firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
          secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 +
          lagrangeCoeffFirst * (secondBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
          lagrangeCoeffSecond * (firstBesselRoot ^ 2 + fifthBesselRoot ^ 2) +
          lagrangeCoeffFifth * (firstBesselRoot ^ 2 + secondBesselRoot ^ 2) := by linarith
    have hm := mul_lt_mul'' (show (17808471254 / 10 ^ 14 : ℝ) / 10395 < besselDualOpt / 10395 by linarith)
      hsum_lo (by norm_num) (by norm_num)
    linarith

/-! ## Extremal Dual Profile `H₁₃*`, Zeros at `z₁, z₂, z₅`, Positive Minimum at `z₃`, and `H₁₃* ≥ 0` -/

/-- The exact 13D cut-free extremal dual spectral profile
`H₁₃*(t) = B₁₃* + c₁₃* Ω₁₃(t) + c₁₁* Ω₁₁(t) + c₉* Ω₉(t) + c₇* Ω₇(t) + c₅* Ω₅(t) + c₃* sinc(t) + B₁₃* cos(t)`. -/
def extremalProfile (t : ℝ) : ℝ :=
  dualProfile besselDualOpt cThirteenOpt cElevenOpt cNineOpt cSevenOpt cFiveOpt cThreeOpt besselDualOpt [] t

theorem extremalProfile_eq (t : ℝ) :
    extremalProfile t =
      besselDualOpt + cThirteenOpt * omegaThirteen t + cElevenOpt * omegaEleven t +
        cNineOpt * omegaNine t + cSevenOpt * omegaSeven t + cFiveOpt * omegaFive t +
        cThreeOpt * Real.sinc t + besselDualOpt * Real.cos t := by
  unfold extremalProfile dualProfile
  simp

theorem continuous_extremalProfile : Continuous extremalProfile := by
  have h : extremalProfile = fun t =>
      besselDualOpt + cThirteenOpt * omegaThirteen t + cElevenOpt * omegaEleven t +
        cNineOpt * omegaNine t + cSevenOpt * omegaSeven t + cFiveOpt * omegaFive t +
        cThreeOpt * Real.sinc t + besselDualOpt * Real.cos t := by
    ext t; exact extremalProfile_eq t
  rw [h]
  exact (((((((continuous_const.add (continuous_const.mul continuous_omegaThirteen)).add
    (continuous_const.mul continuous_omegaEleven)).add
    (continuous_const.mul continuous_omegaNine)).add
    (continuous_const.mul continuous_omegaSeven)).add
    (continuous_const.mul continuous_omegaFive)).add
    (continuous_const.mul Real.continuous_sinc)).add
    (continuous_const.mul Real.continuous_cos))

@[simp] theorem extremalProfile_zero : extremalProfile 0 = 1 := by
  rw [extremalProfile_eq]
  have ho13 : omegaThirteen 0 = 1 := by simp [omegaThirteen]
  have ho11 : omegaEleven 0 = 1 := by simp [omegaEleven]
  have ho9 : omegaNine 0 = 1 := by simp [omegaNine]
  have ho7 : omegaSeven 0 = 1 := by simp [omegaSeven]
  have ho5 : omegaFive 0 = 1 := by simp [omegaFive]
  rw [ho13, ho11, ho9, ho7, ho5, Real.sinc_zero, Real.cos_zero]
  unfold cThirteenOpt cElevenOpt cNineOpt cSevenOpt cFiveOpt cThreeOpt
    dOneOpt dTwoOpt dThreeOpt dFourOpt
  ring

/-- Cubic Lagrange evaluation polynomial `Q(u) = (1 - B₁₃*) + q₁* u + q₂* u² - (B₁₃* / 10395) u³`
governing `H₁₃*(z) = B₁₃* + Ω₁₃(z) Q(z²)` at every nonzero root of `Ω₁₅(z) = 0`. -/
def rootCubicPoly (u : ℝ) : ℝ :=
  (1 - besselDualOpt) + qOneOpt * u + qTwoOpt * u ^ 2 - (besselDualOpt / 10395) * u ^ 3

theorem rootCubicPoly_eq_lagrange (u : ℝ) :
    rootCubicPoly u =
      (besselDualOpt / 10395) *
        (-(u - firstBesselRoot ^ 2) * (u - secondBesselRoot ^ 2) * (u - fifthBesselRoot ^ 2) +
          lagrangeCoeffFirst * (u - secondBesselRoot ^ 2) * (u - fifthBesselRoot ^ 2) +
          lagrangeCoeffSecond * (u - firstBesselRoot ^ 2) * (u - fifthBesselRoot ^ 2) +
          lagrangeCoeffFifth * (u - firstBesselRoot ^ 2) * (u - secondBesselRoot ^ 2)) := by
  unfold rootCubicPoly qOneOpt qTwoOpt
  have hB : besselDualOpt *
      (1 + firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 / 10395 +
        secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst / 10395 +
        firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond / 10395 +
        firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth / 10395) = 1 :=
    inv_mul_cancel₀ (inv_pos.mp besselDualOpt_pos).ne'
  linear_combination -hB

theorem extremalProfile_at_omegaFifteen_zero {z : ℝ} (hz : z ≠ 0) (hp6 : besselSextic z ≠ 0)
    (hroot : omegaFifteen z = 0) :
    extremalProfile z = besselDualOpt + omegaThirteen z * rootCubicPoly (z ^ 2) := by
  have hnum := (omegaFifteen_eq_zero_iff_omegaFifteenNum hz).mp hroot
  have hcos : Real.cos z = omegaThirteen z * besselSextic z / 10395 := by
    have := omegaThirteen_at_omegaFifteenNum_zero hz hp6 hnum
    rw [this]; field_simp [hp6]
  rw [extremalProfile_eq,
      omegaEleven_at_omegaFifteen_zero hroot,
      omegaNine_at_omegaFifteen_zero hroot,
      omegaSeven_at_omegaFifteen_zero hroot,
      omegaFive_at_omegaFifteen_zero hroot,
      sinc_at_omegaFifteen_zero hroot,
      hcos]
  unfold rootCubicPoly cThirteenOpt cElevenOpt cNineOpt cSevenOpt cFiveOpt cThreeOpt
    dOneOpt dTwoOpt dThreeOpt dFourOpt aOneOpt aTwoOpt aThreeOpt besselSextic
  ring

theorem extremalProfile_firstBesselRoot : extremalProfile firstBesselRoot = 0 := by
  have hp6 : besselSextic firstBesselRoot ≠ 0 :=
    (besselSextic_pos_on_band (by linarith [firstBesselRoot_gt]) (by linarith [firstBesselRoot_lt])).ne'
  rw [extremalProfile_at_omegaFifteen_zero firstBesselRoot_pos.ne' hp6 omegaFifteen_firstBesselRoot,
      rootCubicPoly_eq_lagrange, omegaThirteen_firstBesselRoot]
  unfold lagrangeCoeffFirst
  have hr1 : Real.sqrt (besselRadicand firstBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd21 : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 := secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 := fifthBesselRoot_sq_sub_first_pos.ne'
  field_simp [hr1, hd21, hd51]
  ring

theorem extremalProfile_secondBesselRoot : extremalProfile secondBesselRoot = 0 := by
  have hp6 : besselSextic secondBesselRoot ≠ 0 :=
    (besselSextic_neg_of_ge (by linarith [secondBesselRoot_gt])).ne
  rw [extremalProfile_at_omegaFifteen_zero secondBesselRoot_pos.ne' hp6 omegaFifteen_secondBesselRoot,
      rootCubicPoly_eq_lagrange, omegaThirteen_secondBesselRoot]
  unfold lagrangeCoeffSecond
  have hr2 : Real.sqrt (besselRadicand secondBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd21 : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 := secondBesselRoot_sq_sub_first_pos.ne'
  have hd52 : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 ≠ 0 := fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hr2, hd21, hd52]
  ring

theorem extremalProfile_fifthBesselRoot : extremalProfile fifthBesselRoot = 0 := by
  have hp6 : besselSextic fifthBesselRoot ≠ 0 :=
    (besselSextic_neg_of_ge (by linarith [fifthBesselRoot_gt])).ne
  rw [extremalProfile_at_omegaFifteen_zero fifthBesselRoot_pos.ne' hp6 omegaFifteen_fifthBesselRoot,
      rootCubicPoly_eq_lagrange, omegaThirteen_fifthBesselRoot]
  unfold lagrangeCoeffFifth
  have hr5 : Real.sqrt (besselRadicand fifthBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd51 : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 := fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 ≠ 0 := fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hr5, hd51, hd52]
  ring

theorem extremalProfile_thirdBesselRoot_pos : 0 < extremalProfile thirdBesselRoot := by
  have hp6 : besselSextic thirdBesselRoot ≠ 0 :=
    (besselSextic_neg_of_ge (by linarith [thirdBesselRoot_gt])).ne
  rw [extremalProfile_at_omegaFifteen_zero thirdBesselRoot_pos.ne' hp6 omegaFifteen_thirdBesselRoot,
      rootCubicPoly_eq_lagrange, omegaThirteen_thirdBesselRoot]
  let R3 := Real.sqrt (besselRadicand thirdBesselRoot)
  have hR3_pos : 0 < R3 := Real.sqrt_pos.mpr (besselRadicand_pos _)
  have hR3_lo : (31317944 : ℝ) < R3 := by
    have := sqrt_besselRadicand_third_bounds.1; dsimp [R3]; linarith
  have hrew :
      besselDualOpt + (-10395 / R3) *
        ((besselDualOpt / 10395) *
          (-(thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) *
              (thirdBesselRoot ^ 2 - fifthBesselRoot ^ 2) +
            lagrangeCoeffFirst * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) *
              (thirdBesselRoot ^ 2 - fifthBesselRoot ^ 2) +
            lagrangeCoeffSecond * (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) *
              (thirdBesselRoot ^ 2 - fifthBesselRoot ^ 2) +
            lagrangeCoeffFifth * (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) *
              (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2))) =
      (besselDualOpt / R3) *
        (R3 +
          lagrangeCoeffFirst * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) *
            (fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2) +
          lagrangeCoeffSecond * (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) *
            (fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2) -
          (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) *
            ((fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2) + lagrangeCoeffFifth)) := by
    field_simp [hR3_pos.ne']
    ring
  rw [hrew]
  refine mul_pos (div_pos besselDualOpt_pos hR3_pos) ?_
  have hd31_pos : 0 < thirdBesselRoot ^ 2 - firstBesselRoot ^ 2 := by
    nlinarith [firstBesselRoot_lt_secondBesselRoot.trans secondBesselRoot_lt_thirdBesselRoot, firstBesselRoot_pos]
  have hd32_pos : 0 < thirdBesselRoot ^ 2 - secondBesselRoot ^ 2 := by
    nlinarith [secondBesselRoot_lt_thirdBesselRoot, secondBesselRoot_pos]
  have hd53_pos : 0 < fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2 := by
    nlinarith [thirdBesselRoot_lt_fourthBesselRoot.trans fourthBesselRoot_lt_fifthBesselRoot, thirdBesselRoot_pos]
  have hd31_hi : thirdBesselRoot ^ 2 - firstBesselRoot ^ 2 < 2011 := by
    have := thirdBesselRoot_lt; have := firstBesselRoot_gt; have := thirdBesselRoot_pos
    nlinarith
  -- Tighter bounds: 17.65^2 - 10.51^2 = 201.0624 < 202, 17.65^2 - 14.20^2 = 109.8825 < 110, 24.27^2 - 17.64^2 = 277.8633 < 278
  have hd31_ub : thirdBesselRoot ^ 2 - firstBesselRoot ^ 2 < 202 := by
    have := thirdBesselRoot_lt; have := firstBesselRoot_gt; have := thirdBesselRoot_pos; nlinarith
  have hd32_ub : thirdBesselRoot ^ 2 - secondBesselRoot ^ 2 < 110 := by
    have := thirdBesselRoot_lt; have := secondBesselRoot_gt; have := thirdBesselRoot_pos; nlinarith
  have hd53_ub : fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2 < 278 := by
    have := fifthBesselRoot_lt; have := thirdBesselRoot_gt; have := fifthBesselRoot_pos; nlinarith
  have hc5_ub : lagrangeCoeffFifth < 1128 := by
    have := lagrangeCoeffFifth_bounds.2; linarith
  have hc1_nn : 0 ≤ lagrangeCoeffFirst * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) *
      (fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2) := by
    have := lagrangeCoeffFirst_pos; positivity
  have hc2_nn : 0 ≤ lagrangeCoeffSecond * (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) *
      (fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2) := by
    have := lagrangeCoeffSecond_pos; positivity
  have hc5_pos := lagrangeCoeffFifth_pos
  have hprod12 : (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) <
      202 * 110 := mul_lt_mul'' hd31_ub hd32_ub hd31_pos.le hd32_pos.le
  have hprod : (thirdBesselRoot ^ 2 - firstBesselRoot ^ 2) * (thirdBesselRoot ^ 2 - secondBesselRoot ^ 2) *
      ((fifthBesselRoot ^ 2 - thirdBesselRoot ^ 2) + lagrangeCoeffFifth) <
      202 * 110 * (278 + 1128) :=
    mul_lt_mul'' hprod12 (by linarith) (by positivity) (by positivity)
  linarith

/-- Degree-6 even derivative prefactor `A(t) = a₀* + a₁* t² + a₂* t⁴ + a₃* t⁶` in `H₁₃*'(t)`. -/
def extremalCubicFactor (t : ℝ) : ℝ :=
  aZeroOpt + aOneOpt * t ^ 2 + aTwoOpt * t ^ 4 + aThreeOpt * t ^ 6

/-- **Exact Factored Derivative Identity for `H₁₃*`**:
For every `t ∈ ℝ`, `H₁₃*'(t) = -t * extremalCubicFactor t * omegaFifteen t`. -/
theorem hasDerivAt_extremalProfile (t : ℝ) :
    HasDerivAt extremalProfile (-t * extremalCubicFactor t * omegaFifteen t) t := by
  have heq : extremalProfile = fun s =>
      besselDualOpt + cThirteenOpt * omegaThirteen s + cElevenOpt * omegaEleven s +
        cNineOpt * omegaNine s + cSevenOpt * omegaSeven s + cFiveOpt * omegaFive s +
        cThreeOpt * Real.sinc s + besselDualOpt * Real.cos s := by
    ext s; exact extremalProfile_eq s
  rw [heq]
  have hd := (((((((hasDerivAt_const t besselDualOpt).add
    ((hasDerivAt_omegaThirteen_all t).const_mul cThirteenOpt)).add
    ((hasDerivAt_omegaEleven_all t).const_mul cElevenOpt)).add
    ((hasDerivAt_omegaNine_all t).const_mul cNineOpt)).add
    ((hasDerivAt_omegaSeven_all t).const_mul cSevenOpt)).add
    ((hasDerivAt_omegaFive_all t).const_mul cFiveOpt)).add
    ((hasDerivAt_sinc_all t).const_mul cThreeOpt)).add
    ((Real.hasDerivAt_cos t).const_mul besselDualOpt)
  refine hd.congr_deriv ?_
  by_cases ht : t = 0
  · subst ht; simp
  · have hsin : Real.sin t = t * Real.sinc t := by
      rw [Real.sinc_of_ne_zero ht]; exact (mul_div_cancel₀ _ ht).symm
    have he3 : Real.sinc t = Real.cos t + (t ^ 2 / 3) * omegaFive t := by
      have := cos_sub_sinc_eq_omegaFive t; linarith
    have he5 : omegaFive t = Real.sinc t + (t ^ 2 / 15) * omegaSeven t := by
      have := sinc_sub_omegaFive_eq_omegaSeven t; linarith
    have he7 : omegaSeven t = omegaFive t + (t ^ 2 / 35) * omegaNine t := by
      have := omegaFive_sub_omegaSeven_eq_omegaNine t; linarith
    have he9 : omegaNine t = omegaSeven t + (t ^ 2 / 63) * omegaEleven t := by
      have := omegaSeven_sub_omegaNine_eq_omegaEleven t; linarith
    have he11 : omegaEleven t = omegaNine t + (t ^ 2 / 99) * omegaThirteen t := by
      have := omegaNine_sub_omegaEleven_eq_omegaThirteen t; linarith
    have he13 : omegaThirteen t = omegaEleven t + (t ^ 2 / 143) * omegaFifteen t := by
      have := omegaEleven_sub_omegaThirteen_eq_omegaFifteen t; linarith
    -- Express cos, sinc, omegaFive, omegaSeven, omegaNine, omegaEleven, omegaThirteen differences in terms of omegaFifteen!
    have d1 : Real.sinc t = omegaFive t - (t ^ 2 / 15) * omegaSeven t := by linarith [he5]
    have d2 : omegaFive t = omegaSeven t - (t ^ 2 / 35) * omegaNine t := by linarith [he7]
    have d3 : omegaSeven t = omegaNine t - (t ^ 2 / 63) * omegaEleven t := by linarith [he9]
    have d4 : omegaNine t = omegaEleven t - (t ^ 2 / 99) * omegaThirteen t := by linarith [he11]
    have d5 : omegaEleven t = omegaThirteen t - (t ^ 2 / 143) * omegaFifteen t := by linarith [he13]
    rw [hsin, d1, d2, d3, d4, d5]
    unfold extremalCubicFactor aZeroOpt cThirteenOpt cElevenOpt cNineOpt cSevenOpt cFiveOpt cThreeOpt
      dOneOpt dTwoOpt dThreeOpt dFourOpt aThreeOpt
    ring

private theorem extremalCubicFactor_antitone_le_second {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ secondBesselRoot) :
    extremalCubicFactor b ≤ extremalCubicFactor a := by
  unfold extremalCubicFactor aThreeOpt
  have hB_lo := besselDualOpt_gt_tight
  have hB_hi := besselDualOpt_lt_tight
  have ha1_hi := aOneOpt_bounds.2
  have ha2_lo := aTwoOpt_bounds.1
  have ha2_hi := aTwoOpt_bounds.2
  have hb_lt : b < (1421 : ℝ) / 100 := lt_of_le_of_lt hb (lt_trans secondBesselRoot_lt (by norm_num))
  have hab2 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2_nn : 0 ≤ b ^ 2 := sq_nonneg b
  have ha2_le : a ^ 2 ≤ (1421 / 100 : ℝ) ^ 2 := by nlinarith
  have hb2_le : b ^ 2 ≤ (1421 / 100 : ℝ) ^ 2 := by nlinarith
  have h_inc :
      aTwoOpt * (a ^ 2 + b ^ 2) +
        (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) ≤
      aTwoOpt * ((1421 / 100 : ℝ) ^ 2 + (1421 / 100 : ℝ) ^ 2) +
        (-besselDualOpt / 135135) *
          ((1421 / 100 : ℝ) ^ 4 + (1421 / 100 : ℝ) ^ 4 + (1421 / 100 : ℝ) ^ 4) := by
    have hdiff_uv :
        (aTwoOpt * ((1421 / 100 : ℝ) ^ 2 + (1421 / 100 : ℝ) ^ 2) +
          (-besselDualOpt / 135135) *
            ((1421 / 100 : ℝ) ^ 4 + (1421 / 100 : ℝ) ^ 4 + (1421 / 100 : ℝ) ^ 4)) -
        (aTwoOpt * (a ^ 2 + b ^ 2) + (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4)) =
        ((1421 / 100 : ℝ) ^ 2 - a ^ 2) *
          (aTwoOpt + (-besselDualOpt / 135135) * ((1421 / 100 : ℝ) ^ 2 + (1421 / 100 : ℝ) ^ 2 + a ^ 2)) +
        ((1421 / 100 : ℝ) ^ 2 - b ^ 2) *
          (aTwoOpt + (-besselDualOpt / 135135) * ((1421 / 100 : ℝ) ^ 2 + a ^ 2 + b ^ 2)) := by ring
    have hc1 : 0 < aTwoOpt + (-besselDualOpt / 135135) * ((1421 / 100 : ℝ) ^ 2 + (1421 / 100 : ℝ) ^ 2 + a ^ 2) := by nlinarith
    have hc2 : 0 < aTwoOpt + (-besselDualOpt / 135135) * ((1421 / 100 : ℝ) ^ 2 + a ^ 2 + b ^ 2) := by nlinarith
    nlinarith
  have hslope : aOneOpt + aTwoOpt * (a ^ 2 + b ^ 2) +
      (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) < 0 := by linarith
  have hdiff :
      (aZeroOpt + aOneOpt * b ^ 2 + aTwoOpt * b ^ 4 + (-besselDualOpt / 135135) * b ^ 6) -
      (aZeroOpt + aOneOpt * a ^ 2 + aTwoOpt * a ^ 4 + (-besselDualOpt / 135135) * a ^ 6) =
      (b ^ 2 - a ^ 2) * (aOneOpt + aTwoOpt * (a ^ 2 + b ^ 2) +
        (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4)) := by ring
  nlinarith

private theorem extremalCubicFactor_monotone_twenty_nine_halves_to_twenty_six {a b : ℝ}
    (ha : (29 : ℝ) / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 26) :
    extremalCubicFactor a ≤ extremalCubicFactor b := by
  unfold extremalCubicFactor aThreeOpt
  have hB_hi := besselDualOpt_lt_tight
  have ha1_lo := aOneOpt_bounds.1
  have ha2_lo := aTwoOpt_bounds.1
  have hab2 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  have ha2_ge : (29 / 2 : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
  have hb2_ge : (29 / 2 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith
  have ha2_le : a ^ 2 ≤ 676 := by nlinarith
  have hb2_le : b ^ 2 ≤ 676 := by nlinarith
  -- Check slope at u >= 210.25, v >= 210.25: since 2*a2 + 6*a3*w > 0 on [0, 676], a2*(u+v) + a3*(u^2+uv+v^2) is increasing in u and v!
  have h_inc :
      aTwoOpt * ((29 / 2 : ℝ) ^ 2 + (29 / 2 : ℝ) ^ 2) +
        (-besselDualOpt / 135135) * ((29 / 2 : ℝ) ^ 4 + (29 / 2 : ℝ) ^ 4 + (29 / 2 : ℝ) ^ 4) ≤
      aTwoOpt * (a ^ 2 + b ^ 2) +
        (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) := by
    have hdiff_uv :
        (aTwoOpt * (a ^ 2 + b ^ 2) + (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4)) -
        (aTwoOpt * ((29 / 2 : ℝ) ^ 2 + (29 / 2 : ℝ) ^ 2) +
          (-besselDualOpt / 135135) * ((29 / 2 : ℝ) ^ 4 + (29 / 2 : ℝ) ^ 4 + (29 / 2 : ℝ) ^ 4)) =
        (a ^ 2 - (29 / 2 : ℝ) ^ 2) *
          (aTwoOpt + (-besselDualOpt / 135135) * (a ^ 2 + b ^ 2 + (29 / 2 : ℝ) ^ 2)) +
        (b ^ 2 - (29 / 2 : ℝ) ^ 2) *
          (aTwoOpt + (-besselDualOpt / 135135) * (b ^ 2 + 2 * (29 / 2 : ℝ) ^ 2)) := by ring
    have hB_pos := besselDualOpt_pos
    have hc1 : 0 < aTwoOpt + (-besselDualOpt / 135135) * (a ^ 2 + b ^ 2 + (29 / 2 : ℝ) ^ 2) := by nlinarith
    have hc2 : 0 < aTwoOpt + (-besselDualOpt / 135135) * (b ^ 2 + 2 * (29 / 2 : ℝ) ^ 2) := by nlinarith
    nlinarith
  have hslope : 0 < aOneOpt + aTwoOpt * (a ^ 2 + b ^ 2) +
      (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) := by linarith
  have hdiff :
      (aZeroOpt + aOneOpt * b ^ 2 + aTwoOpt * b ^ 4 + (-besselDualOpt / 135135) * b ^ 6) -
      (aZeroOpt + aOneOpt * a ^ 2 + aTwoOpt * a ^ 4 + (-besselDualOpt / 135135) * a ^ 6) =
      (b ^ 2 - a ^ 2) * (aOneOpt + aTwoOpt * (a ^ 2 + b ^ 2) +
        (-besselDualOpt / 135135) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4)) := by ring
  nlinarith

theorem extremalCubicFactor_first_pos : 0 < extremalCubicFactor firstBesselRoot := by
  unfold extremalCubicFactor aZeroOpt aThreeOpt
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have ha1_lo := aOneOpt_bounds.1; have ha1_hi := aOneOpt_bounds.2
  have ha2_lo := aTwoOpt_bounds.1; have ha2_hi := aTwoOpt_bounds.2
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz1_pos := firstBesselRoot_pos
  have h2_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h2_hi : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h4_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 4 < firstBesselRoot ^ 4 :=
    pow_lt_pow_left₀ hz1_lo (by norm_num) (by decide : 4 ≠ 0)
  have h6_hi : firstBesselRoot ^ 6 < (105128354081 / 10 ^ 10 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hz1_hi hz1_pos.le (by decide : 6 ≠ 0)

  have p1 : -(1106946034 / 10 ^ 12 : ℝ) * (105128354081 / 10 ^ 10 : ℝ) ^ 2 < aOneOpt * firstBesselRoot ^ 2 := by
    have : (-aOneOpt) * firstBesselRoot ^ 2 < (1106946034 / 10 ^ 12 : ℝ) * (105128354081 / 10 ^ 10 : ℝ) ^ 2 :=
      mul_lt_mul'' (by linarith) h2_hi (by linarith) (sq_nonneg _)
    linarith
  have p2 : (3093983715 / 10 ^ 15 : ℝ) * (105128354080 / 10 ^ 10 : ℝ) ^ 4 < aTwoOpt * firstBesselRoot ^ 4 :=
    mul_lt_mul'' ha2_lo h4_lo (by norm_num) (by norm_num)
  have p3 : -((17808471257 / 10 ^ 14 : ℝ) / 135135) * (105128354081 / 10 ^ 10 : ℝ) ^ 6 <
      (-besselDualOpt / 135135) * firstBesselRoot ^ 6 := by
    have : (besselDualOpt / 135135) * firstBesselRoot ^ 6 <
        ((17808471257 / 10 ^ 14 : ℝ) / 135135) * (105128354081 / 10 ^ 10 : ℝ) ^ 6 :=
      mul_lt_mul'' (by linarith) h6_hi (by linarith [besselDualOpt_pos]) (by positivity)
    linarith
  linarith

theorem extremalCubicFactor_neg_second_to_twenty_nine_halves {t : ℝ}
    (ht0 : secondBesselRoot ≤ t) (ht1 : t ≤ (29 : ℝ) / 2) :
    extremalCubicFactor t < 0 := by
  unfold extremalCubicFactor aZeroOpt aThreeOpt
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have ha1_lo := aOneOpt_bounds.1; have ha1_hi := aOneOpt_bounds.2
  have ha2_lo := aTwoOpt_bounds.1; have ha2_hi := aTwoOpt_bounds.2
  have hz2_lo := secondBesselRoot_gt
  have ht_lo : (142073924588 : ℝ) / 10 ^ 10 < t := lt_of_lt_of_le hz2_lo ht0
  have ht_pos : 0 < t := by linarith
  have h2_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < t ^ 2 := by nlinarith
  have h2_hi : t ^ 2 ≤ (29 / 2 : ℝ) ^ 2 := by nlinarith
  have h6_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 6 < t ^ 6 :=
    pow_lt_pow_left₀ ht_lo (by norm_num) (by decide : 6 ≠ 0)
  have hquad_neg : aOneOpt + aTwoOpt * t ^ 2 < -(456 : ℝ) / 10 ^ 6 := by nlinarith
  have hprod12 : t ^ 2 * (aOneOpt + aTwoOpt * t ^ 2) <
      (142073924588 / 10 ^ 10 : ℝ) ^ 2 * (-(456 : ℝ) / 10 ^ 6) := by
    have : ((456 : ℝ) / 10 ^ 6) * (142073924588 / 10 ^ 10 : ℝ) ^ 2 <
        (-(aOneOpt + aTwoOpt * t ^ 2)) * t ^ 2 :=
      mul_lt_mul'' (by linarith) h2_lo (by norm_num) (by norm_num)
    linarith
  have p3 : (-besselDualOpt / 135135) * t ^ 6 <
      -((17808471254 / 10 ^ 14 : ℝ) / 135135) * (142073924588 / 10 ^ 10 : ℝ) ^ 6 := by
    have : ((17808471254 / 10 ^ 14 : ℝ) / 135135) * (142073924588 / 10 ^ 10 : ℝ) ^ 6 <
        (besselDualOpt / 135135) * t ^ 6 :=
      mul_lt_mul'' (by linarith) h6_lo (by norm_num) (by norm_num)
    linarith
  nlinarith

theorem extremalCubicFactor_second_neg : extremalCubicFactor secondBesselRoot < 0 :=
  extremalCubicFactor_neg_second_to_twenty_nine_halves le_rfl
    (le_of_lt (lt_trans secondBesselRoot_lt (by norm_num)))

theorem extremalCubicFactor_third_pos : 0 < extremalCubicFactor thirdBesselRoot := by
  unfold extremalCubicFactor aZeroOpt aThreeOpt
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have ha1_lo := aOneOpt_bounds.1; have ha1_hi := aOneOpt_bounds.2
  have ha2_lo := aTwoOpt_bounds.1; have ha2_hi := aTwoOpt_bounds.2
  have hz3_lo := thirdBesselRoot_gt; have hz3_hi := thirdBesselRoot_lt
  have hz3_pos := thirdBesselRoot_pos
  have h2_hi : thirdBesselRoot ^ 2 < (176479748702 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h4_lo : (176479748701 / 10 ^ 10 : ℝ) ^ 4 < thirdBesselRoot ^ 4 :=
    pow_lt_pow_left₀ hz3_lo (by norm_num) (by decide : 4 ≠ 0)
  have h6_hi : thirdBesselRoot ^ 6 < (176479748702 / 10 ^ 10 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hz3_hi hz3_pos.le (by decide : 6 ≠ 0)
  have p1 : -(1106946034 / 10 ^ 12 : ℝ) * (176479748702 / 10 ^ 10 : ℝ) ^ 2 < aOneOpt * thirdBesselRoot ^ 2 := by
    have : (-aOneOpt) * thirdBesselRoot ^ 2 < (1106946034 / 10 ^ 12 : ℝ) * (176479748702 / 10 ^ 10 : ℝ) ^ 2 :=
      mul_lt_mul'' (by linarith) h2_hi (by linarith) (sq_nonneg _)
    linarith
  have p2 : (3093983715 / 10 ^ 15 : ℝ) * (176479748701 / 10 ^ 10 : ℝ) ^ 4 < aTwoOpt * thirdBesselRoot ^ 4 :=
    mul_lt_mul'' ha2_lo h4_lo (by norm_num) (by norm_num)
  have p3 : -((17808471257 / 10 ^ 14 : ℝ) / 135135) * (176479748702 / 10 ^ 10 : ℝ) ^ 6 <
      (-besselDualOpt / 135135) * thirdBesselRoot ^ 6 := by
    have : (besselDualOpt / 135135) * thirdBesselRoot ^ 6 <
        ((17808471257 / 10 ^ 14 : ℝ) / 135135) * (176479748702 / 10 ^ 10 : ℝ) ^ 6 :=
      mul_lt_mul'' (by linarith) h6_hi (by linarith [besselDualOpt_pos]) (by positivity)
    linarith
  linarith

theorem extremalProfile_nonneg_le_twenty_six {t : ℝ} (ht0 : 0 ≤ t) (ht26 : t ≤ 26) :
    0 ≤ extremalProfile t := by
  have hz2_lt29 : secondBesselRoot < (29 : ℝ) / 2 := lt_trans secondBesselRoot_lt (by norm_num)
  have h29_lt3 : (29 : ℝ) / 2 < thirdBesselRoot := lt_trans (by norm_num) thirdBesselRoot_gt
  have hz5_lt26 : fifthBesselRoot < 26 := lt_trans fifthBesselRoot_lt (by norm_num)
  by_cases h1 : t ≤ firstBesselRoot
  · have hanti : AntitoneOn extremalProfile (Set.Icc 0 firstBesselRoot) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        continuous_extremalProfile.continuousOn
        (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      have hq : 0 < extremalCubicFactor s :=
        lt_of_lt_of_le extremalCubicFactor_first_pos
          (extremalCubicFactor_antitone_le_second hs.1.le hs.2.le
            firstBesselRoot_lt_secondBesselRoot.le)
      have hom : 0 < omegaFifteen s := omegaFifteen_pos_of_lt_first hs.1.le hs.2
      nlinarith [mul_pos (mul_pos hs.1 hq) hom]
    rw [← extremalProfile_firstBesselRoot]
    exact hanti ⟨ht0, h1⟩ ⟨firstBesselRoot_pos.le, le_rfl⟩ h1
  · push Not at h1
    by_cases h2 : t ≤ secondBesselRoot
    · by_cases hqt : 0 ≤ extremalCubicFactor t
      · have hmono : MonotoneOn extremalProfile (Set.Icc firstBesselRoot t) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            continuous_extremalProfile.continuousOn
            (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          have hqs : 0 ≤ extremalCubicFactor s :=
            hqt.trans (extremalCubicFactor_antitone_le_second
              (firstBesselRoot_pos.le.trans hs.1.le) hs.2.le h2)
          have hom : omegaFifteen s ≤ 0 := omegaFifteen_nonpos_Icc_first_second hs.1.le (hs.2.le.trans h2)
          have hs_pos : 0 < s := firstBesselRoot_pos.trans hs.1
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hom
        rw [← extremalProfile_firstBesselRoot]
        exact hmono ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
      · push Not at hqt
        have hanti : AntitoneOn extremalProfile (Set.Icc t secondBesselRoot) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
            continuous_extremalProfile.continuousOn
            (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          have hqs : extremalCubicFactor s ≤ 0 :=
            (extremalCubicFactor_antitone_le_second ht0 hs.1.le hs.2.le).trans hqt.le
          have hom : omegaFifteen s ≤ 0 := omegaFifteen_nonpos_Icc_first_second (h1.le.trans hs.1.le) hs.2.le
          have hs_pos : 0 < s := (firstBesselRoot_pos.trans h1).trans hs.1
          exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hom
        rw [← extremalProfile_secondBesselRoot]
        exact hanti ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2
    · push Not at h2
      have h29_nn : 0 ≤ extremalProfile ((29 : ℝ) / 2) := by
        have hmono29 : MonotoneOn extremalProfile (Set.Icc secondBesselRoot ((29 : ℝ) / 2)) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            continuous_extremalProfile.continuousOn
            (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          have hqs : extremalCubicFactor s < 0 :=
            extremalCubicFactor_neg_second_to_twenty_nine_halves hs.1.le hs.2.le
          have hom : 0 ≤ omegaFifteen s :=
            omegaFifteen_nonneg_Icc_second_third hs.1.le (hs.2.le.trans h29_lt3.le)
          have hs_pos : 0 < s := secondBesselRoot_pos.trans hs.1
          exact mul_nonneg (by nlinarith) hom
        rw [← extremalProfile_secondBesselRoot]
        exact hmono29 ⟨le_rfl, hz2_lt29.le⟩ ⟨hz2_lt29.le, le_rfl⟩ hz2_lt29.le
      by_cases h29 : t ≤ (29 : ℝ) / 2
      · have hmono29 : MonotoneOn extremalProfile (Set.Icc secondBesselRoot t) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            continuous_extremalProfile.continuousOn
            (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          have hqs : extremalCubicFactor s < 0 :=
            extremalCubicFactor_neg_second_to_twenty_nine_halves hs.1.le (hs.2.le.trans h29)
          have hom : 0 ≤ omegaFifteen s :=
            omegaFifteen_nonneg_Icc_second_third hs.1.le ((hs.2.le.trans h29).trans h29_lt3.le)
          have hs_pos : 0 < s := secondBesselRoot_pos.trans hs.1
          exact mul_nonneg (by nlinarith) hom
        rw [← extremalProfile_secondBesselRoot]
        exact hmono29 ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2.le
      · push Not at h29
        by_cases h3 : t ≤ thirdBesselRoot
        · by_cases hqt : extremalCubicFactor t ≤ 0
          · have hmono : MonotoneOn extremalProfile (Set.Icc ((29 : ℝ) / 2) t) := by
              refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
                continuous_extremalProfile.continuousOn
                (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
              intro s hs
              rw [interior_Icc] at hs
              have hqs : extremalCubicFactor s ≤ 0 :=
                (extremalCubicFactor_monotone_twenty_nine_halves_to_twenty_six
                  hs.1.le hs.2.le ht26).trans hqt
              have hom : 0 ≤ omegaFifteen s :=
                omegaFifteen_nonneg_Icc_second_third (hz2_lt29.le.trans hs.1.le) (hs.2.le.trans h3)
              have hs_pos : 0 < s := by linarith [hs.1]
              exact mul_nonneg (by nlinarith) hom
            exact h29_nn.trans (hmono ⟨le_rfl, h29.le⟩ ⟨h29.le, le_rfl⟩ h29.le)
          · push Not at hqt
            have hanti : AntitoneOn extremalProfile (Set.Icc t thirdBesselRoot) := by
              refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
                continuous_extremalProfile.continuousOn
                (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
              intro s hs
              rw [interior_Icc] at hs
              have hqs : 0 < extremalCubicFactor s :=
                lt_of_lt_of_le hqt
                  (extremalCubicFactor_monotone_twenty_nine_halves_to_twenty_six
                    h29.le hs.1.le (hs.2.le.trans (by linarith [thirdBesselRoot_lt])))
              have hom : 0 ≤ omegaFifteen s :=
                omegaFifteen_nonneg_Icc_second_third (hz2_lt29.le.trans (h29.le.trans hs.1.le)) hs.2.le
              have hs_pos : 0 < s := by linarith [hs.1]
              exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hom
            exact extremalProfile_thirdBesselRoot_pos.le.trans
              (hanti ⟨le_rfl, h3⟩ ⟨h3, le_rfl⟩ h3)
        · push Not at h3
          have hA_pos : ∀ s ∈ Set.Icc thirdBesselRoot 26, 0 < extremalCubicFactor s := fun s hs =>
            lt_of_lt_of_le extremalCubicFactor_third_pos
              (extremalCubicFactor_monotone_twenty_nine_halves_to_twenty_six
                h29_lt3.le hs.1 hs.2)
          by_cases h4 : t ≤ fourthBesselRoot
          · have hmono : MonotoneOn extremalProfile (Set.Icc thirdBesselRoot t) := by
              refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
                continuous_extremalProfile.continuousOn
                (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
              intro s hs
              rw [interior_Icc] at hs
              have hqs := hA_pos s ⟨hs.1.le, hs.2.le.trans ht26⟩
              have hom := omegaFifteen_nonpos_Icc_third_fourth hs.1.le (hs.2.le.trans h4)
              have hs_pos : 0 < s := thirdBesselRoot_pos.trans hs.1
              exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hom
            exact extremalProfile_thirdBesselRoot_pos.le.trans
              (hmono ⟨le_rfl, h3.le⟩ ⟨h3.le, le_rfl⟩ h3.le)
          · push Not at h4
            by_cases h5 : t ≤ fifthBesselRoot
            · have hanti : AntitoneOn extremalProfile (Set.Icc fourthBesselRoot fifthBesselRoot) := by
                refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
                  continuous_extremalProfile.continuousOn
                  (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
                intro s hs
                rw [interior_Icc] at hs
                have hqs := hA_pos s ⟨thirdBesselRoot_lt_fourthBesselRoot.le.trans hs.1.le,
                  hs.2.le.trans hz5_lt26.le⟩
                have hom := omegaFifteen_nonneg_Icc_fourth_fifth hs.1.le hs.2.le
                have hs_pos : 0 < s := fourthBesselRoot_pos.trans hs.1
                exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hom
              rw [← extremalProfile_fifthBesselRoot]
              exact hanti ⟨h4.le, h5⟩ ⟨fourthBesselRoot_lt_fifthBesselRoot.le, le_rfl⟩ h5
            · push Not at h5
              have hmono : MonotoneOn extremalProfile (Set.Icc fifthBesselRoot 26) := by
                refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
                  continuous_extremalProfile.continuousOn
                  (fun s _ => (hasDerivAt_extremalProfile s).hasDerivWithinAt) ?_
                intro s hs
                rw [interior_Icc] at hs
                have hqs := hA_pos s
                  ⟨(thirdBesselRoot_lt_fourthBesselRoot.trans fourthBesselRoot_lt_fifthBesselRoot).le.trans hs.1.le,
                   hs.2.le⟩
                have hom := omegaFifteen_nonpos_Icc_fifth_twenty_six hs.1.le hs.2.le
                have hs_pos : 0 < s := fifthBesselRoot_pos.trans hs.1
                exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hom
              rw [← extremalProfile_fifthBesselRoot]
              exact hmono ⟨le_rfl, hz5_lt26.le⟩ ⟨h5.le, ht26⟩ h5.le

set_option maxHeartbeats 1200000 in
private theorem cs_tail_poly_neg {B a1 a2 v : ℝ}
    (hB_lo : (17808471254 : ℝ) / 10 ^ 14 < B)
    (hB_hi : B < (17808471257 : ℝ) / 10 ^ 14)
    (ha1_lo : -(1106946034 : ℝ) / 10 ^ 12 < a1)
    (ha1_hi : a1 < -(1106946033 : ℝ) / 10 ^ 12)
    (ha2_lo : (3093983715 : ℝ) / 10 ^ 15 < a2)
    (ha2_hi : a2 < (3093983716 : ℝ) / 10 ^ 15)
    (hv : 0 ≤ v) :
    (((1340491914197149151857746898557 : ℝ) * B ^ 2) + ((-8226758709777509804593692581580 : ℝ) * (B * a1)) + ((-5855764215749344690789486453762800 : ℝ) * (B * a2)) + ((-936419632443555177108536730 : ℝ) * B) + ((1169274245352960201874615696500 : ℝ) * a1 ^ 2) + ((1645745341500028165085486212615200 : ℝ) * (a1 * a2)) + ((269356001123066782049225100 : ℝ) * a1) + ((582303108958019674605420988334587200 : ℝ) * a2 ^ 2) + ((188477886077504784618854396400 : ℝ) * a2) + (15603263753399598570525 : ℝ)) +
      (((19701897607966394830233988449 : ℝ) * B ^ 2) + ((-109127138651116111476942321330 : ℝ) * (B * a1)) + ((-85905613195669535258941629719040 : ℝ) * (B * a2)) + ((-11035398797547812860628610 : ℝ) * B) + ((12120942289401655691679898200 : ℝ) * a1 ^ 2) + ((19399595332997419462673903552400 : ℝ) * (a1 * a2)) + ((2388786680609113924789650 : ℝ) * a1) + ((7687334381598514789275519481291200 : ℝ) * a2 ^ 2) + ((1940982747504198313621305600 : ℝ) * a2) + (114875519465748974625 : ℝ)) * v ^ 1 +
      (((130303554266756284716837528 : ℝ) * B ^ 2) + ((-643376282386452975493423290 : ℝ) * (B * a1)) + ((-567110801994427053868584929850 : ℝ) * (B * a2)) + ((-56898818920087256379960 : ℝ) * B) + ((53849025708094578519783225 : ℝ) * a1 ^ 2) + ((100042013502520117825151054700 : ℝ) * (a1 * a2)) + ((8827211310839990318250 : ℝ) * a1) + ((45101447716673798084143630321200 : ℝ) * a2 ^ 2) + ((8566294793633972115370650 : ℝ) * a2) + (338315928153588000 : ℝ)) * v ^ 2 +
      (((510684371331179149728477 : ℝ) * B ^ 2) + ((-2212713756269256422882700 : ℝ) * (B * a1)) + ((-2218536529198345557785353770 : ℝ) * (B * a2)) + ((-167648747681870033040 : ℝ) * B) + ((132906166959089860961625 : ℝ) * a1 ^ 2) + ((294792023183466662684280450 : ℝ) * (a1 * a2)) + ((17397026452172367000 : ℝ) * a1) + ((154344951321147918726609614400 : ℝ) * a2 ^ 2) + ((21002866929037655912250 : ℝ) * a2) + (498206890825875 : ℝ)) * v ^ 3 +
      (((1313439636598076973825 : ℝ) * B ^ 2) + ((-4892280389368660508220 : ℝ) * (B * a1)) + ((-5695486083650651774325840 : ℝ) * (B * a2)) + ((-308743292715234300 : ℝ) * B) + ((196816748805648972000 : ℝ) * a1 ^ 2) + ((542888424298403670737250 : ℝ) * (a1 * a2)) + ((19286596814735250 : ℝ) * a1) + ((339530786221851274487161725 : ℝ) * a2 ^ 2) + ((30895981305095907000 : ℝ) * a2) + (366850204875 : ℝ)) * v ^ 4 +
      (((2316342841005087405 : ℝ) * B ^ 2) + ((-7211372809753492380 : ℝ) * (B * a1)) + ((-10026159086443134955320 : ℝ) * (B * a2)) + ((-363910934155230 : ℝ) * B) + ((174875380708903875 : ℝ) * a1 ^ 2) + ((639833344728761383200 : ℝ) * (a1 * a2)) + ((11403584542350 : ℝ) * a1) + ((497903073455635491468825 : ℝ) * a2 ^ 2) + ((27268617148923150 : ℝ) * a2) + (108056025 : ℝ)) * v ^ 5 +
      (((2836776248363799 : ℝ) * B ^ 2) + ((-7086721753541430 : ℝ) * (B * a1)) + ((-12256668408438794340 : ℝ) * (B * a2)) + ((-268097840010 : ℝ) * B) + ((86321960299575 : ℝ) * a1 ^ 2) + ((471286018712158650 : ℝ) * (a1 * a2)) + ((2809456650 : ℝ) * a1) + ((486731249910766060200 : ℝ) * a2 ^ 2) + ((13370204197350 : ℝ) * a2)) * v ^ 6 +
      (((2382223867443 : ℝ) * B ^ 2) + ((-4477129847190 : ℝ) * (B * a1)) + ((-10274250975738750 : ℝ) * (B * a2)) + ((-112868910 : ℝ) * B) + ((18261468225 : ℝ) * a1 ^ 2) + ((198356067859950 : ℝ) * (a1 * a2)) + ((305856711149064075 : ℝ) * a2 ^ 2) + ((2809456650 : ℝ) * a2)) * v ^ 7 +
      (((1312808742 : ℝ) * B ^ 2) + ((-1649998350 : ℝ) * (B * a1)) + ((-5651894618370 : ℝ) * (B * a2)) + ((-20790 : ℝ) * B) + ((36522936450 : ℝ) * (a1 * a2)) + ((112107153433275 : ℝ) * a2 ^ 2)) * v ^ 8 +
      (((428715 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a1)) + ((-1842430590 : ℝ) * (B * a2)) + ((18261468225 : ℝ) * a2 ^ 2)) * v ^ 9 +
      (((63 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a2))) * v ^ 10 < 0 := by
  have hB2_lo : ((17808471254 : ℝ) / 10 ^ 14) ^ 2 < B ^ 2 := by nlinarith
  have hB2_hi : B ^ 2 < ((17808471257 : ℝ) / 10 ^ 14) ^ 2 := by nlinarith
  have ha12_lo : (-(1106946033 : ℝ) / 10 ^ 12) ^ 2 < a1 ^ 2 := by nlinarith
  have ha12_hi : a1 ^ 2 < (-(1106946034 : ℝ) / 10 ^ 12) ^ 2 := by nlinarith
  have ha22_lo : ((3093983715 : ℝ) / 10 ^ 15) ^ 2 < a2 ^ 2 := by nlinarith
  have ha22_hi : a2 ^ 2 < ((3093983716 : ℝ) / 10 ^ 15) ^ 2 := by nlinarith
  have hBa1_lo : ((17808471257 : ℝ) / 10 ^ 14) * (-(1106946034 : ℝ) / 10 ^ 12) < B * a1 := by
    have : (-a1) * B < ((1106946034 : ℝ) / 10 ^ 12) * ((17808471257 : ℝ) / 10 ^ 14) :=
      mul_lt_mul'' (by linarith) hB_hi (by linarith) (by linarith)
    linarith
  have hBa1_hi : B * a1 < ((17808471254 : ℝ) / 10 ^ 14) * (-(1106946033 : ℝ) / 10 ^ 12) := by
    have : ((1106946033 : ℝ) / 10 ^ 12) * ((17808471254 : ℝ) / 10 ^ 14) < (-a1) * B :=
      mul_lt_mul'' (by linarith) hB_lo (by norm_num) (by norm_num)
    linarith
  have hBa2_lo : ((17808471254 : ℝ) / 10 ^ 14) * ((3093983715 : ℝ) / 10 ^ 15) < B * a2 :=
    mul_lt_mul'' hB_lo ha2_lo (by norm_num) (by norm_num)
  have hBa2_hi : B * a2 < ((17808471257 : ℝ) / 10 ^ 14) * ((3093983716 : ℝ) / 10 ^ 15) :=
    mul_lt_mul'' hB_hi ha2_hi (by linarith) (by linarith)
  have ha1a2_lo : (-(1106946034 : ℝ) / 10 ^ 12) * ((3093983716 : ℝ) / 10 ^ 15) < a1 * a2 := by
    have : (-a1) * a2 < ((1106946034 : ℝ) / 10 ^ 12) * ((3093983716 : ℝ) / 10 ^ 15) :=
      mul_lt_mul'' (by linarith) ha2_hi (by linarith) (by linarith)
    linarith
  have ha1a2_hi : a1 * a2 < (-(1106946033 : ℝ) / 10 ^ 12) * ((3093983715 : ℝ) / 10 ^ 15) := by
    have : ((1106946033 : ℝ) / 10 ^ 12) * ((3093983715 : ℝ) / 10 ^ 15) < (-a1) * a2 :=
      mul_lt_mul'' (by linarith) ha2_lo (by norm_num) (by norm_num)
    linarith
  have hc0 : (((1340491914197149151857746898557 : ℝ) * B ^ 2) + ((-8226758709777509804593692581580 : ℝ) * (B * a1)) + ((-5855764215749344690789486453762800 : ℝ) * (B * a2)) + ((-936419632443555177108536730 : ℝ) * B) + ((1169274245352960201874615696500 : ℝ) * a1 ^ 2) + ((1645745341500028165085486212615200 : ℝ) * (a1 * a2)) + ((269356001123066782049225100 : ℝ) * a1) + ((582303108958019674605420988334587200 : ℝ) * a2 ^ 2) + ((188477886077504784618854396400 : ℝ) * a2) + (15603263753399598570525 : ℝ)) < 0 := by linarith
  have hc1 : (((19701897607966394830233988449 : ℝ) * B ^ 2) + ((-109127138651116111476942321330 : ℝ) * (B * a1)) + ((-85905613195669535258941629719040 : ℝ) * (B * a2)) + ((-11035398797547812860628610 : ℝ) * B) + ((12120942289401655691679898200 : ℝ) * a1 ^ 2) + ((19399595332997419462673903552400 : ℝ) * (a1 * a2)) + ((2388786680609113924789650 : ℝ) * a1) + ((7687334381598514789275519481291200 : ℝ) * a2 ^ 2) + ((1940982747504198313621305600 : ℝ) * a2) + (114875519465748974625 : ℝ)) < 0 := by linarith
  have hc2 : (((130303554266756284716837528 : ℝ) * B ^ 2) + ((-643376282386452975493423290 : ℝ) * (B * a1)) + ((-567110801994427053868584929850 : ℝ) * (B * a2)) + ((-56898818920087256379960 : ℝ) * B) + ((53849025708094578519783225 : ℝ) * a1 ^ 2) + ((100042013502520117825151054700 : ℝ) * (a1 * a2)) + ((8827211310839990318250 : ℝ) * a1) + ((45101447716673798084143630321200 : ℝ) * a2 ^ 2) + ((8566294793633972115370650 : ℝ) * a2) + (338315928153588000 : ℝ)) < 0 := by linarith
  have hc3 : (((510684371331179149728477 : ℝ) * B ^ 2) + ((-2212713756269256422882700 : ℝ) * (B * a1)) + ((-2218536529198345557785353770 : ℝ) * (B * a2)) + ((-167648747681870033040 : ℝ) * B) + ((132906166959089860961625 : ℝ) * a1 ^ 2) + ((294792023183466662684280450 : ℝ) * (a1 * a2)) + ((17397026452172367000 : ℝ) * a1) + ((154344951321147918726609614400 : ℝ) * a2 ^ 2) + ((21002866929037655912250 : ℝ) * a2) + (498206890825875 : ℝ)) < 0 := by linarith
  have hc4 : (((1313439636598076973825 : ℝ) * B ^ 2) + ((-4892280389368660508220 : ℝ) * (B * a1)) + ((-5695486083650651774325840 : ℝ) * (B * a2)) + ((-308743292715234300 : ℝ) * B) + ((196816748805648972000 : ℝ) * a1 ^ 2) + ((542888424298403670737250 : ℝ) * (a1 * a2)) + ((19286596814735250 : ℝ) * a1) + ((339530786221851274487161725 : ℝ) * a2 ^ 2) + ((30895981305095907000 : ℝ) * a2) + (366850204875 : ℝ)) < 0 := by linarith
  have hc5 : (((2316342841005087405 : ℝ) * B ^ 2) + ((-7211372809753492380 : ℝ) * (B * a1)) + ((-10026159086443134955320 : ℝ) * (B * a2)) + ((-363910934155230 : ℝ) * B) + ((174875380708903875 : ℝ) * a1 ^ 2) + ((639833344728761383200 : ℝ) * (a1 * a2)) + ((11403584542350 : ℝ) * a1) + ((497903073455635491468825 : ℝ) * a2 ^ 2) + ((27268617148923150 : ℝ) * a2) + (108056025 : ℝ)) < 0 := by linarith
  have hc6 : (((2836776248363799 : ℝ) * B ^ 2) + ((-7086721753541430 : ℝ) * (B * a1)) + ((-12256668408438794340 : ℝ) * (B * a2)) + ((-268097840010 : ℝ) * B) + ((86321960299575 : ℝ) * a1 ^ 2) + ((471286018712158650 : ℝ) * (a1 * a2)) + ((2809456650 : ℝ) * a1) + ((486731249910766060200 : ℝ) * a2 ^ 2) + ((13370204197350 : ℝ) * a2)) < 0 := by linarith
  have hc7 : (((2382223867443 : ℝ) * B ^ 2) + ((-4477129847190 : ℝ) * (B * a1)) + ((-10274250975738750 : ℝ) * (B * a2)) + ((-112868910 : ℝ) * B) + ((18261468225 : ℝ) * a1 ^ 2) + ((198356067859950 : ℝ) * (a1 * a2)) + ((305856711149064075 : ℝ) * a2 ^ 2) + ((2809456650 : ℝ) * a2)) < 0 := by linarith
  have hc8 : (((1312808742 : ℝ) * B ^ 2) + ((-1649998350 : ℝ) * (B * a1)) + ((-5651894618370 : ℝ) * (B * a2)) + ((-20790 : ℝ) * B) + ((36522936450 : ℝ) * (a1 * a2)) + ((112107153433275 : ℝ) * a2 ^ 2)) < 0 := by linarith
  have hc9 : (((428715 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a1)) + ((-1842430590 : ℝ) * (B * a2)) + ((18261468225 : ℝ) * a2 ^ 2)) < 0 := by linarith
  have hc10 : (((63 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a2))) < 0 := by linarith
  have ht1 : (((19701897607966394830233988449 : ℝ) * B ^ 2) + ((-109127138651116111476942321330 : ℝ) * (B * a1)) + ((-85905613195669535258941629719040 : ℝ) * (B * a2)) + ((-11035398797547812860628610 : ℝ) * B) + ((12120942289401655691679898200 : ℝ) * a1 ^ 2) + ((19399595332997419462673903552400 : ℝ) * (a1 * a2)) + ((2388786680609113924789650 : ℝ) * a1) + ((7687334381598514789275519481291200 : ℝ) * a2 ^ 2) + ((1940982747504198313621305600 : ℝ) * a2) + (114875519465748974625 : ℝ)) * v ^ 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc1.le (pow_nonneg hv 1)
  have ht2 : (((130303554266756284716837528 : ℝ) * B ^ 2) + ((-643376282386452975493423290 : ℝ) * (B * a1)) + ((-567110801994427053868584929850 : ℝ) * (B * a2)) + ((-56898818920087256379960 : ℝ) * B) + ((53849025708094578519783225 : ℝ) * a1 ^ 2) + ((100042013502520117825151054700 : ℝ) * (a1 * a2)) + ((8827211310839990318250 : ℝ) * a1) + ((45101447716673798084143630321200 : ℝ) * a2 ^ 2) + ((8566294793633972115370650 : ℝ) * a2) + (338315928153588000 : ℝ)) * v ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc2.le (pow_nonneg hv 2)
  have ht3 : (((510684371331179149728477 : ℝ) * B ^ 2) + ((-2212713756269256422882700 : ℝ) * (B * a1)) + ((-2218536529198345557785353770 : ℝ) * (B * a2)) + ((-167648747681870033040 : ℝ) * B) + ((132906166959089860961625 : ℝ) * a1 ^ 2) + ((294792023183466662684280450 : ℝ) * (a1 * a2)) + ((17397026452172367000 : ℝ) * a1) + ((154344951321147918726609614400 : ℝ) * a2 ^ 2) + ((21002866929037655912250 : ℝ) * a2) + (498206890825875 : ℝ)) * v ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc3.le (pow_nonneg hv 3)
  have ht4 : (((1313439636598076973825 : ℝ) * B ^ 2) + ((-4892280389368660508220 : ℝ) * (B * a1)) + ((-5695486083650651774325840 : ℝ) * (B * a2)) + ((-308743292715234300 : ℝ) * B) + ((196816748805648972000 : ℝ) * a1 ^ 2) + ((542888424298403670737250 : ℝ) * (a1 * a2)) + ((19286596814735250 : ℝ) * a1) + ((339530786221851274487161725 : ℝ) * a2 ^ 2) + ((30895981305095907000 : ℝ) * a2) + (366850204875 : ℝ)) * v ^ 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc4.le (pow_nonneg hv 4)
  have ht5 : (((2316342841005087405 : ℝ) * B ^ 2) + ((-7211372809753492380 : ℝ) * (B * a1)) + ((-10026159086443134955320 : ℝ) * (B * a2)) + ((-363910934155230 : ℝ) * B) + ((174875380708903875 : ℝ) * a1 ^ 2) + ((639833344728761383200 : ℝ) * (a1 * a2)) + ((11403584542350 : ℝ) * a1) + ((497903073455635491468825 : ℝ) * a2 ^ 2) + ((27268617148923150 : ℝ) * a2) + (108056025 : ℝ)) * v ^ 5 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc5.le (pow_nonneg hv 5)
  have ht6 : (((2836776248363799 : ℝ) * B ^ 2) + ((-7086721753541430 : ℝ) * (B * a1)) + ((-12256668408438794340 : ℝ) * (B * a2)) + ((-268097840010 : ℝ) * B) + ((86321960299575 : ℝ) * a1 ^ 2) + ((471286018712158650 : ℝ) * (a1 * a2)) + ((2809456650 : ℝ) * a1) + ((486731249910766060200 : ℝ) * a2 ^ 2) + ((13370204197350 : ℝ) * a2)) * v ^ 6 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc6.le (pow_nonneg hv 6)
  have ht7 : (((2382223867443 : ℝ) * B ^ 2) + ((-4477129847190 : ℝ) * (B * a1)) + ((-10274250975738750 : ℝ) * (B * a2)) + ((-112868910 : ℝ) * B) + ((18261468225 : ℝ) * a1 ^ 2) + ((198356067859950 : ℝ) * (a1 * a2)) + ((305856711149064075 : ℝ) * a2 ^ 2) + ((2809456650 : ℝ) * a2)) * v ^ 7 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc7.le (pow_nonneg hv 7)
  have ht8 : (((1312808742 : ℝ) * B ^ 2) + ((-1649998350 : ℝ) * (B * a1)) + ((-5651894618370 : ℝ) * (B * a2)) + ((-20790 : ℝ) * B) + ((36522936450 : ℝ) * (a1 * a2)) + ((112107153433275 : ℝ) * a2 ^ 2)) * v ^ 8 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc8.le (pow_nonneg hv 8)
  have ht9 : (((428715 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a1)) + ((-1842430590 : ℝ) * (B * a2)) + ((18261468225 : ℝ) * a2 ^ 2)) * v ^ 9 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc9.le (pow_nonneg hv 9)
  have ht10 : (((63 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a2))) * v ^ 10 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc10.le (pow_nonneg hv 10)
  linarith

set_option maxHeartbeats 1200000 in
theorem extremalProfile_pos_of_ge_twenty_six {t : ℝ} (ht : 26 ≤ t) :
    0 < extremalProfile t := by
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  let B := besselDualOpt
  let a1 := aOneOpt
  let a2 := aTwoOpt
  let α_num : ℝ :=
    (-189 * B - 135135 * a2) * t ^ 9 +
      (2079 * B - 135135 * a1 + 20675655 * a2) * t ^ 7 +
      (-22869 * B + 19864845 * a1 - 93648555 * a2 - 10395) * t ^ 5 +
      (2401245 * B - 468242775 * a1 - 11237826600 * a2 + 1091475) * t ^ 3 +
      (-21611205 * B + 2809456650 * a1 + 101140439400 * a2 - 9823275) * t
  let β_num : ℝ :=
    (-21 * B) * t ^ 10 +
      (882 * B + 2567565 * a2) * t ^ 8 +
      (-2079 * B + 2297295 * a1 - 87567480 * a2) * t ^ 6 +
      (343035 * B - 113513400 * a1 - 1404728325 * a2 + 155925) * t ^ 4 +
      (-9604980 * B + 1404728325 * a1 + 44951306400 * a2 - 4365900) * t ^ 2 +
      (21611205 * B - 2809456650 * a1 - 101140439400 * a2 + 9823275)
  let α : ℝ := α_num / t ^ 11
  let β : ℝ := β_num / t ^ 11
  have ht11_ne : t ^ 11 ≠ 0 := pow_ne_zero 11 ht_ne
  have hdecomp : extremalProfile t = B + (B + α) * Real.cos t + β * Real.sin t := by
    refine mul_left_cancel₀ ht11_ne ?_
    rw [extremalProfile_eq, omegaThirteen_of_ne_zero ht_ne, omegaEleven_of_ne_zero ht_ne,
      omegaNine_of_ne_zero ht_ne, omegaSeven_of_ne_zero ht_ne,
      omegaFive_of_ne_zero ht_ne, Real.sinc_of_ne_zero ht_ne]
    dsimp only [α, β, α_num, β_num, B, a1, a2]
    unfold cThirteenOpt cElevenOpt cNineOpt cSevenOpt cFiveOpt cThreeOpt
      dOneOpt dTwoOpt dThreeOpt dFourOpt aThreeOpt
    field_simp [ht_ne]
    ring
  let v : ℝ := t ^ 2 - 676
  have hv : 0 ≤ v := by dsimp [v]; nlinarith
  have ht22_ne : t ^ 22 ≠ 0 := pow_ne_zero 22 ht_ne
  have hcs_clear : t ^ 22 * (2 * B * α + α ^ 2 + β ^ 2) =
      2 * B * t ^ 11 * α_num + α_num ^ 2 + β_num ^ 2 := by
    dsimp only [α, β]
    field_simp [ht_ne]
  have hcs_poly :
      t ^ 22 * (2 * B * α + α ^ 2 + β ^ 2) =
        (((1340491914197149151857746898557 : ℝ) * B ^ 2) + ((-8226758709777509804593692581580 : ℝ) * (B * a1)) + ((-5855764215749344690789486453762800 : ℝ) * (B * a2)) + ((-936419632443555177108536730 : ℝ) * B) + ((1169274245352960201874615696500 : ℝ) * a1 ^ 2) + ((1645745341500028165085486212615200 : ℝ) * (a1 * a2)) + ((269356001123066782049225100 : ℝ) * a1) + ((582303108958019674605420988334587200 : ℝ) * a2 ^ 2) + ((188477886077504784618854396400 : ℝ) * a2) + (15603263753399598570525 : ℝ)) +
      (((19701897607966394830233988449 : ℝ) * B ^ 2) + ((-109127138651116111476942321330 : ℝ) * (B * a1)) + ((-85905613195669535258941629719040 : ℝ) * (B * a2)) + ((-11035398797547812860628610 : ℝ) * B) + ((12120942289401655691679898200 : ℝ) * a1 ^ 2) + ((19399595332997419462673903552400 : ℝ) * (a1 * a2)) + ((2388786680609113924789650 : ℝ) * a1) + ((7687334381598514789275519481291200 : ℝ) * a2 ^ 2) + ((1940982747504198313621305600 : ℝ) * a2) + (114875519465748974625 : ℝ)) * v ^ 1 +
      (((130303554266756284716837528 : ℝ) * B ^ 2) + ((-643376282386452975493423290 : ℝ) * (B * a1)) + ((-567110801994427053868584929850 : ℝ) * (B * a2)) + ((-56898818920087256379960 : ℝ) * B) + ((53849025708094578519783225 : ℝ) * a1 ^ 2) + ((100042013502520117825151054700 : ℝ) * (a1 * a2)) + ((8827211310839990318250 : ℝ) * a1) + ((45101447716673798084143630321200 : ℝ) * a2 ^ 2) + ((8566294793633972115370650 : ℝ) * a2) + (338315928153588000 : ℝ)) * v ^ 2 +
      (((510684371331179149728477 : ℝ) * B ^ 2) + ((-2212713756269256422882700 : ℝ) * (B * a1)) + ((-2218536529198345557785353770 : ℝ) * (B * a2)) + ((-167648747681870033040 : ℝ) * B) + ((132906166959089860961625 : ℝ) * a1 ^ 2) + ((294792023183466662684280450 : ℝ) * (a1 * a2)) + ((17397026452172367000 : ℝ) * a1) + ((154344951321147918726609614400 : ℝ) * a2 ^ 2) + ((21002866929037655912250 : ℝ) * a2) + (498206890825875 : ℝ)) * v ^ 3 +
      (((1313439636598076973825 : ℝ) * B ^ 2) + ((-4892280389368660508220 : ℝ) * (B * a1)) + ((-5695486083650651774325840 : ℝ) * (B * a2)) + ((-308743292715234300 : ℝ) * B) + ((196816748805648972000 : ℝ) * a1 ^ 2) + ((542888424298403670737250 : ℝ) * (a1 * a2)) + ((19286596814735250 : ℝ) * a1) + ((339530786221851274487161725 : ℝ) * a2 ^ 2) + ((30895981305095907000 : ℝ) * a2) + (366850204875 : ℝ)) * v ^ 4 +
      (((2316342841005087405 : ℝ) * B ^ 2) + ((-7211372809753492380 : ℝ) * (B * a1)) + ((-10026159086443134955320 : ℝ) * (B * a2)) + ((-363910934155230 : ℝ) * B) + ((174875380708903875 : ℝ) * a1 ^ 2) + ((639833344728761383200 : ℝ) * (a1 * a2)) + ((11403584542350 : ℝ) * a1) + ((497903073455635491468825 : ℝ) * a2 ^ 2) + ((27268617148923150 : ℝ) * a2) + (108056025 : ℝ)) * v ^ 5 +
      (((2836776248363799 : ℝ) * B ^ 2) + ((-7086721753541430 : ℝ) * (B * a1)) + ((-12256668408438794340 : ℝ) * (B * a2)) + ((-268097840010 : ℝ) * B) + ((86321960299575 : ℝ) * a1 ^ 2) + ((471286018712158650 : ℝ) * (a1 * a2)) + ((2809456650 : ℝ) * a1) + ((486731249910766060200 : ℝ) * a2 ^ 2) + ((13370204197350 : ℝ) * a2)) * v ^ 6 +
      (((2382223867443 : ℝ) * B ^ 2) + ((-4477129847190 : ℝ) * (B * a1)) + ((-10274250975738750 : ℝ) * (B * a2)) + ((-112868910 : ℝ) * B) + ((18261468225 : ℝ) * a1 ^ 2) + ((198356067859950 : ℝ) * (a1 * a2)) + ((305856711149064075 : ℝ) * a2 ^ 2) + ((2809456650 : ℝ) * a2)) * v ^ 7 +
      (((1312808742 : ℝ) * B ^ 2) + ((-1649998350 : ℝ) * (B * a1)) + ((-5651894618370 : ℝ) * (B * a2)) + ((-20790 : ℝ) * B) + ((36522936450 : ℝ) * (a1 * a2)) + ((112107153433275 : ℝ) * a2 ^ 2)) * v ^ 8 +
      (((428715 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a1)) + ((-1842430590 : ℝ) * (B * a2)) + ((18261468225 : ℝ) * a2 ^ 2)) * v ^ 9 +
      (((63 : ℝ) * B ^ 2) + ((-270270 : ℝ) * (B * a2))) * v ^ 10 := by
    rw [hcs_clear]
    dsimp only [α_num, β_num, v]
    ring
  have hprod_neg : t ^ 22 * (2 * B * α + α ^ 2 + β ^ 2) < 0 := by
    rw [hcs_poly]
    exact cs_tail_poly_neg besselDualOpt_gt_tight besselDualOpt_lt_tight
      aOneOpt_bounds.1 aOneOpt_bounds.2 aTwoOpt_bounds.1 aTwoOpt_bounds.2 hv
  have ht22_pos : 0 < t ^ 22 := pow_pos ht_pos 22
  have hcs_neg : 2 * B * α + α ^ 2 + β ^ 2 < 0 := by
    by_contra hge; push Not at hge
    linarith [mul_nonneg ht22_pos.le hge]
  have hlagrange :
      ((B + α) * Real.cos t + β * Real.sin t) ^ 2 +
        ((B + α) * Real.sin t - β * Real.cos t) ^ 2 =
      ((B + α) ^ 2 + β ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hlagrange
  have hsq_lt : ((B + α) * Real.cos t + β * Real.sin t) ^ 2 < B ^ 2 := by
    nlinarith [sq_nonneg ((B + α) * Real.sin t - β * Real.cos t)]
  have hB_pos : 0 < B := besselDualOpt_pos
  rw [hdecomp]
  nlinarith [sq_nonneg (B + ((B + α) * Real.cos t + β * Real.sin t))]

/-- **Global Nonnegativity of the 13D Extremal Bessel Dual Profile `H₁₃*` on `[0, ∞)`**. -/
theorem extremalProfile_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extremalProfile t := by
  by_cases h26 : t ≤ 26
  · exact extremalProfile_nonneg_le_twenty_six ht h26
  · push Not at h26
    exact (extremalProfile_pos_of_ge_twenty_six h26.le).le

end

end TruthMines.UnitDistanceDensityThirteenDim
