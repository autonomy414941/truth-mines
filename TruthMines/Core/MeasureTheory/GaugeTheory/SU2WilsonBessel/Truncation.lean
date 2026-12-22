module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion

/-!
# Certified finite Wilson character approximants with rational coefficients

At the retained spins use the midpoint of the existing rational enclosure.
Combine its error on all holonomies with the uniform spin tail from the exact
expansion. The result encloses the normalized Wilson kernel for every real
coupling in the input rational interval and every actual SU(2) plaquette.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open Set

/-- Rational midpoint of the coefficient enclosure, at the chosen depth. -/
def wilsonCoefficientMidpoint (x y : ℚ) (d m : ℕ) : ℚ :=
  ((normalizedRationalBounds x d m).1 + (normalizedRationalBounds y d m).2) / 2

/-- Finite Weyl expansion with rational coefficient midpoints. The character
values are still evaluated on the actual group element, not on approximate
matrix data. -/
noncomputable def wilsonRationalCharacterTruncation (x y : ℚ) (d N : ℕ) (U : SUN 2) : ℝ :=
  ∑ m ∈ Finset.range N,
    ((m+1 : ℕ) : ℝ) * (wilsonCoefficientMidpoint x y d m : ℝ) * spinCharacter m U

/-- Exact rational error budget: geometric spin tail plus the weighted sum
of half-widths for the retained spins. -/
def wilsonRationalCharacterError (x y : ℚ) (d N : ℕ) : ℚ :=
  2 * (((N+1 : ℕ) : ℚ) * (y/2)^N / (N.factorial : ℚ)) +
    ∑ m ∈ Finset.range N, ((m+1 : ℕ) : ℚ)^2 *
      (((normalizedRationalBounds y d m).2 - (normalizedRationalBounds x d m).1) / 2)

private theorem wilsonSpinMajorant_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    wilsonSpinMajorant a m ≤ wilsonSpinMajorant b m := by
  unfold wilsonSpinMajorant
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg ha (by norm_num))
      (div_le_div_of_nonneg_right hab (by norm_num)) m) (by positivity)

private theorem wilsonCoefficientMidpoint_error {x y : ℚ} (hx : 0 ≤ x) {β : ℝ}
    (hβ : β ∈ Icc (x : ℝ) (y : ℝ)) (d m : ℕ) :
    |wilsonNormalizedCoeff m β - (wilsonCoefficientMidpoint x y d m : ℝ)| ≤
      (((normalizedRationalBounds y d m).2 : ℝ) -
        ((normalizedRationalBounds x d m).1 : ℝ)) / 2 := by
  have h := wilsonNormalizedCoeff_mem_rationalInterval hx d m hβ
  rw [abs_le]
  simp only [wilsonCoefficientMidpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  constructor <;> linarith only [h.1,h.2]

private theorem wilsonCharacterTermMidpoint_error {x y : ℚ} (hx : 0 ≤ x) {β : ℝ}
    (hβ : β ∈ Icc (x : ℝ) (y : ℝ)) (d m : ℕ) (U : SUN 2) :
    |((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β * spinCharacter m U -
      ((m+1 : ℕ) : ℝ) * (wilsonCoefficientMidpoint x y d m : ℝ) * spinCharacter m U| ≤
      ((m+1 : ℕ) : ℝ)^2 *
        ((((normalizedRationalBounds y d m).2 : ℝ) -
          ((normalizedRationalBounds x d m).1 : ℝ)) / 2) := by
  let M := ((m+1 : ℕ) : ℝ)
  let w := ((((normalizedRationalBounds y d m).2 : ℝ) -
    ((normalizedRationalBounds x d m).1 : ℝ)) / 2)
  let z := wilsonNormalizedCoeff m β - (wilsonCoefficientMidpoint x y d m : ℝ)
  have hz : |z| ≤ w := wilsonCoefficientMidpoint_error hx hβ d m
  have hw := (abs_nonneg z).trans hz
  have hM : 0 ≤ M := by dsimp [M]; positivity
  change |M * wilsonNormalizedCoeff m β * spinCharacter m U -
      M * (wilsonCoefficientMidpoint x y d m : ℝ) * spinCharacter m U| ≤ M^2*w
  rw [show M * wilsonNormalizedCoeff m β * spinCharacter m U -
      M * (wilsonCoefficientMidpoint x y d m : ℝ) * spinCharacter m U =
        M * z * spinCharacter m U by dsimp [z]; ring,
      abs_mul, abs_mul, abs_of_nonneg hM]
  calc
    _ ≤ (M*w)*M := mul_le_mul (mul_le_mul_of_nonneg_left hz hM)
      (abs_spinCharacter_le m U) (abs_nonneg _) (mul_nonneg hM hw)
    _ = _ := by ring

/-- One-call uniform error for the actual normalized Wilson kernel: the real
coupling can range over the rational input interval and the output error is
a computable rational, independent of the plaquette holonomy. -/
theorem wilsonRationalCharacterTruncation_error {x y : ℚ} (hx : 0 ≤ x) {β : ℝ}
    (hβ : β ∈ Icc (x : ℝ) (y : ℝ)) (d N : ℕ) (hN : 2*y ≤ ((N+1 : ℕ) : ℚ)) (U : SUN 2) :
    |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β -
        wilsonRationalCharacterTruncation x y d N U| ≤
      (wilsonRationalCharacterError x y d N : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hβ0 := hxR.trans hβ.1
  have hNr : 2 * (y : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hNβ := (mul_le_mul_of_nonneg_left hβ.2 (by norm_num : (0 : ℝ) ≤ 2)).trans hNr
  let f (m : ℕ) := ((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β * spinCharacter m U
  let g (m : ℕ) := ((m+1 : ℕ) : ℝ) * (wilsonCoefficientMidpoint x y d m : ℝ) * spinCharacter m U
  let w (m : ℕ) := ((m+1 : ℕ) : ℝ)^2 *
    ((((normalizedRationalBounds y d m).2 : ℝ) - ((normalizedRationalBounds x d m).1 : ℝ)) / 2)
  have hTail : |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β - ∑ m ∈ Finset.range N, f m| ≤
      2*wilsonSpinMajorant (y : ℝ) N :=
    (wilsonNormalizedCharacterExpansion_tail_bound hβ0 N hNβ U).trans
      (mul_le_mul_of_nonneg_left (wilsonSpinMajorant_mono hβ0 hβ.2 N) (by norm_num))
  have hFinite : |(∑ m ∈ Finset.range N, f m) - ∑ m ∈ Finset.range N, g m| ≤
      ∑ m ∈ Finset.range N, w m := by
    rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ => by
      rw [Real.norm_eq_abs]
      exact wilsonCharacterTermMidpoint_error hx hβ d m U
  change |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β - (∑ m ∈ Finset.range N, g m)| ≤ _
  calc
    _ ≤ |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β - ∑ m ∈ Finset.range N, f m| +
        |(∑ m ∈ Finset.range N, f m) - ∑ m ∈ Finset.range N, g m| := by
      have e : wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β -
          (∑ m ∈ Finset.range N, g m) =
          (wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β - ∑ m ∈ Finset.range N, f m) +
          ((∑ m ∈ Finset.range N, f m) - ∑ m ∈ Finset.range N, g m) := by ring
      conv_lhs => rw [e]
      exact abs_add_le _ _
    _ ≤ 2 * wilsonSpinMajorant (y : ℝ) N + ∑ m ∈ Finset.range N, w m := add_le_add hTail hFinite
    _ = _ := by push_cast [wilsonRationalCharacterError, wilsonSpinMajorant, w]; rfl


/-- At beta 2.4, the first sixteen spin sectors and depth twelve give an error at most
`3.1 * 10^-11`, uniformly over the plaquette holonomy. -/
theorem wilsonRationalCharacterTruncation_twoPointFour (U : SUN 2) :
    |wilsonPlaquetteKernel (12/5 : ℝ) U / wilsonCharacterCoeff 0 (12/5 : ℝ) -
      wilsonRationalCharacterTruncation (12/5) (12/5) 12 16 U| ≤
      (31/1000000000000 : ℝ) := by
  have h := wilsonRationalCharacterTruncation_error (x := (12/5 : ℚ)) (y := (12/5 : ℚ))
    (by norm_num) (β := ((12/5 : ℚ) : ℝ)) ⟨le_rfl, le_rfl⟩ 12 16 (by norm_num) U
  have hq : wilsonRationalCharacterError (12/5) (12/5) 12 16 ≤ (31/1000000000000 : ℚ) := by
    decide +kernel
  have hCast : (wilsonRationalCharacterError (12/5) (12/5) 12 16 : ℝ) ≤
      ((31/1000000000000 : ℚ) : ℝ) := by exact_mod_cast hq
  have hR : (wilsonRationalCharacterError (12/5) (12/5) 12 16 : ℝ) ≤
      (31/1000000000000 : ℝ) := by simpa using hCast
  simpa using h.trans hR


/-- The same certification method works for a coupling only known within
`[2.399,2.401]`. The larger budget includes actual coupling uncertainty. -/
theorem wilsonRationalCharacterTruncation_uncertainCoupling {β : ℝ}
    (hβ : β ∈ Icc (2399/1000 : ℝ) (2401/1000 : ℝ)) (U : SUN 2) :
    |wilsonPlaquetteKernel β U / wilsonCharacterCoeff 0 β -
      wilsonRationalCharacterTruncation (2399/1000) (2401/1000) 10 12 U| ≤ (3/1000 : ℝ) := by
  have h := wilsonRationalCharacterTruncation_error (x := (2399/1000 : ℚ)) (y := (2401/1000 : ℚ))
    (by norm_num) (β := β) (by simpa using hβ) 10 12 (by norm_num) U
  have hq : wilsonRationalCharacterError (2399/1000) (2401/1000) 10 12 ≤ (3/1000 : ℚ) := by
    decide +kernel
  have hCast : (wilsonRationalCharacterError (2399/1000) (2401/1000) 10 12 : ℝ) ≤
      ((3/1000 : ℚ) : ℝ) := by exact_mod_cast hq
  have hR : (wilsonRationalCharacterError (2399/1000) (2401/1000) 10 12 : ℝ) ≤
      (3/1000 : ℝ) := by simpa using hCast
  exact h.trans hR

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
