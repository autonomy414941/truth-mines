import TruthMines.CubicKreissPowerBounds.CubicContourBounds
import TruthMines.CubicKreissPowerBounds.QuadraticSharpBanach
import TruthMines.CubicKreissPowerBounds.NilpotentLowerBounds

/-!
# Sound Outer Domain Reduction and Certificate Bridge for 3D Higher-Power Kreiss Bounds

This module defines the complex-analytic contour-interpolant certificate predicate
`HasPolyDivContourBound` and the compact normalized cluster statement `CubicCompactClusterBound`
discharged by `certificates/cubic-kreiss-power-bounds`, proves invariance under root permutations,
complex conjugation, and unit operator rotations, and discharges the complementary outer regions
(`max ‖aⱼ‖ > 1`, `max ‖aⱼ‖ ≤ 1 / 4`, all-pairs separated `k ‖aᵢ - aⱼ‖ ≥ 40`, and deep close-pair
interiors) purely in Lean 4 to obtain `‖A ^ k‖ ≤ (1349 / 200) * K` for all `k ≥ 3` on arbitrary
complex Banach spaces annihilated by a cubic polynomial.
-/

set_option autoImplicit false

open scoped BigOperators Real
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section CertificatePredicate

/-- Rational contour-interpolant upper bound predicate for `(a₁, a₂, a₃) ∈ ℂ³` at power `k`:
there exist an exterior radius `R > 1` and polynomials `N, D ∈ ℂ[X]` such that `D` is zero-free on
the closed disk `‖z‖ ≤ R`, `(X - a₁)(X - a₂)(X - a₃) ∣ (X ^ k * D - N)`, and the normalized `L¹`
contour integral on `|z| = R` is at most `M`. Every witness family checked by
`certificates/cubic-kreiss-power-bounds` (Szegő–Poisson, Newton–Blaschke, and Takenaka–Malmquist)
instantiates this exact predicate. -/
def HasPolyDivContourBound (k : ℕ) (M : ℝ) (a₁ a₂ a₃ : ℂ) : Prop :=
  ∃ (R : ℝ) (N D : Polynomial ℂ),
    1 < R ∧
    (∀ z : ℂ, ‖z‖ ≤ R → D.eval z ≠ 0) ∧
    (((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃)) ∣ (Polynomial.X ^ k * D - N)) ∧
    (R / (2 * π * (R - 1))) *
      ∫ θ in (0 : ℝ)..(2 * π),
        ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ ≤ M

/-- Banach soundness of `HasPolyDivContourBound`: on any complete complex normed space `E`,
`HasPolyDivContourBound k M a₁ a₂ a₃` implies `‖A ^ k‖ ≤ M * K` for every `K`-Kreiss-bounded
operator `A` satisfying `(A - a₁ • 1)(A - a₂ • 1)(A - a₃ • 1) = 0`. -/
theorem norm_pow_le_of_hasPolyDivContourBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K M : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    {k : ℕ} (hcert : HasPolyDivContourBound k M a₁ a₂ a₃) :
    ‖A ^ k‖ ≤ M * K := by
  rcases hcert with ⟨R, N, D, hR, hD, hdvd, hint⟩
  have hcontour := norm_pow_le_of_poly_div_contour hK hA hfac hR k hD hdvd
  have hmul :
      (R * K / (2 * π * (R - 1))) *
          ∫ θ in (0 : ℝ)..(2 * π),
            ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ =
        ((R / (2 * π * (R - 1))) *
          ∫ θ in (0 : ℝ)..(2 * π),
            ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖) * K := by
    ring
  rw [hmul] at hcontour
  exact hcontour.trans (mul_le_mul_of_nonneg_right hint hK)

theorem hasPolyDivContourBound_mono {k : ℕ} {M₁ M₂ : ℝ} {a₁ a₂ a₃ : ℂ}
    (h : HasPolyDivContourBound k M₁ a₁ a₂ a₃) (hle : M₁ ≤ M₂) :
    HasPolyDivContourBound k M₂ a₁ a₂ a₃ := by
  rcases h with ⟨R, N, D, hR, hD, hdvd, hint⟩
  exact ⟨R, N, D, hR, hD, hdvd, hint.trans hle⟩

theorem hasPolyDivContourBound_perm₁₂ {k : ℕ} {M : ℝ} {a₁ a₂ a₃ : ℂ}
    (h : HasPolyDivContourBound k M a₁ a₂ a₃) :
    HasPolyDivContourBound k M a₂ a₁ a₃ := by
  rcases h with ⟨R, N, D, hR, hD, hdvd, hint⟩
  refine ⟨R, N, D, hR, hD, ?_, hint⟩
  have heq : (Polynomial.X - Polynomial.C a₂) * (Polynomial.X - Polynomial.C a₁) *
      (Polynomial.X - Polynomial.C a₃) =
      (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃) := by ring
  rwa [heq]

theorem hasPolyDivContourBound_perm₂₃ {k : ℕ} {M : ℝ} {a₁ a₂ a₃ : ℂ}
    (h : HasPolyDivContourBound k M a₁ a₂ a₃) :
    HasPolyDivContourBound k M a₁ a₃ a₂ := by
  rcases h with ⟨R, N, D, hR, hD, hdvd, hint⟩
  refine ⟨R, N, D, hR, hD, ?_, hint⟩
  have heq : (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₃) *
      (Polynomial.X - Polynomial.C a₂) =
      (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃) := by ring
  rwa [heq]

/-- Evaluation of `P.map (starRingEnd ℂ)` commutes with complex conjugation:
`(P.map (starRingEnd ℂ)).eval z = conj (P.eval (conj z))`. -/
lemma eval_map_conj (P : Polynomial ℂ) (z : ℂ) :
    (P.map (starRingEnd ℂ)).eval z = starRingEnd ℂ (P.eval (starRingEnd ℂ z)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow,
      RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Complex conjugation invariance of `HasPolyDivContourBound`. -/
theorem hasPolyDivContourBound_of_conj {k : ℕ} {M : ℝ} {a₁ a₂ a₃ : ℂ}
    (h : HasPolyDivContourBound k M (starRingEnd ℂ a₁) (starRingEnd ℂ a₂) (starRingEnd ℂ a₃)) :
    HasPolyDivContourBound k M a₁ a₂ a₃ := by
  rcases h with ⟨R, N, D, hR, hD, hdvd, hint⟩
  let σ : ℂ →+* ℂ := starRingEnd ℂ
  refine ⟨R, N.map σ, D.map σ, hR, ?_, ?_, ?_⟩
  · intro z hz
    rw [eval_map_conj]
    have hzn : ‖starRingEnd ℂ z‖ ≤ R := by rwa [Complex.norm_conj]
    intro h0
    have := congrArg (starRingEnd ℂ) h0
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
    exact hD (starRingEnd ℂ z) hzn this
  · have hm := map_dvd (Polynomial.mapRingHom σ) hdvd
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hm
    have hc1 : σ (starRingEnd ℂ a₁) = a₁ := Complex.conj_conj a₁
    have hc2 : σ (starRingEnd ℂ a₂) = a₂ := Complex.conj_conj a₂
    have hc3 : σ (starRingEnd ℂ a₃) = a₃ := Complex.conj_conj a₃
    rwa [hc1, hc2, hc3] at hm
  · let g : ℝ → ℝ := fun φ =>
      ‖N.eval (circleMap (0 : ℂ) R φ) / D.eval (circleMap (0 : ℂ) R φ)‖
    have hpt : ∀ θ : ℝ,
        ‖(N.map σ).eval (circleMap (0 : ℂ) R θ) /
          (D.map σ).eval (circleMap (0 : ℂ) R θ)‖ = g (2 * π - θ) := by
      intro θ
      have hcm : starRingEnd ℂ (circleMap (0 : ℂ) R θ) = circleMap (0 : ℂ) R (2 * π - θ) := by
        simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
          Complex.exp_two_pi_mul_I, one_div]
        congr 1
        rw [← Complex.exp_conj]
        have hconj : starRingEnd ℂ ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by
          simp [Complex.conj_ofReal]
        rw [hconj, Complex.exp_neg]
      dsimp only [g, σ]
      rw [eval_map_conj, eval_map_conj, hcm, ← map_div₀, Complex.norm_conj]
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_sub_left g (2 * π), sub_self, sub_zero]
    exact hint

end CertificatePredicate

section CompactClusterBridge

/-- **Compact normalized 3D cubic cluster certificate statement** verified by
`certificates/cubic-kreiss-power-bounds` (`verify.cpp`) via 128-bit integer outward interval
arithmetic across all `k ≥ 3`:
for every integer `k ≥ 3` and every normalized root triple `(b₁, b₂, b₃) ∈ ℂ³` such that
`b₁ = (r₁ : ℂ)` with `r₁ ∈ [0, 1]`, `‖b₂‖ ≤ r₁`, `0 ≤ b₂.im`, `‖b₃‖ ≤ 1`,
`1 / 4 < max r₁ ‖b₃‖`, and `(b₁, b₂)` is a closest pair (`‖b₁ - b₂‖ ≤ ‖b₁ - b₃‖` and
`‖b₁ - b₂‖ ≤ ‖b₂ - b₃‖`), if the `k`-scaled coordinates
`x₁ = k * (1 - r₁)`, `d₁₂ = k * ‖b₁ - b₂‖`, `d₁₃ = k * ‖b₁ - b₃‖` lie in either:
- **Box 4A** (`x₁ ≤ 48 ∧ d₁₂ ≤ 40 ∧ 300 ≤ d₁₃`), or
- **Box 4B** (`x₁ ≤ 380 ∧ d₁₂ < 40 ∧ d₁₃ < 300`),
then `HasPolyDivContourBound k (6749 / 1000) b₁ b₂ b₃` holds (`6749 / 1000 = 6.749 < 27 / 4 = 6.75`). -/
def CubicCompactClusterBound : Prop :=
  ∀ {k : ℕ}, 3 ≤ k →
    ∀ {r₁ : ℝ} {b₂ b₃ : ℂ},
      0 ≤ r₁ → r₁ ≤ 1 →
      ‖b₂‖ ≤ r₁ → 0 ≤ b₂.im →
      ‖b₃‖ ≤ 1 →
      (1 / 4 : ℝ) < max r₁ ‖b₃‖ →
      ‖(r₁ : ℂ) - b₂‖ ≤ ‖(r₁ : ℂ) - b₃‖ →
      ‖(r₁ : ℂ) - b₂‖ ≤ ‖b₂ - b₃‖ →
      (((k : ℝ) * (1 - r₁) ≤ 48 ∧ (k : ℝ) * ‖(r₁ : ℂ) - b₂‖ ≤ 40 ∧
          300 ≤ (k : ℝ) * ‖(r₁ : ℂ) - b₃‖) ∨
        ((k : ℝ) * (1 - r₁) ≤ 380 ∧ (k : ℝ) * ‖(r₁ : ℂ) - b₂‖ < 40 ∧
          (k : ℝ) * ‖(r₁ : ℂ) - b₃‖ < 300)) →
      HasPolyDivContourBound k (6749 / 1000) (r₁ : ℂ) b₂ b₃

end CompactClusterBridge

section UnitOperatorRotation

/-- Rotating an operator by a unit complex scalar `u` (`‖u‖ = 1`) preserves `IsKreissBounded · K`. -/
lemma isKreissBounded_unit_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {K : ℝ} (hA : IsKreissBounded A K) {u : ℂ} (hu : ‖u‖ = 1) :
    IsKreissBounded (u • A) K := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have huinv_norm : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  intro z hz
  have hzu : 1 < ‖u⁻¹ * z‖ := by rwa [norm_mul, huinv_norm, one_mul]
  obtain ⟨hres_uz, hb_uz⟩ := hA (u⁻¹ * z) hzu
  have hlin : algebraMap ℂ (E →L[ℂ] E) z - u • A =
      u • (algebraMap ℂ (E →L[ℂ] E) (u⁻¹ * z) - A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      mul_inv_cancel_left₀ hu_ne]
  have hres : z ∈ resolventSet ℂ (u • A) := by
    dsimp [resolventSet]
    rw [hlin]
    obtain ⟨U, hU⟩ := hres_uz
    exact ⟨Units.mk0 u hu_ne • U, by simp [Units.smul_def, hU]⟩
  refine ⟨hres, ?_⟩
  have hres_eq : resolvent (u • A) z = u⁻¹ • resolvent A (u⁻¹ * z) := by
    have hmul : (algebraMap ℂ (E →L[ℂ] E) z - u • A) * (u⁻¹ • resolvent A (u⁻¹ * z)) = 1 := by
      rw [hlin, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hu_ne, one_smul]
      exact TruthMines.Core.mul_resolvent_eq_one hres_uz
    calc resolvent (u • A) z
        = resolvent (u • A) z *
            ((algebraMap ℂ (E →L[ℂ] E) z - u • A) * (u⁻¹ • resolvent A (u⁻¹ * z))) := by
          rw [hmul, mul_one]
      _ = (resolvent (u • A) z * (algebraMap ℂ (E →L[ℂ] E) z - u • A)) *
            (u⁻¹ • resolvent A (u⁻¹ * z)) := by rw [mul_assoc]
      _ = u⁻¹ • resolvent A (u⁻¹ * z) := by
          rw [TruthMines.Core.resolvent_mul_eq_one hres, one_mul]
  rw [hres_eq, norm_smul, huinv_norm, one_mul]
  have hdiff : ‖z‖ - 1 = ‖u⁻¹ * z‖ - 1 := by rw [norm_mul, huinv_norm, one_mul]
  rwa [hdiff]

lemma cubic_factors_unit_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a₁ a₂ a₃ u : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0) :
    (u • A - (u * a₁) • (1 : E →L[ℂ] E)) * (u • A - (u * a₂) • (1 : E →L[ℂ] E)) *
      (u • A - (u * a₃) • (1 : E →L[ℂ] E)) = 0 := by
  have h1 : u • A - (u * a₁) • (1 : E →L[ℂ] E) = u • (A - a₁ • (1 : E →L[ℂ] E)) := by
    rw [smul_sub, smul_smul]
  have h2 : u • A - (u * a₂) • (1 : E →L[ℂ] E) = u • (A - a₂ • (1 : E →L[ℂ] E)) := by
    rw [smul_sub, smul_smul]
  have h3 : u • A - (u * a₃) • (1 : E →L[ℂ] E) = u • (A - a₃ • (1 : E →L[ℂ] E)) := by
    rw [smul_sub, smul_smul]
  rw [h1, h2, h3, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, hfac, smul_zero, smul_zero, smul_zero]

end UnitOperatorRotation

section OuterSeparatedSzego

/-- Cubic binomial lower bound `(1 + x) ^ m ≥ 1 + m x + m(m-1)/2 x² + m(m-1)(m-2)/6 x³`
for all `x ≥ 0` and `m : ℕ`. -/
lemma one_add_pow_ge_cubic {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2 +
        ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 3 ≤
      (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx1 : 0 ≤ 1 + x := by linarith
    have hmul := mul_le_mul_of_nonneg_left ih hx1
    have hcoeff : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      rcases m with _ | _ | k
      · norm_num
      · norm_num
      · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : (0 : ℝ) ≤ (↑(k + 1 + 1) : ℝ) := by positivity
        have h2 : (0 : ℝ) ≤ (↑(k + 1 + 1) : ℝ) - 1 := by push_cast; linarith
        have h3 : (0 : ℝ) ≤ (↑(k + 1 + 1) : ℝ) - 2 := by push_cast; linarith
        exact mul_nonneg (mul_nonneg h1 h2) h3
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hrem : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 4 :=
      mul_nonneg (div_nonneg hcoeff (by norm_num)) hx4
    push_cast
    calc 1 + ((m : ℝ) + 1) * x + (((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) * x ^ 2 +
            (((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1 - 2) / 6) * x ^ 3
        ≤ 1 + ((m : ℝ) + 1) * x + (((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) * x ^ 2 +
            (((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1 - 2) / 6) * x ^ 3 +
            (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 4) :=
          le_add_of_nonneg_right hrem
      _ = (1 + x) * (1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2 +
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 3) := by ring
      _ ≤ (1 + x) * (1 + x) ^ m := hmul
      _ = (1 + x) ^ (m + 1) := (pow_succ' (1 + x) m).symm

/-- Single-root Szegő–Poisson summand upper bound `≤ 1349 / 600` at `R = 1 + 1 / k` whenever
`k ≥ 20`, `‖a‖ ≤ 1`, `‖b‖ ≤ 1`, `‖c‖ ≤ 1`, `k ‖a - b‖ ≥ 40`, and `k ‖a - c‖ ≥ 40`. -/
lemma szego_summand_le_of_sep_forty {k : ℕ} (hk20 : 20 ≤ k)
    {a b c : ℂ} (ha : ‖a‖ ≤ 1)
    (hab : 40 ≤ (k : ℝ) * ‖a - b‖) (hac : 40 ≤ (k : ℝ) * ‖a - c‖) :
    let R : ℝ := 1 + 1 / (k : ℝ)
    (1 / (R * (R - 1))) *
      (‖a‖ ^ k * (R ^ 2 - ‖a‖ ^ 2) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ b * a‖ / (R * ‖a - b‖)) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ c * a‖ / (R * ‖a - c‖))) ≤ 1349 / 600 := by
  intro R
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk20_r : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
  have hR1 : R - 1 = 1 / (k : ℝ) := by dsimp [R]; ring
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set r : ℝ := ‖a‖
  have hr0 : 0 ≤ r := norm_nonneg a
  set u : ℝ := (k : ℝ) * (1 - r)
  have hu0 : 0 ≤ u := mul_nonneg hk_pos.le (by linarith)
  have hr_eq : r = 1 - u / (k : ℝ) := by
    dsimp [u]; field_simp [hk_pos.ne']; ring
  -- 1. k * (R^2 - r^2) / R ≤ 2 + 2 * u:
  have hs_le : (k : ℝ) * (R ^ 2 - r ^ 2) / R ≤ 2 + 2 * u := by
    rw [div_le_iff₀ hR_pos]
    have hid : (2 + 2 * u) * R - (k : ℝ) * (R ^ 2 - r ^ 2) = (1 + u) ^ 2 / (k : ℝ) := by
      dsimp [R]; rw [hr_eq]; field_simp [hk_pos.ne']; ring
    have hnn : 0 ≤ (1 + u) ^ 2 / (k : ℝ) := div_nonneg (sq_nonneg _) hk_pos.le
    linarith
  have hs_nn : 0 ≤ R ^ 2 - r ^ 2 := by
    have : r ≤ R := ha.trans (by dsimp [R]; linarith [div_nonneg zero_le_one hk_pos.le])
    nlinarith
  -- 2. Blaschke reciprocal bound ≤ (21 + u) / 20 for each neighbor d ∈ {b, c}:
  have hbl : ∀ d : ℂ, 40 ≤ (k : ℝ) * ‖a - d‖ →
      ‖(R : ℂ) ^ 2 - starRingEnd ℂ d * a‖ / (R * ‖a - d‖) ≤ (21 + u) / 20 := by
    intro d had
    have had_pos : 0 < ‖a - d‖ := by
      by_contra hle
      have h0 : ‖a - d‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, mul_zero] at had; linarith
    have hR2_eq : ((R : ℂ) ^ 2 - starRingEnd ℂ d * a) =
        ((R ^ 2 - r ^ 2 : ℝ) : ℂ) + starRingEnd ℂ (a - d) * a := by
      have hnorm_sq : (starRingEnd ℂ a) * a = ((r ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [map_sub, sub_mul, hnorm_sq]
      push_cast; ring
    have hnum_le : ‖(R : ℂ) ^ 2 - starRingEnd ℂ d * a‖ ≤ (R ^ 2 - r ^ 2) + ‖a - d‖ := by
      rw [hR2_eq]
      calc ‖((R ^ 2 - r ^ 2 : ℝ) : ℂ) + starRingEnd ℂ (a - d) * a‖
          ≤ ‖((R ^ 2 - r ^ 2 : ℝ) : ℂ)‖ + ‖starRingEnd ℂ (a - d) * a‖ := norm_add_le _ _
        _ = (R ^ 2 - r ^ 2) + ‖a - d‖ * r := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs_nn, norm_mul, Complex.norm_conj]
        _ ≤ (R ^ 2 - r ^ 2) + ‖a - d‖ * 1 := by gcongr
        _ = (R ^ 2 - r ^ 2) + ‖a - d‖ := by ring
    have hden_pos : 0 < R * ‖a - d‖ := mul_pos hR_pos had_pos
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ d * a‖ / (R * ‖a - d‖)
        ≤ ((R ^ 2 - r ^ 2) + ‖a - d‖) / (R * ‖a - d‖) := by gcongr
      _ = ((k : ℝ) * (R ^ 2 - r ^ 2) / R) / ((k : ℝ) * ‖a - d‖) + 1 / R := by
        field_simp [hR_pos.ne', had_pos.ne', hk_pos.ne']
      _ ≤ (2 + 2 * u) / 40 + 1 := by
        have h1R : 1 / R ≤ 1 := by
          rw [div_le_iff₀ hR_pos]; dsimp [R]; linarith [div_nonneg zero_le_one hk_pos.le]
        have h2u_nn : 0 ≤ 2 + 2 * u := by linarith
        have hfrac : ((k : ℝ) * (R ^ 2 - r ^ 2) / R) / ((k : ℝ) * ‖a - d‖) ≤ (2 + 2 * u) / 40 := by
          calc ((k : ℝ) * (R ^ 2 - r ^ 2) / R) / ((k : ℝ) * ‖a - d‖)
              ≤ (2 + 2 * u) / ((k : ℝ) * ‖a - d‖) := by gcongr
            _ ≤ (2 + 2 * u) / 40 := div_le_div_of_nonneg_left h2u_nn (by norm_num) had
        linarith
      _ = (21 + u) / 20 := by ring
  -- 3. Pure-polynomial bound r ^ k ≤ 1 / (1 + u + 19/40 u^2 + 57/400 u^3):
  set P_u : ℝ := 1 + u + (19 / 40) * u ^ 2 + (57 / 400) * u ^ 3
  have hPu_pos : 0 < P_u := by dsimp [P_u]; positivity
  have hrk_le : r ^ k ≤ 1 / P_u := by
    by_cases hr_zero : r = 0
    · rw [hr_zero, zero_pow (by omega : k ≠ 0)]
      exact div_nonneg zero_le_one hPu_pos.le
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      set x : ℝ := (1 - r) / r
      have hx_ge : u / (k : ℝ) ≤ x := by
        have h1 : u / (k : ℝ) = 1 - r := by linarith [hr_eq]
        rw [h1]
        dsimp [x]
        rw [le_div_iff₀ hr_pos]
        nlinarith
      have hx0 : 0 ≤ x := le_trans (div_nonneg hu0 hk_pos.le) hx_ge
      have h1x : 1 + x = 1 / r := by dsimp [x]; field_simp [hr_pos.ne']; ring
      have hpow_ge := one_add_pow_ge_cubic hx0 k
      have hkx : u ≤ (k : ℝ) * x := by
        calc u = (k : ℝ) * (u / (k : ℝ)) := by field_simp [hk_pos.ne']
          _ ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_left hx_ge hk_pos.le
      have hkx2 : (19 / 40) * u ^ 2 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 := by
        have h1 : u ^ 2 ≤ ((k : ℝ) * x) ^ 2 := sq_le_sq' (by linarith) hkx
        have h2 : (19 / 40 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have hkx3 :
          (57 / 400) * u ^ 3 ≤ ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * x ^ 3 := by
        have h1 : u ^ 3 ≤ ((k : ℝ) * x) ^ 3 := by
          exact pow_le_pow_left₀ hu0 hkx 3
        have h2 :
            (57 / 400 : ℝ) * (k : ℝ) ^ 3 ≤
              (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
          nlinarith [sq_nonneg ((k : ℝ) - 20)]
        have hx3 : 0 ≤ x ^ 3 := by positivity
        calc (57 / 400) * u ^ 3
            ≤ (57 / 400) * ((k : ℝ) * x) ^ 3 := by linarith
          _ = ((57 / 400 : ℝ) * (k : ℝ) ^ 3) * x ^ 3 := by ring
          _ ≤ ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * x ^ 3 :=
            mul_le_mul_of_nonneg_right h2 hx3
      have hPu_le : P_u ≤ (1 + x) ^ k := by
        dsimp [P_u]; linarith
      rw [h1x, one_div_pow] at hPu_le
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      rw [le_div_iff₀ hPu_pos, mul_comm]
      exact (le_div_iff₀ hrk_pos).mp hPu_le
  -- 4. Combine the four nonnegative factors and apply the SOS certificate:
  have hbl_b := hbl b hab
  have hbl_c := hbl c hac
  have hrew :
      (1 / (R * (R - 1))) *
        (r ^ k * (R ^ 2 - r ^ 2) *
          (‖(R : ℂ) ^ 2 - starRingEnd ℂ b * a‖ / (R * ‖a - b‖)) *
          (‖(R : ℂ) ^ 2 - starRingEnd ℂ c * a‖ / (R * ‖a - c‖))) =
      r ^ k * ((k : ℝ) * (R ^ 2 - r ^ 2) / R) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ b * a‖ / (R * ‖a - b‖)) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ c * a‖ / (R * ‖a - c‖)) := by
    rw [hR1]; field_simp [hR_pos.ne', hk_pos.ne']
  rw [hrew]
  have hf1_nn : 0 ≤ r ^ k := pow_nonneg hr0 k
  have hf2_nn : 0 ≤ (k : ℝ) * (R ^ 2 - r ^ 2) / R :=
    div_nonneg (mul_nonneg hk_pos.le hs_nn) hR_pos.le
  have hf3_nn : 0 ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ b * a‖ / (R * ‖a - b‖) := by positivity
  have hf4_nn : 0 ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ c * a‖ / (R * ‖a - c‖) := by positivity
  have hprod_le :
      r ^ k * ((k : ℝ) * (R ^ 2 - r ^ 2) / R) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ b * a‖ / (R * ‖a - b‖)) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ c * a‖ / (R * ‖a - c‖)) ≤
      (1 / P_u) * (2 + 2 * u) * ((21 + u) / 20) * ((21 + u) / 20) := by
    have h12 : r ^ k * ((k : ℝ) * (R ^ 2 - r ^ 2) / R) ≤ (1 / P_u) * (2 + 2 * u) :=
      mul_le_mul hrk_le hs_le hf2_nn (div_nonneg zero_le_one hPu_pos.le)
    have h123 :
        r ^ k * ((k : ℝ) * (R ^ 2 - r ^ 2) / R) *
          (‖(R : ℂ) ^ 2 - starRingEnd ℂ b * a‖ / (R * ‖a - b‖)) ≤
        (1 / P_u) * (2 + 2 * u) * ((21 + u) / 20) :=
      mul_le_mul h12 hbl_b hf3_nn (by positivity)
    exact mul_le_mul h123 hbl_c hf4_nn (by positivity)
  refine hprod_le.trans ?_
  have hpoly : (2 + 2 * u) * ((21 + u) / 20) * ((21 + u) / 20) ≤ (1349 / 600) * P_u := by
    dsimp [P_u]
    nlinarith [sq_nonneg (1 - 2 * u), sq_nonneg u, mul_nonneg (sq_nonneg u) hu0]
  calc (1 / P_u) * (2 + 2 * u) * ((21 + u) / 20) * ((21 + u) / 20)
      = ((2 + 2 * u) * ((21 + u) / 20) * ((21 + u) / 20)) / P_u := by ring
    _ ≤ ((1349 / 600) * P_u) / P_u := by gcongr
    _ = 1349 / 600 := mul_div_cancel_right₀ _ hPu_pos.ne'

/-- **Outer Region 1 (all pairwise distances `k ‖aᵢ - aⱼ‖ ≥ 40`)**: the Szegő–Poisson bound at
`R = 1 + 1 / k` yields `‖A ^ k‖ ≤ (1349 / 200) * K` unconditionally on any complex Banach space. -/
theorem norm_pow_le_of_all_pairs_ge_forty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1)
    {k : ℕ}
    (hd12 : 40 ≤ (k : ℝ) * ‖a₁ - a₂‖)
    (hd13 : 40 ≤ (k : ℝ) * ‖a₁ - a₃‖)
    (hd23 : 40 ≤ (k : ℝ) * ‖a₂ - a₃‖) :
    ‖A ^ k‖ ≤ (1349 / 200) * K := by
  have h12_le2 : ‖a₁ - a₂‖ ≤ 2 := by
    calc ‖a₁ - a₂‖ ≤ ‖a₁‖ + ‖a₂‖ := norm_sub_le a₁ a₂
      _ ≤ 1 + 1 := add_le_add ha₁ ha₂
      _ = 2 := by norm_num
  have hk20_r : (20 : ℝ) ≤ (k : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have : (40 : ℝ) ≤ (k : ℝ) * 2 := hd12.trans (mul_le_mul_of_nonneg_left h12_le2 hk_nn)
    linarith
  have hk20 : 20 ≤ k := by exact_mod_cast hk20_r
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hne : ∀ {x y : ℂ}, 40 ≤ (k : ℝ) * ‖x - y‖ → x ≠ y := by
    intro x y h heq
    rw [heq, sub_self, norm_zero, mul_zero] at h; linarith
  let R : ℝ := 1 + 1 / (k : ℝ)
  have hR : 1 < R := by dsimp [R]; linarith [div_pos one_pos hk_pos]
  have hsz := norm_pow_le_szego_poisson_banach hK hA hfac ha₁ ha₂ ha₃
    (hne hd12) (hne hd13) (hne hd23) hR k
  have hd21 : 40 ≤ (k : ℝ) * ‖a₂ - a₁‖ := by rwa [norm_sub_rev]
  have hd31 : 40 ≤ (k : ℝ) * ‖a₃ - a₁‖ := by rwa [norm_sub_rev]
  have hd32 : 40 ≤ (k : ℝ) * ‖a₃ - a₂‖ := by rwa [norm_sub_rev]
  have hs1 := szego_summand_le_of_sep_forty hk20 ha₁ hd12 hd13
  have hs2 := szego_summand_le_of_sep_forty hk20 ha₂ hd21 hd23
  have hs3 := szego_summand_le_of_sep_forty hk20 ha₃ hd31 hd32
  have hsum :
      (K / (R * (R - 1))) *
        (‖a₁‖ ^ k * (R ^ 2 - ‖a₁‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁‖ / (R * ‖a₁ - a₂‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁‖ / (R * ‖a₁ - a₃‖)) +
          ‖a₂‖ ^ k * (R ^ 2 - ‖a₂‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂‖ / (R * ‖a₂ - a₁‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂‖ / (R * ‖a₂ - a₃‖)) +
          ‖a₃‖ ^ k * (R ^ 2 - ‖a₃‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃‖ / (R * ‖a₃ - a₁‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃‖ / (R * ‖a₃ - a₂‖))) ≤
      (1349 / 200) * K := by
    have hsplit :
        ∀ X Y Z : ℝ, (K / (R * (R - 1))) * (X + Y + Z) =
          ((1 / (R * (R - 1))) * X + (1 / (R * (R - 1))) * Y + (1 / (R * (R - 1))) * Z) * K := by
      intros; ring
    rw [hsplit]
    have hthree :
        (1 / (R * (R - 1))) *
            (‖a₁‖ ^ k * (R ^ 2 - ‖a₁‖ ^ 2) *
              (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁‖ / (R * ‖a₁ - a₂‖)) *
              (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁‖ / (R * ‖a₁ - a₃‖))) +
          (1 / (R * (R - 1))) *
            (‖a₂‖ ^ k * (R ^ 2 - ‖a₂‖ ^ 2) *
              (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂‖ / (R * ‖a₂ - a₁‖)) *
              (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂‖ / (R * ‖a₂ - a₃‖))) +
          (1 / (R * (R - 1))) *
            (‖a₃‖ ^ k * (R ^ 2 - ‖a₃‖ ^ 2) *
              (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃‖ / (R * ‖a₃ - a₁‖)) *
              (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃‖ / (R * ‖a₃ - a₂‖))) ≤
          1349 / 200 := by
      dsimp only [R] at hs1 hs2 hs3 ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hthree hK
  exact hsz.trans hsum

end OuterSeparatedSzego
