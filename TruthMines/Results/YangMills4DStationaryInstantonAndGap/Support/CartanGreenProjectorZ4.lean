/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.CartanHodgeZ4
public import TruthMines.Results.YangMills4DStationaryGap.TwoPiSqFloor

/-!
# 4D Lattice Green Kernel, Coexact Hodge Projector `P`, and Two-Moment Contact Bounds on `ℤ⁴`

Constructs the mass-regularized (`ε > 0`) and exact massless (`ε = 0`) 4D scalar lattice Green
kernels `greenEpsZ4` and `greenZ4` on `ℤ⁴` via the 4D simple random walk `rwProbZ4` and the
compact-torus `boxInt4 Real.pi` Fourier representation, and proves:
1. Uniform 4D transience bound `greenEpsZ4 ε z ≤ 12 / π²`, exact massless Poisson equation
   `laplacianSiteZ4 greenZ4 z = if z = originSiteZ4 then 1 else 0`, `greenZ4 0 - greenZ4 e_μ = 1/8`,
   and discrete maximum principle `z ≠ originSiteZ4 → greenZ4 z ≤ greenZ4 (unitSiteZ4 0)`;
2. Zero-mode `ℓ²` decay `∑' z, (ε * greenEpsZ4 ε z)² → 0` as `ε → 0⁺` and full `ℓ²(P(ℤ⁴))`
   Hodge orthogonality `⟨θ, σ⟩_{ℓ²} = 0` whenever `d₂ θ = 0` and `d₁* σ = 0`;
3. Exact coexact 2-form Hodge projector matrix `projPlaqZ4 p q = δ_{p,q} - (d₁ G d₁* δ_q)(p) = (d₂* G d₂ δ_q)(p)`
   with diagonal `1 / 2`, two-moment perpendicular contact bounds `83 / 800 ≤ contactTZ4 ≤ 7 / 64`,
   parallel maximum-principle bound `|projPlaqZ4 p q| ≤ 1 / 2 - 4 * contactTZ4`, finite-column
   Bessel bound `∑ r ∈ F, projPlaqZ4 r p ^ 2 ≤ 1 / 2`, and 16-orbit mixed non-contact bound
   `|projPlaqZ4 p q| ≤ 1 / 24`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. Product Factorization of `boxInt4` and Trigonometric Moments on `[-π, π]⁴` -/

/-- Unit lattice vector `e_μ ∈ ℤ⁴` (`1` in coordinate `μ`, `0` elsewhere). -/
def unitSiteZ4 (μ : Fin 4) : SiteZ4 :=
  shiftSiteZ4 originSiteZ4 μ

/-- Coordinatewise difference `x - y` on `SiteZ4`. -/
def subSiteZ4 (x y : SiteZ4) : SiteZ4 :=
  fun μ => x μ - y μ

/-- Coordinatewise negation `-x` on `SiteZ4`. -/
def negSiteZ4 (x : SiteZ4) : SiteZ4 :=
  fun μ => -x μ

/-- `ℓ¹` lattice norm `∑_{μ=0}^3 |z_μ|` on `SiteZ4`. -/
def l1NormSiteZ4 (z : SiteZ4) : ℕ :=
  ∑ μ : Fin 4, (z μ).natAbs

/-- Normalized average `(2π)⁻⁴ ∫_{[-π, π]⁴} F(k) dk` over the 4-torus Brillouin zone. -/
noncomputable def avg4 (F : Pt4 → ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ 4) * boxInt4 Real.pi F

/-- Fourier phase `z · k = ∑_{μ=0}^3 z_μ k_μ`. -/
def dotZ4 (z : SiteZ4) (k : Pt4) : ℝ :=
  ∑ μ : Fin 4, (z μ : ℝ) * k μ

/-- Random-walk characteristic function `φ(k) = (1/4) ∑_{μ=0}^3 cos(k_μ) ∈ [-1, 1]`. -/
noncomputable def rwSymbolZ4 (k : Pt4) : ℝ :=
  (1 / 4) * ∑ μ : Fin 4, Real.cos (k μ)

/-- Positive-semidefinite 4D lattice Laplacian Fourier symbol `λ(k) = ∑_{μ=0}^3 (2 - 2 cos k_μ)`. -/
noncomputable def lapSymbolZ4 (k : Pt4) : ℝ :=
  ∑ μ : Fin 4, (2 - 2 * Real.cos (k μ))

theorem continuous_dotZ4 (z : SiteZ4) : Continuous (dotZ4 z) := by
  unfold dotZ4
  exact continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_apply μ)

theorem continuous_rwSymbolZ4 : Continuous rwSymbolZ4 := by
  unfold rwSymbolZ4
  exact continuous_const.mul (continuous_finsetSum _ fun μ _ => Real.continuous_cos.comp (continuous_apply μ))

theorem continuous_lapSymbolZ4 : Continuous lapSymbolZ4 := by
  unfold lapSymbolZ4
  exact continuous_finsetSum _ fun μ _ =>
    continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_apply μ)))

theorem lapSymbolZ4_eq_eight_sub (k : Pt4) :
    lapSymbolZ4 k = 8 * (1 - rwSymbolZ4 k) := by
  unfold lapSymbolZ4 rwSymbolZ4
  simp only [Fin.sum_univ_four]
  ring

theorem abs_rwSymbolZ4_le_one (k : Pt4) : |rwSymbolZ4 k| ≤ 1 := by
  unfold rwSymbolZ4
  rw [abs_le]
  have h0 := Real.neg_one_le_cos (k 0); have h0' := Real.cos_le_one (k 0)
  have h1 := Real.neg_one_le_cos (k 1); have h1' := Real.cos_le_one (k 1)
  have h2 := Real.neg_one_le_cos (k 2); have h2' := Real.cos_le_one (k 2)
  have h3 := Real.neg_one_le_cos (k 3); have h3' := Real.cos_le_one (k 3)
  simp only [Fin.sum_univ_four]
  constructor <;> linarith

theorem lapSymbolZ4_bounds (k : Pt4) :
    0 ≤ lapSymbolZ4 k ∧ lapSymbolZ4 k ≤ 16 := by
  rw [lapSymbolZ4_eq_eight_sub]
  have h := abs_le.mp (abs_rwSymbolZ4_le_one k)
  constructor <;> linarith

theorem avg4_const (c : ℝ) : avg4 (fun _ => c) = c := by
  unfold avg4
  rw [boxInt4_const]
  have hpi : (2 * Real.pi) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  field_simp [hpi]

theorem avg4_const_mul (c : ℝ) (F : Pt4 → ℝ) :
    avg4 (fun k => c * F k) = c * avg4 F := by
  unfold avg4
  rw [boxInt4_const_mul]; ring

theorem avg4_add {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    avg4 (fun k => F k + G k) = avg4 F + avg4 G := by
  unfold avg4; rw [boxInt4_add hF hG]; ring

theorem avg4_sub {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    avg4 (fun k => F k - G k) = avg4 F - avg4 G := by
  unfold avg4; rw [boxInt4_sub hF hG]; ring

theorem avg4_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Pt4 → ℝ}
    (hF : ∀ i ∈ s, Continuous (F i)) :
    avg4 (fun k => ∑ i ∈ s, F i k) = ∑ i ∈ s, avg4 (F i) := by
  unfold avg4
  rw [boxInt4_finset_sum s hF, Finset.mul_sum]

theorem avg4_nonneg {F : Pt4 → ℝ} (hF : ∀ k, 0 ≤ F k) : 0 ≤ avg4 F := by
  unfold avg4
  exact mul_nonneg (by positivity) (boxInt4_nonneg (le_of_lt Real.pi_pos) hF)

theorem avg4_mono_on {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ x₀ ∈ Icc (-Real.pi) Real.pi, ∀ x₁ ∈ Icc (-Real.pi) Real.pi,
      ∀ x₂ ∈ Icc (-Real.pi) Real.pi, ∀ x₃ ∈ Icc (-Real.pi) Real.pi,
      F (vec4 x₀ x₁ x₂ x₃) ≤ G (vec4 x₀ x₁ x₂ x₃)) :
    avg4 F ≤ avg4 G := by
  unfold avg4
  exact mul_le_mul_of_nonneg_left
    (boxInt4_mono_on (le_of_lt Real.pi_pos) hF hG hle) (by positivity)

theorem avg4_mono {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ k : Pt4, F k ≤ G k) :
    avg4 F ≤ avg4 G := by
  unfold avg4
  exact mul_le_mul_of_nonneg_left
    (boxInt4_mono (le_of_lt Real.pi_pos) hF hG hle) (by positivity)

theorem avg4_prod4 (f₀ f₁ f₂ f₃ : ℝ → ℝ) :
    avg4 (fun k => f₀ (k 0) * f₁ (k 1) * f₂ (k 2) * f₃ (k 3)) =
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, f₀ t) *
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, f₁ t) *
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, f₂ t) *
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, f₃ t) := by
  unfold avg4
  rw [boxInt4_prod4]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

private theorem int_pi_one : (∫ (_ : ℝ) in (-Real.pi)..Real.pi, (1 : ℝ)) = 2 * Real.pi := by
  simp; ring

private theorem int_pi_cos_int (m : ℤ) :
    (∫ t in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * t)) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; ring
  · simp only [hm, ↓reduceIte]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ t ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => Real.sin ((m : ℝ) * s) / (m : ℝ))
          (Real.cos ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) * s) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      exact ((Real.hasDerivAt_sin ((m : ℝ) * t)).comp t h1).div_const (m : ℝ) |>.congr_deriv
        (by field_simp [hmR])
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos ((m : ℝ) * t)) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hs1 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi m
    have hs2 : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
      have hr : (m : ℝ) * (-Real.pi) = ((-m : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [hr]; exact Real.sin_int_mul_pi (-m)
    rw [hs1, hs2, zero_div, sub_self]

private theorem int_pi_sin_int (m : ℤ) :
    (∫ t in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * t)) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ t ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => -Real.cos ((m : ℝ) * s) / (m : ℝ))
          (Real.sin ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) * s) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      exact ((Real.hasDerivAt_cos ((m : ℝ) * t)).comp t h1).neg.div_const (m : ℝ) |>.congr_deriv
        (by field_simp [hmR])
    have hint : IntervalIntegrable (fun t : ℝ => Real.sin ((m : ℝ) * t)) volume (-Real.pi) Real.pi :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc : Real.cos ((m : ℝ) * (-Real.pi)) = Real.cos ((m : ℝ) * Real.pi) := by
      rw [mul_neg, Real.cos_neg]
    rw [hc, sub_self]

theorem avg4_cos_dotZ4 (z : SiteZ4) :
    avg4 (fun k => Real.cos (dotZ4 z k)) = if z = originSiteZ4 then 1 else 0 := by
  -- Expand `cos(a₀ + a₁ + a₂ + a₃)` into 8 cosine/sine products; every term with a `sin` factor
  -- has `∫ sin(z_μ k_μ) = 0` by `int_pi_sin_int`.
  have hexp : ∀ k : Pt4,
      Real.cos (dotZ4 z k) =
        Real.cos ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
          Real.cos ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3) -
        Real.sin ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
          Real.cos ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3) -
        Real.cos ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
          Real.sin ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3) +
        Real.sin ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
          Real.sin ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3) -
        Real.sin ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
          Real.sin ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3) -
        Real.sin ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
          Real.cos ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3) -
        Real.cos ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
          Real.sin ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3) -
        Real.cos ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
          Real.cos ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3) := by
    intro k
    unfold dotZ4
    simp only [Fin.sum_univ_four]
    have hsplit : (z 0 : ℝ) * k 0 + (z 1 : ℝ) * k 1 + (z 2 : ℝ) * k 2 + (z 3 : ℝ) * k 3 =
        ((z 0 : ℝ) * k 0 + (z 1 : ℝ) * k 1) + ((z 2 : ℝ) * k 2 + (z 3 : ℝ) * k 3) := by ring
    rw [hsplit, Real.cos_add, Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add]
    ring
  have hc (μ : Fin 4) : Continuous (fun k : Pt4 => Real.cos ((z μ : ℝ) * k μ)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_apply μ))
  have hs (μ : Fin 4) : Continuous (fun k : Pt4 => Real.sin ((z μ : ℝ) * k μ)) :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_apply μ))
  let T₀ (k : Pt4) := Real.cos ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
    Real.cos ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3)
  let T₁ (k : Pt4) := Real.sin ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
    Real.cos ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3)
  let T₂ (k : Pt4) := Real.cos ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
    Real.sin ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3)
  let T₃ (k : Pt4) := Real.sin ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
    Real.sin ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3)
  let T₄ (k : Pt4) := Real.sin ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
    Real.sin ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3)
  let T₅ (k : Pt4) := Real.sin ((z 0 : ℝ) * k 0) * Real.cos ((z 1 : ℝ) * k 1) *
    Real.cos ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3)
  let T₆ (k : Pt4) := Real.cos ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
    Real.sin ((z 2 : ℝ) * k 2) * Real.cos ((z 3 : ℝ) * k 3)
  let T₇ (k : Pt4) := Real.cos ((z 0 : ℝ) * k 0) * Real.sin ((z 1 : ℝ) * k 1) *
    Real.cos ((z 2 : ℝ) * k 2) * Real.sin ((z 3 : ℝ) * k 3)
  have c₀ : Continuous T₀ := (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)
  have c₁ : Continuous T₁ := (((hs 0).mul (hs 1)).mul (hc 2)).mul (hc 3)
  have c₂ : Continuous T₂ := (((hc 0).mul (hc 1)).mul (hs 2)).mul (hs 3)
  have c₃ : Continuous T₃ := (((hs 0).mul (hs 1)).mul (hs 2)).mul (hs 3)
  have c₄ : Continuous T₄ := (((hs 0).mul (hc 1)).mul (hs 2)).mul (hc 3)
  have c₅ : Continuous T₅ := (((hs 0).mul (hc 1)).mul (hc 2)).mul (hs 3)
  have c₆ : Continuous T₆ := (((hc 0).mul (hs 1)).mul (hs 2)).mul (hc 3)
  have c₇ : Continuous T₇ := (((hc 0).mul (hs 1)).mul (hc 2)).mul (hs 3)
  have hfun : (fun k => Real.cos (dotZ4 z k)) =
      fun k => ((((((T₀ - T₁) - T₂) + T₃) - T₄) - T₅) - T₆ - T₇) k :=
    funext hexp
  rw [hfun]
  have hlin : avg4 (fun k => ((((((T₀ - T₁) - T₂) + T₃) - T₄) - T₅) - T₆ - T₇) k) =
      avg4 T₀ - avg4 T₁ - avg4 T₂ + avg4 T₃ - avg4 T₄ - avg4 T₅ - avg4 T₆ - avg4 T₇ := by
    have s7 := avg4_sub ((((((c₀.sub c₁).sub c₂).add c₃).sub c₄).sub c₅).sub c₆) c₇
    have s6 := avg4_sub (((((c₀.sub c₁).sub c₂).add c₃).sub c₄).sub c₅) c₆
    have s5 := avg4_sub ((((c₀.sub c₁).sub c₂).add c₃).sub c₄) c₅
    have s4 := avg4_sub (((c₀.sub c₁).sub c₂).add c₃) c₄
    have s3 := avg4_add ((c₀.sub c₁).sub c₂) c₃
    have s2 := avg4_sub (c₀.sub c₁) c₂
    have s1 := avg4_sub c₀ c₁
    change avg4 ((((((T₀ - T₁) - T₂) + T₃) - T₄) - T₅) - T₆ - T₇) = _
    change avg4 ((((((T₀ - T₁) - T₂) + T₃) - T₄) - T₅) - T₆ - T₇) = _ at s7
    change avg4 ((((((T₀ - T₁) - T₂) + T₃) - T₄) - T₅) - T₆) = _ at s6
    change avg4 (((((T₀ - T₁) - T₂) + T₃) - T₄) - T₅) = _ at s5
    change avg4 ((((T₀ - T₁) - T₂) + T₃) - T₄) = _ at s4
    change avg4 (((T₀ - T₁) - T₂) + T₃) = _ at s3
    change avg4 ((T₀ - T₁) - T₂) = _ at s2
    change avg4 (T₀ - T₁) = _ at s1
    linarith
  rw [hlin]
  have hz1 : avg4 T₁ = 0 := by
    dsimp [T₁]
    rw [avg4_prod4 (fun t => Real.sin ((z 0 : ℝ) * t)) (fun t => Real.sin ((z 1 : ℝ) * t))
      (fun t => Real.cos ((z 2 : ℝ) * t)) (fun t => Real.cos ((z 3 : ℝ) * t)), int_pi_sin_int (z 0)]
    ring
  have hz2 : avg4 T₂ = 0 := by
    dsimp [T₂]
    rw [avg4_prod4 (fun t => Real.cos ((z 0 : ℝ) * t)) (fun t => Real.cos ((z 1 : ℝ) * t))
      (fun t => Real.sin ((z 2 : ℝ) * t)) (fun t => Real.sin ((z 3 : ℝ) * t)), int_pi_sin_int (z 2)]
    ring
  have hz3 : avg4 T₃ = 0 := by
    dsimp [T₃]
    rw [avg4_prod4 (fun t => Real.sin ((z 0 : ℝ) * t)) (fun t => Real.sin ((z 1 : ℝ) * t))
      (fun t => Real.sin ((z 2 : ℝ) * t)) (fun t => Real.sin ((z 3 : ℝ) * t)), int_pi_sin_int (z 0)]
    ring
  have hz4 : avg4 T₄ = 0 := by
    dsimp [T₄]
    rw [avg4_prod4 (fun t => Real.sin ((z 0 : ℝ) * t)) (fun t => Real.cos ((z 1 : ℝ) * t))
      (fun t => Real.sin ((z 2 : ℝ) * t)) (fun t => Real.cos ((z 3 : ℝ) * t)), int_pi_sin_int (z 0)]
    ring
  have hz5 : avg4 T₅ = 0 := by
    dsimp [T₅]
    rw [avg4_prod4 (fun t => Real.sin ((z 0 : ℝ) * t)) (fun t => Real.cos ((z 1 : ℝ) * t))
      (fun t => Real.cos ((z 2 : ℝ) * t)) (fun t => Real.sin ((z 3 : ℝ) * t)), int_pi_sin_int (z 0)]
    ring
  have hz6 : avg4 T₆ = 0 := by
    dsimp [T₆]
    rw [avg4_prod4 (fun t => Real.cos ((z 0 : ℝ) * t)) (fun t => Real.sin ((z 1 : ℝ) * t))
      (fun t => Real.sin ((z 2 : ℝ) * t)) (fun t => Real.cos ((z 3 : ℝ) * t)), int_pi_sin_int (z 1)]
    ring
  have hz7 : avg4 T₇ = 0 := by
    dsimp [T₇]
    rw [avg4_prod4 (fun t => Real.cos ((z 0 : ℝ) * t)) (fun t => Real.sin ((z 1 : ℝ) * t))
      (fun t => Real.cos ((z 2 : ℝ) * t)) (fun t => Real.sin ((z 3 : ℝ) * t)), int_pi_sin_int (z 1)]
    ring
  rw [hz1, hz2, hz3, hz4, hz5, hz6, hz7]
  dsimp [T₀]
  rw [avg4_prod4 (fun t => Real.cos ((z 0 : ℝ) * t)) (fun t => Real.cos ((z 1 : ℝ) * t))
      (fun t => Real.cos ((z 2 : ℝ) * t)) (fun t => Real.cos ((z 3 : ℝ) * t)),
      int_pi_cos_int (z 0), int_pi_cos_int (z 1),
      int_pi_cos_int (z 2), int_pi_cos_int (z 3)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  by_cases hz : z = originSiteZ4
  · subst hz
    have h0 : originSiteZ4 0 = 0 := rfl
    have h1 : originSiteZ4 1 = 0 := rfl
    have h2 : originSiteZ4 2 = 0 := rfl
    have h3 : originSiteZ4 3 = 0 := rfl
    simp [h0, h1, h2, h3]; field_simp [hpi]
  · simp only [hz, ↓reduceIte]
    have hne : ¬ (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0) := by
      rintro ⟨h0, h1, h2, h3⟩
      apply hz; ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    by_cases h0 : z 0 = 0
    · by_cases h1 : z 1 = 0
      · by_cases h2 : z 2 = 0
        · have h3 : z 3 ≠ 0 := fun h3 => hne ⟨h0, h1, h2, h3⟩
          simp [h3]
        · simp [h2]
      · simp [h1]
    · simp [h0]

/-! ### 2. 4D Simple Random Walk `rwProbZ4`, Mass-Regularized `greenEpsZ4`, and Massless `greenZ4` -/

/-- `n`-step transition probability `P_n(z)` of the symmetric simple random walk on `ℤ⁴`. -/
noncomputable def rwProbZ4 : ℕ → SiteZ4 → ℝ
  | 0, z => if z = originSiteZ4 then 1 else 0
  | n + 1, z =>
      (1 / 8) * ∑ μ : Fin 4,
        (rwProbZ4 n (shiftSiteZ4 z μ) + rwProbZ4 n (unShiftSiteZ4 z μ))

theorem rwProbZ4_nonneg : ∀ (n : ℕ) (z : SiteZ4), 0 ≤ rwProbZ4 n z
  | 0, z => by unfold rwProbZ4; split_ifs <;> norm_num
  | n + 1, z => by
      unfold rwProbZ4
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun μ _ =>
        add_nonneg (rwProbZ4_nonneg n _) (rwProbZ4_nonneg n _))

theorem rwProbZ4_eq_zero_of_notMem :
    ∀ (n : ℕ) {z : SiteZ4}, z ∉ siteCube n → rwProbZ4 n z = 0
  | 0, z, hz => by
      unfold rwProbZ4
      have hne : z ≠ originSiteZ4 := by
        rintro rfl
        apply hz
        rw [mem_siteCube_iff]
        unfold supNormSiteZ4
        simp [originSiteZ4]
      simp [hne]
  | n + 1, z, hz => by
      rw [mem_siteCube_iff, not_le] at hz
      unfold rwProbZ4
      suffices h0 : ∀ μ : Fin 4,
          rwProbZ4 n (shiftSiteZ4 z μ) = 0 ∧ rwProbZ4 n (unShiftSiteZ4 z μ) = 0 by
        rw [Finset.sum_eq_zero fun μ _ => by rw [(h0 μ).1, (h0 μ).2, add_zero], mul_zero]
      intro μ
      have hsup : n + 2 ≤ supNormSiteZ4 z := hz
      obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset (Fin 4)), n + 2 ≤ (z k).natAbs := by
        by_contra hlt
        simp only [not_exists, not_and, not_le] at hlt
        have hle : supNormSiteZ4 z ≤ n + 1 := by
          unfold supNormSiteZ4
          rw [Finset.sup_le_iff]
          intro j hj; exact Nat.le_of_lt_succ (hlt j hj)
        omega
      refine ⟨rwProbZ4_eq_zero_of_notMem n ?_, rwProbZ4_eq_zero_of_notMem n ?_⟩
      · rw [mem_siteCube_iff, not_le]
        have h1 : n + 1 ≤ (shiftSiteZ4 z μ k).natAbs := by
          by_cases hkμ : k = μ
          · subst hkμ; simp only [shiftSiteZ4, Function.update_self]; omega
          · simp only [shiftSiteZ4, Function.update_of_ne hkμ]; omega
        exact lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans h1 (Finset.le_sup (f := fun j : Fin 4 => (shiftSiteZ4 z μ j).natAbs)
            (Finset.mem_univ k)))
      · rw [mem_siteCube_iff, not_le]
        have h1 : n + 1 ≤ (unShiftSiteZ4 z μ k).natAbs := by
          by_cases hkμ : k = μ
          · subst hkμ; simp only [unShiftSiteZ4, Function.update_self]; omega
          · simp only [unShiftSiteZ4, Function.update_of_ne hkμ]; omega
        exact lt_of_lt_of_le (Nat.lt_succ_self n)
          (le_trans h1 (Finset.le_sup (f := fun j : Fin 4 => (unShiftSiteZ4 z μ j).natAbs)
            (Finset.mem_univ k)))

/-- Translation bijections `z ↦ z + e_μ` and `z ↦ z - e_μ` on `SiteZ4`. -/
def shiftEquivZ4 (μ : Fin 4) : SiteZ4 ≃ SiteZ4 where
  toFun z := shiftSiteZ4 z μ
  invFun z := unShiftSiteZ4 z μ
  left_inv z := unShiftSiteZ4_shiftSiteZ4 z μ
  right_inv z := shiftSiteZ4_unShiftSiteZ4 z μ

/-- Coordinatewise translation bijection `z ↦ z - w` on `SiteZ4`. -/
def subRightEquivZ4 (w : SiteZ4) : SiteZ4 ≃ SiteZ4 where
  toFun z := subSiteZ4 z w
  invFun z := fun μ => z μ + w μ
  left_inv z := by ext μ; dsimp [subSiteZ4]; ring
  right_inv z := by ext μ; dsimp [subSiteZ4]; ring

/-- Negation involution `z ↦ -z` on `SiteZ4`. -/
def negEquivZ4 : SiteZ4 ≃ SiteZ4 where
  toFun := negSiteZ4
  invFun := negSiteZ4
  left_inv z := by ext μ; dsimp [negSiteZ4]; ring
  right_inv z := by ext μ; dsimp [negSiteZ4]; ring

theorem summable_rwProbZ4_site (n : ℕ) : Summable (rwProbZ4 n) :=
  summable_of_ne_finset_zero (s := siteCube n) fun _ hz => rwProbZ4_eq_zero_of_notMem n hz

theorem tsum_rwProbZ4_eq_one : ∀ n : ℕ, (∑' z : SiteZ4, rwProbZ4 n z) = 1
  | 0 => by
      rw [tsum_eq_single originSiteZ4 fun z hz => by simp [rwProbZ4, hz]]
      simp [rwProbZ4]
  | n + 1 => by
      have hs (μ : Fin 4) :
          Summable (fun z : SiteZ4 => rwProbZ4 n (shiftSiteZ4 z μ) + rwProbZ4 n (unShiftSiteZ4 z μ)) :=
        ((summable_rwProbZ4_site n).comp_injective (shiftEquivZ4 μ).injective).add
          ((summable_rwProbZ4_site n).comp_injective (shiftEquivZ4 μ).symm.injective)
      unfold rwProbZ4
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun μ _ => hs μ)]
      have hterm : ∀ μ : Fin 4,
          (∑' z : SiteZ4, (rwProbZ4 n (shiftSiteZ4 z μ) + rwProbZ4 n (unShiftSiteZ4 z μ))) = 2 := by
        intro μ
        have hs1 : Summable (fun z : SiteZ4 => rwProbZ4 n (shiftSiteZ4 z μ)) :=
          (summable_rwProbZ4_site n).comp_injective (shiftEquivZ4 μ).injective
        have hs2 : Summable (fun z : SiteZ4 => rwProbZ4 n (unShiftSiteZ4 z μ)) :=
          (summable_rwProbZ4_site n).comp_injective (shiftEquivZ4 μ).symm.injective
        rw [Summable.tsum_add hs1 hs2]
        change (∑' z : SiteZ4, rwProbZ4 n ((shiftEquivZ4 μ) z)) +
          (∑' z : SiteZ4, rwProbZ4 n ((shiftEquivZ4 μ).symm z)) = 2
        rw [(shiftEquivZ4 μ).tsum_eq (rwProbZ4 n),
            (shiftEquivZ4 μ).symm.tsum_eq (rwProbZ4 n),
            tsum_rwProbZ4_eq_one n]
        norm_num
      simp_rw [hterm]
      norm_num

theorem rwProbZ4_eq_avg4 : ∀ (n : ℕ) (z : SiteZ4),
    rwProbZ4 n z = avg4 (fun k => rwSymbolZ4 k ^ n * Real.cos (dotZ4 z k))
  | 0, z => by
      simp only [pow_zero, one_mul, avg4_cos_dotZ4]
      rfl
  | n + 1, z => by
      unfold rwProbZ4
      simp_rw [rwProbZ4_eq_avg4 n]
      have hc_shift (μ : Fin 4) :
          Continuous (fun k : Pt4 => rwSymbolZ4 k ^ n * Real.cos (dotZ4 (shiftSiteZ4 z μ) k)) :=
        (continuous_rwSymbolZ4.pow n).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
      have hc_unshift (μ : Fin 4) :
          Continuous (fun k : Pt4 => rwSymbolZ4 k ^ n * Real.cos (dotZ4 (unShiftSiteZ4 z μ) k)) :=
        (continuous_rwSymbolZ4.pow n).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
      have hadd_avg : ∀ μ : Fin 4,
          avg4 (fun k => rwSymbolZ4 k ^ n * Real.cos (dotZ4 (shiftSiteZ4 z μ) k)) +
            avg4 (fun k => rwSymbolZ4 k ^ n * Real.cos (dotZ4 (unShiftSiteZ4 z μ) k)) =
          avg4 (fun k => rwSymbolZ4 k ^ n * (2 * Real.cos (k μ) * Real.cos (dotZ4 z k))) := by
        intro μ
        rw [← avg4_add (hc_shift μ) (hc_unshift μ)]
        congr 1; funext k
        have hd_p : dotZ4 (shiftSiteZ4 z μ) k = dotZ4 z k + k μ := by
          unfold dotZ4
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          have hrest : ∑ ν ∈ Finset.univ.erase μ, (shiftSiteZ4 z μ ν : ℝ) * k ν =
              ∑ ν ∈ Finset.univ.erase μ, (z ν : ℝ) * k ν :=
            Finset.sum_congr rfl fun ν hν => by
              simp [shiftSiteZ4, Function.update_of_ne (Finset.mem_erase.mp hν).1]
          rw [hrest]
          simp only [shiftSiteZ4, Function.update_self, Int.cast_add, Int.cast_one]
          ring
        have hd_m : dotZ4 (unShiftSiteZ4 z μ) k = dotZ4 z k - k μ := by
          unfold dotZ4
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          have hrest : ∑ ν ∈ Finset.univ.erase μ, (unShiftSiteZ4 z μ ν : ℝ) * k ν =
              ∑ ν ∈ Finset.univ.erase μ, (z ν : ℝ) * k ν :=
            Finset.sum_congr rfl fun ν hν => by
              simp [unShiftSiteZ4, Function.update_of_ne (Finset.mem_erase.mp hν).1]
          rw [hrest]
          simp only [unShiftSiteZ4, Function.update_self, Int.cast_sub, Int.cast_one]
          ring
        rw [hd_p, hd_m, Real.cos_add, Real.cos_sub]
        ring
      simp_rw [hadd_avg]
      have hcf (μ : Fin 4) : Continuous (fun k : Pt4 =>
          rwSymbolZ4 k ^ n * (2 * Real.cos (k μ) * Real.cos (dotZ4 z k))) :=
        (continuous_rwSymbolZ4.pow n).mul
          ((continuous_const.mul (Real.continuous_cos.comp (continuous_apply μ))).mul
            (Real.continuous_cos.comp (continuous_dotZ4 z)))
      rw [← avg4_finset_sum Finset.univ (fun μ _ => hcf μ), ← avg4_const_mul]
      congr 1; funext k
      unfold rwSymbolZ4
      simp only [Fin.sum_univ_four, pow_succ]
      ring

theorem rwProbZ4_le_one (n : ℕ) (z : SiteZ4) : rwProbZ4 n z ≤ 1 := by
  have hsum := tsum_rwProbZ4_eq_one n
  have hle := (summable_rwProbZ4_site n).sum_le_tsum ({z} : Finset SiteZ4)
    (fun w _ => rwProbZ4_nonneg n w)
  simpa [hsum] using hle

/-- Signed hypercubic axis permutation `(σ, s)` acting on `SiteZ4`: `(act z)_μ = (±1) * z_{σ μ}`. -/
theorem rwProbZ4_hypercube_symm (σ : Equiv.Perm (Fin 4)) (sgn : Fin 4 → Bool)
    (n : ℕ) (z : SiteZ4) :
    rwProbZ4 n (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) = rwProbZ4 n z := by
  induction n generalizing z with
  | zero =>
      unfold rwProbZ4
      have heq : ((fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) = originSiteZ4) ↔
          z = originSiteZ4 := by
        constructor
        · intro h; ext ν
          have hc := congrFun h (σ.symm ν)
          simp only [Equiv.apply_symm_apply] at hc
          change (if sgn (σ.symm ν) then (-1 : ℤ) else 1) * z ν = 0 at hc
          change z ν = 0
          by_cases hs : sgn (σ.symm ν) <;> simp [hs] at hc <;> omega
        · rintro rfl; ext μ; simp [originSiteZ4]
      exact if_congr heq rfl rfl
  | succ m ih =>
      unfold rwProbZ4
      congr 1
      -- Reindex `μ ↦ σ.symm μ`:
      rw [← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      -- Notice shifting coordinate `σ.symm ν` of `act z` shifts `z` at `ν` by `±1`:
      by_cases hs : sgn (σ.symm ν)
      · have h1 : shiftSiteZ4 (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) (σ.symm ν) =
            fun μ => (if sgn μ then (-1 : ℤ) else 1) * (unShiftSiteZ4 z ν) (σ μ) := by
          ext μ
          by_cases hμ : μ = σ.symm ν
          · subst hμ; simp [shiftSiteZ4, unShiftSiteZ4, hs]; ring
          · have hσ : σ μ ≠ ν := fun h => hμ (σ.injective (by simpa using h))
            simp [shiftSiteZ4, unShiftSiteZ4, hμ, hσ]
        have h2 : unShiftSiteZ4 (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) (σ.symm ν) =
            fun μ => (if sgn μ then (-1 : ℤ) else 1) * (shiftSiteZ4 z ν) (σ μ) := by
          ext μ
          by_cases hμ : μ = σ.symm ν
          · subst hμ; simp [shiftSiteZ4, unShiftSiteZ4, hs]; ring
          · have hσ : σ μ ≠ ν := fun h => hμ (σ.injective (by simpa using h))
            simp [shiftSiteZ4, unShiftSiteZ4, hμ, hσ]
        rw [h1, h2, ih (unShiftSiteZ4 z ν), ih (shiftSiteZ4 z ν), add_comm]
      · have h1 : shiftSiteZ4 (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) (σ.symm ν) =
            fun μ => (if sgn μ then (-1 : ℤ) else 1) * (shiftSiteZ4 z ν) (σ μ) := by
          ext μ
          by_cases hμ : μ = σ.symm ν
          · subst hμ; simp [shiftSiteZ4, hs]
          · have hσ : σ μ ≠ ν := fun h => hμ (σ.injective (by simpa using h))
            simp [shiftSiteZ4, hμ, hσ]
        have h2 : unShiftSiteZ4 (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) (σ.symm ν) =
            fun μ => (if sgn μ then (-1 : ℤ) else 1) * (unShiftSiteZ4 z ν) (σ μ) := by
          ext μ
          by_cases hμ : μ = σ.symm ν
          · subst hμ; simp [unShiftSiteZ4, hs]
          · have hσ : σ μ ≠ ν := fun h => hμ (σ.injective (by simpa using h))
            simp [unShiftSiteZ4, hμ, hσ]
        rw [h1, h2, ih (shiftSiteZ4 z ν), ih (unShiftSiteZ4 z ν)]

theorem rwProbZ4_neg (n : ℕ) (z : SiteZ4) : rwProbZ4 n (negSiteZ4 z) = rwProbZ4 n z := by
  have h := rwProbZ4_hypercube_symm (Equiv.refl (Fin 4)) (fun _ => true) n z
  have heq : (fun μ => (if true then (-1 : ℤ) else 1) * z ((Equiv.refl (Fin 4)) μ)) = negSiteZ4 z := by
    ext μ; simp [negSiteZ4]
  rw [heq] at h
  exact h

/-- Mass-regularized (`ε > 0`) 4D scalar lattice Green kernel
`G_ε(z) = (8 + ε)⁻¹ ∑_{n ≥ 0} (8 / (8 + ε))^n P_n(z)`. -/
noncomputable def greenEpsZ4 (ε : ℝ) (z : SiteZ4) : ℝ :=
  (1 / (8 + ε)) * ∑' n : ℕ, (8 / (8 + ε)) ^ n * rwProbZ4 n z

theorem summable_greenEpsZ4_series {ε : ℝ} (hε : 0 < ε) (z : SiteZ4) :
    Summable (fun n : ℕ => (8 / (8 + ε)) ^ n * rwProbZ4 n z) := by
  have hr0 : 0 ≤ 8 / (8 + ε) := by positivity
  have hr1 : 8 / (8 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hr0 n) (rwProbZ4_nonneg n z))
    (fun n => mul_le_of_le_one_right (pow_nonneg hr0 n) (rwProbZ4_le_one n z))
    (summable_geometric_of_lt_one hr0 hr1)

theorem greenEpsZ4_nonneg {ε : ℝ} (hε : 0 < ε) (z : SiteZ4) :
    0 ≤ greenEpsZ4 ε z := by
  unfold greenEpsZ4
  exact mul_nonneg (by positivity)
    (tsum_nonneg fun n => mul_nonneg (pow_nonneg (by positivity) n) (rwProbZ4_nonneg n z))

theorem greenEpsZ4_hypercube_symm (σ : Equiv.Perm (Fin 4)) (sgn : Fin 4 → Bool)
    (ε : ℝ) (z : SiteZ4) :
    greenEpsZ4 ε (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) = greenEpsZ4 ε z := by
  unfold greenEpsZ4
  simp_rw [rwProbZ4_hypercube_symm σ sgn]

theorem greenEpsZ4_neg (ε : ℝ) (z : SiteZ4) :
    greenEpsZ4 ε (negSiteZ4 z) = greenEpsZ4 ε z := by
  unfold greenEpsZ4
  simp_rw [rwProbZ4_neg]

theorem summable_greenEpsZ4 {ε : ℝ} (hε : 0 < ε) : Summable (greenEpsZ4 ε) := by
  have hr0 : 0 ≤ 8 / (8 + ε) := by positivity
  have hr1 : 8 / (8 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (8 / (8 + ε)) ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hfin : ∀ S : Finset SiteZ4, ∑ z ∈ S, greenEpsZ4 ε z ≤ 1 / ε := by
    intro S
    unfold greenEpsZ4
    rw [← Finset.mul_sum,
        ← Summable.tsum_finsetSum (fun z _ => summable_greenEpsZ4_series hε z)]
    have hpt : ∀ n : ℕ,
        (∑ z ∈ S, (8 / (8 + ε)) ^ n * rwProbZ4 n z) ≤ (8 / (8 + ε)) ^ n := fun n => by
      rw [← Finset.mul_sum]
      have hsub : ∑ z ∈ S, rwProbZ4 n z ≤ 1 := by
        rw [← tsum_rwProbZ4_eq_one n]
        exact (summable_rwProbZ4_site n).sum_le_tsum S (fun z _ => rwProbZ4_nonneg n z)
      exact mul_le_of_le_one_right (pow_nonneg hr0 n) hsub
    have hsum_lhs : Summable (fun n : ℕ => ∑ z ∈ S, (8 / (8 + ε)) ^ n * rwProbZ4 n z) :=
      summable_sum fun z _ => summable_greenEpsZ4_series hε z
    have hle := Summable.tsum_le_tsum hpt hsum_lhs hgeom
    rw [tsum_geometric_of_lt_one hr0 hr1] at hle
    have hid : (1 / (8 + ε)) * (1 - 8 / (8 + ε))⁻¹ = 1 / ε := by
      have h1 : 1 - 8 / (8 + ε) = ε / (8 + ε) := by field_simp [show (8 + ε) ≠ 0 by linarith]; ring
      rw [h1, inv_div]
      field_simp [ne_of_gt hε, show (8 + ε) ≠ 0 by linarith]
    calc (1 / (8 + ε)) * ∑' n : ℕ, ∑ z ∈ S, (8 / (8 + ε)) ^ n * rwProbZ4 n z
        ≤ (1 / (8 + ε)) * (1 - 8 / (8 + ε))⁻¹ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / ε := hid
  exact summable_of_sum_le (fun z => greenEpsZ4_nonneg hε z) hfin

theorem tsum_greenEpsZ4_eq_inv_eps {ε : ℝ} (hε : 0 < ε) :
    (∑' z : SiteZ4, greenEpsZ4 ε z) = 1 / ε := by
  have hr0 : 0 ≤ 8 / (8 + ε) := by positivity
  have hr1 : 8 / (8 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (8 / (8 + ε)) ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hid : (1 / (8 + ε)) * (1 - 8 / (8 + ε))⁻¹ = 1 / ε := by
    have h1 : 1 - 8 / (8 + ε) = ε / (8 + ε) := by field_simp [show (8 + ε) ≠ 0 by linarith]; ring
    rw [h1, inv_div]
    field_simp [ne_of_gt hε, show (8 + ε) ≠ 0 by linarith]
  refine le_antisymm ?_ ?_
  · refine (summable_greenEpsZ4 hε).tsum_le_of_sum_le fun S => ?_
    unfold greenEpsZ4
    rw [← Finset.mul_sum,
        ← Summable.tsum_finsetSum (fun z _ => summable_greenEpsZ4_series hε z)]
    have hpt : ∀ n : ℕ,
        (∑ z ∈ S, (8 / (8 + ε)) ^ n * rwProbZ4 n z) ≤ (8 / (8 + ε)) ^ n := fun n => by
      rw [← Finset.mul_sum]
      have hsub : ∑ z ∈ S, rwProbZ4 n z ≤ 1 := by
        rw [← tsum_rwProbZ4_eq_one n]
        exact (summable_rwProbZ4_site n).sum_le_tsum S (fun z _ => rwProbZ4_nonneg n z)
      exact mul_le_of_le_one_right (pow_nonneg hr0 n) hsub
    have hle := Summable.tsum_le_tsum hpt
      (summable_sum fun z _ => summable_greenEpsZ4_series hε z) hgeom
    rw [tsum_geometric_of_lt_one hr0 hr1] at hle
    calc (1 / (8 + ε)) * ∑' n : ℕ, ∑ z ∈ S, (8 / (8 + ε)) ^ n * rwProbZ4 n z
        ≤ (1 / (8 + ε)) * (1 - 8 / (8 + ε))⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / ε := hid
  · -- Lower bound via partial sums on `siteCube N`:
    by_contra hlt; rw [not_le] at hlt
    have hlim : Tendsto (fun N : ℕ =>
        (1 / (8 + ε)) * ∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n) atTop (𝓝 (1 / ε)) := by
      rw [← hid, ← tsum_geometric_of_lt_one hr0 hr1]
      exact (hgeom.hasSum.tendsto_sum_nat).const_mul (1 / (8 + ε))
    have hev := hlim.eventually (lt_mem_nhds hlt)
    obtain ⟨N, hN⟩ := hev.exists
    have hleN : (1 / (8 + ε)) * (∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n) ≤
        ∑' z : SiteZ4, greenEpsZ4 ε z := by
      refine le_trans ?_ ((summable_greenEpsZ4 hε).sum_le_tsum (siteCube N)
        (fun z _ => greenEpsZ4_nonneg hε z))
      unfold greenEpsZ4
      rw [← Finset.mul_sum,
          ← Summable.tsum_finsetSum (fun z _ => summable_greenEpsZ4_series hε z)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans ?_
        ((summable_sum fun z (_ : z ∈ siteCube N) => summable_greenEpsZ4_series hε z).sum_le_tsum
          (Finset.range N) (fun n _ => Finset.sum_nonneg fun z _ =>
            mul_nonneg (pow_nonneg hr0 n) (rwProbZ4_nonneg n z)))
      refine Finset.sum_le_sum fun n hn => ?_
      rw [← Finset.mul_sum]
      have hsub : siteCube n ⊆ siteCube N := fun z hz => by
        rw [mem_siteCube_iff] at hz ⊢
        have hnN : n < N := Finset.mem_range.mp hn
        omega
      have hone : ∑ z ∈ siteCube N, rwProbZ4 n z = 1 := by
        rw [← tsum_rwProbZ4_eq_one n,
            tsum_eq_sum (s := siteCube N) fun z hz =>
              rwProbZ4_eq_zero_of_notMem n fun hzn => hz (hsub hzn)]
      rw [hone, mul_one]
    linarith

/-- Pointwise mass-regularized Poisson equation `(ε + Δ_{ℤ⁴}) G_ε(z) = δ_{z, 0}`. -/
theorem greenEpsZ4_pde {ε : ℝ} (hε : 0 < ε) (z : SiteZ4) :
    ε * greenEpsZ4 ε z + laplacianSiteZ4 (greenEpsZ4 ε) z =
      if z = originSiteZ4 then 1 else 0 := by
  have hsplit := (summable_greenEpsZ4_series hε z).tsum_eq_zero_add
  have hstep : (∑' n : ℕ, (8 / (8 + ε)) ^ (n + 1) * rwProbZ4 (n + 1) z) =
      (1 / (8 + ε)) * ∑ μ : Fin 4,
        (∑' n : ℕ, (8 / (8 + ε)) ^ n * rwProbZ4 n (shiftSiteZ4 z μ) +
         ∑' n : ℕ, (8 / (8 + ε)) ^ n * rwProbZ4 n (unShiftSiteZ4 z μ)) := by
    have hcongr : (fun n : ℕ => (8 / (8 + ε)) ^ (n + 1) * rwProbZ4 (n + 1) z) =
        fun n : ℕ => (1 / (8 + ε)) * ∑ μ : Fin 4,
          ((8 / (8 + ε)) ^ n * rwProbZ4 n (shiftSiteZ4 z μ) +
           (8 / (8 + ε)) ^ n * rwProbZ4 n (unShiftSiteZ4 z μ)) := by
      funext n
      change (8 / (8 + ε)) ^ (n + 1) *
          ((1 / 8 : ℝ) * ∑ μ : Fin 4,
            (rwProbZ4 n (shiftSiteZ4 z μ) + rwProbZ4 n (unShiftSiteZ4 z μ))) = _
      rw [pow_succ, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hden : (8 + ε) ≠ 0 := by linarith
      field_simp [hden]
    rw [hcongr, tsum_mul_left,
        Summable.tsum_finsetSum (fun μ _ =>
          (summable_greenEpsZ4_series hε (shiftSiteZ4 z μ)).add
            (summable_greenEpsZ4_series hε (unShiftSiteZ4 z μ)))]
    congr 1
    refine Finset.sum_congr rfl fun μ _ =>
      Summable.tsum_add (summable_greenEpsZ4_series hε _) (summable_greenEpsZ4_series hε _)
  have hG : (8 + ε) * greenEpsZ4 ε z =
      rwProbZ4 0 z + ∑ μ : Fin 4,
        (greenEpsZ4 ε (shiftSiteZ4 z μ) + greenEpsZ4 ε (unShiftSiteZ4 z μ)) := by
    unfold greenEpsZ4
    have hden : (8 + ε) ≠ 0 := by linarith
    rw [← mul_assoc, mul_one_div_cancel hden, one_mul, hsplit, pow_zero, one_mul, hstep,
        Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => by ring
  unfold laplacianSiteZ4
  have hlap : (∑ α : Fin 4,
      (greenEpsZ4 ε z + greenEpsZ4 ε z - greenEpsZ4 ε (shiftSiteZ4 z α) -
        greenEpsZ4 ε (unShiftSiteZ4 z α))) =
      8 * greenEpsZ4 ε z - ∑ μ : Fin 4,
        (greenEpsZ4 ε (shiftSiteZ4 z μ) + greenEpsZ4 ε (unShiftSiteZ4 z μ)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hlap]
  unfold rwProbZ4 at hG
  linarith

/-- Exact compact-torus Fourier integral representation of `greenEpsZ4 ε z` (`ε > 0`). -/
theorem greenEpsZ4_eq_avg4 {ε : ℝ} (hε : 0 < ε) (z : SiteZ4) :
    greenEpsZ4 ε z =
      avg4 (fun k => Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)) := by
  have hr0 : 0 ≤ 8 / (8 + ε) := by positivity
  have hr1 : 8 / (8 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcont_target : Continuous (fun k : Pt4 => Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)) :=
    (Real.continuous_cos.comp (continuous_dotZ4 z)).div
      (continuous_const.add continuous_lapSymbolZ4)
      (fun k => ne_of_gt (by linarith [(lapSymbolZ4_bounds k).1]))
  have hpart : Tendsto (fun N : ℕ =>
      (1 / (8 + ε)) * ∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z)
      atTop (𝓝 (greenEpsZ4 ε z)) :=
    ((summable_greenEpsZ4_series hε z).hasSum.tendsto_sum_nat).const_mul (1 / (8 + ε))
  have hpart2 : Tendsto (fun N : ℕ =>
      (1 / (8 + ε)) * ∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z)
      atTop (𝓝 (avg4 (fun k => Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun N : ℕ => (1 / ε) * (8 / (8 + ε)) ^ N) ?_ ?_
    · intro N
      have hsum_avg : (1 / (8 + ε)) * (∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z) =
          avg4 (fun k => (1 / (8 + ε)) *
            (∑ n ∈ Finset.range N, ((8 / (8 + ε)) * rwSymbolZ4 k) ^ n) *
            Real.cos (dotZ4 z k)) := by
        simp_rw [rwProbZ4_eq_avg4, ← avg4_const_mul]
        have hcf_n (n : ℕ) : Continuous (fun k : Pt4 =>
            (8 / (8 + ε)) ^ n * (rwSymbolZ4 k ^ n * Real.cos (dotZ4 z k))) :=
          continuous_const.mul ((continuous_rwSymbolZ4.pow n).mul
            (Real.continuous_cos.comp (continuous_dotZ4 z)))
        rw [← avg4_finset_sum (Finset.range N) (fun n _ => hcf_n n), ← avg4_const_mul]
        congr 1; funext k
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by rw [mul_pow]; ring
      let SN (k : Pt4) : ℝ := (1 / (8 + ε)) *
        (∑ n ∈ Finset.range N, ((8 / (8 + ε)) * rwSymbolZ4 k) ^ n) * Real.cos (dotZ4 z k)
      let T (k : Pt4) : ℝ := Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)
      have hc_S : Continuous SN :=
        (continuous_const.mul (continuous_finsetSum _ fun n _ =>
          (continuous_const.mul continuous_rwSymbolZ4).pow n)).mul
          (Real.continuous_cos.comp (continuous_dotZ4 z))
      have hc_diff : Continuous (fun k : Pt4 => SN k - T k) := hc_S.sub hcont_target
      change ‖(1 / (8 + ε)) * (∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z) - avg4 T‖ ≤ _
      change (1 / (8 + ε)) * (∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z) = avg4 SN at hsum_avg
      rw [hsum_avg, ← avg4_sub hc_S hcont_target, Real.norm_eq_abs]
      have hpt : ∀ k : Pt4, |SN k - T k| ≤ (1 / ε) * (8 / (8 + ε)) ^ N := by
        intro k
        dsimp only [SN, T]
        let r : ℝ := (8 / (8 + ε)) * rwSymbolZ4 k
        have hden_k : ε + lapSymbolZ4 k = (8 + ε) * (1 - r) := by
          dsimp [r]; rw [lapSymbolZ4_eq_eight_sub]
          have hd : (8 + ε) ≠ 0 := by linarith
          field_simp [hd]; ring
        have hpos_den : 0 < ε + lapSymbolZ4 k := by linarith [(lapSymbolZ4_bounds k).1]
        have h1_sub_ne : 1 - r ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hden_k; linarith
        have hgeomN : (∑ n ∈ Finset.range N, r ^ n) * (1 - r) = 1 - r ^ N := by
          have h := geom_sum_mul r N
          linarith
        have hid_gen : ∀ u : ℝ, 1 - u ≠ 0 →
            (∑ n ∈ Finset.range N, u ^ n) * (1 - u) = 1 - u ^ N →
            (1 / (8 + ε)) * (∑ n ∈ Finset.range N, u ^ n) * Real.cos (dotZ4 z k) -
              Real.cos (dotZ4 z k) / ((8 + ε) * (1 - u)) =
            -(u ^ N * Real.cos (dotZ4 z k)) / ((8 + ε) * (1 - u)) := by
          intro u hu hgu
          have hd : (8 + ε) ≠ 0 := by linarith
          field_simp [hd, hu]
          linear_combination Real.cos (dotZ4 z k) * hgu
        have hid_diff : (1 / (8 + ε)) * (∑ n ∈ Finset.range N, r ^ n) * Real.cos (dotZ4 z k) -
            Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k) =
            -(r ^ N * Real.cos (dotZ4 z k)) / (ε + lapSymbolZ4 k) := by
          rw [hden_k]
          exact hid_gen r h1_sub_ne hgeomN
        change |(1 / (8 + ε)) * (∑ n ∈ Finset.range N, r ^ n) * Real.cos (dotZ4 z k) -
            Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)| ≤ _
        rw [hid_diff, abs_div, abs_neg, abs_mul, abs_of_pos hpos_den, abs_pow]
        have hr_abs : |r| = (8 / (8 + ε)) * |rwSymbolZ4 k| := by
          dsimp [r]; rw [abs_mul, abs_of_nonneg hr0]
        rw [hr_abs, mul_pow]
        have hphi : |rwSymbolZ4 k| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_rwSymbolZ4_le_one k)
        have hcos : |Real.cos (dotZ4 z k)| ≤ 1 := Real.abs_cos_le_one _
        have hnum : (8 / (8 + ε)) ^ N * |rwSymbolZ4 k| ^ N * |Real.cos (dotZ4 z k)| ≤
            (8 / (8 + ε)) ^ N := by
          calc (8 / (8 + ε)) ^ N * |rwSymbolZ4 k| ^ N * |Real.cos (dotZ4 z k)|
              ≤ (8 / (8 + ε)) ^ N * 1 * 1 := by gcongr
            _ = (8 / (8 + ε)) ^ N := by ring
        calc ((8 / (8 + ε)) ^ N * |rwSymbolZ4 k| ^ N * |Real.cos (dotZ4 z k)|) /
              (ε + lapSymbolZ4 k)
            ≤ (8 / (8 + ε)) ^ N / ε :=
              div_le_div₀ (pow_nonneg hr0 N) hnum hε (by linarith [(lapSymbolZ4_bounds k).1])
          _ = (1 / ε) * (8 / (8 + ε)) ^ N := by ring
      rw [abs_le]
      constructor
      · have hle := avg4_mono
          (continuous_const : Continuous (fun _ : Pt4 => -((1 / ε) * (8 / (8 + ε)) ^ N)))
          hc_diff fun k => (abs_le.mp (hpt k)).1
        rwa [avg4_const] at hle
      · have hle := avg4_mono hc_diff
          (continuous_const : Continuous (fun _ : Pt4 => (1 / ε) * (8 / (8 + ε)) ^ N))
          fun k => (abs_le.mp (hpt k)).2
        rwa [avg4_const] at hle
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (1 / ε)
  exact tendsto_nhds_unique hpart hpart2

/-! ### 3. Elementary Trigonometric Lower Bound `2 - 2 cos t ≥ t² / 3`, Uniform 4D Transience, and Zero-Mode `ℓ²` Decay -/

private theorem sin_ge_sub_cube_div_six {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  -- Step 1: `0 ≤ u - sin u` by integrating `1 - cos s ≥ 0` on `[0, u]`:
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x := fun x hx => by
    have hd : ∀ s ∈ uIcc 0 x, HasDerivAt (fun r : ℝ => r - Real.sin r) (1 - Real.cos s) s :=
      fun s _ => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    have hint : IntervalIntegrable (fun s : ℝ => 1 - Real.cos s) volume 0 x :=
      (continuous_const.sub Real.continuous_cos).intervalIntegrable _ _
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, (1 - Real.cos s) :=
      intervalIntegral.integral_nonneg hx fun s _ => by linarith [Real.cos_le_one s]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.sin_zero, sub_zero, sub_zero]
      at hnn
    exact hnn
  -- Step 2: `0 ≤ x² / 2 + cos x - 1` by integrating `s - sin s ≥ 0` on `[0, x]`:
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 + Real.cos x - 1 := fun x hx => by
    have hd : ∀ s ∈ uIcc 0 x,
        HasDerivAt (fun r : ℝ => r ^ 2 / 2 + Real.cos r - 1) (s - Real.sin s) s := fun s _ => by
      have hp : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s :=
        ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      exact ((hp.add (Real.hasDerivAt_cos s)).sub (hasDerivAt_const s 1)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s : ℝ => s - Real.sin s) volume 0 x :=
      (continuous_id.sub Real.continuous_sin).intervalIntegrable _ _
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, (s - Real.sin s) :=
      intervalIntegral.integral_nonneg hx fun s hs => h1 s hs.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.cos_zero] at hnn
    linarith
  -- Step 3: `0 ≤ u³ / 6 + sin u - u` by integrating `s² / 2 + cos s - 1 ≥ 0` on `[0, u]`:
  have hd3 : ∀ s ∈ uIcc 0 u,
      HasDerivAt (fun r : ℝ => r ^ 3 / 6 + Real.sin r - r) (s ^ 2 / 2 + Real.cos s - 1) s :=
    fun s _ => by
      have hp : HasDerivAt (fun r : ℝ => r ^ 3 / 6) (s ^ 2 / 2) s :=
        ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
      exact ((hp.add (Real.hasDerivAt_sin s)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hint3 : IntervalIntegrable (fun s : ℝ => s ^ 2 / 2 + Real.cos s - 1) volume 0 u :=
    (((continuous_id.pow 2).div_const 2).add Real.continuous_cos |>.sub continuous_const).intervalIntegrable _ _
  have hnn3 : 0 ≤ ∫ s in (0 : ℝ)..u, (s ^ 2 / 2 + Real.cos s - 1) :=
    intervalIntegral.integral_nonneg hu fun s hs => h2 s hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3 hint3, Real.sin_zero] at hnn3
  linarith

private theorem two_sub_two_cos_ge_sq_div_three {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi) :
    t ^ 2 / 3 ≤ 2 - 2 * Real.cos t := by
  have hu0 : 0 ≤ |t| / 2 := by positivity
  have hu_le : |t| / 2 ≤ 3.15 / 2 := by
    have ha : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1, ht.2⟩
    linarith [Real.pi_lt_d2]
  have hsin := sin_ge_sub_cube_div_six hu0
  have h712 : (7 / 12 : ℝ) * (|t| / 2) ≤ Real.sin (|t| / 2) := by
    have hsq : (|t| / 2) ^ 2 ≤ 5 / 2 := by nlinarith
    have hsub : (7 / 12 : ℝ) * (|t| / 2) ≤ (|t| / 2) - (|t| / 2) ^ 3 / 6 := by nlinarith
    linarith
  have hsq_sin : ((7 / 12 : ℝ) * (|t| / 2)) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h712 2
  have hcos_id : 2 - 2 * Real.cos t = 4 * Real.sin (|t| / 2) ^ 2 := by
    have hc : Real.cos t = Real.cos |t| := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, Real.cos_neg]
    have h2 : Real.cos |t| = 1 - 2 * Real.sin (|t| / 2) ^ 2 := by
      have hr : |t| = 2 * (|t| / 2) := by ring
      conv_lhs => rw [hr]
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (|t| / 2)]
    rw [hc, h2]; ring
  have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg t]

private theorem int_rpow_neg_quarter_le {γ : ℝ} (hγ : 0 < γ) :
    (∫ t in (-Real.pi)..Real.pi, (γ + t ^ 2) ^ (-(1 / 4 : ℝ))) ≤ 4 * Real.sqrt Real.pi := by
  have hpos_t : ∀ t : ℝ, 0 < γ + t ^ 2 := fun t => add_pos_of_pos_of_nonneg hγ (sq_nonneg t)
  let g1 (t : ℝ) : ℝ := (γ + t ^ 2) ^ (-(1 / 4 : ℝ))
  have hg1_cont : Continuous g1 :=
    Continuous.rpow_const (continuous_const.add (continuous_id.pow 2))
      fun t => Or.inl (ne_of_gt (hpos_t t))
  let F (t : ℝ) : ℝ := 2 * t * (γ + t ^ 2) ^ (-(1 / 4 : ℝ))
  let dF (t : ℝ) : ℝ := ((2 * γ + t ^ 2) / (γ + t ^ 2)) * (γ + t ^ 2) ^ (-(1 / 4 : ℝ))
  have hdF_cont : Continuous dF :=
    ((continuous_const.add (continuous_id.pow 2)).div
      (continuous_const.add (continuous_id.pow 2))
      (fun t => ne_of_gt (hpos_t t))).mul hg1_cont
  have hF_deriv : ∀ t ∈ uIcc (-Real.pi) Real.pi, HasDerivAt F (dF t) t := by
    intro t _
    have hq : HasDerivAt (fun s : ℝ => γ + s ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add γ)
    have hrp : HasDerivAt (fun s : ℝ => (γ + s ^ 2) ^ (-(1 / 4 : ℝ)))
        ((2 * t) * (-(1 / 4 : ℝ)) * (γ + t ^ 2) ^ (-(1 / 4 : ℝ) - 1)) t :=
      hq.rpow_const (Or.inl (ne_of_gt (hpos_t t)))
    refine (((hasDerivAt_id t).const_mul 2).mul hrp).congr_deriv ?_
    dsimp [dF]
    have hpos := hpos_t t
    have hpow_sub : (γ + t ^ 2) ^ (-(1 / 4 : ℝ) - 1) =
        (γ + t ^ 2) ^ (-(1 / 4 : ℝ)) / (γ + t ^ 2) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [hpow_sub]; field_simp [ne_of_gt hpos]; ring
  have hint_le : (∫ t in (-Real.pi)..Real.pi, g1 t) ≤ ∫ t in (-Real.pi)..Real.pi, dF t :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hg1_cont.intervalIntegrable _ _) (hdF_cont.intervalIntegrable _ _)
      fun t _ => by
        dsimp [g1, dF]
        have h1 : (1 : ℝ) ≤ (2 * γ + t ^ 2) / (γ + t ^ 2) :=
          (one_le_div (hpos_t t)).mpr (by linarith)
        have h2 : 0 ≤ (γ + t ^ 2) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (le_of_lt (hpos_t t)) _
        nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hdF_cont.intervalIntegrable _ _)]
    at hint_le
  have hF_val : F Real.pi - F (-Real.pi) = 4 * Real.pi * (γ + Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) := by
    dsimp [F]; rw [neg_sq]; ring
  rw [hF_val] at hint_le
  have hpos_pi : 0 < γ + Real.pi ^ 2 := hpos_t Real.pi
  have hrpow_le : (γ + Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) ≤ (Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hneg_eq : (-(1 / 4 : ℝ)) = -((1 / 4 : ℝ)) := rfl
    rw [hneg_eq, Real.rpow_neg (le_of_lt hpos_pi), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos Real.pi_pos 2) _)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  have hpi_rpow : 4 * Real.pi * (Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) = 4 * Real.sqrt Real.pi := by
    have hp0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    rw [← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul hp0, Real.sqrt_eq_rpow]
    have h1 : Real.pi = Real.pi ^ (1 : ℝ) := (Real.rpow_one Real.pi).symm
    conv_lhs => rw [mul_assoc]; rhs; lhs; rw [h1]
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  calc (∫ t in (-Real.pi)..Real.pi, g1 t)
      ≤ 4 * Real.pi * (γ + Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) := hint_le
    _ ≤ 4 * Real.pi * (Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = 4 * Real.sqrt Real.pi := hpi_rpow

/-- Uniform 4D transience upper bound: `greenEpsZ4 ε z ≤ 12 / π²` for all `ε > 0` and `z ∈ ℤ⁴`. -/
theorem greenEpsZ4_le_twelve_div_pi_sq {ε : ℝ} (hε : 0 < ε) (z : SiteZ4) :
    greenEpsZ4 ε z ≤ 12 / Real.pi ^ 2 := by
  rw [greenEpsZ4_eq_avg4 hε z]
  let δ : ℝ := 3 * ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpos_δ : ∀ t : ℝ, 0 < δ + t ^ 2 := fun t => add_pos_of_pos_of_nonneg hδ (sq_nonneg t)
  have hcont_lhs : Continuous (fun k : Pt4 => Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)) :=
    (Real.continuous_cos.comp (continuous_dotZ4 z)).div
      (continuous_const.add continuous_lapSymbolZ4)
      (fun k => ne_of_gt (by change 0 < ε + lapSymbolZ4 k; linarith [(lapSymbolZ4_bounds k).1]))
  let g1 (t : ℝ) : ℝ := (δ + t ^ 2) ^ (-(1 / 4 : ℝ))
  have hg1_cont : Continuous g1 :=
    Continuous.rpow_const (continuous_const.add (continuous_id.pow 2))
      fun t => Or.inl (ne_of_gt (hpos_δ t))
  have hcont_rhs : Continuous (fun k : Pt4 => (3 / 4 : ℝ) * (g1 (k 0) * g1 (k 1) * g1 (k 2) * g1 (k 3))) :=
    continuous_const.mul ((((hg1_cont.comp (continuous_apply 0)).mul
      (hg1_cont.comp (continuous_apply 1))).mul
      (hg1_cont.comp (continuous_apply 2))).mul
      (hg1_cont.comp (continuous_apply 3)))
  have hpt : ∀ x₀ ∈ Icc (-Real.pi) Real.pi, ∀ x₁ ∈ Icc (-Real.pi) Real.pi,
      ∀ x₂ ∈ Icc (-Real.pi) Real.pi, ∀ x₃ ∈ Icc (-Real.pi) Real.pi,
      Real.cos (dotZ4 z (vec4 x₀ x₁ x₂ x₃)) / (ε + lapSymbolZ4 (vec4 x₀ x₁ x₂ x₃)) ≤
        (3 / 4 : ℝ) * (g1 x₀ * g1 x₁ * g1 x₂ * g1 x₃) := by
    intro x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃
    let k := vec4 x₀ x₁ x₂ x₃
    have h0 := two_sub_two_cos_ge_sq_div_three hx₀
    have h1 := two_sub_two_cos_ge_sq_div_three hx₁
    have h2 := two_sub_two_cos_ge_sq_div_three hx₂
    have h3 := two_sub_two_cos_ge_sq_div_three hx₃
    have hden_ge : (1 / 3 : ℝ) * ((δ + x₀ ^ 2) + (δ + x₁ ^ 2) + (δ + x₂ ^ 2) + (δ + x₃ ^ 2)) ≤
        ε + lapSymbolZ4 k := by
      unfold lapSymbolZ4
      simp only [Fin.sum_univ_four, k, vec4_0, vec4_1, vec4_2, vec4_3]
      dsimp [δ]; linarith
    have ham := am_gm_four_rpow
      (le_of_lt (hpos_δ x₀)) (le_of_lt (hpos_δ x₁))
      (le_of_lt (hpos_δ x₂)) (le_of_lt (hpos_δ x₃))
    have hprod_pos : 0 < (δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2) :=
      mul_pos (mul_pos (mul_pos (hpos_δ x₀) (hpos_δ x₁)) (hpos_δ x₂)) (hpos_δ x₃)
    have hrpow_pos : 0 < ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos hprod_pos _
    have hden_am : (4 / 3 : ℝ) *
        ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ) ≤
        ε + lapSymbolZ4 k := by linarith
    have hcos_le : Real.cos (dotZ4 z k) ≤ 1 := Real.cos_le_one _
    have hdiv : Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k) ≤
        1 / ((4 / 3 : ℝ) * ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ)) := by
      calc Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)
          ≤ 1 / (ε + lapSymbolZ4 k) :=
            div_le_div_of_nonneg_right hcos_le (by linarith)
        _ ≤ 1 / ((4 / 3 : ℝ) *
              ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hden_am
    refine le_trans hdiv (le_of_eq ?_)
    have hmul_rpow : ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ) *
        (g1 x₀ * g1 x₁ * g1 x₂ * g1 x₃) = 1 := by
      dsimp [g1]
      rw [Real.mul_rpow (le_of_lt (mul_pos (mul_pos (hpos_δ x₀) (hpos_δ x₁)) (hpos_δ x₂))) (le_of_lt (hpos_δ x₃)),
          Real.mul_rpow (le_of_lt (mul_pos (hpos_δ x₀) (hpos_δ x₁))) (le_of_lt (hpos_δ x₂)),
          Real.mul_rpow (le_of_lt (hpos_δ x₀)) (le_of_lt (hpos_δ x₁))]
      have hcancel (u : ℝ) (hu : 0 < u) : u ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hu]; norm_num
      calc ((δ + x₀ ^ 2) ^ (1 / 4 : ℝ) * (δ + x₁ ^ 2) ^ (1 / 4 : ℝ) *
              (δ + x₂ ^ 2) ^ (1 / 4 : ℝ) * (δ + x₃ ^ 2) ^ (1 / 4 : ℝ)) *
            ((δ + x₀ ^ 2) ^ (-(1 / 4 : ℝ)) * (δ + x₁ ^ 2) ^ (-(1 / 4 : ℝ)) *
              (δ + x₂ ^ 2) ^ (-(1 / 4 : ℝ)) * (δ + x₃ ^ 2) ^ (-(1 / 4 : ℝ)))
          = ((δ + x₀ ^ 2) ^ (1 / 4 : ℝ) * (δ + x₀ ^ 2) ^ (-(1 / 4 : ℝ))) *
            ((δ + x₁ ^ 2) ^ (1 / 4 : ℝ) * (δ + x₁ ^ 2) ^ (-(1 / 4 : ℝ))) *
            ((δ + x₂ ^ 2) ^ (1 / 4 : ℝ) * (δ + x₂ ^ 2) ^ (-(1 / 4 : ℝ))) *
            ((δ + x₃ ^ 2) ^ (1 / 4 : ℝ) * (δ + x₃ ^ 2) ^ (-(1 / 4 : ℝ))) := by ring
        _ = 1 := by
            rw [hcancel _ (hpos_δ x₀), hcancel _ (hpos_δ x₁),
                hcancel _ (hpos_δ x₂), hcancel _ (hpos_δ x₃)]
            ring
    calc 1 / ((4 / 3 : ℝ) *
            ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ))
        = (((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ) *
            (g1 x₀ * g1 x₁ * g1 x₂ * g1 x₃)) /
          ((4 / 3 : ℝ) *
            ((δ + x₀ ^ 2) * (δ + x₁ ^ 2) * (δ + x₂ ^ 2) * (δ + x₃ ^ 2)) ^ (1 / 4 : ℝ)) := by
          rw [hmul_rpow]
      _ = (3 / 4 : ℝ) * (g1 x₀ * g1 x₁ * g1 x₂ * g1 x₃) := by
          field_simp [ne_of_gt hrpow_pos]
  have hint1d : (∫ t in (-Real.pi)..Real.pi, g1 t) ≤ 4 * Real.sqrt Real.pi :=
    int_rpow_neg_quarter_le hδ
  have hmono := avg4_mono_on hcont_lhs hcont_rhs hpt
  rw [avg4_const_mul, avg4_prod4 g1 g1 g1 g1] at hmono
  have hg1_int_nn : 0 ≤ (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun t _ => Real.rpow_nonneg (le_of_lt (hpos_δ t)) _)
  have h1d_div : (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi, g1 t) ≤
      2 / Real.sqrt Real.pi := by
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt (le_of_lt Real.pi_pos)
    calc (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t
        ≤ (1 / (2 * Real.pi)) * (4 * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left hint1d (by positivity)
      _ = 2 / Real.sqrt Real.pi := by
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsqrt_pos]
          nlinarith [hsq_pi]
  have hpow4 : ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t) ^ 4 ≤
      (2 / Real.sqrt Real.pi) ^ 4 :=
    pow_le_pow_left₀ hg1_int_nn h1d_div 4
  have h4eq : ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t) *
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t) *
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t) *
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t) =
      ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, g1 t) ^ 4 := by ring
  rw [h4eq] at hmono
  have hrhs_val : (3 / 4 : ℝ) * (2 / Real.sqrt Real.pi) ^ 4 = 12 / Real.pi ^ 2 := by
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hsq4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [h2]
    rw [div_pow, hsq4]
    field_simp [ne_of_gt Real.pi_pos]; ring
  linarith

/-- Summability of the massless 4D random-walk return/transition series `∑_{n ≥ 0} P_n(z) < ∞`. -/
theorem summable_rwProbZ4_time (z : SiteZ4) :
    Summable (fun n : ℕ => rwProbZ4 n z) := by
  refine summable_of_sum_le (fun n => rwProbZ4_nonneg n z) (c := 288 / Real.pi ^ 2) fun S => ?_
  let N : ℕ := S.sup id + 1
  have hsub : S ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => rwProbZ4_nonneg n z) ?_
  let ε : ℝ := 4 / ((N : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let a : ℝ := 1 / (2 * (N : ℝ) + 3)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * a ≤ (1 - a) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1a : 0 ≤ 1 - a := by linarith
        nlinarith [mul_le_mul_of_nonneg_right ih h1a, sq_nonneg a, Nat.cast_nonneg (α := ℝ) k]
  have hratio : 8 / (8 + ε) = 1 - a := by
    dsimp [ε, a]
    have hd1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : 2 * (N : ℝ) + 3 ≠ 0 := by positivity
    have hd3 : (8 : ℝ) + 4 / ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hd1, hd2, hd3]; ring
  have hpow_ge : ∀ n ∈ Finset.range N, (1 / 2 : ℝ) ≤ (8 / (8 + ε)) ^ n := by
    intro n hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_of_lt (Finset.mem_range.mp hn)
    have hna : (n : ℝ) * a ≤ 1 / 2 := by
      dsimp [a]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [hratio]
    linarith [hbern n]
  have hsum_le : (1 / 2 : ℝ) * (∑ n ∈ Finset.range N, rwProbZ4 n z) ≤
      (8 + ε) * greenEpsZ4 ε z := by
    unfold greenEpsZ4
    have hd : (8 + ε) ≠ 0 := by linarith
    rw [← mul_assoc, mul_one_div_cancel hd, one_mul, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_right (hpow_ge n hn) (rwProbZ4_nonneg n z)) ?_
    exact (summable_greenEpsZ4_series hε z).sum_le_tsum (Finset.range N)
      fun n _ => mul_nonneg (pow_nonneg (by positivity) n) (rwProbZ4_nonneg n z)
  have hε_le4 : ε ≤ 4 := by
    dsimp [ε]
    exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hG_le := greenEpsZ4_le_twelve_div_pi_sq hε z
  have h12 : (8 + ε) * greenEpsZ4 ε z ≤ 12 * (12 / Real.pi ^ 2) := by
    calc (8 + ε) * greenEpsZ4 ε z
        ≤ 12 * greenEpsZ4 ε z :=
          mul_le_mul_of_nonneg_right (by linarith) (greenEpsZ4_nonneg hε z)
      _ ≤ 12 * (12 / Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_left hG_le (by norm_num)
  have h288 : 2 * (12 * (12 / Real.pi ^ 2)) = 288 / Real.pi ^ 2 := by ring
  linarith

/-- Exact massless 4D scalar lattice Green kernel `G(z) = (1/8) ∑_{n ≥ 0} P_n(z)`. -/
noncomputable def greenZ4 (z : SiteZ4) : ℝ :=
  (1 / 8) * ∑' n : ℕ, rwProbZ4 n z

theorem greenZ4_nonneg (z : SiteZ4) : 0 ≤ greenZ4 z := by
  unfold greenZ4
  exact mul_nonneg (by norm_num) (tsum_nonneg fun n => rwProbZ4_nonneg n z)

theorem greenZ4_hypercube_symm (σ : Equiv.Perm (Fin 4)) (sgn : Fin 4 → Bool) (z : SiteZ4) :
    greenZ4 (fun μ => (if sgn μ then (-1 : ℤ) else 1) * z (σ μ)) = greenZ4 z := by
  unfold greenZ4
  simp_rw [rwProbZ4_hypercube_symm σ sgn]

theorem greenZ4_neg (z : SiteZ4) : greenZ4 (negSiteZ4 z) = greenZ4 z := by
  unfold greenZ4
  simp_rw [rwProbZ4_neg]

theorem greenEpsZ4_le_greenZ4 {ε : ℝ} (hε : 0 < ε) (z : SiteZ4) :
    greenEpsZ4 ε z ≤ greenZ4 z := by
  unfold greenEpsZ4 greenZ4
  have hr0 : 0 ≤ 8 / (8 + ε) := by positivity
  have hr1 : 8 / (8 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1 : 1 / (8 + ε) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc (1 / (8 + ε)) * ∑' n : ℕ, (8 / (8 + ε)) ^ n * rwProbZ4 n z
      ≤ (1 / 8) * ∑' n : ℕ, (8 / (8 + ε)) ^ n * rwProbZ4 n z :=
        mul_le_mul_of_nonneg_right h1
          (tsum_nonneg fun n => mul_nonneg (pow_nonneg hr0 n) (rwProbZ4_nonneg n z))
    _ ≤ (1 / 8) * ∑' n : ℕ, rwProbZ4 n z :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum
            (fun n => mul_le_of_le_one_left (rwProbZ4_nonneg n z) (pow_le_one₀ hr0 hr1))
            (summable_greenEpsZ4_series hε z)
            (summable_rwProbZ4_time z))
          (by norm_num)

theorem tendsto_greenEpsZ4_nhdsWithin_zero (z : SiteZ4) :
    Tendsto (fun ε : ℝ => greenEpsZ4 ε z) (𝓝[>] 0) (𝓝 (greenZ4 z)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- Truncate the summable series `(1/8) ∑_n rwProbZ4 n z` so the tail `< δ / 2`:
  have hlimN : Tendsto (fun N : ℕ => (1 / 8 : ℝ) * ∑ n ∈ Finset.range N, rwProbZ4 n z)
      atTop (𝓝 (greenZ4 z)) :=
    ((summable_rwProbZ4_time z).hasSum.tendsto_sum_nat).const_mul (1 / 8)
  have hevN := (Metric.tendsto_nhds.mp hlimN) (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := hevN.exists
  rw [Real.dist_eq] at hN
  -- On `Finset.range N`, `(1 / (8 + ε)) * ∑_{n < N} (8 / (8 + ε))^n P_n(z) → (1 / 8) * ∑_{n < N} P_n(z)` as `ε → 0`:
  have hlim0 : Tendsto
      (fun ε : ℝ => (1 / (8 + ε)) * ∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z)
      (𝓝 0) (𝓝 ((1 / 8 : ℝ) * ∑ n ∈ Finset.range N, rwProbZ4 n z)) := by
    have h1 : Tendsto (fun ε : ℝ => 1 / (8 + ε)) (𝓝 0) (𝓝 (1 / (8 + (0 : ℝ)))) :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).tendsto
    have h2 : Tendsto
        (fun ε : ℝ => ∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z)
        (𝓝 0)
        (𝓝 (∑ n ∈ Finset.range N, (8 / (8 + (0 : ℝ))) ^ n * rwProbZ4 n z)) :=
      tendsto_finsetSum (Finset.range N) fun n _ =>
        (((continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by norm_num)).tendsto).pow n).mul tendsto_const_nhds
    simpa using h1.mul h2
  have hevε := ((Metric.tendsto_nhds.mp
    (hlim0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))) (δ / 2)
    (by positivity)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  refine hevε.mono fun ε ⟨hε_close, hε_pos⟩ => ?_
  have hε0 : 0 < ε := hε_pos
  rw [Real.dist_eq] at hε_close ⊢
  have hle_up : greenEpsZ4 ε z ≤ greenZ4 z := greenEpsZ4_le_greenZ4 hε0 z
  have hge_low : (1 / (8 + ε)) * (∑ n ∈ Finset.range N, (8 / (8 + ε)) ^ n * rwProbZ4 n z) ≤
      greenEpsZ4 ε z := by
    unfold greenEpsZ4
    exact mul_le_mul_of_nonneg_left
      ((summable_greenEpsZ4_series hε0 z).sum_le_tsum (Finset.range N)
        fun n _ => mul_nonneg (pow_nonneg (by positivity) n) (rwProbZ4_nonneg n z))
      (by positivity)
  rw [abs_of_nonpos (by linarith)]
  have h1 := (abs_lt.mp hN).1
  have h2 := (abs_lt.mp hε_close).1
  linarith

/-- Exact massless 4D lattice Poisson equation `Δ_{ℤ⁴} G(z) = δ_{z, 0}` on `SiteZ4`. -/
theorem greenZ4_pde (z : SiteZ4) :
    laplacianSiteZ4 greenZ4 z = if z = originSiteZ4 then 1 else 0 := by
  have hsplit := (summable_rwProbZ4_time z).tsum_eq_zero_add
  have hstep : (∑' n : ℕ, rwProbZ4 (n + 1) z) =
      (1 / 8) * ∑ μ : Fin 4,
        (∑' n : ℕ, rwProbZ4 n (shiftSiteZ4 z μ) + ∑' n : ℕ, rwProbZ4 n (unShiftSiteZ4 z μ)) := by
    have hcongr : (fun n : ℕ => rwProbZ4 (n + 1) z) =
        fun n : ℕ => (1 / 8 : ℝ) * ∑ μ : Fin 4,
          (rwProbZ4 n (shiftSiteZ4 z μ) + rwProbZ4 n (unShiftSiteZ4 z μ)) := by
      funext n; rfl
    rw [hcongr, tsum_mul_left,
        Summable.tsum_finsetSum (fun μ _ =>
          (summable_rwProbZ4_time (shiftSiteZ4 z μ)).add
            (summable_rwProbZ4_time (unShiftSiteZ4 z μ)))]
    congr 1
    refine Finset.sum_congr rfl fun μ _ =>
      Summable.tsum_add (summable_rwProbZ4_time _) (summable_rwProbZ4_time _)
  have h8 : 8 * greenZ4 z =
      rwProbZ4 0 z + ∑ μ : Fin 4, (greenZ4 (shiftSiteZ4 z μ) + greenZ4 (unShiftSiteZ4 z μ)) := by
    unfold greenZ4
    rw [← mul_assoc, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_mul, hsplit, hstep, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => by ring
  unfold laplacianSiteZ4
  have hlap : (∑ α : Fin 4,
      (greenZ4 z + greenZ4 z - greenZ4 (shiftSiteZ4 z α) - greenZ4 (unShiftSiteZ4 z α))) =
      8 * greenZ4 z - ∑ μ : Fin 4, (greenZ4 (shiftSiteZ4 z μ) + greenZ4 (unShiftSiteZ4 z μ)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hlap]
  unfold rwProbZ4 at h8
  linarith

theorem greenZ4_unit_eq (μ : Fin 4) :
    greenZ4 (unitSiteZ4 μ) = greenZ4 (unitSiteZ4 0) ∧
      greenZ4 (unShiftSiteZ4 originSiteZ4 μ) = greenZ4 (unitSiteZ4 0) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have h1 := greenZ4_hypercube_symm σ (fun _ => false) (unitSiteZ4 μ)
  have heq1 : (fun κ => (if false then (-1 : ℤ) else 1) * unitSiteZ4 μ (σ κ)) = unitSiteZ4 0 := by
    ext κ
    by_cases hκ : κ = 0
    · subst hκ; simp [σ, unitSiteZ4, shiftSiteZ4, originSiteZ4]
    · have hσκ : σ κ ≠ μ := by
        intro h; apply hκ
        have := σ.injective (h.trans (Equiv.swap_apply_left 0 μ).symm)
        exact this
      simp [unitSiteZ4, shiftSiteZ4, originSiteZ4, hκ, hσκ]
  rw [heq1] at h1
  have h2 := greenZ4_neg (unitSiteZ4 μ)
  have heq2 : negSiteZ4 (unitSiteZ4 μ) = unShiftSiteZ4 originSiteZ4 μ := by
    ext κ
    by_cases hκ : κ = μ
    · subst hκ; simp [negSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4]
    · simp [negSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ]
  rw [heq2, ← h1] at h2
  exact ⟨h1.symm, h2⟩

theorem greenEpsZ4_unit_eq (ε : ℝ) (μ : Fin 4) :
    greenEpsZ4 ε (unitSiteZ4 μ) = greenEpsZ4 ε (unitSiteZ4 0) ∧
      greenEpsZ4 ε (unShiftSiteZ4 originSiteZ4 μ) = greenEpsZ4 ε (unitSiteZ4 0) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have h1 := greenEpsZ4_hypercube_symm σ (fun _ => false) ε (unitSiteZ4 μ)
  have heq1 : (fun κ => (if false then (-1 : ℤ) else 1) * unitSiteZ4 μ (σ κ)) = unitSiteZ4 0 := by
    ext κ
    by_cases hκ : κ = 0
    · subst hκ; simp [σ, unitSiteZ4, shiftSiteZ4, originSiteZ4]
    · have hσκ : σ κ ≠ μ := fun h => hκ (σ.injective (h.trans (Equiv.swap_apply_left 0 μ).symm))
      simp [unitSiteZ4, shiftSiteZ4, originSiteZ4, hκ, hσκ]
  rw [heq1] at h1
  have h2 := greenEpsZ4_neg ε (unitSiteZ4 μ)
  have heq2 : negSiteZ4 (unitSiteZ4 μ) = unShiftSiteZ4 originSiteZ4 μ := by
    ext κ
    by_cases hκ : κ = μ
    · subst hκ; simp [negSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4]
    · simp [negSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ]
  rw [heq2, ← h1] at h2
  exact ⟨h1.symm, h2⟩

/-- Nearest-neighbor Green difference `G(0) - G(e_μ) = 1 / 8` on `ℤ⁴`. -/
theorem greenZ4_origin_sub_unit (μ : Fin 4) :
    greenZ4 originSiteZ4 - greenZ4 (unitSiteZ4 μ) = 1 / 8 := by
  rw [(greenZ4_unit_eq μ).1]
  have hpde := greenZ4_pde originSiteZ4
  simp only [↓reduceIte] at hpde
  unfold laplacianSiteZ4 at hpde
  have hsh : ∀ α : Fin 4, shiftSiteZ4 originSiteZ4 α = unitSiteZ4 α := fun _ => rfl
  simp_rw [hsh, (greenZ4_unit_eq _).1, (greenZ4_unit_eq _).2] at hpde
  simp only [Fin.sum_univ_four] at hpde
  linarith

/-- Reusable finite-`ε` discrete maximum principle on `{z ∈ ℤ⁴ : l1NormSiteZ4 z ≥ 1}`:
if `f : SiteZ4 → ℝ` vanishes at infinity (`∀ η > 0, ∃ K, ∀ z ∉ siteCube K, |f z| ≤ η`), satisfies
`((8 + ε) * f z = ∑_μ (f (z + e_μ) + f (z - e_μ)))` whenever `l1NormSiteZ4 z ≥ 2`, and satisfies
`|f w| ≤ M` (`M ≥ 0`) on the 8-point unit `ℓ¹`-sphere `l1NormSiteZ4 w = 1`, then `|f z| ≤ M` for
every `z ≠ originSiteZ4`. -/
theorem discrete_max_principle_outside_origin {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    {f : SiteZ4 → ℝ}
    (hvanish : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ z ∉ siteCube K, |f z| ≤ η)
    (hharm : ∀ z : SiteZ4, 2 ≤ l1NormSiteZ4 z →
      (8 + ε) * f z = ∑ μ : Fin 4, (f (shiftSiteZ4 z μ) + f (unShiftSiteZ4 z μ)))
    (hsphere : ∀ w : SiteZ4, l1NormSiteZ4 w = 1 → |f w| ≤ M)
    {z₀ : SiteZ4} (hz₀ : z₀ ≠ originSiteZ4) :
    |f z₀| ≤ M := by
  have hl1_pos : ∀ z : SiteZ4, z ≠ originSiteZ4 ↔ 1 ≤ l1NormSiteZ4 z := by
    intro z
    constructor
    · intro hne
      by_contra h0
      rw [not_le, Nat.lt_one_iff] at h0
      apply hne; ext μ
      unfold l1NormSiteZ4 at h0
      have hμ0 : (z μ).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun κ : Fin 4 => (z κ).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
        omega
      change z μ = 0
      omega
    · rintro hge rfl
      unfold l1NormSiteZ4 originSiteZ4 at hge
      simp at hge
  by_contra hgt_M
  rw [not_le] at hgt_M
  let η : ℝ := (|f z₀| - M) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨K₀, hK₀⟩ := hvanish η hη
  let K : ℕ := max K₀ (supNormSiteZ4 z₀ + 1)
  let B : Finset SiteZ4 := (siteCube K).filter fun z => 1 ≤ l1NormSiteZ4 z
  have hz₀_in_B : z₀ ∈ B := by
    refine Finset.mem_filter.mpr ⟨?_, (hl1_pos z₀).mp hz₀⟩
    rw [mem_siteCube_iff]
    exact le_trans (Nat.le_succ _) (le_max_right _ _)
  obtain ⟨w, hw_in_B, hw_max⟩ := B.exists_max_image (fun z => |f z|) ⟨z₀, hz₀_in_B⟩
  have hw_ge_z₀ : |f z₀| ≤ |f w| := hw_max z₀ hz₀_in_B
  have hw_gt_M : M < |f w| := lt_of_lt_of_le hgt_M hw_ge_z₀
  have hw_gt_η : η < |f w| := by dsimp [η]; linarith [hM]
  have hw_l1 : 1 ≤ l1NormSiteZ4 w := (Finset.mem_filter.mp hw_in_B).2
  have hw_ge2 : 2 ≤ l1NormSiteZ4 w := by
    by_cases h1 : l1NormSiteZ4 w = 1
    · exact absurd (hsphere w h1) (not_le.mpr hw_gt_M)
    · omega
  -- Every neighbor `y = w ± e_μ` has `l1NormSiteZ4 y ≥ l1NormSiteZ4 w - 1 ≥ 1`:
  have hnb_le : ∀ y : SiteZ4, 1 ≤ l1NormSiteZ4 y → |f y| ≤ |f w| := by
    intro y hy1
    by_cases hyK : y ∈ siteCube K
    · exact hw_max y (Finset.mem_filter.mpr ⟨hyK, hy1⟩)
    · have hyK₀ : y ∉ siteCube K₀ := by
        intro hmem
        apply hyK
        rw [mem_siteCube_iff] at hmem ⊢
        exact le_trans hmem (le_max_left _ _)
      exact le_trans (hK₀ y hyK₀) (le_of_lt hw_gt_η)
  have hl1_shift : ∀ μ : Fin 4, 1 ≤ l1NormSiteZ4 (shiftSiteZ4 w μ) ∧
      1 ≤ l1NormSiteZ4 (unShiftSiteZ4 w μ) := by
    intro μ
    have hdiff_s : l1NormSiteZ4 w ≤ l1NormSiteZ4 (shiftSiteZ4 w μ) + 1 := by
      unfold l1NormSiteZ4
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      conv_rhs => lhs; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have hrest : ∑ ν ∈ Finset.univ.erase μ, (shiftSiteZ4 w μ ν).natAbs =
          ∑ ν ∈ Finset.univ.erase μ, (w ν).natAbs :=
        Finset.sum_congr rfl fun ν hν => by
          simp [shiftSiteZ4, Function.update_of_ne (Finset.mem_erase.mp hν).1]
      rw [hrest]; simp only [shiftSiteZ4, Function.update_self]; omega
    have hdiff_u : l1NormSiteZ4 w ≤ l1NormSiteZ4 (unShiftSiteZ4 w μ) + 1 := by
      unfold l1NormSiteZ4
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      conv_rhs => lhs; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have hrest : ∑ ν ∈ Finset.univ.erase μ, (unShiftSiteZ4 w μ ν).natAbs =
          ∑ ν ∈ Finset.univ.erase μ, (w ν).natAbs :=
        Finset.sum_congr rfl fun ν hν => by
          simp [unShiftSiteZ4, Function.update_of_ne (Finset.mem_erase.mp hν).1]
      rw [hrest]; simp only [unShiftSiteZ4, Function.update_self]; omega
    omega
  have heq := hharm w hw_ge2
  have habs_eq : (8 + ε) * |f w| =
      |∑ μ : Fin 4, (f (shiftSiteZ4 w μ) + f (unShiftSiteZ4 w μ))| := by
    rw [← abs_of_pos (show 0 < 8 + ε by linarith), ← abs_mul, heq]
  have hsum_le8 : |∑ μ : Fin 4, (f (shiftSiteZ4 w μ) + f (unShiftSiteZ4 w μ))| ≤ 8 * |f w| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ μ ∈ (Finset.univ : Finset (Fin 4)),
        |f (shiftSiteZ4 w μ) + f (unShiftSiteZ4 w μ)| ≤ 2 * |f w| := fun μ _ => by
      have hs := hnb_le _ (hl1_shift μ).1
      have hu := hnb_le _ (hl1_shift μ).2
      have htri := abs_add_le (f (shiftSiteZ4 w μ)) (f (unShiftSiteZ4 w μ))
      linarith
    calc ∑ μ : Fin 4, |f (shiftSiteZ4 w μ) + f (unShiftSiteZ4 w μ)|
        ≤ ∑ _μ : Fin 4, (2 * |f w|) := Finset.sum_le_sum hpt
      _ = 8 * |f w| := by simp; ring
  have hpos_fw : 0 < |f w| := lt_of_le_of_lt hM hw_gt_M
  nlinarith

theorem summable_vanish_outside_siteCube {f : SiteZ4 → ℝ} (hf : Summable f)
    (hnn : ∀ z, 0 ≤ f z) :
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ z ∉ siteCube K, f z ≤ η := by
  intro η hη
  have hlim : Tendsto (fun K : ℕ => ∑ z ∈ siteCube K, f z) atTop (𝓝 (∑' z : SiteZ4, f z)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hhs : Tendsto (fun s : Finset SiteZ4 => ∑ z ∈ s, f z) atTop (𝓝 (∑' z : SiteZ4, f z)) :=
      hf.hasSum
    have hmem := hhs.eventually (Metric.ball_mem_nhds _ hδ)
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨S, hS⟩ := hmem
    refine ⟨S.sup supNormSiteZ4, fun K hK => hS (siteCube K) fun z hz =>
      (mem_siteCube_iff K z).mpr (le_trans (Finset.le_sup (f := supNormSiteZ4) hz) hK)⟩
  have hev := (Metric.tendsto_nhds.mp hlim) η hη
  obtain ⟨K, hK⟩ := hev.exists
  rw [Real.dist_eq] at hK
  refine ⟨K, fun z hz => ?_⟩
  have hins : ∑ w ∈ insert z (siteCube K), f w ≤ ∑' w : SiteZ4, f w :=
    hf.sum_le_tsum (insert z (siteCube K)) (fun w _ => hnn w)
  rw [Finset.sum_insert hz] at hins
  have hlt := (abs_lt.mp hK).1
  linarith

theorem l1NormSiteZ4_eq_one_iff (w : SiteZ4) :
    l1NormSiteZ4 w = 1 ↔
      ∃ μ : Fin 4, w = unitSiteZ4 μ ∨ w = unShiftSiteZ4 originSiteZ4 μ := by
  constructor
  · intro h1
    unfold l1NormSiteZ4 at h1
    simp only [Fin.sum_univ_four] at h1
    have hex : (w 0).natAbs = 1 ∨ (w 1).natAbs = 1 ∨ (w 2).natAbs = 1 ∨ (w 3).natAbs = 1 := by
      omega
    have hunit_of_coord : ∀ μ : Fin 4, (w μ).natAbs = 1 →
        (∀ ν : Fin 4, ν ≠ μ → (w ν).natAbs = 0) →
        w = unitSiteZ4 μ ∨ w = unShiftSiteZ4 originSiteZ4 μ := by
      intro μ hμ hrest
      have hpm : w μ = 1 ∨ w μ = -1 := Int.natAbs_eq_iff.mp hμ
      rcases hpm with hp | hm
      · left; ext ν
        by_cases hν : ν = μ
        · subst hν; simp [unitSiteZ4, shiftSiteZ4, originSiteZ4, hp]
        · have hz : w ν = 0 := Int.natAbs_eq_zero.mp (hrest ν hν)
          simp [unitSiteZ4, shiftSiteZ4, originSiteZ4, hν, hz]
      · right; ext ν
        by_cases hν : ν = μ
        · subst hν; simp [unShiftSiteZ4, originSiteZ4, hm]
        · have hz : w ν = 0 := Int.natAbs_eq_zero.mp (hrest ν hν)
          simp [unShiftSiteZ4, originSiteZ4, hν, hz]
    rcases hex with c0 | c1 | c2 | c3
    · refine ⟨0, hunit_of_coord 0 c0 fun ν hν => ?_⟩
      fin_cases ν <;> dsimp at * <;> first | exact absurd rfl hν | omega
    · refine ⟨1, hunit_of_coord 1 c1 fun ν hν => ?_⟩
      fin_cases ν <;> dsimp at * <;> first | exact absurd rfl hν | omega
    · refine ⟨2, hunit_of_coord 2 c2 fun ν hν => ?_⟩
      fin_cases ν <;> dsimp at * <;> first | exact absurd rfl hν | omega
    · refine ⟨3, hunit_of_coord 3 c3 fun ν hν => ?_⟩
      fin_cases ν <;> dsimp at * <;> first | exact absurd rfl hν | omega
  · rintro ⟨μ, rfl | rfl⟩
    · unfold l1NormSiteZ4 unitSiteZ4 shiftSiteZ4 originSiteZ4
      fin_cases μ <;> decide
    · unfold l1NormSiteZ4 unShiftSiteZ4 originSiteZ4
      fin_cases μ <;> decide

/-- Discrete maximum principle for `greenZ4`: `G(z) ≤ G(e_0)` for every `z ≠ 0` on `ℤ⁴`. -/
theorem greenZ4_le_unit_of_ne_origin {z : SiteZ4} (hz : z ≠ originSiteZ4) :
    greenZ4 z ≤ greenZ4 (unitSiteZ4 0) := by
  have heps : ∀ ε : ℝ, 0 < ε → greenEpsZ4 ε z ≤ greenEpsZ4 ε (unitSiteZ4 0) := by
    intro ε hε
    have habs := discrete_max_principle_outside_origin hε (greenEpsZ4_nonneg hε (unitSiteZ4 0))
      (f := greenEpsZ4 ε)
      (fun η hη => by
        obtain ⟨K, hK⟩ := summable_vanish_outside_siteCube (summable_greenEpsZ4 hε)
          (greenEpsZ4_nonneg hε) η hη
        exact ⟨K, fun w hw => by rw [abs_of_nonneg (greenEpsZ4_nonneg hε w)]; exact hK w hw⟩)
      (fun w hw => by
        have hw0 : w ≠ originSiteZ4 := by
          rintro rfl; unfold l1NormSiteZ4 originSiteZ4 at hw; simp at hw
        have hpde := greenEpsZ4_pde hε w
        simp only [hw0, ↓reduceIte] at hpde
        unfold laplacianSiteZ4 at hpde
        simp only [Fin.sum_univ_four] at hpde ⊢
        linarith)
      (fun w hw => by
        rcases (l1NormSiteZ4_eq_one_iff w).mp hw with ⟨μ, rfl | rfl⟩
        · rw [abs_of_nonneg (greenEpsZ4_nonneg hε _), (greenEpsZ4_unit_eq ε μ).1]
        · rw [abs_of_nonneg (greenEpsZ4_nonneg hε _), (greenEpsZ4_unit_eq ε μ).2])
      hz
    rwa [abs_of_nonneg (greenEpsZ4_nonneg hε z)] at habs
  exact le_of_tendsto_of_tendsto
    (tendsto_greenEpsZ4_nhdsWithin_zero z)
    (tendsto_greenEpsZ4_nhdsWithin_zero (unitSiteZ4 0))
    (eventually_nhdsWithin_of_forall fun ε hε => heps ε hε)

/-! ### 4. Zero-Mode `ℓ²` Decay, Schur Convolution Contraction, and Full `ℓ²(P(ℤ⁴))` Hodge Orthogonality -/

theorem summable_sq_greenEpsZ4 {ε : ℝ} (hε : 0 < ε) :
    Summable (fun z : SiteZ4 => greenEpsZ4 ε z ^ 2) := by
  have hG0 : ∀ z : SiteZ4, greenEpsZ4 ε z ≤ 12 / Real.pi ^ 2 :=
    greenEpsZ4_le_twelve_div_pi_sq hε
  exact Summable.of_nonneg_of_le
    (fun z => sq_nonneg _)
    (fun z => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hG0 z) (greenEpsZ4_nonneg hε z))
    ((summable_greenEpsZ4 hε).mul_left (12 / Real.pi ^ 2))

private theorem sum_sq_eps_greenEpsZ4_le_avg4 {ε : ℝ} (hε : 0 < ε) (S : Finset SiteZ4) :
    (∑ z ∈ S, (ε * greenEpsZ4 ε z) ^ 2) ≤
      avg4 (fun k => (ε / (ε + lapSymbolZ4 k)) ^ 2) := by
  let K : ℕ := S.sup supNormSiteZ4
  have hsub : S ⊆ siteCube K := fun z hz =>
    (mem_siteCube_iff K z).mpr (Finset.le_sup (f := supNormSiteZ4) hz)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ?_
  let Φ (k : Pt4) : ℝ := ∑ z ∈ siteCube K, (ε * greenEpsZ4 ε z) * Real.cos (dotZ4 z k)
  let Ψ (k : Pt4) : ℝ := ε / (ε + lapSymbolZ4 k)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun z _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 z))
  have hΨ_cont : Continuous Ψ :=
    continuous_const.div (continuous_const.add continuous_lapSymbolZ4)
      fun k => ne_of_gt (by change 0 < ε + lapSymbolZ4 k; linarith [(lapSymbolZ4_bounds k).1])
  have hpair : avg4 (fun k => Φ k * Ψ k) = ∑ z ∈ siteCube K, (ε * greenEpsZ4 ε z) ^ 2 := by
    dsimp only [Φ, Ψ]
    have hrew : (fun k => (∑ z ∈ siteCube K, (ε * greenEpsZ4 ε z) * Real.cos (dotZ4 z k)) *
          (ε / (ε + lapSymbolZ4 k))) =
        fun k => ∑ z ∈ siteCube K,
          (ε * greenEpsZ4 ε z) * (ε * (Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k))) := by
      funext k; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hcf_z (z : SiteZ4) : Continuous (fun k : Pt4 =>
        (ε * greenEpsZ4 ε z) * (ε * (Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)))) :=
      continuous_const.mul (continuous_const.mul
        ((Real.continuous_cos.comp (continuous_dotZ4 z)).div
          (continuous_const.add continuous_lapSymbolZ4)
          fun k => ne_of_gt (by change 0 < ε + lapSymbolZ4 k; linarith [(lapSymbolZ4_bounds k).1])))
    rw [hrew, avg4_finset_sum (siteCube K) (fun z _ => hcf_z z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [avg4_const_mul, avg4_const_mul, ← greenEpsZ4_eq_avg4 hε z, sq]
  have hΦ_sq : avg4 (fun k => Φ k ^ 2) = ∑ z ∈ siteCube K, (ε * greenEpsZ4 ε z) ^ 2 := by
    have hexp : (fun k => Φ k ^ 2) =
        fun k => ∑ z ∈ siteCube K, ∑ w ∈ siteCube K,
          ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
            (Real.cos (dotZ4 (subSiteZ4 z w) k) + Real.cos (dotZ4 (fun μ => z μ + w μ) k)) := by
      funext k; dsimp only [Φ]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hd1 : dotZ4 (subSiteZ4 z w) k = dotZ4 z k - dotZ4 w k := by
        unfold dotZ4 subSiteZ4; simp only [Fin.sum_univ_four, Int.cast_sub]; ring
      have hd2 : dotZ4 (fun μ => z μ + w μ) k = dotZ4 z k + dotZ4 w k := by
        unfold dotZ4; simp only [Fin.sum_univ_four, Int.cast_add]; ring
      rw [hd1, hd2, Real.cos_sub, Real.cos_add]; ring
    have hcf_zw (z w : SiteZ4) : Continuous (fun k : Pt4 =>
        ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
          (Real.cos (dotZ4 (subSiteZ4 z w) k) + Real.cos (dotZ4 (fun μ => z μ + w μ) k))) :=
      continuous_const.mul ((Real.continuous_cos.comp (continuous_dotZ4 _)).add
        (Real.continuous_cos.comp (continuous_dotZ4 _)))
    have hcf_outer (z : SiteZ4) : Continuous (fun k : Pt4 =>
        ∑ w ∈ siteCube K,
          ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
            (Real.cos (dotZ4 (subSiteZ4 z w) k) + Real.cos (dotZ4 (fun μ => z μ + w μ) k))) :=
      continuous_finsetSum _ fun w _ => hcf_zw z w
    rw [hexp, avg4_finset_sum (siteCube K) (fun z _ => hcf_outer z)]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [avg4_finset_sum (siteCube K) (fun w _ => hcf_zw z w)]
    have hterm : ∀ w ∈ siteCube K,
        avg4 (fun k => ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
          (Real.cos (dotZ4 (subSiteZ4 z w) k) + Real.cos (dotZ4 (fun μ => z μ + w μ) k))) =
        ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
          (if w = z then 1 else 0) +
        ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
          (if w = negSiteZ4 z then 1 else 0) := by
      intro w _
      have hc1 : Continuous (fun k : Pt4 => Real.cos (dotZ4 (subSiteZ4 z w) k)) :=
        Real.continuous_cos.comp (continuous_dotZ4 _)
      have hc2 : Continuous (fun k : Pt4 => Real.cos (dotZ4 (fun μ => z μ + w μ) k)) :=
        Real.continuous_cos.comp (continuous_dotZ4 _)
      rw [avg4_const_mul, avg4_add hc1 hc2, avg4_cos_dotZ4, avg4_cos_dotZ4]
      have heq1 : (subSiteZ4 z w = originSiteZ4) ↔ w = z := by
        constructor
        · intro h; ext μ; have hc := congrFun h μ; change z μ - w μ = 0 at hc; omega
        · rintro rfl; ext μ; change w μ - w μ = 0; omega
      have heq2 : ((fun μ => z μ + w μ) = originSiteZ4) ↔ w = negSiteZ4 z := by
        constructor
        · intro h; ext μ; have hc := congrFun h μ; change z μ + w μ = 0 at hc; change w μ = -z μ; omega
        · rintro rfl; ext μ; change z μ + -z μ = 0; omega
      have hite1 : (if subSiteZ4 z w = originSiteZ4 then (1 : ℝ) else 0) =
          if w = z then 1 else 0 := if_congr heq1 rfl rfl
      have hite2 : (if (fun μ => z μ + w μ) = originSiteZ4 then (1 : ℝ) else 0) =
          if w = negSiteZ4 z then 1 else 0 := if_congr heq2 rfl rfl
      rw [hite1, hite2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hneg_in : negSiteZ4 z ∈ siteCube K := by
      rw [mem_siteCube_iff] at hz ⊢
      have heq_norm : supNormSiteZ4 (negSiteZ4 z) = supNormSiteZ4 z := by
        unfold supNormSiteZ4 negSiteZ4; simp
      rwa [heq_norm]
    have hs1 : (∑ w ∈ siteCube K, ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
        (if w = z then 1 else 0)) = (ε * greenEpsZ4 ε z) ^ 2 / 2 := by
      rw [Finset.sum_eq_single z
        (fun w _ hw => by simp [hw])
        (fun hnot => absurd hz hnot)]
      simp [sq]
    have hs2 : (∑ w ∈ siteCube K, ((ε * greenEpsZ4 ε z) * (ε * greenEpsZ4 ε w) / 2) *
        (if w = negSiteZ4 z then 1 else 0)) = (ε * greenEpsZ4 ε z) ^ 2 / 2 := by
      rw [Finset.sum_eq_single (negSiteZ4 z)
        (fun w _ hw => by simp [hw])
        (fun hnot => absurd hneg_in hnot)]
      simp [greenEpsZ4_neg, sq]
    rw [hs1, hs2]; ring
  have hcs := boxInt4_cauchy_schwarz (le_of_lt Real.pi_pos) hΦ_cont hΨ_cont
  have havg_cs : (avg4 (fun k => Φ k * Ψ k)) ^ 2 ≤
      avg4 (fun k => Φ k ^ 2) * avg4 (fun k => Ψ k ^ 2) := by
    unfold avg4
    have hc2 : (1 / (2 * Real.pi) ^ 4) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hcs, hc2]
  rw [hpair, hΦ_sq] at havg_cs
  by_cases h0 : (∑ z ∈ siteCube K, (ε * greenEpsZ4 ε z) ^ 2) = 0
  · rw [h0]; exact avg4_nonneg fun _ => sq_nonneg _
  · have hpos : 0 < ∑ z ∈ siteCube K, (ε * greenEpsZ4 ε z) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    nlinarith

private theorem eps_lap_sq_pt_le {ε : ℝ} (hε : 0 < ε)
    {x₀ x₁ x₂ x₃ : ℝ}
    (hx₀ : x₀ ∈ Icc (-Real.pi) Real.pi) (hx₁ : x₁ ∈ Icc (-Real.pi) Real.pi)
    (hx₂ : x₂ ∈ Icc (-Real.pi) Real.pi) (hx₃ : x₃ ∈ Icc (-Real.pi) Real.pi) :
    (ε / (ε + lapSymbolZ4 (vec4 x₀ x₁ x₂ x₃))) ^ 2 ≤
      ε / Real.sqrt ε +
        3 * (((3 * Real.sqrt ε) ^ (1 / 4 : ℝ) * (3 * Real.sqrt ε + x₀ ^ 2) ^ (-(1 / 4 : ℝ))) *
             ((3 * Real.sqrt ε) ^ (1 / 4 : ℝ) * (3 * Real.sqrt ε + x₁ ^ 2) ^ (-(1 / 4 : ℝ))) *
             ((3 * Real.sqrt ε) ^ (1 / 4 : ℝ) * (3 * Real.sqrt ε + x₂ ^ 2) ^ (-(1 / 4 : ℝ))) *
             ((3 * Real.sqrt ε) ^ (1 / 4 : ℝ) * (3 * Real.sqrt ε + x₃ ^ 2) ^ (-(1 / 4 : ℝ)))) := by
  let η : ℝ := Real.sqrt ε
  let γ : ℝ := 3 * η
  have hη : 0 < η := Real.sqrt_pos.mpr hε
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hpos_γ : ∀ t : ℝ, 0 < γ + t ^ 2 := fun t => add_pos_of_pos_of_nonneg hγ (sq_nonneg t)
  let b1 (t : ℝ) : ℝ := γ ^ (1 / 4 : ℝ) * (γ + t ^ 2) ^ (-(1 / 4 : ℝ))
  change (ε / (ε + lapSymbolZ4 (vec4 x₀ x₁ x₂ x₃))) ^ 2 ≤
    ε / η + 3 * (b1 x₀ * b1 x₁ * b1 x₂ * b1 x₃)
  let k := vec4 x₀ x₁ x₂ x₃
  have hl0 : 0 ≤ lapSymbolZ4 k := (lapSymbolZ4_bounds k).1
  have hfrac_le1 : ε / (ε + lapSymbolZ4 k) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hfrac_nn : 0 ≤ ε / (ε + lapSymbolZ4 k) := by positivity
  have hsq_le : (ε / (ε + lapSymbolZ4 k)) ^ 2 ≤ ε / (ε + lapSymbolZ4 k) := by nlinarith
  have hb1_nn : ∀ t : ℝ, 0 ≤ b1 t := fun t =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hγ) _) (Real.rpow_nonneg (le_of_lt (hpos_γ t)) _)
  by_cases hbig : η ≤ lapSymbolZ4 k
  · have h1 : ε / (ε + lapSymbolZ4 k) ≤ ε / η :=
      div_le_div_of_nonneg_left (le_of_lt hε) hη (by linarith)
    have hprod_nn : 0 ≤ 3 * (b1 x₀ * b1 x₁ * b1 x₂ * b1 x₃) :=
      mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (mul_nonneg (hb1_nn x₀) (hb1_nn x₁)) (hb1_nn x₂)) (hb1_nn x₃))
    linarith
  · rw [not_le] at hbig
    have hc0 := two_sub_two_cos_ge_sq_div_three hx₀
    have hc1 := two_sub_two_cos_ge_sq_div_three hx₁
    have hc2 := two_sub_two_cos_ge_sq_div_three hx₂
    have hc3 := two_sub_two_cos_ge_sq_div_three hx₃
    have hsum_sq_lt : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 < γ := by
      unfold lapSymbolZ4 at hbig
      simp only [Fin.sum_univ_four, k, vec4_0, vec4_1, vec4_2, vec4_3] at hbig
      dsimp [γ]; linarith
    have hb1_ge : ∀ t : ℝ, γ / (γ + t ^ 2) ≤ b1 t := fun t => by
      dsimp [b1]
      have hpos_den : 0 < γ + t ^ 2 := hpos_γ t
      have hneg_eq : (-(1 / 4 : ℝ)) = -((1 / 4 : ℝ)) := rfl
      have hrw : γ ^ (1 / 4 : ℝ) * (γ + t ^ 2) ^ (-(1 / 4 : ℝ)) =
          (γ / (γ + t ^ 2)) ^ (1 / 4 : ℝ) := by
        rw [hneg_eq, Real.div_rpow (le_of_lt hγ) (le_of_lt hpos_den),
            Real.rpow_neg (le_of_lt hpos_den), ← div_eq_mul_inv]
      rw [hrw]
      have hle1 : γ / (γ + t ^ 2) ≤ 1 := (div_le_one hpos_den).mpr (by linarith [sq_nonneg t])
      have hpos_q : 0 < γ / (γ + t ^ 2) := div_pos hγ hpos_den
      calc γ / (γ + t ^ 2) = (γ / (γ + t ^ 2)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (γ / (γ + t ^ 2)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hpos_q hle1 (by norm_num)
    have hprod_ge : (γ / (γ + x₀ ^ 2)) * (γ / (γ + x₁ ^ 2)) *
        (γ / (γ + x₂ ^ 2)) * (γ / (γ + x₃ ^ 2)) ≤
        b1 x₀ * b1 x₁ * b1 x₂ * b1 x₃ := by
      have h01 : (γ / (γ + x₀ ^ 2)) * (γ / (γ + x₁ ^ 2)) ≤ b1 x₀ * b1 x₁ :=
        mul_le_mul (hb1_ge x₀) (hb1_ge x₁) (le_of_lt (div_pos hγ (hpos_γ x₁))) (hb1_nn x₀)
      have h23 : (γ / (γ + x₂ ^ 2)) * (γ / (γ + x₃ ^ 2)) ≤ b1 x₂ * b1 x₃ :=
        mul_le_mul (hb1_ge x₂) (hb1_ge x₃) (le_of_lt (div_pos hγ (hpos_γ x₃))) (hb1_nn x₂)
      have h0123 := mul_le_mul h01 h23
        (mul_nonneg (le_of_lt (div_pos hγ (hpos_γ x₂))) (le_of_lt (div_pos hγ (hpos_γ x₃))))
        (mul_nonneg (hb1_nn x₀) (hb1_nn x₁))
      linarith
    let u₀ := x₀ ^ 2 / γ; let u₁ := x₁ ^ 2 / γ; let u₂ := x₂ ^ 2 / γ; let u₃ := x₃ ^ 2 / γ
    have hu_sum : u₀ + u₁ + u₂ + u₃ < 1 := by
      dsimp [u₀, u₁, u₂, u₃]
      have hr : x₀ ^ 2 / γ + x₁ ^ 2 / γ + x₂ ^ 2 / γ + x₃ ^ 2 / γ =
          (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / γ := by ring
      rw [hr, div_lt_one hγ]; exact hsum_sq_lt
    have hu0_nn : 0 ≤ u₀ := div_nonneg (sq_nonneg _) (le_of_lt hγ)
    have hu1_nn : 0 ≤ u₁ := div_nonneg (sq_nonneg _) (le_of_lt hγ)
    have hu2_nn : 0 ≤ u₂ := div_nonneg (sq_nonneg _) (le_of_lt hγ)
    have hu3_nn : 0 ≤ u₃ := div_nonneg (sq_nonneg _) (le_of_lt hγ)
    have ham12 : (1 + u₀) * (1 + u₁) ≤ (1 + (u₀ + u₁) / 2) ^ 2 := by
      nlinarith [sq_nonneg (u₀ - u₁)]
    have ham34 : (1 + u₂) * (1 + u₃) ≤ (1 + (u₂ + u₃) / 2) ^ 2 := by
      nlinarith [sq_nonneg (u₂ - u₃)]
    have h1234 : (1 + u₀) * (1 + u₁) * ((1 + u₂) * (1 + u₃)) ≤
        ((1 + (u₀ + u₁) / 2) * (1 + (u₂ + u₃) / 2)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul ham12 ham34 (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have ham_all : (1 + (u₀ + u₁) / 2) * (1 + (u₂ + u₃) / 2) ≤
        (1 + (u₀ + u₁ + u₂ + u₃) / 4) ^ 2 := by
      nlinarith [sq_nonneg ((u₀ + u₁) / 2 - (u₂ + u₃) / 2)]
    have hprod_lt3 : (1 + u₀) * (1 + u₁) * (1 + u₂) * (1 + u₃) < 3 := by
      have hm_nn : 0 ≤ (1 + (u₀ + u₁) / 2) * (1 + (u₂ + u₃) / 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hstep1 : (1 + u₀) * (1 + u₁) * (1 + u₂) * (1 + u₃) ≤
          (1 + (u₀ + u₁ + u₂ + u₃) / 4) ^ 4 := by
        calc (1 + u₀) * (1 + u₁) * (1 + u₂) * (1 + u₃)
            = (1 + u₀) * (1 + u₁) * ((1 + u₂) * (1 + u₃)) := by ring
          _ ≤ ((1 + (u₀ + u₁) / 2) * (1 + (u₂ + u₃) / 2)) ^ 2 := h1234
          _ ≤ ((1 + (u₀ + u₁ + u₂ + u₃) / 4) ^ 2) ^ 2 := pow_le_pow_left₀ hm_nn ham_all 2
          _ = (1 + (u₀ + u₁ + u₂ + u₃) / 4) ^ 4 := by ring
      have h54 : 1 + (u₀ + u₁ + u₂ + u₃) / 4 < 5 / 4 := by linarith
      have hpow4 : (1 + (u₀ + u₁ + u₂ + u₃) / 4) ^ 4 < (5 / 4 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ h54 (by linarith) (by norm_num)
      linarith [show (5 / 4 : ℝ) ^ 4 < 3 by norm_num]
    have h_one : ∀ x : ℝ, (γ / (γ + x ^ 2)) * (1 + x ^ 2 / γ) = 1 := fun x => by
      have hd : γ + x ^ 2 ≠ 0 := ne_of_gt (hpos_γ x)
      field_simp [ne_of_gt hγ, hd]
    have hinv_eq : (γ / (γ + x₀ ^ 2)) * (γ / (γ + x₁ ^ 2)) *
        (γ / (γ + x₂ ^ 2)) * (γ / (γ + x₃ ^ 2)) *
        ((1 + u₀) * (1 + u₁) * (1 + u₂) * (1 + u₃)) = 1 := by
      dsimp [u₀, u₁, u₂, u₃]
      calc (γ / (γ + x₀ ^ 2)) * (γ / (γ + x₁ ^ 2)) *
            (γ / (γ + x₂ ^ 2)) * (γ / (γ + x₃ ^ 2)) *
            ((1 + x₀ ^ 2 / γ) * (1 + x₁ ^ 2 / γ) * (1 + x₂ ^ 2 / γ) * (1 + x₃ ^ 2 / γ))
          = ((γ / (γ + x₀ ^ 2)) * (1 + x₀ ^ 2 / γ)) *
            ((γ / (γ + x₁ ^ 2)) * (1 + x₁ ^ 2 / γ)) *
            ((γ / (γ + x₂ ^ 2)) * (1 + x₂ ^ 2 / γ)) *
            ((γ / (γ + x₃ ^ 2)) * (1 + x₃ ^ 2 / γ)) := by ring
        _ = 1 := by rw [h_one, h_one, h_one, h_one]; ring
    have hgt_third : (1 / 3 : ℝ) <
        (γ / (γ + x₀ ^ 2)) * (γ / (γ + x₁ ^ 2)) *
          (γ / (γ + x₂ ^ 2)) * (γ / (γ + x₃ ^ 2)) := by
      have hpos_p : 0 < (γ / (γ + x₀ ^ 2)) * (γ / (γ + x₁ ^ 2)) *
          (γ / (γ + x₂ ^ 2)) * (γ / (γ + x₃ ^ 2)) :=
        mul_pos (mul_pos (mul_pos (div_pos hγ (hpos_γ x₀)) (div_pos hγ (hpos_γ x₁)))
          (div_pos hγ (hpos_γ x₂))) (div_pos hγ (hpos_γ x₃))
      have hmul_lt3 := mul_lt_mul_of_pos_left hprod_lt3 hpos_p
      rw [hinv_eq] at hmul_lt3
      linarith
    have h1_lt : 1 < 3 * (b1 x₀ * b1 x₁ * b1 x₂ * b1 x₃) := by linarith
    have hεη_nn : 0 ≤ ε / η := by positivity
    linarith

theorem tsum_sq_eps_greenEpsZ4_le {ε : ℝ} (hε : 0 < ε) :
    (∑' z : SiteZ4, (ε * greenEpsZ4 ε z) ^ 2) ≤
      (1 + 144 / Real.pi ^ 2) * Real.sqrt ε := by
  have hsum_sq : Summable (fun z : SiteZ4 => (ε * greenEpsZ4 ε z) ^ 2) := by
    simp_rw [mul_pow]
    exact (summable_sq_greenEpsZ4 hε).mul_left (ε ^ 2)
  refine le_trans (hsum_sq.tsum_le_of_sum_le (sum_sq_eps_greenEpsZ4_le_avg4 hε)) ?_
  let η : ℝ := Real.sqrt ε
  let γ : ℝ := 3 * η
  have hη : 0 < η := Real.sqrt_pos.mpr hε
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hpos_γ : ∀ t : ℝ, 0 < γ + t ^ 2 := fun t => add_pos_of_pos_of_nonneg hγ (sq_nonneg t)
  let b1 (t : ℝ) : ℝ := γ ^ (1 / 4 : ℝ) * (γ + t ^ 2) ^ (-(1 / 4 : ℝ))
  have hb1_cont : Continuous b1 :=
    continuous_const.mul (Continuous.rpow_const (continuous_const.add (continuous_id.pow 2))
      fun t => Or.inl (ne_of_gt (hpos_γ t)))
  have hcont_lhs : Continuous (fun k : Pt4 => (ε / (ε + lapSymbolZ4 k)) ^ 2) :=
    (continuous_const.div (continuous_const.add continuous_lapSymbolZ4)
      fun k => ne_of_gt (by change 0 < ε + lapSymbolZ4 k; linarith [(lapSymbolZ4_bounds k).1])).pow 2
  have hcont_c : Continuous (fun _ : Pt4 => ε / η) := continuous_const
  have hcont_b4 : Continuous (fun k : Pt4 => 3 * (b1 (k 0) * b1 (k 1) * b1 (k 2) * b1 (k 3))) :=
    continuous_const.mul
      ((((hb1_cont.comp (continuous_apply 0)).mul (hb1_cont.comp (continuous_apply 1))).mul
        (hb1_cont.comp (continuous_apply 2))).mul (hb1_cont.comp (continuous_apply 3)))
  have hcont_rhs : Continuous (fun k : Pt4 =>
      ε / η + 3 * (b1 (k 0) * b1 (k 1) * b1 (k 2) * b1 (k 3))) :=
    hcont_c.add hcont_b4
  have hmono := avg4_mono_on hcont_lhs hcont_rhs
    (fun x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃ => eps_lap_sq_pt_le hε hx₀ hx₁ hx₂ hx₃)
  have hrhs_eval : avg4 (fun k : Pt4 => ε / η + 3 * (b1 (k 0) * b1 (k 1) * b1 (k 2) * b1 (k 3))) =
      ε / η + 3 * (((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, b1 t) ^ 4) := by
    rw [avg4_add hcont_c hcont_b4, avg4_const, avg4_const_mul, avg4_prod4 b1 b1 b1 b1]
    ring
  rw [hrhs_eval] at hmono
  have hb1_int_le : (1 / (2 * Real.pi)) * (∫ t in (-Real.pi)..Real.pi, b1 t) ≤
      γ ^ (1 / 4 : ℝ) * (2 / Real.sqrt Real.pi) := by
    dsimp only [b1]
    rw [intervalIntegral.integral_const_mul]
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
    have hdiv : (1 / (2 * Real.pi)) * (4 * Real.sqrt Real.pi) = 2 / Real.sqrt Real.pi := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsqrt_pos]
      rw [hsq_pi]; ring
    calc (1 / (2 * Real.pi)) * (γ ^ (1 / 4 : ℝ) * ∫ t in (-Real.pi)..Real.pi, (γ + t ^ 2) ^ (-(1 / 4 : ℝ)))
        = γ ^ (1 / 4 : ℝ) * ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, (γ + t ^ 2) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ γ ^ (1 / 4 : ℝ) * ((1 / (2 * Real.pi)) * (4 * Real.sqrt Real.pi)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (int_rpow_neg_quarter_le hγ) (by positivity))
            (Real.rpow_nonneg (le_of_lt hγ) _)
      _ = γ ^ (1 / 4 : ℝ) * (2 / Real.sqrt Real.pi) := by rw [hdiv]
  have hb1_int_nn : 0 ≤ (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, b1 t :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun t _ => mul_nonneg (Real.rpow_nonneg (le_of_lt hγ) _)
          (Real.rpow_nonneg (le_of_lt (hpos_γ t)) _))
  have hpow4 := pow_le_pow_left₀ hb1_int_nn hb1_int_le 4
  have h4_rhs : 3 * (γ ^ (1 / 4 : ℝ) * (2 / Real.sqrt Real.pi)) ^ 4 =
      (144 / Real.pi ^ 2) * Real.sqrt ε := by
    have hγ4 : (γ ^ (1 / 4 : ℝ)) ^ 4 = γ := by
      rw [← Real.rpow_natCast (γ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hγ)]
      have h14 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      rw [h14, Real.rpow_one]
    have hsq4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [h2]
    rw [mul_pow, hγ4, div_pow, hsq4]
    dsimp [γ, η]; ring
  have hε_div_η : ε / η = Real.sqrt ε := by
    dsimp [η]
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
    field_simp [ne_of_gt hη]
    linarith
  rw [hε_div_η] at hmono
  linarith

theorem tsum_sq_eps_greenEpsZ4_tendsto_zero :
    Tendsto (fun ε : ℝ => ∑' z : SiteZ4, (ε * greenEpsZ4 ε z) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero'
    (eventually_nhdsWithin_of_forall fun ε _ => tsum_nonneg fun _ => sq_nonneg _)
    (eventually_nhdsWithin_of_forall fun ε hε => tsum_sq_eps_greenEpsZ4_le hε) ?_
  have h0 : Tendsto (fun ε : ℝ => (1 + 144 / Real.pi ^ 2) * Real.sqrt ε)
      (𝓝 0) (𝓝 ((1 + 144 / Real.pi ^ 2) * Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).const_mul _
  rw [Real.sqrt_zero, mul_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- Countable `ℓ²` Cauchy–Schwarz inequality on any discrete index type `ι`. -/
theorem tsum_mul_abs_le_sqrt_tsum_sq {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun i => g i ^ 2)) :
    Summable (fun i => |f i * g i|) ∧
      Summable (fun i => f i * g i) ∧
      |∑' i : ι, f i * g i| ≤
        Real.sqrt (∑' i : ι, f i ^ 2) * Real.sqrt (∑' i : ι, g i ^ 2) := by
  have hbound : ∀ S : Finset ι,
      ∑ i ∈ S, |f i * g i| ≤
        Real.sqrt (∑' i : ι, f i ^ 2) * Real.sqrt (∑' i : ι, g i ^ 2) := by
    intro S
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |f i|) (fun i => |g i|)
    simp only [sq_abs] at hcs
    have hsum_nn : 0 ≤ ∑ i ∈ S, |f i| * |g i| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h1 : ∑ i ∈ S, |f i * g i| = Real.sqrt ((∑ i ∈ S, |f i| * |g i|) ^ 2) := by
      rw [Real.sqrt_sq hsum_nn]
      exact Finset.sum_congr rfl fun i _ => abs_mul (f i) (g i)
    rw [h1]
    refine le_trans (Real.sqrt_le_sqrt hcs) ?_
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul
      (Real.sqrt_le_sqrt (hf.sum_le_tsum S fun _ _ => sq_nonneg _))
      (Real.sqrt_le_sqrt (hg.sum_le_tsum S fun _ _ => sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum_abs : Summable (fun i => |f i * g i|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hbound
  have hsum_pos : Summable (fun i => |f i * g i| + f i * g i) :=
    Summable.of_nonneg_of_le (fun i => by linarith [neg_le_abs (f i * g i)])
      (fun i => by linarith [le_abs_self (f i * g i)]) (hsum_abs.mul_left 2)
  have hsum : Summable (fun i => f i * g i) := by
    have h := hsum_pos.sub hsum_abs
    exact h.congr fun i => by ring
  refine ⟨hsum_abs, hsum, ?_⟩
  have hup : (∑' i : ι, f i * g i) ≤ ∑' i : ι, |f i * g i| :=
    Summable.tsum_le_tsum (fun i => le_abs_self _) hsum hsum_abs
  have hlow : -(∑' i : ι, |f i * g i|) ≤ ∑' i : ι, f i * g i := by
    have hn : (∑' i : ι, -(f i * g i)) ≤ ∑' i : ι, |f i * g i| :=
      Summable.tsum_le_tsum (fun i => neg_le_abs _) hsum.neg hsum_abs
    rw [tsum_neg] at hn
    linarith
  exact le_trans (abs_le.mpr ⟨hlow, hup⟩) (hsum_abs.tsum_le_of_sum_le hbound)

theorem summable_sq_add {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun i => g i ^ 2)) :
    Summable (fun i => (f i + g i) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => by
      have h : (f i + g i) ^ 2 ≤ 2 * (f i ^ 2 + g i ^ 2) := by nlinarith [sq_nonneg (f i - g i)]
      exact h)
    ((hf.add hg).mul_left 2)

theorem summable_sq_sub {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun i => g i ^ 2)) :
    Summable (fun i => (f i - g i) ^ 2) := by
  have heq : (fun i => (f i - g i) ^ 2) = fun i => (f i + (-g i)) ^ 2 := by
    funext i; ring
  rw [heq]
  exact summable_sq_add hf (by simpa [neg_sq] using hg)

/-- Sitewise convolution `(G_ε * g)(x) = ∑'_z G_ε(z) g(x - z)` on `SiteZ4`. -/
noncomputable def convGreenEpsSiteZ4 (ε : ℝ) (g : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  ∑' z : SiteZ4, greenEpsZ4 ε z * g (subSiteZ4 x z)

private def subFromEquivZ4 (x : SiteZ4) : SiteZ4 ≃ SiteZ4 where
  toFun z := subSiteZ4 x z
  invFun z := subSiteZ4 x z
  left_inv z := by ext μ; dsimp [subSiteZ4]; ring
  right_inv z := by ext μ; dsimp [subSiteZ4]; ring

theorem summable_convGreenEpsSiteZ4_term {ε : ℝ} (hε : 0 < ε)
    {g : SiteZ4 → ℝ} (hg : Summable (fun x => g x ^ 2)) (x : SiteZ4) :
    Summable (fun z : SiteZ4 => greenEpsZ4 ε z * g (subSiteZ4 x z)) := by
  have hshift : Summable (fun z : SiteZ4 => g (subSiteZ4 x z) ^ 2) :=
    hg.comp_injective (subFromEquivZ4 x).injective
  exact (tsum_mul_abs_le_sqrt_tsum_sq (summable_sq_greenEpsZ4 hε) hshift).2.1

/-- Schur's `ℓ¹ * ℓ² → ℓ²` contraction for `K_ε = ε G_ε`:
`∑'_x (ε (G_ε * g)(x))² ≤ ∑'_x g(x)²` for all `ε > 0` and `g ∈ ℓ²(ℤ⁴)`. -/
theorem tsum_sq_eps_convGreenEpsSiteZ4_le {ε : ℝ} (hε : 0 < ε)
    {g : SiteZ4 → ℝ} (hg : Summable (fun x => g x ^ 2)) :
    Summable (fun x : SiteZ4 => (ε * convGreenEpsSiteZ4 ε g x) ^ 2) ∧
      (∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε g x) ^ 2) ≤ ∑' x : SiteZ4, g x ^ 2 := by
  let K (z : SiteZ4) : ℝ := ε * greenEpsZ4 ε z
  have hK_nn : ∀ z, 0 ≤ K z := fun z => mul_nonneg (le_of_lt hε) (greenEpsZ4_nonneg hε z)
  have hK_sum : Summable K := (summable_greenEpsZ4 hε).mul_left ε
  have hK_one : (∑' z : SiteZ4, K z) = 1 := by
    dsimp [K]; rw [tsum_mul_left, tsum_greenEpsZ4_eq_inv_eps hε, mul_one_div_cancel (ne_of_gt hε)]
  have hKg2_sum : ∀ x : SiteZ4, Summable (fun z : SiteZ4 => K z * g (subSiteZ4 x z) ^ 2) := by
    intro x
    have hg_shift : Summable (fun z : SiteZ4 => g (subSiteZ4 x z) ^ 2) :=
      hg.comp_injective (subFromEquivZ4 x).injective
    have hK_le : ∀ z : SiteZ4, K z ≤ ε * (12 / Real.pi ^ 2) :=
      fun z => mul_le_mul_of_nonneg_left (greenEpsZ4_le_twelve_div_pi_sq hε z) (le_of_lt hε)
    exact Summable.of_nonneg_of_le
      (fun z => mul_nonneg (hK_nn z) (sq_nonneg _))
      (fun z => mul_le_mul_of_nonneg_right (hK_le z) (sq_nonneg _))
      (hg_shift.mul_left (ε * (12 / Real.pi ^ 2)))
  have hpt_sq : ∀ x : SiteZ4,
      (ε * convGreenEpsSiteZ4 ε g x) ^ 2 ≤ ∑' z : SiteZ4, K z * g (subSiteZ4 x z) ^ 2 := by
    intro x
    have hrw : ε * convGreenEpsSiteZ4 ε g x =
        ∑' z : SiteZ4, Real.sqrt (K z) * (Real.sqrt (K z) * g (subSiteZ4 x z)) := by
      unfold convGreenEpsSiteZ4
      rw [← tsum_mul_left]
      congr 1; funext z
      have hsq : Real.sqrt (K z) * Real.sqrt (K z) = K z := Real.mul_self_sqrt (hK_nn z)
      calc ε * (greenEpsZ4 ε z * g (subSiteZ4 x z))
          = K z * g (subSiteZ4 x z) := by dsimp [K]; ring
        _ = (Real.sqrt (K z) * Real.sqrt (K z)) * g (subSiteZ4 x z) := by rw [hsq]
        _ = Real.sqrt (K z) * (Real.sqrt (K z) * g (subSiteZ4 x z)) := by ring
    have hs1 : Summable (fun z : SiteZ4 => Real.sqrt (K z) ^ 2) := by
      simpa [Real.sq_sqrt (hK_nn _)] using hK_sum
    have hs2 : Summable (fun z : SiteZ4 => (Real.sqrt (K z) * g (subSiteZ4 x z)) ^ 2) := by
      have heq : (fun z : SiteZ4 => (Real.sqrt (K z) * g (subSiteZ4 x z)) ^ 2) =
          fun z : SiteZ4 => K z * g (subSiteZ4 x z) ^ 2 := by
        funext z; rw [mul_pow, Real.sq_sqrt (hK_nn z)]
      rw [heq]; exact hKg2_sum x
    have hcs := (tsum_mul_abs_le_sqrt_tsum_sq hs1 hs2).2.2
    rw [← hrw] at hcs
    have hsq_both : (ε * convGreenEpsSiteZ4 ε g x) ^ 2 ≤
        (Real.sqrt (∑' z : SiteZ4, Real.sqrt (K z) ^ 2) *
          Real.sqrt (∑' z : SiteZ4, (Real.sqrt (K z) * g (subSiteZ4 x z)) ^ 2)) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs] at h
    have hrhs_sq : (Real.sqrt (∑' z : SiteZ4, Real.sqrt (K z) ^ 2) *
          Real.sqrt (∑' z : SiteZ4, (Real.sqrt (K z) * g (subSiteZ4 x z)) ^ 2)) ^ 2 =
        (∑' z : SiteZ4, Real.sqrt (K z) ^ 2) *
          (∑' z : SiteZ4, (Real.sqrt (K z) * g (subSiteZ4 x z)) ^ 2) := by
      rw [mul_pow,
          Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    have heq1 : (∑' z : SiteZ4, Real.sqrt (K z) ^ 2) = 1 := by
      have hr : (fun z : SiteZ4 => Real.sqrt (K z) ^ 2) = K :=
        funext fun z => Real.sq_sqrt (hK_nn z)
      rw [hr, hK_one]
    have heq2 : (∑' z : SiteZ4, (Real.sqrt (K z) * g (subSiteZ4 x z)) ^ 2) =
        ∑' z : SiteZ4, K z * g (subSiteZ4 x z) ^ 2 := by
      congr 1; funext z; rw [mul_pow, Real.sq_sqrt (hK_nn z)]
    rw [hrhs_sq, heq1, one_mul, heq2] at hsq_both
    exact hsq_both
  have hfin : ∀ F : Finset SiteZ4,
      (∑ x ∈ F, (ε * convGreenEpsSiteZ4 ε g x) ^ 2) ≤ ∑' x : SiteZ4, g x ^ 2 := by
    intro F
    refine le_trans (Finset.sum_le_sum fun x _ => hpt_sq x) ?_
    rw [← Summable.tsum_finsetSum (fun x _ => hKg2_sum x)]
    have hle_z : ∀ z : SiteZ4,
        (∑ x ∈ F, K z * g (subSiteZ4 x z) ^ 2) ≤ K z * ∑' y : SiteZ4, g y ^ 2 := fun z => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hK_nn z)
      -- Reindex `x ∈ F` by injective `x ↦ subSiteZ4 x z`:
      have hinj : ∀ a ∈ F, ∀ b ∈ F, subSiteZ4 a z = subSiteZ4 b z → a = b := by
        intro a _ b _ h; ext μ; have hc := congrFun h μ; dsimp [subSiteZ4] at hc; omega
      rw [← Finset.sum_image (f := fun y => g y ^ 2) (g := fun x => subSiteZ4 x z) hinj]
      exact hg.sum_le_tsum (F.image fun x => subSiteZ4 x z) (fun _ _ => sq_nonneg _)
    refine le_trans (Summable.tsum_le_tsum hle_z
      (summable_sum fun x _ => hKg2_sum x)
      (hK_sum.mul_right (∑' y : SiteZ4, g y ^ 2))) ?_
    rw [tsum_mul_right, hK_one, one_mul]
  have hsum_out : Summable (fun x : SiteZ4 => (ε * convGreenEpsSiteZ4 ε g x) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hsum_out, hsum_out.tsum_le_of_sum_le hfin⟩

/-- Strong `ℓ²(ℤ⁴)` zero-mode vanishing: `∑'_x (ε (G_ε * g)(x))² → 0` as `ε → 0⁺` for every `g ∈ ℓ²(ℤ⁴)`. -/
theorem tendsto_tsum_sq_eps_convGreenEpsSiteZ4_zero
    {g : SiteZ4 → ℝ} (hg : Summable (fun x => g x ^ 2)) :
    Tendsto (fun ε : ℝ => ∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε g x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- Split `g = g_K + g_tail` on `siteCube K` where `∑_{x ∉ siteCube K} g(x)² < δ / 4`:
  obtain ⟨K, hK_tail⟩ : ∃ K : ℕ, (∑' x : SiteZ4, (if x ∈ siteCube K then 0 else g x) ^ 2) < δ / 4 := by
    have hlim : Tendsto (fun K : ℕ => ∑ x ∈ siteCube K, g x ^ 2) atTop (𝓝 (∑' x : SiteZ4, g x ^ 2)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hhs : Tendsto (fun s : Finset SiteZ4 => ∑ x ∈ s, g x ^ 2) atTop
          (𝓝 (∑' x : SiteZ4, g x ^ 2)) := hg.hasSum
      have hmem := hhs.eventually (Metric.ball_mem_nhds _ hη)
      rw [Filter.eventually_atTop] at hmem
      obtain ⟨S, hS⟩ := hmem
      refine ⟨S.sup supNormSiteZ4, fun K hK => hS (siteCube K) fun z hz =>
        (mem_siteCube_iff K z).mpr (le_trans (Finset.le_sup (f := supNormSiteZ4) hz) hK)⟩
    obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.mp hlim) (δ / 4) (by positivity)).exists
    rw [Real.dist_eq] at hK
    refine ⟨K, ?_⟩
    have htail_sum : Summable (fun x : SiteZ4 => (if x ∈ siteCube K then (0 : ℝ) else g x) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun x => by split_ifs <;> simp [sq_nonneg]) hg
    have hsplit : (∑' x : SiteZ4, g x ^ 2) =
        (∑ x ∈ siteCube K, g x ^ 2) +
          ∑' x : SiteZ4, (if x ∈ siteCube K then (0 : ℝ) else g x) ^ 2 := by
      have h1 : Summable (fun x : SiteZ4 => if x ∈ siteCube K then g x ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := siteCube K) fun x hx => by simp [hx]
      have hadd := Summable.tsum_add h1 htail_sum
      have heq : (fun x : SiteZ4 => (if x ∈ siteCube K then g x ^ 2 else 0) +
            (if x ∈ siteCube K then (0 : ℝ) else g x) ^ 2) = fun x => g x ^ 2 := by
        funext x; by_cases hx : x ∈ siteCube K <;> simp [hx]
      rw [heq] at hadd
      rw [hadd, tsum_eq_sum (s := siteCube K) fun x hx => by simp [hx]]
      congr 1; exact Finset.sum_congr rfl fun x hx => by simp [hx]
    have hlt := (abs_lt.mp hK).1
    linarith
  let gK (x : SiteZ4) : ℝ := if x ∈ siteCube K then g x else 0
  let gT (x : SiteZ4) : ℝ := if x ∈ siteCube K then 0 else g x
  have hgK_sum : Summable (fun x => gK x ^ 2) :=
    summable_of_ne_finset_zero (s := siteCube K) fun x hx => by dsimp [gK]; simp [hx]
  have hgT_sum : Summable (fun x => gT x ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun x => by dsimp [gT]; split_ifs <;> simp [sq_nonneg]) hg
  -- For finite-support `gK`, `∑'_x (ε (G_ε * gK)(x))² ≤ |siteCube K| * (∑_{y ∈ siteCube K} g(y)²) * ∑'_z (ε G_ε(z))²`:
  let C : ℝ := ((siteCube K).card : ℝ) * (∑ y ∈ siteCube K, g y ^ 2) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 ≤ ((siteCube K).card : ℝ) * (∑ y ∈ siteCube K, g y ^ 2) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hevK := ((Metric.tendsto_nhds.mp tsum_sq_eps_greenEpsZ4_tendsto_zero)
    (δ / (4 * C)) (by positivity)).and self_mem_nhdsWithin
  refine hevK.mono fun ε ⟨hε_small, hε_pos⟩ => ?_
  have hε0 : 0 < ε := hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at hε_small ⊢
  -- Decomposition `conv g = conv gK + conv gT`:
  have hconv_split : ∀ x : SiteZ4,
      ε * convGreenEpsSiteZ4 ε g x =
        ε * convGreenEpsSiteZ4 ε gK x + ε * convGreenEpsSiteZ4 ε gT x := fun x => by
    unfold convGreenEpsSiteZ4
    rw [← mul_add, ← Summable.tsum_add (summable_convGreenEpsSiteZ4_term hε0 hgK_sum x)
          (summable_convGreenEpsSiteZ4_term hε0 hgT_sum x)]
    congr 1
    refine tsum_congr fun z => ?_
    dsimp [gK, gT]
    by_cases hz : subSiteZ4 x z ∈ siteCube K <;> simp [hz]
  --Finite-support bound on `ε * convGreenEpsSiteZ4 ε gK`:
  have hgK_conv_le : (∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε gK x) ^ 2) ≤
      C * ∑' z : SiteZ4, (ε * greenEpsZ4 ε z) ^ 2 := by
    have hpt_K : ∀ x : SiteZ4,
        (ε * convGreenEpsSiteZ4 ε gK x) ^ 2 ≤
          ((siteCube K).card : ℝ) *
            ∑ y ∈ siteCube K, g y ^ 2 * (ε * greenEpsZ4 ε (subSiteZ4 x y)) ^ 2 := by
      intro x
      have hfin_eq : ε * convGreenEpsSiteZ4 ε gK x =
          ∑ y ∈ siteCube K, g y * (ε * greenEpsZ4 ε (subSiteZ4 x y)) := by
        unfold convGreenEpsSiteZ4
        have hre : (∑' z : SiteZ4, greenEpsZ4 ε z * gK (subSiteZ4 x z)) =
            ∑' y : SiteZ4, greenEpsZ4 ε (subSiteZ4 x y) * gK y := by
          have he := (subFromEquivZ4 x).tsum_eq (fun y => greenEpsZ4 ε (subSiteZ4 x y) * gK y)
          have hlhs : (fun z : SiteZ4 => greenEpsZ4 ε (subSiteZ4 x (subFromEquivZ4 x z)) *
              gK (subFromEquivZ4 x z)) = fun z => greenEpsZ4 ε z * gK (subSiteZ4 x z) := by
            funext z
            have hinv : subSiteZ4 x (subFromEquivZ4 x z) = z := (subFromEquivZ4 x).left_inv z
            change greenEpsZ4 ε (subSiteZ4 x (subFromEquivZ4 x z)) * gK (subSiteZ4 x z) = _
            rw [hinv]
          change (∑' z : SiteZ4, greenEpsZ4 ε (subSiteZ4 x (subFromEquivZ4 x z)) *
            gK (subFromEquivZ4 x z)) = _ at he
          rwa [hlhs] at he
        rw [hre, tsum_eq_sum (s := siteCube K) fun y hy => by dsimp [gK]; simp [hy],
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => by dsimp [gK]; simp [hy]; ring
      rw [hfin_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (siteCube K)
        (fun _ => (1 : ℝ)) (fun y => g y * (ε * greenEpsZ4 ε (subSiteZ4 x y)))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      refine le_trans hcs (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring
    have hs0 : Summable (fun z : SiteZ4 => (ε * greenEpsZ4 ε z) ^ 2) := by
      simp_rw [mul_pow]; exact (summable_sq_greenEpsZ4 hε0).mul_left (ε ^ 2)
    have hsy (y : SiteZ4) : Summable (fun x : SiteZ4 =>
        g y ^ 2 * (ε * greenEpsZ4 ε (subSiteZ4 x y)) ^ 2) :=
      (hs0.comp_injective (subRightEquivZ4 y).injective).mul_left (g y ^ 2)
    have hsum_rhs : Summable (fun x : SiteZ4 =>
        ((siteCube K).card : ℝ) *
          ∑ y ∈ siteCube K, g y ^ 2 * (ε * greenEpsZ4 ε (subSiteZ4 x y)) ^ 2) :=
      (summable_sum fun y (_ : y ∈ siteCube K) => hsy y).mul_left _
    refine le_trans (Summable.tsum_le_tsum hpt_K
      (tsum_sq_eps_convGreenEpsSiteZ4_le hε0 hgK_sum).1 hsum_rhs) ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun y _ => hsy y)]
    have hshift_y : ∀ y : SiteZ4,
        (∑' x : SiteZ4, g y ^ 2 * (ε * greenEpsZ4 ε (subSiteZ4 x y)) ^ 2) =
          g y ^ 2 * ∑' z : SiteZ4, (ε * greenEpsZ4 ε z) ^ 2 := fun y => by
      rw [tsum_mul_left]; congr 1
      exact (subRightEquivZ4 y).tsum_eq (fun z => (ε * greenEpsZ4 ε z) ^ 2)
    simp_rw [hshift_y, ← Finset.sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ => sq_nonneg _)
    dsimp [C]; linarith
  -- Combine via `(A + B)² ≤ 2 A² + 2 B²`:
  have h2_le : (∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε g x) ^ 2) ≤
      2 * (∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε gK x) ^ 2) +
        2 * (∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε gT x) ^ 2) := by
    have hpt2 : ∀ x : SiteZ4,
        (ε * convGreenEpsSiteZ4 ε g x) ^ 2 ≤
          2 * (ε * convGreenEpsSiteZ4 ε gK x) ^ 2 +
            2 * (ε * convGreenEpsSiteZ4 ε gT x) ^ 2 := fun x => by
      rw [hconv_split x]
      nlinarith [sq_nonneg (ε * convGreenEpsSiteZ4 ε gK x - ε * convGreenEpsSiteZ4 ε gT x)]
    have hsK := (tsum_sq_eps_convGreenEpsSiteZ4_le hε0 hgK_sum).1
    have hsT := (tsum_sq_eps_convGreenEpsSiteZ4_le hε0 hgT_sum).1
    refine le_trans (Summable.tsum_le_tsum hpt2
      (tsum_sq_eps_convGreenEpsSiteZ4_le hε0 hg).1
      ((hsK.mul_left 2).add (hsT.mul_left 2))) ?_
    rw [Summable.tsum_add (hsK.mul_left 2) (hsT.mul_left 2), tsum_mul_left, tsum_mul_left]
  have hT_le := (tsum_sq_eps_convGreenEpsSiteZ4_le hε0 hgT_sum).2
  have hC_prod : C * (∑' z : SiteZ4, (ε * greenEpsZ4 ε z) ^ 2) < δ / 4 := by
    have h := mul_lt_mul_of_pos_left hε_small hC_pos
    have hcancel : C * (δ / (4 * C)) = δ / 4 := by field_simp [ne_of_gt hC_pos]
    rwa [hcancel] at h
  dsimp [gT] at hT_le
  linarith

/-- Plaquettewise convolution `(G_ε * ω)(x, μ < ν) = (G_ε * ω(·, μ < ν))(x)` on `PlaquetteZ4`. -/
noncomputable def convGreenEpsPlaqZ4 (ε : ℝ) (ω : PlaquetteZ4 → ℝ) (p : PlaquetteZ4) : ℝ :=
  convGreenEpsSiteZ4 ε (fun x => ω ⟨(x, p.1.2.1, p.1.2.2), p.2⟩) p.1.1

/-- Equivalence `PlaquetteZ4 ≃ SiteZ4 × { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }`. -/
def plaqEquivSitePairZ4 :
    PlaquetteZ4 ≃ SiteZ4 × { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1.1, q.2.1.2), q.2.2⟩
  left_inv p := by rcases p with ⟨⟨x, μ, ν⟩, h⟩; rfl
  right_inv q := by rcases q with ⟨x, ⟨⟨μ, ν⟩, h⟩⟩; rfl

private theorem tsum_prod_fintype_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : SiteZ4 × ι → ℝ} (hF : Summable F) :
    (∑' p : SiteZ4 × ι, F p) = ∑ u : ι, ∑' x : SiteZ4, F (x, u) := by
  have hu_hasSum : ∀ u : ι,
      HasSum (fun p : SiteZ4 × ι => if p.2 = u then F p else 0)
        (∑' x : SiteZ4, F (x, u)) := by
    intro u
    have hgu : Summable (fun x : SiteZ4 => F (x, u)) :=
      hF.comp_injective fun x y h => (Prod.mk.inj h).1
    change Tendsto (fun T : Finset (SiteZ4 × ι) => ∑ p ∈ T, if p.2 = u then F p else 0)
      atTop (𝓝 (∑' x : SiteZ4, F (x, u)))
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhs : Tendsto (fun S : Finset SiteZ4 => ∑ x ∈ S, F (x, u))
        atTop (𝓝 (∑' x : SiteZ4, F (x, u))) := hgu.hasSum
    have hmem := hhs.eventually (Metric.ball_mem_nhds _ hδ)
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨S₀, hS₀⟩ := hmem
    rw [Filter.eventually_atTop]
    refine ⟨S₀.image (fun x => (x, u)), fun T hT => ?_⟩
    let SX : Finset SiteZ4 := (T.filter fun p => p.2 = u).image Prod.fst
    have hsub : S₀ ⊆ SX := fun x hx =>
      Finset.mem_image.mpr ⟨(x, u),
        Finset.mem_filter.mpr ⟨hT (Finset.mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩, rfl⟩
    have hsum_eq : (∑ p ∈ T, if p.2 = u then F p else 0) = ∑ x ∈ SX, F (x, u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => p.1)
        (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        (fun p₁ hp₁ p₂ hp₂ h1 => Prod.ext h1
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
        (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨p, hp, rfl⟩)
        (fun ⟨x, v⟩ hp => by
          have hv : v = u := (Finset.mem_filter.mp hp).2
          subst hv; rfl)
    rw [hsum_eq]
    exact hS₀ SX hsub
  have hpt : F = fun p : SiteZ4 × ι => ∑ u : ι, if p.2 = u then F p else 0 := by
    funext ⟨x, v⟩
    rw [Finset.sum_eq_single v (fun u _ huv => by simp [Ne.symm huv])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp
  conv_lhs => rw [hpt]
  rw [Summable.tsum_finsetSum (fun u _ => (hu_hasSum u).summable)]
  exact Finset.sum_congr rfl fun u _ => (hu_hasSum u).tsum_eq

theorem summable_plaq_iff_planes {F : PlaquetteZ4 → ℝ} (hnn : ∀ p, 0 ≤ F p) :
    Summable F ↔
      ∀ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
        Summable (fun x : SiteZ4 => F (plaqEquivSitePairZ4.symm (x, u))) := by
  rw [← plaqEquivSitePairZ4.symm.summable_iff]
  constructor
  · intro h u
    exact h.comp_injective fun x y hxy => (Prod.mk.inj hxy).1
  · intro hu
    have heq : (F ∘ plaqEquivSitePairZ4.symm) =
        fun q : SiteZ4 × { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } =>
          ∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
            if q.2 = u then F (plaqEquivSitePairZ4.symm (q.1, u)) else 0 := by
      funext ⟨x, v⟩
      rw [Finset.sum_eq_single v (fun u _ huv => by simp [Ne.symm huv])
        (fun h => absurd (Finset.mem_univ v) h)]
      simp
    rw [heq]
    refine summable_sum fun u _ => ?_
    refine summable_of_sum_le
      (fun q => by split_ifs <;> [exact hnn _; exact le_refl 0])
      (c := ∑' x : SiteZ4, F (plaqEquivSitePairZ4.symm (x, u))) fun S => ?_
    let SX : Finset SiteZ4 := (S.filter fun q => q.2 = u).image Prod.fst
    have hle_S : (∑ q ∈ S, if q.2 = u then F (plaqEquivSitePairZ4.symm (q.1, u)) else 0) =
        ∑ x ∈ SX, F (plaqEquivSitePairZ4.symm (x, u)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q _ => q.1)
        (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
        (fun q₁ hq₁ q₂ hq₂ h1 => Prod.ext h1
          ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm))
        (fun x hx => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨q, hq, rfl⟩)
        (fun _ _ => rfl)
    rw [hle_S]
    exact (hu u).sum_le_tsum SX fun _ _ => hnn _

theorem tsum_plaq_eq_sum_planes {F : PlaquetteZ4 → ℝ} (hF : Summable F) :
    (∑' p : PlaquetteZ4, F p) =
      ∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
        ∑' x : SiteZ4, F (plaqEquivSitePairZ4.symm (x, u)) := by
  rw [← plaqEquivSitePairZ4.symm.tsum_eq F]
  exact tsum_prod_fintype_right (plaqEquivSitePairZ4.symm.summable_iff.mpr hF)

theorem summable_sq_convGreenEpsPlaqZ4 {ε : ℝ} (hε : 0 < ε)
    {ω : PlaquetteZ4 → ℝ} (hω : Summable (fun p => ω p ^ 2)) :
    Summable (fun p : PlaquetteZ4 => convGreenEpsPlaqZ4 ε ω p ^ 2) := by
  rw [summable_plaq_iff_planes (fun _ => sq_nonneg _)]
  intro u
  have hu := ((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hω) u
  have hschur := (tsum_sq_eps_convGreenEpsSiteZ4_le hε hu).1
  have heq : (fun x : SiteZ4 => convGreenEpsPlaqZ4 ε ω (plaqEquivSitePairZ4.symm (x, u)) ^ 2) =
      fun x : SiteZ4 => (1 / ε ^ 2) *
        (ε * convGreenEpsSiteZ4 ε (fun y => ω (plaqEquivSitePairZ4.symm (y, u))) x) ^ 2 := by
    funext x
    unfold convGreenEpsPlaqZ4 plaqEquivSitePairZ4
    dsimp only [Equiv.coe_fn_symm_mk]
    field_simp [ne_of_gt hε]
  rw [heq]
  exact hschur.mul_left (1 / ε ^ 2)

theorem tendsto_tsum_sq_eps_convGreenEpsPlaqZ4_zero
    {ω : PlaquetteZ4 → ℝ} (hω : Summable (fun p => ω p ^ 2)) :
    Tendsto (fun ε : ℝ => ∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε ω p) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hu_all := (summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hω
  have hlim_u : ∀ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
      Tendsto (fun ε : ℝ =>
        ∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε
          (fun y => ω (plaqEquivSitePairZ4.symm (y, u))) x) ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
    fun u => tendsto_tsum_sq_eps_convGreenEpsSiteZ4_zero (hu_all u)
  have hsum_lim : Tendsto (fun ε : ℝ =>
      ∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
        ∑' x : SiteZ4, (ε * convGreenEpsSiteZ4 ε
          (fun y => ω (plaqEquivSitePairZ4.symm (y, u))) x) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun u _ => hlim_u u
  refine hsum_lim.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  have hε0 : 0 < ε := hε
  have hs : Summable (fun p : PlaquetteZ4 => (ε * convGreenEpsPlaqZ4 ε ω p) ^ 2) := by
    simp_rw [mul_pow]
    exact (summable_sq_convGreenEpsPlaqZ4 hε0 hω).mul_left (ε ^ 2)
  dsimp only
  exact (tsum_plaq_eq_sum_planes hs).symm

theorem subSiteZ4_shift_left (x z : SiteZ4) (α : Fin 4) :
    subSiteZ4 (shiftSiteZ4 x α) z = shiftSiteZ4 (subSiteZ4 x z) α := by
  ext μ
  by_cases hμ : μ = α
  · subst hμ; simp [subSiteZ4, shiftSiteZ4]; ring
  · simp [subSiteZ4, shiftSiteZ4, hμ]

theorem subSiteZ4_unShift_left (x z : SiteZ4) (α : Fin 4) :
    subSiteZ4 (unShiftSiteZ4 x α) z = unShiftSiteZ4 (subSiteZ4 x z) α := by
  ext μ
  by_cases hμ : μ = α
  · subst hμ; simp [subSiteZ4, unShiftSiteZ4]; ring
  · simp [subSiteZ4, unShiftSiteZ4, hμ]

theorem subSiteZ4_shift_both (x z : SiteZ4) (α : Fin 4) :
    subSiteZ4 (shiftSiteZ4 x α) (shiftSiteZ4 z α) = subSiteZ4 x z := by
  ext μ
  by_cases hμ : μ = α
  · subst hμ; simp [subSiteZ4, shiftSiteZ4]
  · simp [subSiteZ4, shiftSiteZ4, hμ]

theorem convGreenEpsPlaqZ4_pde {ε : ℝ} (hε : 0 < ε)
    {ω : PlaquetteZ4 → ℝ} (hω : Summable (fun p => ω p ^ 2)) (p : PlaquetteZ4) :
    ε * convGreenEpsPlaqZ4 ε ω p + laplacianPlaqZ4 (convGreenEpsPlaqZ4 ε ω) p = ω p := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  let f (y : SiteZ4) : ℝ := ω ⟨(y, μ, ν), hμν⟩
  have hf_sum : Summable (fun y : SiteZ4 => f y ^ 2) :=
    ((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hω) ⟨(μ, ν), hμν⟩
  have hshift_conv : ∀ α : Fin 4,
      convGreenEpsSiteZ4 ε f (shiftSiteZ4 x α) =
        ∑' z : SiteZ4, greenEpsZ4 ε (shiftSiteZ4 z α) * f (subSiteZ4 x z) := fun α => by
    unfold convGreenEpsSiteZ4
    rw [← (shiftEquivZ4 α).tsum_eq]
    congr 1; funext z
    dsimp [shiftEquivZ4]
    rw [subSiteZ4_shift_both]
  have hunshift_conv : ∀ α : Fin 4,
      convGreenEpsSiteZ4 ε f (unShiftSiteZ4 x α) =
        ∑' z : SiteZ4, greenEpsZ4 ε (unShiftSiteZ4 z α) * f (subSiteZ4 x z) := fun α => by
    unfold convGreenEpsSiteZ4
    rw [← (shiftEquivZ4 α).symm.tsum_eq]
    congr 1; funext z
    dsimp [shiftEquivZ4]
    have hboth : subSiteZ4 (unShiftSiteZ4 x α) (unShiftSiteZ4 z α) = subSiteZ4 x z := by
      ext κ; by_cases hκ : κ = α
      · subst hκ; simp [subSiteZ4, unShiftSiteZ4]
      · simp [subSiteZ4, unShiftSiteZ4, hκ]
    rw [hboth]
  change ε * convGreenEpsSiteZ4 ε f x +
      ∑ α : Fin 4,
        (convGreenEpsSiteZ4 ε f x + convGreenEpsSiteZ4 ε f x -
          convGreenEpsSiteZ4 ε f (shiftSiteZ4 x α) -
          convGreenEpsSiteZ4 ε f (unShiftSiteZ4 x α)) = f x
  simp_rw [hshift_conv, hunshift_conv]
  have hs0 := summable_convGreenEpsSiteZ4_term hε hf_sum x
  have hs_p (α : Fin 4) : Summable (fun z : SiteZ4 => greenEpsZ4 ε (shiftSiteZ4 z α) * f (subSiteZ4 x z)) := by
    have h := summable_convGreenEpsSiteZ4_term hε hf_sum (shiftSiteZ4 x α)
    rw [← (shiftEquivZ4 α).summable_iff] at h
    exact h.congr fun z => by dsimp [shiftEquivZ4]; rw [subSiteZ4_shift_both]
  have hs_m (α : Fin 4) : Summable (fun z : SiteZ4 => greenEpsZ4 ε (unShiftSiteZ4 z α) * f (subSiteZ4 x z)) := by
    have h := summable_convGreenEpsSiteZ4_term hε hf_sum (unShiftSiteZ4 x α)
    rw [← (shiftEquivZ4 α).symm.summable_iff] at h
    exact h.congr fun z => by
      dsimp [shiftEquivZ4]
      have hb : subSiteZ4 (unShiftSiteZ4 x α) (unShiftSiteZ4 z α) = subSiteZ4 x z := by
        ext κ; by_cases hκ : κ = α <;> simp [subSiteZ4, unShiftSiteZ4, hκ]
      rw [hb]
  have hlap_each : ∀ α : Fin 4,
      convGreenEpsSiteZ4 ε f x + convGreenEpsSiteZ4 ε f x -
        (∑' z : SiteZ4, greenEpsZ4 ε (shiftSiteZ4 z α) * f (subSiteZ4 x z)) -
        (∑' z : SiteZ4, greenEpsZ4 ε (unShiftSiteZ4 z α) * f (subSiteZ4 x z)) =
      ∑' z : SiteZ4,
        (greenEpsZ4 ε z + greenEpsZ4 ε z - greenEpsZ4 ε (shiftSiteZ4 z α) -
          greenEpsZ4 ε (unShiftSiteZ4 z α)) * f (subSiteZ4 x z) := by
    intro α
    unfold convGreenEpsSiteZ4
    rw [← Summable.tsum_add hs0 hs0,
        ← Summable.tsum_sub (hs0.add hs0) (hs_p α),
        ← Summable.tsum_sub ((hs0.add hs0).sub (hs_p α)) (hs_m α)]
    congr 1; funext z; ring
  simp_rw [hlap_each]
  rw [← Summable.tsum_finsetSum (fun α _ => by
        have h := ((hs0.add hs0).sub (hs_p α)).sub (hs_m α)
        exact h.congr fun z => by ring)]
  unfold convGreenEpsSiteZ4
  rw [← tsum_mul_left,
      ← Summable.tsum_add (hs0.mul_left ε)
        (summable_sum fun α (_ : α ∈ Finset.univ) =>
          (((hs0.add hs0).sub (hs_p α)).sub (hs_m α)).congr fun z => by ring)]
  have hpt : (fun z : SiteZ4 =>
      ε * (greenEpsZ4 ε z * f (subSiteZ4 x z)) +
        ∑ α : Fin 4,
          (greenEpsZ4 ε z + greenEpsZ4 ε z - greenEpsZ4 ε (shiftSiteZ4 z α) -
            greenEpsZ4 ε (unShiftSiteZ4 z α)) * f (subSiteZ4 x z)) =
      fun z : SiteZ4 => (if z = originSiteZ4 then 1 else 0) * f (subSiteZ4 x z) := by
    funext z
    rw [← Finset.sum_mul]
    have hpde := greenEpsZ4_pde hε z
    unfold laplacianSiteZ4 at hpde
    calc ε * (greenEpsZ4 ε z * f (subSiteZ4 x z)) +
          (∑ α : Fin 4, (greenEpsZ4 ε z + greenEpsZ4 ε z - greenEpsZ4 ε (shiftSiteZ4 z α) -
            greenEpsZ4 ε (unShiftSiteZ4 z α))) * f (subSiteZ4 x z)
        = (ε * greenEpsZ4 ε z + ∑ α : Fin 4,
            (greenEpsZ4 ε z + greenEpsZ4 ε z - greenEpsZ4 ε (shiftSiteZ4 z α) -
              greenEpsZ4 ε (unShiftSiteZ4 z α))) * f (subSiteZ4 x z) := by ring
      _ = (if z = originSiteZ4 then 1 else 0) * f (subSiteZ4 x z) := by rw [hpde]
  rw [hpt, tsum_eq_single originSiteZ4 fun z hz => by simp [hz]]
  have hsub0 : subSiteZ4 x originSiteZ4 = x := by ext κ; simp [subSiteZ4, originSiteZ4]
  simp [hsub0, f]

theorem d2Z4_convGreenEpsPlaqZ4_eq_zero {ε : ℝ} (hε : 0 < ε)
    {θ : PlaquetteZ4 → ℝ} (hθ : Summable (fun p => θ p ^ 2))
    (hd2 : ∀ c : Cube3Z4, d2Z4 θ c = 0) (c : Cube3Z4) :
    d2Z4 (convGreenEpsPlaqZ4 ε θ) c = 0 := by
  rcases c with ⟨x, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
  dsimp only at h1 h2
  have h13 : α < γ := lt_trans h1 h2
  rw [d2Z4_eq_faces]
  dsimp only [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
    cubeFace_ab_hi, cubeFace_ab_lo, mkPlaq, convGreenEpsPlaqZ4, convGreenEpsSiteZ4]
  have hu (a b : Fin 4) (hab : a < b) (y : SiteZ4) :
      Summable (fun z : SiteZ4 => greenEpsZ4 ε z * θ ⟨(subSiteZ4 y z, a, b), hab⟩) :=
    summable_convGreenEpsSiteZ4_term hε
      (((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hθ) ⟨(a, b), hab⟩) y
  have s1 := hu β γ h2 (shiftSiteZ4 x α)
  have s2 := hu β γ h2 x
  have s3 := hu α γ h13 (shiftSiteZ4 x β)
  have s4 := hu α γ h13 x
  have s5 := hu α β h1 (shiftSiteZ4 x γ)
  have s6 := hu α β h1 x
  rw [← Summable.tsum_sub s1 s2, ← Summable.tsum_sub s3 s4, ← Summable.tsum_sub s5 s6,
      ← Summable.tsum_sub (s1.sub s2) (s3.sub s4),
      ← Summable.tsum_add ((s1.sub s2).sub (s3.sub s4)) (s5.sub s6)]
  convert tsum_zero with z
  simp only [subSiteZ4_shift_left]
  have hc_z := hd2 (mkCube3 (subSiteZ4 x z) α β γ h1 h2)
  rw [d2Z4_eq_faces] at hc_z
  dsimp only [mkCube3, cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
    cubeFace_ab_hi, cubeFace_ab_lo, mkPlaq] at hc_z
  linear_combination greenEpsZ4 ε z * hc_z

theorem summable_sq_d1StarZ4_of_l2 {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) :
    Summable (fun e : LinkZ4 => d1StarZ4 ω e ^ 2) := by
  have hdir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => d1StarZ4 ω (x, μ) ^ 2) := by
    intro μ
    have hnu : ∀ ν : Fin 4,
        Summable (fun x : SiteZ4 =>
          (extPlaqZ4 ω x μ ν - extPlaqZ4 ω (unShiftSiteZ4 x ν) μ ν) ^ 2) := by
      intro ν
      rcases lt_trichotomy μ ν with hlt | rfl | hgt
      · have hs := ((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hω) ⟨(μ, ν), hlt⟩
        simp_rw [extPlaqZ4_of_lt _ _ hlt]
        exact summable_sq_sub hs (hs.comp_injective (shiftEquivZ4 ν).symm.injective)
      · simp [extPlaqZ4_self]
      · have hs := ((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hω) ⟨(ν, μ), hgt⟩
        have heq : (fun x : SiteZ4 => (extPlaqZ4 ω x μ ν - extPlaqZ4 ω (unShiftSiteZ4 x ν) μ ν) ^ 2) =
            fun x : SiteZ4 => (ω ⟨(unShiftSiteZ4 x ν, ν, μ), hgt⟩ - ω ⟨(x, ν, μ), hgt⟩) ^ 2 := by
          funext x
          rw [extPlaqZ4_swap ω x ν μ, extPlaqZ4_swap ω (unShiftSiteZ4 x ν) ν μ,
              extPlaqZ4_of_lt _ _ hgt, extPlaqZ4_of_lt _ _ hgt]
          ring
        rw [heq]
        exact summable_sq_sub (hs.comp_injective (shiftEquivZ4 ν).symm.injective) hs
    have hsum4 : Summable (fun x : SiteZ4 =>
        4 * ∑ ν : Fin 4, (extPlaqZ4 ω x μ ν - extPlaqZ4 ω (unShiftSiteZ4 x ν) μ ν) ^ 2) :=
      (summable_sum fun ν _ => hnu ν).mul_left 4
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_) hsum4
    unfold d1StarZ4; dsimp only
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun _ => (1 : ℝ)) (fun ν => extPlaqZ4 ω x μ ν - extPlaqZ4 ω (unShiftSiteZ4 x ν) μ ν)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
    exact hcs
  -- Combine the 4 directions `Fin 4`:
  refine summable_of_sum_le (fun _ => sq_nonneg _)
    (c := ∑ μ : Fin 4, ∑' x : SiteZ4, d1StarZ4 ω (x, μ) ^ 2) fun S => ?_
  have hsplit : (∑ e ∈ S, d1StarZ4 ω e ^ 2) ≤
      ∑ μ : Fin 4, ∑ x ∈ (S.filter fun e => e.2 = μ).image Prod.fst, d1StarZ4 ω (x, μ) ^ 2 := by
    refine le_of_eq ?_
    calc (∑ e ∈ S, d1StarZ4 ω e ^ 2)
        = ∑ μ : Fin 4, ∑ e ∈ S.filter (fun e => e.2 = μ), d1StarZ4 ω e ^ 2 := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext e; simp
            · intro μ _ ν _ hμν
              unfold Function.onFun
              rw [Finset.disjoint_left]
              intro e h1 h2
              exact hμν ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = ∑ μ : Fin 4, ∑ x ∈ (S.filter fun e => e.2 = μ).image Prod.fst, d1StarZ4 ω (x, μ) ^ 2 := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            refine Finset.sum_bij (fun e _ => e.1)
              (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)
              (fun e₁ he₁ e₂ he₂ h1 => Prod.ext h1
                ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
              (fun x hx => by
                obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
                exact ⟨e, he, rfl⟩)
              (fun e he => by rw [← (Finset.mem_filter.mp he).2])
  refine le_trans hsplit (Finset.sum_le_sum fun μ _ =>
    (hdir μ).sum_le_tsum _ fun _ _ => sq_nonneg _)

/-- Full `ℓ²` adjointness `⟨d₁ a, σ⟩_{ℓ²} = ⟨a, d₁* σ⟩_{ℓ²}` on `ℤ⁴`. -/
theorem tsum_d1Z4_mul_eq_l2 {a : LinkZ4 → ℝ} {σ : PlaquetteZ4 → ℝ}
    (ha : Summable (fun e => a e ^ 2)) (hσ : Summable (fun p => σ p ^ 2)) :
    Summable (fun p : PlaquetteZ4 => d1Z4 a p ^ 2) ∧
      (∑' p : PlaquetteZ4, d1Z4 a p * σ p) = ∑' e : LinkZ4, a e * d1StarZ4 σ e := by
  have ha_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => a (x, μ) ^ 2) :=
    fun μ => ha.comp_injective fun x y h => (Prod.mk.inj h).1
  have hd1_l2 : Summable (fun p : PlaquetteZ4 => d1Z4 a p ^ 2) := by
    rw [summable_plaq_iff_planes (fun _ => sq_nonneg _)]
    intro ⟨⟨μ, ν⟩, hμν⟩
    unfold d1Z4 plaqEquivSitePairZ4
    dsimp only [Equiv.coe_fn_symm_mk]
    exact summable_sq_sub
      (summable_sq_sub
        (summable_sq_add (ha_dir μ) ((ha_dir ν).comp_injective (shiftEquivZ4 μ).injective))
        ((ha_dir μ).comp_injective (shiftEquivZ4 ν).injective))
      (ha_dir ν)
  refine ⟨hd1_l2, ?_⟩
  have hlink_sum_eq : ∀ F : LinkZ4 → ℝ, Summable F →
      (∑' e : LinkZ4, F e) = ∑ μ : Fin 4, ∑' x : SiteZ4, F (x, μ) :=
    fun _ hF => tsum_prod_fintype_right hF
  have hprod_lhs := (tsum_mul_abs_le_sqrt_tsum_sq hd1_l2 hσ).2.1
  have hprod_rhs := (tsum_mul_abs_le_sqrt_tsum_sq ha (summable_sq_d1StarZ4_of_l2 hσ)).2.1
  rw [tsum_plaq_eq_sum_planes hprod_lhs, hlink_sum_eq _ hprod_rhs]
  have hσ_plane (u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }) :
      Summable (fun x : SiteZ4 => σ (plaqEquivSitePairZ4.symm (x, u)) ^ 2) :=
    ((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hσ) u
  have hplane_eval : ∀ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
      (∑' x : SiteZ4,
        d1Z4 a (plaqEquivSitePairZ4.symm (x, u)) * σ (plaqEquivSitePairZ4.symm (x, u))) =
      (∑' x : SiteZ4, a (x, u.1.1) *
        (extPlaqZ4 σ x u.1.1 u.1.2 - extPlaqZ4 σ (unShiftSiteZ4 x u.1.2) u.1.1 u.1.2)) +
      (∑' x : SiteZ4, a (x, u.1.2) *
        (extPlaqZ4 σ x u.1.2 u.1.1 - extPlaqZ4 σ (unShiftSiteZ4 x u.1.1) u.1.2 u.1.1)) := by
    rintro ⟨⟨μ, ν⟩, hμν⟩
    dsimp only at hμν ⊢
    let s (x : SiteZ4) : ℝ := σ ⟨(x, μ, ν), hμν⟩
    have hs : Summable (fun x => s x ^ 2) := hσ_plane ⟨(μ, ν), hμν⟩
    have t1 : Summable (fun x : SiteZ4 => a (x, μ) * s x) :=
      (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir μ) hs).2.1
    have t2 : Summable (fun x : SiteZ4 => a (shiftSiteZ4 x μ, ν) * s x) :=
      (tsum_mul_abs_le_sqrt_tsum_sq ((ha_dir ν).comp_injective (shiftEquivZ4 μ).injective) hs).2.1
    have t3 : Summable (fun x : SiteZ4 => a (shiftSiteZ4 x ν, μ) * s x) :=
      (tsum_mul_abs_le_sqrt_tsum_sq ((ha_dir μ).comp_injective (shiftEquivZ4 ν).injective) hs).2.1
    have t4 : Summable (fun x : SiteZ4 => a (x, ν) * s x) :=
      (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir ν) hs).2.1
    unfold d1Z4 plaqEquivSitePairZ4
    dsimp only [Equiv.coe_fn_symm_mk]
    have hsplit4 : (fun x : SiteZ4 =>
        (a (x, μ) + a (shiftSiteZ4 x μ, ν) - a (shiftSiteZ4 x ν, μ) - a (x, ν)) * s x) =
        fun x => a (x, μ) * s x + a (shiftSiteZ4 x μ, ν) * s x -
          a (shiftSiteZ4 x ν, μ) * s x - a (x, ν) * s x := by funext x; ring
    change (∑' x : SiteZ4,
      (a (x, μ) + a (shiftSiteZ4 x μ, ν) - a (shiftSiteZ4 x ν, μ) - a (x, ν)) * s x) = _
    rw [hsplit4, Summable.tsum_sub ((t1.add t2).sub t3) t4,
        Summable.tsum_sub (t1.add t2) t3, Summable.tsum_add t1 t2]
    have hr2 : (∑' x : SiteZ4, a (shiftSiteZ4 x μ, ν) * s x) =
        ∑' x : SiteZ4, a (x, ν) * s (unShiftSiteZ4 x μ) := by
      rw [← (shiftEquivZ4 μ).symm.tsum_eq]
      congr 1; funext x; dsimp [shiftEquivZ4]; rw [shiftSiteZ4_unShiftSiteZ4]
    have hr3 : (∑' x : SiteZ4, a (shiftSiteZ4 x ν, μ) * s x) =
        ∑' x : SiteZ4, a (x, μ) * s (unShiftSiteZ4 x ν) := by
      rw [← (shiftEquivZ4 ν).symm.tsum_eq]
      congr 1; funext x; dsimp [shiftEquivZ4]; rw [shiftSiteZ4_unShiftSiteZ4]
    rw [hr2, hr3]
    have t2' : Summable (fun x : SiteZ4 => a (x, ν) * s (unShiftSiteZ4 x μ)) :=
      (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir ν)
        (hs.comp_injective (shiftEquivZ4 μ).symm.injective)).2.1
    have t3' : Summable (fun x : SiteZ4 => a (x, μ) * s (unShiftSiteZ4 x ν)) :=
      (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir μ)
        (hs.comp_injective (shiftEquivZ4 ν).symm.injective)).2.1
    have hsub_μ := Summable.tsum_sub t1 t3'
    have hsub_ν := Summable.tsum_sub t2' t4
    have hrew_μ : (∑' x : SiteZ4, a (x, μ) * (extPlaqZ4 σ x μ ν - extPlaqZ4 σ (unShiftSiteZ4 x ν) μ ν)) =
        (∑' x : SiteZ4, a (x, μ) * s x) - ∑' x : SiteZ4, a (x, μ) * s (unShiftSiteZ4 x ν) := by
      rw [← hsub_μ]; congr 1; funext x
      rw [extPlaqZ4_of_lt _ _ hμν, extPlaqZ4_of_lt _ _ hμν]; dsimp [s]; ring
    have hrew_ν : (∑' x : SiteZ4, a (x, ν) * (extPlaqZ4 σ x ν μ - extPlaqZ4 σ (unShiftSiteZ4 x μ) ν μ)) =
        (∑' x : SiteZ4, a (x, ν) * s (unShiftSiteZ4 x μ)) - ∑' x : SiteZ4, a (x, ν) * s x := by
      rw [← hsub_ν]; congr 1; funext x
      rw [extPlaqZ4_swap σ x μ ν, extPlaqZ4_swap σ (unShiftSiteZ4 x μ) μ ν,
          extPlaqZ4_of_lt _ _ hμν, extPlaqZ4_of_lt _ _ hμν]; dsimp [s]; ring
    rw [hrew_μ, hrew_ν]; ring
  simp_rw [hplane_eval]
  let T (μ ν : Fin 4) : ℝ :=
    ∑' x : SiteZ4, a (x, μ) * (extPlaqZ4 σ x μ ν - extPlaqZ4 σ (unShiftSiteZ4 x ν) μ ν)
  have hT_diag : ∀ μ : Fin 4, T μ μ = 0 := fun μ => by
    dsimp [T]; simp [extPlaqZ4_self]
  have hrhs_T : (∑ μ : Fin 4, ∑' x : SiteZ4, a (x, μ) * d1StarZ4 σ (x, μ)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold d1StarZ4; dsimp only [T]
    simp_rw [Finset.mul_sum]
    refine Summable.tsum_finsetSum fun ν _ => ?_
    rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · have hs := hσ_plane ⟨(μ, ν), hlt⟩
      simp_rw [extPlaqZ4_of_lt _ _ hlt]
      exact (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir μ)
        (summable_sq_sub hs (hs.comp_injective (shiftEquivZ4 ν).symm.injective))).2.1
    · simp [extPlaqZ4_self]
    · have hs := hσ_plane ⟨(ν, μ), hgt⟩
      have hsq : Summable (fun x : SiteZ4 => (extPlaqZ4 σ x μ ν - extPlaqZ4 σ (unShiftSiteZ4 x ν) μ ν) ^ 2) := by
        have heq : (fun x : SiteZ4 => (extPlaqZ4 σ x μ ν - extPlaqZ4 σ (unShiftSiteZ4 x ν) μ ν) ^ 2) =
            fun x => (σ ⟨(unShiftSiteZ4 x ν, ν, μ), hgt⟩ - σ ⟨(x, ν, μ), hgt⟩) ^ 2 := by
          funext x
          rw [extPlaqZ4_swap σ x ν μ, extPlaqZ4_swap σ (unShiftSiteZ4 x ν) ν μ,
              extPlaqZ4_of_lt _ _ hgt, extPlaqZ4_of_lt _ _ hgt]; ring
        rw [heq]; exact summable_sq_sub (hs.comp_injective (shiftEquivZ4 ν).symm.injective) hs
      exact (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir μ) hsq).2.1
  rw [hrhs_T]
  change (∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }, (T u.1.1 u.1.2 + T u.1.2 u.1.1)) =
    ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν
  rw [Finset.sum_add_distrib]
  let ltSet : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  have hsub1 : (∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }, T u.1.1 u.1.2) =
      ∑ p ∈ ltSet, T p.1 p.2 := by
    dsimp [ltSet]
    exact (Finset.sum_subtype _ (fun _ => by simp) (fun p : Fin 4 × Fin 4 => T p.1 p.2)).symm
  have hsub2 : (∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }, T u.1.2 u.1.1) =
      ∑ p ∈ ltSet, T p.2 p.1 := by
    dsimp [ltSet]
    exact (Finset.sum_subtype _ (fun _ => by simp) (fun p : Fin 4 × Fin 4 => T p.2 p.1)).symm
  rw [hsub1, hsub2, ← Finset.sum_add_distrib]
  have hlt_eval : ltSet = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hlt_eval]
  simp only [Fin.sum_univ_four, hT_diag 0, hT_diag 1, hT_diag 2, hT_diag 3]
  -- Expand the 6-element `Finset` explicitly:
  have d0 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by decide
  have d1 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by decide
  have d2 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by decide
  have d3 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by decide
  have d4 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4)) := by decide
  rw [Finset.sum_insert d0, Finset.sum_insert d1, Finset.sum_insert d2,
      Finset.sum_insert d3, Finset.sum_insert d4, Finset.sum_singleton]
  ring

/-- **Full `ℓ²(P(ℤ⁴))` Hodge Orthogonality Theorem**:
Every closed square-summable 2-cochain `θ ∈ ℓ²(P(ℤ⁴))` (`d2Z4 θ = 0`) is `ℓ²`-orthogonal to every
coclosed square-summable 2-cochain `σ ∈ ℓ²(P(ℤ⁴))` (`d1StarZ4 σ = 0`), with no finite-support
assumption on either `θ` or `σ`. -/
theorem tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
    {θ σ : PlaquetteZ4 → ℝ}
    (hθ : Summable (fun p => θ p ^ 2)) (hσ : Summable (fun p => σ p ^ 2))
    (hd2 : ∀ c : Cube3Z4, d2Z4 θ c = 0)
    (hd1s : ∀ e : LinkZ4, d1StarZ4 σ e = 0) :
    (∑' p : PlaquetteZ4, θ p * σ p) = 0 := by
  -- For every `ε > 0`, `θ = ε u_ε + d₁ (d₁* u_ε)` where `u_ε = G_ε * θ ∈ ℓ²(P(ℤ⁴))`:
  have heps_bound : ∀ ε : ℝ, 0 < ε →
      |∑' p : PlaquetteZ4, θ p * σ p| ≤
        Real.sqrt (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε θ p) ^ 2) *
          Real.sqrt (∑' p : PlaquetteZ4, σ p ^ 2) := by
    intro ε hε
    let u := convGreenEpsPlaqZ4 ε θ
    have hu_l2 : Summable (fun p => u p ^ 2) := summable_sq_convGreenEpsPlaqZ4 hε hθ
    have ha_l2 : Summable (fun e => d1StarZ4 u e ^ 2) := summable_sq_d1StarZ4_of_l2 hu_l2
    have hpt_θ : ∀ p : PlaquetteZ4, θ p = ε * u p + d1Z4 (d1StarZ4 u) p := by
      intro p
      have hpde := convGreenEpsPlaqZ4_pde hε hθ p
      have hhw := hodge_weitzenbock_plaqZ4 u p
      have hd2u : d2Z4 u = fun _ => 0 := funext (d2Z4_convGreenEpsPlaqZ4_eq_zero hε hθ hd2)
      have hd2s0 : d2StarZ4 (d2Z4 u) p = 0 := by rw [hd2u]; simp [d2StarZ4, extCube3Z4]
      dsimp [u] at hhw hd2s0 ⊢
      linarith
    have heu_l2 : Summable (fun p : PlaquetteZ4 => (ε * u p) ^ 2) := by
      simp_rw [mul_pow]; exact hu_l2.mul_left (ε ^ 2)
    have hd1_adj := tsum_d1Z4_mul_eq_l2 ha_l2 hσ
    have hs1 := (tsum_mul_abs_le_sqrt_tsum_sq heu_l2 hσ).2
    have hs2 := (tsum_mul_abs_le_sqrt_tsum_sq hd1_adj.1 hσ).2
    have hsplit : (∑' p : PlaquetteZ4, θ p * σ p) =
        (∑' p : PlaquetteZ4, (ε * u p) * σ p) +
          (∑' p : PlaquetteZ4, d1Z4 (d1StarZ4 u) p * σ p) := by
      rw [← Summable.tsum_add hs1.1 hs2.1]
      congr 1; funext p; rw [hpt_θ p]; ring
    rw [hsplit, hd1_adj.2]
    have hzero : (∑' e : LinkZ4, d1StarZ4 u e * d1StarZ4 σ e) = 0 := by
      simp_rw [hd1s, mul_zero, tsum_zero]
    rw [hzero, add_zero]
    exact hs1.2
  -- Send `ε → 0⁺`:
  have hlim0 : Tendsto (fun ε : ℝ =>
      Real.sqrt (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε θ p) ^ 2) *
        Real.sqrt (∑' p : PlaquetteZ4, σ p ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hs0 : Tendsto (fun ε : ℝ =>
        Real.sqrt (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε θ p) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_tsum_sq_eps_convGreenEpsPlaqZ4_zero hθ)
    rw [Real.sqrt_zero] at hs0
    simpa using hs0.mul_const (Real.sqrt (∑' p : PlaquetteZ4, σ p ^ 2))
  have hle0 : |∑' p : PlaquetteZ4, θ p * σ p| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim0
      (eventually_nhdsWithin_of_forall fun ε hε => heps_bound ε hε)
  exact abs_nonpos_iff.mp hle0

/-! ### 5. Two-Moment Green Contact Constants, Coexact Hodge Projector `projPlaqZ4`, and `ℓ²` Projector Algebra -/

/-- Two-step axis-diagonal vector `e_μ + e_ν` on `SiteZ4`. -/
def diagSiteZ4 (μ ν : Fin 4) : SiteZ4 :=
  shiftSiteZ4 (unitSiteZ4 μ) ν

/-- Double unit vector `2 e_μ` on `SiteZ4`. -/
def doubleUnitSiteZ4 (μ : Fin 4) : SiteZ4 :=
  shiftSiteZ4 (unitSiteZ4 μ) μ

/-- Perpendicular edge-contact Green constant `t = G(0) - 2 G(e_0) + G(e_0 + e_1)`. -/
noncomputable def contactTZ4 : ℝ :=
  greenZ4 originSiteZ4 - 2 * greenZ4 (unitSiteZ4 0) + greenZ4 (diagSiteZ4 0 1)

/-- Parallel nearest-translate Green constant `s = 1 / 2 - 4 t`. -/
noncomputable def contactSZ4 : ℝ :=
  1 / 2 - 4 * contactTZ4

/-- Hypercubic symmetry identifies `greenZ4 z` with `greenZ4 (diagSiteZ4 0 1)` on all 24 vectors
with two `±1` coordinates and two `0` coordinates. -/
theorem greenZ4_two_ones_eq {z : SiteZ4} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hμ : (z μ).natAbs = 1) (hν : (z ν).natAbs = 1)
    (hrest : ∀ κ : Fin 4, κ ≠ μ → κ ≠ ν → z κ = 0) :
    greenZ4 z = greenZ4 (diagSiteZ4 0 1) := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let k : Fin 4 := τ₁.symm ν
  have hk0 : k ≠ 0 := by
    intro h0
    apply hμν
    have h1 : τ₁ k = τ₁ 0 := congrArg τ₁ h0
    dsimp [k] at h1
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h1
    exact h1.symm
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 k
  let σ : Equiv.Perm (Fin 4) := τ₂.trans τ₁
  have hσ0 : σ 0 = μ := by
    dsimp [σ, τ₂, τ₁]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hk0.symm,
        Equiv.swap_apply_left]
  have hσ1 : σ 1 = ν := by
    change τ₁ (τ₂ 1) = ν
    have h21 : τ₂ 1 = k := Equiv.swap_apply_left 1 k
    rw [h21]
    exact Equiv.apply_symm_apply τ₁ ν
  let sgn (κ : Fin 4) : Bool := decide (z (σ κ) < 0)
  have hsym := greenZ4_hypercube_symm σ sgn z
  have htarget : (fun κ : Fin 4 => (if sgn κ then (-1 : ℤ) else 1) * z (σ κ)) = diagSiteZ4 0 1 := by
    ext κ
    have habs_val : (if sgn κ then (-1 : ℤ) else 1) * z (σ κ) = ((z (σ κ)).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      dsimp [sgn]
      by_cases hlt : z (σ κ) < 0
      · simp only [decide_eq_true hlt, ↓reduceIte]; rw [abs_of_neg hlt]; ring
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_nonneg (not_lt.mp hlt)]; ring
    rw [habs_val]
    fin_cases κ
    · dsimp at *; rw [hσ0, hμ]; rfl
    · dsimp at *; rw [hσ1, hν]; rfl
    · dsimp at *
      have hne0 : σ 2 ≠ μ := fun h => (by decide : (2 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne1 : σ 2 ≠ ν := fun h => (by decide : (2 : Fin 4) ≠ 1) (σ.injective (h.trans hσ1.symm))
      rw [hrest (σ 2) hne0 hne1]; rfl
    · dsimp at *
      have hne0 : σ 3 ≠ μ := fun h => (by decide : (3 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne1 : σ 3 ≠ ν := fun h => (by decide : (3 : Fin 4) ≠ 1) (σ.injective (h.trans hσ1.symm))
      rw [hrest (σ 3) hne0 hne1]; rfl
  rw [htarget] at hsym
  exact hsym.symm

theorem greenZ4_doubleUnit_eq (μ : Fin 4) :
    greenZ4 (doubleUnitSiteZ4 μ) = greenZ4 (doubleUnitSiteZ4 0) ∧
      greenZ4 (unShiftSiteZ4 (unShiftSiteZ4 originSiteZ4 μ) μ) = greenZ4 (doubleUnitSiteZ4 0) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  have h1 := greenZ4_hypercube_symm σ (fun _ => false) (doubleUnitSiteZ4 μ)
  have heq1 : (fun κ => (if false then (-1 : ℤ) else 1) * doubleUnitSiteZ4 μ (σ κ)) =
      doubleUnitSiteZ4 0 := by
    ext κ
    by_cases hκ : κ = 0
    · subst hκ; simp [σ, doubleUnitSiteZ4, unitSiteZ4, shiftSiteZ4, originSiteZ4]
    · have hσκ : σ κ ≠ μ := fun h => hκ (σ.injective (h.trans (Equiv.swap_apply_left 0 μ).symm))
      simp [doubleUnitSiteZ4, unitSiteZ4, shiftSiteZ4, originSiteZ4, hκ, hσκ]
  rw [heq1] at h1
  have h2 := greenZ4_neg (doubleUnitSiteZ4 μ)
  have heq2 : negSiteZ4 (doubleUnitSiteZ4 μ) = unShiftSiteZ4 (unShiftSiteZ4 originSiteZ4 μ) μ := by
    ext κ
    by_cases hκ : κ = μ
    · subst hκ; simp [negSiteZ4, doubleUnitSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4]
    · simp [negSiteZ4, doubleUnitSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ]
  rw [heq2, ← h1] at h2
  exact ⟨h1.symm, h2⟩

/-- Second difference along a single coordinate axis:
`G(0) - 2 G(e_0) + G(2 e_0) = 3 / 4 - 6 * contactTZ4`. -/
theorem greenZ4_origin_sub_doubleUnit :
    greenZ4 originSiteZ4 - 2 * greenZ4 (unitSiteZ4 0) + greenZ4 (doubleUnitSiteZ4 0) =
      3 / 4 - 6 * contactTZ4 := by
  have hpde := greenZ4_pde (unitSiteZ4 0)
  have hne : unitSiteZ4 0 ≠ originSiteZ4 := by
    intro h; have hc := congrFun h 0; simp [unitSiteZ4, shiftSiteZ4, originSiteZ4] at hc
  simp only [hne, ↓reduceIte] at hpde
  unfold laplacianSiteZ4 at hpde
  simp only [Fin.sum_univ_four] at hpde
  have hu0 : unShiftSiteZ4 (unitSiteZ4 0) 0 = originSiteZ4 :=
    unShiftSiteZ4_shiftSiteZ4 originSiteZ4 0
  have hs0 : shiftSiteZ4 (unitSiteZ4 0) 0 = doubleUnitSiteZ4 0 := rfl
  have hs1 : greenZ4 (shiftSiteZ4 (unitSiteZ4 0) 1) = greenZ4 (diagSiteZ4 0 1) := rfl
  have hu1 : greenZ4 (unShiftSiteZ4 (unitSiteZ4 0) 1) = greenZ4 (diagSiteZ4 0 1) :=
    greenZ4_two_ones_eq (μ := 0) (ν := 1) (by decide) (by decide) (by decide)
      (fun κ h0 h1 => by fin_cases κ <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl)
  have hs2 : greenZ4 (shiftSiteZ4 (unitSiteZ4 0) 2) = greenZ4 (diagSiteZ4 0 1) :=
    greenZ4_two_ones_eq (μ := 0) (ν := 2) (by decide) (by decide) (by decide)
      (fun κ h0 h2 => by fin_cases κ <;> first | exact absurd rfl h0 | exact absurd rfl h2 | rfl)
  have hu2 : greenZ4 (unShiftSiteZ4 (unitSiteZ4 0) 2) = greenZ4 (diagSiteZ4 0 1) :=
    greenZ4_two_ones_eq (μ := 0) (ν := 2) (by decide) (by decide) (by decide)
      (fun κ h0 h2 => by fin_cases κ <;> first | exact absurd rfl h0 | exact absurd rfl h2 | rfl)
  have hs3 : greenZ4 (shiftSiteZ4 (unitSiteZ4 0) 3) = greenZ4 (diagSiteZ4 0 1) :=
    greenZ4_two_ones_eq (μ := 0) (ν := 3) (by decide) (by decide) (by decide)
      (fun κ h0 h3 => by fin_cases κ <;> first | exact absurd rfl h0 | exact absurd rfl h3 | rfl)
  have hu3 : greenZ4 (unShiftSiteZ4 (unitSiteZ4 0) 3) = greenZ4 (diagSiteZ4 0 1) :=
    greenZ4_two_ones_eq (μ := 0) (ν := 3) (by decide) (by decide) (by decide)
      (fun κ h0 h3 => by fin_cases κ <;> first | exact absurd rfl h0 | exact absurd rfl h3 | rfl)
  rw [hu0, hs0, hs1, hu1, hs2, hu2, hs3, hu3] at hpde
  have h01 := greenZ4_origin_sub_unit 0
  unfold contactTZ4
  linarith

/-- Parity vanishing of the 4D simple random walk: `P_n(z) = 0` whenever `n` and `z₀ + z₁ + z₂ + z₃`
have opposite parity mod 2. -/
private theorem rwProbZ4_eq_zero_of_parity :
    ∀ (n : ℕ) (z : SiteZ4),
      ((n : ℤ) + (z 0 + z 1 + z 2 + z 3)) % 2 ≠ 0 → rwProbZ4 n z = 0
  | 0, z, hpar => by
      unfold rwProbZ4
      have hne : z ≠ originSiteZ4 := by
        rintro rfl; simp [originSiteZ4] at hpar
      simp [hne]
  | n + 1, z, hpar => by
      unfold rwProbZ4
      suffices h0 : ∀ μ : Fin 4,
          rwProbZ4 n (shiftSiteZ4 z μ) = 0 ∧ rwProbZ4 n (unShiftSiteZ4 z μ) = 0 by
        rw [Finset.sum_eq_zero fun μ _ => by rw [(h0 μ).1, (h0 μ).2, add_zero], mul_zero]
      intro μ
      refine ⟨rwProbZ4_eq_zero_of_parity n _ ?_, rwProbZ4_eq_zero_of_parity n _ ?_⟩
      · fin_cases μ <;> simp [shiftSiteZ4] <;> omega
      · fin_cases μ <;> simp [unShiftSiteZ4] <;> omega

/-- For every even-parity site `z` (`(z₀ + z₁ + z₂ + z₃) % 2 = 0`) and every `n : ℕ`,
`0 ≤ rwProbZ4 n originSiteZ4 - rwProbZ4 n z`. -/
private theorem rwProbZ4_origin_sub_nonneg_of_even {z : SiteZ4}
    (heven : (z 0 + z 1 + z 2 + z 3) % 2 = 0) (n : ℕ) :
    0 ≤ rwProbZ4 n originSiteZ4 - rwProbZ4 n z := by
  by_cases hodd : (n : ℤ) % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    have hc_orig : Continuous (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k)) :=
      (continuous_rwSymbolZ4.pow (2 * m)).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
    have hc_z : Continuous (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z k)) :=
      (continuous_rwSymbolZ4.pow (2 * m)).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
    rw [rwProbZ4_eq_avg4 (2 * m) originSiteZ4, rwProbZ4_eq_avg4 (2 * m) z,
        ← avg4_sub hc_orig hc_z]
    refine avg4_nonneg fun k => ?_
    have hd0 : dotZ4 originSiteZ4 k = 0 := by unfold dotZ4 originSiteZ4; simp
    rw [hd0, Real.cos_zero, ← mul_sub (rwSymbolZ4 k ^ (2 * m)) 1 (Real.cos (dotZ4 z k))]
    have hpow_nn : 0 ≤ rwSymbolZ4 k ^ (2 * m) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    exact mul_nonneg hpow_nn (by linarith [Real.cos_le_one (dotZ4 z k)])
  · have h0 : rwProbZ4 n originSiteZ4 = 0 :=
      rwProbZ4_eq_zero_of_parity n originSiteZ4 (by simp [originSiteZ4]; omega)
    have hz : rwProbZ4 n z = 0 :=
      rwProbZ4_eq_zero_of_parity n z (by omega)
    rw [h0, hz]; norm_num

/-- Two-moment lower bound `109 / 1024 ≤ contactTZ4` (hence `83 / 800 < contactTZ4`). -/
theorem contactTZ4_ge_109_div_1024 : 109 / 1024 ≤ contactTZ4 := by
  have heven : (doubleUnitSiteZ4 0 0 + doubleUnitSiteZ4 0 1 +
      doubleUnitSiteZ4 0 2 + doubleUnitSiteZ4 0 3) % 2 = 0 := by decide
  have hsum_diff : Summable (fun n : ℕ =>
      rwProbZ4 n originSiteZ4 - rwProbZ4 n (doubleUnitSiteZ4 0)) :=
    (summable_rwProbZ4_time originSiteZ4).sub (summable_rwProbZ4_time (doubleUnitSiteZ4 0))
  have hle3 : (∑ n ∈ Finset.range 3,
      (rwProbZ4 n originSiteZ4 - rwProbZ4 n (doubleUnitSiteZ4 0))) ≤
      8 * (greenZ4 originSiteZ4 - greenZ4 (doubleUnitSiteZ4 0)) := by
    have htsum := hsum_diff.sum_le_tsum (Finset.range 3)
      (fun n _ => rwProbZ4_origin_sub_nonneg_of_even heven n)
    rw [Summable.tsum_sub (summable_rwProbZ4_time originSiteZ4)
          (summable_rwProbZ4_time (doubleUnitSiteZ4 0))] at htsum
    unfold greenZ4
    linarith
  have hp0_0 : rwProbZ4 0 originSiteZ4 = 1 := by simp [rwProbZ4]
  have hp0_2 : rwProbZ4 0 (doubleUnitSiteZ4 0) = 0 := by
    have hne : doubleUnitSiteZ4 0 ≠ originSiteZ4 := by
      intro h; have hc := congrFun h 0
      simp [doubleUnitSiteZ4, unitSiteZ4, shiftSiteZ4, originSiteZ4] at hc
    simp [rwProbZ4, hne]
  have hp1_0 : rwProbZ4 1 originSiteZ4 = 0 :=
    rwProbZ4_eq_zero_of_parity 1 originSiteZ4 (by decide)
  have hp1_2 : rwProbZ4 1 (doubleUnitSiteZ4 0) = 0 :=
    rwProbZ4_eq_zero_of_parity 1 (doubleUnitSiteZ4 0) (by decide)
  have hp1_u_pos : ∀ μ : Fin 4, rwProbZ4 1 (unitSiteZ4 μ) = 1 / 8 := by
    intro μ
    unfold rwProbZ4
    have hu : unShiftSiteZ4 (unitSiteZ4 μ) μ = originSiteZ4 :=
      unShiftSiteZ4_shiftSiteZ4 originSiteZ4 μ
    have hs_ne : ∀ α : Fin 4, shiftSiteZ4 (unitSiteZ4 μ) α ≠ originSiteZ4 := by
      intro α h; have hc := congrFun h μ
      by_cases hα : α = μ
      · subst hα; simp [unitSiteZ4, shiftSiteZ4, originSiteZ4] at hc
      · simp [unitSiteZ4, shiftSiteZ4, originSiteZ4, Ne.symm hα] at hc
    have hu_ne : ∀ α : Fin 4, α ≠ μ → unShiftSiteZ4 (unitSiteZ4 μ) α ≠ originSiteZ4 := by
      intro α hα h; have hc := congrFun h μ
      simp [unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, Ne.symm hα] at hc
    rw [Finset.sum_eq_single μ
      (fun α _ hα => by simp [rwProbZ4, hs_ne α, hu_ne α hα])
      (fun h => absurd (Finset.mem_univ μ) h)]
    simp [rwProbZ4, hs_ne μ, hu]
  have hp1_u_neg : ∀ μ : Fin 4, rwProbZ4 1 (unShiftSiteZ4 originSiteZ4 μ) = 1 / 8 := by
    intro μ
    have hneg := rwProbZ4_neg 1 (unitSiteZ4 μ)
    have heq : negSiteZ4 (unitSiteZ4 μ) = unShiftSiteZ4 originSiteZ4 μ := by
      ext κ; by_cases hκ : κ = μ <;>
        simp [negSiteZ4, unitSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ]
    rw [heq] at hneg
    rw [hneg, hp1_u_pos μ]
  have hp2_0 : rwProbZ4 2 originSiteZ4 = 1 / 8 := by
    change (1 / 8 : ℝ) * ∑ μ : Fin 4,
      (rwProbZ4 1 (unitSiteZ4 μ) + rwProbZ4 1 (unShiftSiteZ4 originSiteZ4 μ)) = 1 / 8
    simp_rw [hp1_u_pos, hp1_u_neg]
    simp; norm_num
  have hp2_2 : rwProbZ4 2 (doubleUnitSiteZ4 0) = 1 / 64 := by
    change (1 / 8 : ℝ) * ∑ μ : Fin 4,
      (rwProbZ4 1 (shiftSiteZ4 (doubleUnitSiteZ4 0) μ) +
       rwProbZ4 1 (unShiftSiteZ4 (doubleUnitSiteZ4 0) μ)) = 1 / 64
    have hs_out : ∀ μ : Fin 4, rwProbZ4 1 (shiftSiteZ4 (doubleUnitSiteZ4 0) μ) = 0 := by
      intro μ
      refine rwProbZ4_eq_zero_of_notMem 1 ?_
      rw [mem_siteCube_iff, not_le]
      have hge : 2 ≤ (shiftSiteZ4 (doubleUnitSiteZ4 0) μ 0).natAbs := by
        fin_cases μ <;> decide
      exact lt_of_lt_of_le (by decide : 1 < 2)
        (le_trans hge (Finset.le_sup (f := fun j : Fin 4 => (shiftSiteZ4 (doubleUnitSiteZ4 0) μ j).natAbs)
          (Finset.mem_univ 0)))
    have hu_out : ∀ μ : Fin 4, μ ≠ 0 → rwProbZ4 1 (unShiftSiteZ4 (doubleUnitSiteZ4 0) μ) = 0 := by
      intro μ hμ
      refine rwProbZ4_eq_zero_of_notMem 1 ?_
      rw [mem_siteCube_iff, not_le]
      have hge : 2 ≤ (unShiftSiteZ4 (doubleUnitSiteZ4 0) μ 0).natAbs := by
        fin_cases μ <;> first | exact absurd rfl hμ | decide
      exact lt_of_lt_of_le (by decide : 1 < 2)
        (le_trans hge (Finset.le_sup (f := fun j : Fin 4 => (unShiftSiteZ4 (doubleUnitSiteZ4 0) μ j).natAbs)
          (Finset.mem_univ 0)))
    have hu0 : unShiftSiteZ4 (doubleUnitSiteZ4 0) 0 = unitSiteZ4 0 :=
      unShiftSiteZ4_shiftSiteZ4 (unitSiteZ4 0) 0
    rw [Finset.sum_eq_single 0
      (fun μ _ hμ => by rw [hs_out μ, hu_out μ hμ, add_zero])
      (fun h => absurd (Finset.mem_univ 0) h)]
    rw [hs_out 0, zero_add, hu0, hp1_u_pos 0]
    norm_num
  have hrange3 : (∑ n ∈ Finset.range 3,
      (rwProbZ4 n originSiteZ4 - rwProbZ4 n (doubleUnitSiteZ4 0))) = 71 / 64 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hp0_0, hp0_2, hp1_0, hp1_2, hp2_0, hp2_2]
    norm_num
  rw [hrange3] at hle3
  have hrel := greenZ4_origin_sub_doubleUnit
  have h01 := greenZ4_origin_sub_unit 0
  linarith

theorem contactTZ4_ge_83_div_800 : 83 / 800 ≤ contactTZ4 :=
  le_trans (by norm_num : (83 / 800 : ℝ) ≤ 109 / 1024) contactTZ4_ge_109_div_1024

/-- Two-moment upper bound `contactTZ4 ≤ 7 / 64` via the even-parity nonnegativity of
`Q_n = P_n(0) + (1/2) P_n(2 e_0) + (1/2) P_n(2 e_1) - P_n(e_0 + e_1) - P_n(e_0 - e_1)
     = avg4 (φ(k)^n (cos k_0 - cos k_1)^2) ≥ 0` and `Q_0 = 1`. -/
theorem contactTZ4_le_seven_div_64 : contactTZ4 ≤ 7 / 64 := by
  let z20 : SiteZ4 := doubleUnitSiteZ4 0
  let z02 : SiteZ4 := doubleUnitSiteZ4 1
  let z11 : SiteZ4 := diagSiteZ4 0 1
  let z1m1 : SiteZ4 := unShiftSiteZ4 (unitSiteZ4 0) 1
  let Q (n : ℕ) : ℝ :=
    rwProbZ4 n originSiteZ4 + (1 / 2) * rwProbZ4 n z20 + (1 / 2) * rwProbZ4 n z02 -
      rwProbZ4 n z11 - rwProbZ4 n z1m1
  have hQ_nn : ∀ n : ℕ, 0 ≤ Q n := by
    intro n
    by_cases hev : (n : ℤ) % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
      dsimp [Q]
      rw [rwProbZ4_eq_avg4 (2 * m) originSiteZ4, rwProbZ4_eq_avg4 (2 * m) z20,
          rwProbZ4_eq_avg4 (2 * m) z02, rwProbZ4_eq_avg4 (2 * m) z11,
          rwProbZ4_eq_avg4 (2 * m) z1m1]
      have hc0 : Continuous (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k)) :=
        (continuous_rwSymbolZ4.pow _).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
      have hc20 : Continuous (fun k : Pt4 => (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z20 k))) :=
        continuous_const.mul ((continuous_rwSymbolZ4.pow _).mul (Real.continuous_cos.comp (continuous_dotZ4 _)))
      have hc02 : Continuous (fun k : Pt4 => (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z02 k))) :=
        continuous_const.mul ((continuous_rwSymbolZ4.pow _).mul (Real.continuous_cos.comp (continuous_dotZ4 _)))
      have hc11 : Continuous (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z11 k)) :=
        (continuous_rwSymbolZ4.pow _).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
      have hc1m1 : Continuous (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z1m1 k)) :=
        (continuous_rwSymbolZ4.pow _).mul (Real.continuous_cos.comp (continuous_dotZ4 _))
      rw [← avg4_const_mul (1 / 2), ← avg4_const_mul (1 / 2)]
      have hlin : avg4 (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k)) +
          avg4 (fun k : Pt4 => (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z20 k))) +
          avg4 (fun k : Pt4 => (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z02 k))) -
          avg4 (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z11 k)) -
          avg4 (fun k : Pt4 => rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z1m1 k)) =
          avg4 (fun k : Pt4 =>
            rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k) +
            (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z20 k)) +
            (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z02 k)) -
            rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z11 k) -
            rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z1m1 k)) := by
        have a1 := avg4_add hc0 hc20
        have a2 := avg4_add (show Continuous (fun k =>
          rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k) +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z20 k))) from hc0.add hc20) hc02
        have a3 := avg4_sub (show Continuous (fun k =>
          rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k) +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z20 k)) +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z02 k))) from (hc0.add hc20).add hc02) hc11
        have a4 := avg4_sub (show Continuous (fun k =>
          rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 originSiteZ4 k) +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z20 k)) +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z02 k)) -
          rwSymbolZ4 k ^ (2 * m) * Real.cos (dotZ4 z11 k)) from ((hc0.add hc20).add hc02).sub hc11) hc1m1
        linarith
      rw [hlin]
      refine avg4_nonneg fun k => ?_
      have hd0 : dotZ4 originSiteZ4 k = 0 := by unfold dotZ4 originSiteZ4; simp
      have hd20 : dotZ4 z20 k = 2 * k 0 := by
        unfold dotZ4; simp only [Fin.sum_univ_four]
        have : z20 0 = 2 ∧ z20 1 = 0 ∧ z20 2 = 0 ∧ z20 3 = 0 := by decide
        rcases this with ⟨e0, e1, e2, e3⟩; rw [e0, e1, e2, e3]; push_cast; ring
      have hd02 : dotZ4 z02 k = 2 * k 1 := by
        unfold dotZ4; simp only [Fin.sum_univ_four]
        have : z02 0 = 0 ∧ z02 1 = 2 ∧ z02 2 = 0 ∧ z02 3 = 0 := by decide
        rcases this with ⟨e0, e1, e2, e3⟩; rw [e0, e1, e2, e3]; push_cast; ring
      have hd11 : dotZ4 z11 k = k 0 + k 1 := by
        unfold dotZ4; simp only [Fin.sum_univ_four]
        have : z11 0 = 1 ∧ z11 1 = 1 ∧ z11 2 = 0 ∧ z11 3 = 0 := by decide
        rcases this with ⟨e0, e1, e2, e3⟩; rw [e0, e1, e2, e3]; push_cast; ring
      have hd1m1 : dotZ4 z1m1 k = k 0 - k 1 := by
        unfold dotZ4; simp only [Fin.sum_univ_four]
        have : z1m1 0 = 1 ∧ z1m1 1 = -1 ∧ z1m1 2 = 0 ∧ z1m1 3 = 0 := by decide
        rcases this with ⟨e0, e1, e2, e3⟩; rw [e0, e1, e2, e3]; push_cast; ring
      rw [hd0, hd20, hd02, hd11, hd1m1, Real.cos_zero,
          Real.cos_two_mul (k 0), Real.cos_two_mul (k 1),
          Real.cos_add (k 0) (k 1), Real.cos_sub (k 0) (k 1)]
      have htrig : rwSymbolZ4 k ^ (2 * m) * 1 +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * (2 * Real.cos (k 0) ^ 2 - 1)) +
          (1 / 2 : ℝ) * (rwSymbolZ4 k ^ (2 * m) * (2 * Real.cos (k 1) ^ 2 - 1)) -
          rwSymbolZ4 k ^ (2 * m) * (Real.cos (k 0) * Real.cos (k 1) - Real.sin (k 0) * Real.sin (k 1)) -
          rwSymbolZ4 k ^ (2 * m) * (Real.cos (k 0) * Real.cos (k 1) + Real.sin (k 0) * Real.sin (k 1)) =
          rwSymbolZ4 k ^ (2 * m) * (Real.cos (k 0) - Real.cos (k 1)) ^ 2 := by ring
      rw [htrig]
      have hpow_nn : 0 ≤ rwSymbolZ4 k ^ (2 * m) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      exact mul_nonneg hpow_nn (sq_nonneg _)
    · dsimp [Q]
      have h0 : rwProbZ4 n originSiteZ4 = 0 :=
        rwProbZ4_eq_zero_of_parity n originSiteZ4 (by simp [originSiteZ4]; omega)
      have h20 : rwProbZ4 n z20 = 0 :=
        rwProbZ4_eq_zero_of_parity n z20 (by
          have : (z20 0 + z20 1 + z20 2 + z20 3) = 2 := by decide
          rw [this]; omega)
      have h02 : rwProbZ4 n z02 = 0 :=
        rwProbZ4_eq_zero_of_parity n z02 (by
          have : (z02 0 + z02 1 + z02 2 + z02 3) = 2 := by decide
          rw [this]; omega)
      have h11 : rwProbZ4 n z11 = 0 :=
        rwProbZ4_eq_zero_of_parity n z11 (by
          have : (z11 0 + z11 1 + z11 2 + z11 3) = 2 := by decide
          rw [this]; omega)
      have h1m1 : rwProbZ4 n z1m1 = 0 :=
        rwProbZ4_eq_zero_of_parity n z1m1 (by
          have : (z1m1 0 + z1m1 1 + z1m1 2 + z1m1 3) = 0 := by decide
          rw [this]; omega)
      rw [h0, h20, h02, h11, h1m1]; norm_num
  have hQ_sum : Summable Q :=
    ((((summable_rwProbZ4_time originSiteZ4).add
      ((summable_rwProbZ4_time z20).mul_left (1 / 2))).add
      ((summable_rwProbZ4_time z02).mul_left (1 / 2))).sub
      (summable_rwProbZ4_time z11)).sub (summable_rwProbZ4_time z1m1)
  have hQ0 : Q 0 = 1 := by
    dsimp [Q]
    have hne20 : z20 ≠ originSiteZ4 := by decide
    have hne02 : z02 ≠ originSiteZ4 := by decide
    have hne11 : z11 ≠ originSiteZ4 := by decide
    have hne1m1 : z1m1 ≠ originSiteZ4 := by decide
    simp [rwProbZ4, hne20, hne02, hne11, hne1m1]
  have h1_le : (1 : ℝ) ≤ ∑' n : ℕ, Q n := by
    have h := hQ_sum.sum_le_tsum ({0} : Finset ℕ) (fun n _ => hQ_nn n)
    simpa [hQ0] using h
  have htsum_Q : (∑' n : ℕ, Q n) =
      8 * (greenZ4 originSiteZ4 + (1 / 2) * greenZ4 z20 + (1 / 2) * greenZ4 z02 -
        greenZ4 z11 - greenZ4 z1m1) := by
    dsimp [Q]
    have s0 := summable_rwProbZ4_time originSiteZ4
    have s20 := (summable_rwProbZ4_time z20).mul_left (1 / 2 : ℝ)
    have s02 := (summable_rwProbZ4_time z02).mul_left (1 / 2 : ℝ)
    have s11 := summable_rwProbZ4_time z11
    have s1m1 := summable_rwProbZ4_time z1m1
    rw [Summable.tsum_sub (((s0.add s20).add s02).sub s11) s1m1,
        Summable.tsum_sub ((s0.add s20).add s02) s11,
        Summable.tsum_add (s0.add s20) s02,
        Summable.tsum_add s0 s20,
        tsum_mul_left, tsum_mul_left]
    unfold greenZ4
    ring
  have hg02 : greenZ4 z02 = greenZ4 z20 := (greenZ4_doubleUnit_eq 1).1
  have hg1m1 : greenZ4 z1m1 = greenZ4 z11 :=
    greenZ4_two_ones_eq (μ := 0) (ν := 1) (by decide) (by decide) (by decide)
      (fun κ h0 h1 => by fin_cases κ <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl)
  rw [htsum_Q, hg02, hg1m1] at h1_le
  have hrel := greenZ4_origin_sub_doubleUnit
  have h01 := greenZ4_origin_sub_unit 0
  dsimp [z20, z11] at h1_le
  unfold contactTZ4 at hrel ⊢
  linarith

theorem contactTZ4_bounds : 83 / 800 ≤ contactTZ4 ∧ contactTZ4 ≤ 7 / 64 :=
  ⟨contactTZ4_ge_83_div_800, contactTZ4_le_seven_div_64⟩

theorem contactSZ4_bounds : 1 / 16 ≤ contactSZ4 ∧ contactSZ4 ≤ 17 / 200 := by
  unfold contactSZ4
  have h := contactTZ4_bounds
  constructor <;> linarith

/-- Elementary basis 2-cochain `δ_q` on `PlaquetteZ4`. -/
def singlePlaq2 (q : PlaquetteZ4) : PlaquetteZ4 → ℝ :=
  fun p => if p = q then 1 else 0

/-- Oriented boundary incidence sign `∈ {-1, 0, 1}` of edge `e` in plaquette `p`. -/
def plaqIncSignZ4 (p : PlaquetteZ4) (e : LinkZ4) : ℝ :=
  d1Z4 (singleLink1 e) p

/-- Massless Green potential `(G * δ_q)(p)` of an elementary plaquette `q`. -/
noncomputable def greenSinglePlaqZ4 (q : PlaquetteZ4) : PlaquetteZ4 → ℝ :=
  fun p => if p.1.2 = q.1.2 then greenZ4 (subSiteZ4 p.1.1 q.1.1) else 0

/-- Explicit finite-sum coexact Hodge projector matrix
`P(p, q) = δ_{p, q} - (d₁ d₁* G δ_q)(p) = (d₂* d₂ G δ_q)(p)` on `PlaquetteZ4`. -/
noncomputable def projPlaqZ4 (p q : PlaquetteZ4) : ℝ :=
  singlePlaq2 q p - d1Z4 (d1StarZ4 (greenSinglePlaqZ4 q)) p

theorem laplacianPlaqZ4_greenSinglePlaqZ4 (q p : PlaquetteZ4) :
    laplacianPlaqZ4 (greenSinglePlaqZ4 q) p = singlePlaq2 q p := by
  rcases p with ⟨⟨x, μ₁, ν₁⟩, h₁⟩
  rcases q with ⟨⟨y, μ₂, ν₂⟩, h₂⟩
  unfold laplacianPlaqZ4 greenSinglePlaqZ4 singlePlaq2
  dsimp only
  by_cases hplane : (μ₁, ν₁) = (μ₂, ν₂)
  · rcases Prod.mk.inj hplane with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    simp_rw [subSiteZ4_shift_left, subSiteZ4_unShift_left]
    have hpde := greenZ4_pde (subSiteZ4 x y)
    unfold laplacianSiteZ4 at hpde
    rw [hpde]
    have heq : (subSiteZ4 x y = originSiteZ4) ↔
        (⟨(x, μ₁, ν₁), h₁⟩ : PlaquetteZ4) = ⟨(y, μ₁, ν₁), h₂⟩ := by
      constructor
      · intro hz
        have hxy : x = y := by
          ext κ; have hc := congrFun hz κ; change x κ - y κ = 0 at hc; omega
        subst hxy; rfl
      · intro hpq
        have hxy : x = y := (Prod.mk.inj (Subtype.mk.inj hpq)).1
        subst hxy; ext κ; change x κ - x κ = 0; omega
    exact if_congr heq rfl rfl
  · simp only [hplane, ↓reduceIte, add_zero, sub_zero, Finset.sum_const_zero]
    have hne : (⟨(x, μ₁, ν₁), h₁⟩ : PlaquetteZ4) ≠ ⟨(y, μ₂, ν₂), h₂⟩ := by
      intro h; exact hplane (Prod.mk.inj (Subtype.mk.inj h)).2
    simp [hne]

/-- Coexact representation `projPlaqZ4 p q = d2StarZ4 (d2Z4 (greenSinglePlaqZ4 q)) p`. -/
theorem projPlaqZ4_eq_d2Star_d2 (p q : PlaquetteZ4) :
    projPlaqZ4 p q = d2StarZ4 (d2Z4 (greenSinglePlaqZ4 q)) p := by
  unfold projPlaqZ4
  have hhw := hodge_weitzenbock_plaqZ4 (greenSinglePlaqZ4 q) p
  rw [laplacianPlaqZ4_greenSinglePlaqZ4] at hhw
  linarith

theorem d1StarZ4_projPlaqZ4_col (q : PlaquetteZ4) (e : LinkZ4) :
    d1StarZ4 (fun p => projPlaqZ4 p q) e = 0 := by
  have heq : (fun p => projPlaqZ4 p q) = d2StarZ4 (d2Z4 (greenSinglePlaqZ4 q)) :=
    funext fun p => projPlaqZ4_eq_d2Star_d2 p q
  rw [heq]
  exact d1StarZ4_d2StarZ4 _ e

theorem d2Z4_projPlaqZ4_col (q : PlaquetteZ4) (c : Cube3Z4) :
    d2Z4 (fun p => projPlaqZ4 p q) c = d2Z4 (singlePlaq2 q) c := by
  have hd1 := d2Z4_d1Z4 (d1StarZ4 (greenSinglePlaqZ4 q)) c
  unfold projPlaqZ4
  rw [d2Z4_eq_faces] at hd1 ⊢
  rw [d2Z4_eq_faces (singlePlaq2 q)]
  linarith

theorem d2Z4_sub_projPlaqZ4_col (q : PlaquetteZ4) (c : Cube3Z4) :
    d2Z4 (fun p => singlePlaq2 q p - projPlaqZ4 p q) c = 0 := by
  have heq : (fun p => singlePlaq2 q p - projPlaqZ4 p q) =
      d1Z4 (d1StarZ4 (greenSinglePlaqZ4 q)) := by
    funext p; unfold projPlaqZ4; ring
  rw [heq]
  exact d2Z4_d1Z4 _ c

/-- Explicit formula for `d1StarZ4 (greenSinglePlaqZ4 q)` on every link `(y, α)`. -/
theorem d1StarZ4_greenSinglePlaqZ4_eq (q : PlaquetteZ4) (y : SiteZ4) (α : Fin 4) :
    d1StarZ4 (greenSinglePlaqZ4 q) (y, α) =
      if α = q.1.2.1 then
        greenZ4 (subSiteZ4 y q.1.1) - greenZ4 (unShiftSiteZ4 (subSiteZ4 y q.1.1) q.1.2.2)
      else if α = q.1.2.2 then
        -(greenZ4 (subSiteZ4 y q.1.1) - greenZ4 (unShiftSiteZ4 (subSiteZ4 y q.1.1) q.1.2.1))
      else 0 := by
  rcases q with ⟨⟨x₂, μ₂, ν₂⟩, h₂⟩
  unfold d1StarZ4
  dsimp only
  by_cases hα1 : α = μ₂
  · subst hα1
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ν₂
      (fun β _ hβ => by
        rcases lt_trichotomy α β with hlt | rfl | hgt
        · rw [extPlaqZ4_of_lt _ _ hlt, extPlaqZ4_of_lt _ _ hlt]
          have hne : (α, β) ≠ (α, ν₂) := fun h => hβ (Prod.mk.inj h).2
          simp [greenSinglePlaqZ4, hne]
        · simp [extPlaqZ4_self]
        · rw [extPlaqZ4_swap _ _ β α, extPlaqZ4_swap _ _ β α,
              extPlaqZ4_of_lt _ _ hgt, extPlaqZ4_of_lt _ _ hgt]
          have hne : (β, α) ≠ (α, ν₂) := fun h => ne_of_lt hgt (Prod.mk.inj h).1
          simp [greenSinglePlaqZ4, hne])
      (fun h => absurd (Finset.mem_univ ν₂) h)]
    rw [extPlaqZ4_of_lt _ _ h₂, extPlaqZ4_of_lt _ _ h₂]
    simp [greenSinglePlaqZ4, subSiteZ4_unShift_left]
  · simp only [hα1, ↓reduceIte]
    by_cases hα2 : α = ν₂
    · subst hα2
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single μ₂
        (fun β _ hβ => by
          rcases lt_trichotomy α β with hlt | rfl | hgt
          · rw [extPlaqZ4_of_lt _ _ hlt, extPlaqZ4_of_lt _ _ hlt]
            have hne : (α, β) ≠ (μ₂, α) := fun h => ne_of_lt h₂ (Prod.mk.inj h).1.symm
            simp [greenSinglePlaqZ4, hne]
          · simp [extPlaqZ4_self]
          · rw [extPlaqZ4_swap _ _ β α, extPlaqZ4_swap _ _ β α,
                extPlaqZ4_of_lt _ _ hgt, extPlaqZ4_of_lt _ _ hgt]
            have hne : (β, α) ≠ (μ₂, α) := fun h => hβ (Prod.mk.inj h).1
            simp [greenSinglePlaqZ4, hne])
        (fun h => absurd (Finset.mem_univ μ₂) h)]
      rw [extPlaqZ4_swap _ _ μ₂ α, extPlaqZ4_swap _ _ μ₂ α,
          extPlaqZ4_of_lt _ _ h₂, extPlaqZ4_of_lt _ _ h₂]
      simp [greenSinglePlaqZ4, subSiteZ4_unShift_left]; ring
    · simp only [hα2, ↓reduceIte]
      refine Finset.sum_eq_zero fun β _ => ?_
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · rw [extPlaqZ4_of_lt _ _ hlt, extPlaqZ4_of_lt _ _ hlt]
        have hne : (α, β) ≠ (μ₂, ν₂) := fun h => hα1 (Prod.mk.inj h).1
        simp [greenSinglePlaqZ4, hne]
      · simp [extPlaqZ4_self]
      · rw [extPlaqZ4_swap _ _ β α, extPlaqZ4_swap _ _ β α,
            extPlaqZ4_of_lt _ _ hgt, extPlaqZ4_of_lt _ _ hgt]
        have hne : (β, α) ≠ (μ₂, ν₂) := fun h => hα2 (Prod.mk.inj h).2
        simp [greenSinglePlaqZ4, hne]

/-- Explicit parallel-plane formula (`p.1.2 = q.1.2 = (μ, ν)`, `z = p.1.1 - q.1.1`):
`projPlaqZ4 p q = δ_{z, 0} - (2 G(z) - G(z + e_μ) - G(z - e_μ)) - (2 G(z) - G(z + e_ν) - G(z - e_ν))`. -/
theorem projPlaqZ4_parallel_eq {p q : PlaquetteZ4} (hpar : p.1.2 = q.1.2) :
    projPlaqZ4 p q =
      (if subSiteZ4 p.1.1 q.1.1 = originSiteZ4 then 1 else 0) -
        (2 * greenZ4 (subSiteZ4 p.1.1 q.1.1) -
          greenZ4 (shiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) p.1.2.1) -
          greenZ4 (unShiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) p.1.2.1)) -
        (2 * greenZ4 (subSiteZ4 p.1.1 q.1.1) -
          greenZ4 (shiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) p.1.2.2) -
          greenZ4 (unShiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) p.1.2.2)) := by
  rcases p with ⟨⟨x₁, μ, ν⟩, h₁⟩
  rcases q with ⟨⟨x₂, μ₂, ν₂⟩, h₂⟩
  dsimp only at hpar ⊢
  rcases Prod.mk.inj hpar with ⟨rfl, rfl⟩
  have hne_μν : μ ≠ ν := ne_of_lt h₁
  unfold projPlaqZ4 d1Z4
  dsimp only
  simp only [d1StarZ4_greenSinglePlaqZ4_eq, ↓reduceIte, hne_μν.symm,
    subSiteZ4_shift_left]
  have hun1 : unShiftSiteZ4 (shiftSiteZ4 (subSiteZ4 x₁ x₂) μ) μ = subSiteZ4 x₁ x₂ :=
    unShiftSiteZ4_shiftSiteZ4 _ _
  have hun2 : unShiftSiteZ4 (shiftSiteZ4 (subSiteZ4 x₁ x₂) ν) ν = subSiteZ4 x₁ x₂ :=
    unShiftSiteZ4_shiftSiteZ4 _ _
  rw [hun1, hun2]
  have hite : singlePlaq2 ⟨(x₂, μ, ν), h₂⟩ ⟨(x₁, μ, ν), h₁⟩ =
      if subSiteZ4 x₁ x₂ = originSiteZ4 then 1 else 0 := by
    unfold singlePlaq2
    have heq : ((⟨(x₁, μ, ν), h₁⟩ : PlaquetteZ4) = ⟨(x₂, μ, ν), h₂⟩) ↔
        subSiteZ4 x₁ x₂ = originSiteZ4 := by
      constructor
      · intro h
        have hx : x₁ = x₂ := (Prod.mk.inj (Subtype.mk.inj h)).1
        subst hx; ext κ; change x₁ κ - x₁ κ = 0; omega
      · intro hz
        have hx : x₁ = x₂ := by
          ext κ; have hc := congrFun hz κ; change x₁ κ - x₂ κ = 0 at hc; omega
        subst hx; rfl
    exact if_congr heq rfl rfl
  rw [hite]; ring

/-- Diagonal value of the coexact projector: `projPlaqZ4 p p = 1 / 2` for every plaquette `p`. -/
theorem projPlaqZ4_self (p : PlaquetteZ4) : projPlaqZ4 p p = 1 / 2 := by
  rw [projPlaqZ4_parallel_eq rfl]
  have hz0 : subSiteZ4 p.1.1 p.1.1 = originSiteZ4 := by
    ext κ; change p.1.1 κ - p.1.1 κ = 0; omega
  rw [hz0]
  simp only [↓reduceIte]
  have hsh : ∀ α : Fin 4, shiftSiteZ4 originSiteZ4 α = unitSiteZ4 α := fun _ => rfl
  rw [hsh, hsh,
      (greenZ4_unit_eq p.1.2.1).1, (greenZ4_unit_eq p.1.2.1).2,
      (greenZ4_unit_eq p.1.2.2).1, (greenZ4_unit_eq p.1.2.2).2]
  have h01 := greenZ4_origin_sub_unit 0
  linarith

/-- Complementary planes give `projPlaqZ4 p q = 0` identically. -/
theorem projPlaqZ4_complementary_eq_zero {p q : PlaquetteZ4}
    (h11 : p.1.2.1 ≠ q.1.2.1) (h12 : p.1.2.1 ≠ q.1.2.2)
    (h21 : p.1.2.2 ≠ q.1.2.1) (h22 : p.1.2.2 ≠ q.1.2.2) :
    projPlaqZ4 p q = 0 := by
  rcases p with ⟨⟨x₁, μ₁, ν₁⟩, h₁⟩
  rcases q with ⟨⟨x₂, μ₂, ν₂⟩, h₂⟩
  dsimp only at h11 h12 h21 h22
  have hpq : (⟨(x₁, μ₁, ν₁), h₁⟩ : PlaquetteZ4) ≠ ⟨(x₂, μ₂, ν₂), h₂⟩ := by
    intro h; exact h11 (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj h)).2).1
  unfold projPlaqZ4 singlePlaq2 d1Z4
  simp only [hpq, ↓reduceIte, d1StarZ4_greenSinglePlaqZ4_eq, h11, h12, h21, h22]
  norm_num

/-- `singlePlaq2 q` belongs to `ℓ²(P(ℤ⁴))` with `∑' p, singlePlaq2 q p ^ 2 = 1`. -/
theorem summable_sq_singlePlaq2 (q : PlaquetteZ4) :
    Summable (fun p : PlaquetteZ4 => singlePlaq2 q p ^ 2) :=
  summable_of_ne_finset_zero (s := {q}) fun p hp => by
    have hne : p ≠ q := fun h => hp (Finset.mem_singleton.mpr h)
    simp [singlePlaq2, hne]

theorem tsum_sq_singlePlaq2 (q : PlaquetteZ4) :
    (∑' p : PlaquetteZ4, singlePlaq2 q p ^ 2) = 1 := by
  rw [tsum_eq_single q fun p hp => by simp [singlePlaq2, hp]]
  simp [singlePlaq2]

private theorem convGreenEpsPlaqZ4_singlePlaq2_eq (ε : ℝ) (q p : PlaquetteZ4) :
    convGreenEpsPlaqZ4 ε (singlePlaq2 q) p =
      if p.1.2 = q.1.2 then greenEpsZ4 ε (subSiteZ4 p.1.1 q.1.1) else 0 := by
  rcases p with ⟨⟨x, μ₁, ν₁⟩, h₁⟩
  rcases q with ⟨⟨y, μ₂, ν₂⟩, h₂⟩
  unfold convGreenEpsPlaqZ4 convGreenEpsSiteZ4 singlePlaq2
  dsimp only
  by_cases hplane : (μ₁, ν₁) = (μ₂, ν₂)
  · rcases Prod.mk.inj hplane with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    rw [tsum_eq_single (subSiteZ4 x y)]
    · have hsub : subSiteZ4 x (subSiteZ4 x y) = y := by
        ext κ; change x κ - (x κ - y κ) = y κ; omega
      simp [hsub]
    · intro z hz
      have hne : (⟨(subSiteZ4 x z, μ₁, ν₁), h₁⟩ : PlaquetteZ4) ≠ ⟨(y, μ₁, ν₁), h₂⟩ := by
        intro heq
        have hxy : subSiteZ4 x z = y := (Prod.mk.inj (Subtype.mk.inj heq)).1
        apply hz; ext κ; have hc := congrFun hxy κ; change x κ - z κ = y κ at hc
        change z κ = x κ - y κ; omega
      simp [hne]
  · simp only [hplane, ↓reduceIte]
    have hzero : ∀ z : SiteZ4,
        greenEpsZ4 ε z *
          (if (⟨(subSiteZ4 x z, μ₁, ν₁), h₁⟩ : PlaquetteZ4) = ⟨(y, μ₂, ν₂), h₂⟩ then 1 else 0) = 0 := by
      intro z
      have hne : (⟨(subSiteZ4 x z, μ₁, ν₁), h₁⟩ : PlaquetteZ4) ≠ ⟨(y, μ₂, ν₂), h₂⟩ :=
        fun h => hplane (Prod.mk.inj (Subtype.mk.inj h)).2
      simp [hne]
    simp_rw [hzero, tsum_zero]

private theorem tendsto_convGreenEpsPlaqZ4_singlePlaq2 (q p : PlaquetteZ4) :
    Tendsto (fun ε : ℝ => convGreenEpsPlaqZ4 ε (singlePlaq2 q) p)
      (𝓝[>] 0) (𝓝 (greenSinglePlaqZ4 q p)) := by
  simp_rw [convGreenEpsPlaqZ4_singlePlaq2_eq]
  unfold greenSinglePlaqZ4
  by_cases hplane : p.1.2 = q.1.2
  · simp only [hplane, ↓reduceIte]
    exact tendsto_greenEpsZ4_nhdsWithin_zero _
  · simp only [hplane, ↓reduceIte]
    exact tendsto_const_nhds

private theorem tendsto_d1StarZ4_of_pointwise {f : ℝ → PlaquetteZ4 → ℝ} {g : PlaquetteZ4 → ℝ}
    (hf : ∀ p : PlaquetteZ4, Tendsto (fun ε => f ε p) (𝓝[>] 0) (𝓝 (g p))) (e : LinkZ4) :
    Tendsto (fun ε : ℝ => d1StarZ4 (f ε) e) (𝓝[>] 0) (𝓝 (d1StarZ4 g e)) := by
  rcases e with ⟨y, α⟩
  unfold d1StarZ4; dsimp only
  refine tendsto_finsetSum Finset.univ fun β _ => ?_
  have h1 : ∀ z : SiteZ4, Tendsto (fun ε => extPlaqZ4 (f ε) z α β) (𝓝[>] 0) (𝓝 (extPlaqZ4 g z α β)) := by
    intro z
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · simp_rw [extPlaqZ4_of_lt _ _ hlt]; exact hf _
    · simp_rw [extPlaqZ4_self]; exact tendsto_const_nhds
    · simp_rw [extPlaqZ4_swap _ _ β α, extPlaqZ4_of_lt _ _ hgt]; exact (hf _).neg
  exact (h1 y).sub (h1 (unShiftSiteZ4 y β))

private theorem tendsto_d1Z4_d1StarZ4_convGreenEps (q p : PlaquetteZ4) :
    Tendsto (fun ε : ℝ => d1Z4 (d1StarZ4 (convGreenEpsPlaqZ4 ε (singlePlaq2 q))) p)
      (𝓝[>] 0) (𝓝 (singlePlaq2 q p - projPlaqZ4 p q)) := by
  have heq : singlePlaq2 q p - projPlaqZ4 p q = d1Z4 (d1StarZ4 (greenSinglePlaqZ4 q)) p := by
    unfold projPlaqZ4; ring
  rw [heq]
  rcases p with ⟨⟨x, μ, ν⟩, h⟩
  unfold d1Z4; dsimp only
  have hl := fun e => tendsto_d1StarZ4_of_pointwise (tendsto_convGreenEpsPlaqZ4_singlePlaq2 q) e
  exact (((hl (x, μ)).add (hl (shiftSiteZ4 x μ, ν))).sub (hl (shiftSiteZ4 x ν, μ))).sub (hl (x, ν))

/-- Finite-column Bessel bound off the diagonal: `∑ p ∈ F.erase q, projPlaqZ4 p q ^ 2 ≤ 1 / 4`,
and full finite-column Bessel bound `∑ p ∈ F, projPlaqZ4 p q ^ 2 ≤ 1 / 2`. -/
theorem finset_sum_sq_projPlaqZ4_erase_le_quarter (q : PlaquetteZ4) (F : Finset PlaquetteZ4) :
    (∑ p ∈ F.erase q, projPlaqZ4 p q ^ 2) ≤ 1 / 4 := by
  let G : Finset PlaquetteZ4 := insert q (F.erase q)
  -- At every `ε > 0`, `w_ε = singlePlaq2 q - ε u_ε` splits `ℓ²`-orthogonally into `e_ε + c_ε`:
  have hG_le_one : (∑ p ∈ G, ((singlePlaq2 q p - projPlaqZ4 p q) ^ 2 + projPlaqZ4 p q ^ 2)) ≤ 1 := by
    have hδ_l2 := summable_sq_singlePlaq2 q
    let u (ε : ℝ) := convGreenEpsPlaqZ4 ε (singlePlaq2 q)
    let e (ε : ℝ) := d1Z4 (d1StarZ4 (u ε))
    let c (ε : ℝ) (p : PlaquetteZ4) := singlePlaq2 q p - ε * u ε p - e ε p
    have hlim_lhs : Tendsto
        (fun ε : ℝ => ∑ p ∈ G, (e ε p ^ 2 + c ε p ^ 2))
        (𝓝[>] 0)
        (𝓝 (∑ p ∈ G, ((singlePlaq2 q p - projPlaqZ4 p q) ^ 2 + projPlaqZ4 p q ^ 2))) := by
      refine tendsto_finsetSum G fun p _ => ?_
      have he_lim : Tendsto (fun ε => e ε p) (𝓝[>] 0) (𝓝 (singlePlaq2 q p - projPlaqZ4 p q)) :=
        tendsto_d1Z4_d1StarZ4_convGreenEps q p
      have heu_lim : Tendsto (fun ε : ℝ => ε * u ε p) (𝓝[>] 0) (𝓝 0) := by
        have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using hid.mul (tendsto_convGreenEpsPlaqZ4_singlePlaq2 q p)
      have hc_lim : Tendsto (fun ε => c ε p) (𝓝[>] 0) (𝓝 (projPlaqZ4 p q)) := by
        have htarget : singlePlaq2 q p - 0 - (singlePlaq2 q p - projPlaqZ4 p q) = projPlaqZ4 p q := by
          ring
        rw [← htarget]
        exact ((tendsto_const_nhds.sub heu_lim).sub he_lim)
      exact (he_lim.pow 2).add (hc_lim.pow 2)
    have hlim_rhs : Tendsto
        (fun ε : ℝ => 1 + 2 * Real.sqrt (∑' p : PlaquetteZ4, (ε * u ε p) ^ 2) +
          ∑' p : PlaquetteZ4, (ε * u ε p) ^ 2)
        (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun ε : ℝ => ∑' p : PlaquetteZ4, (ε * u ε p) ^ 2) (𝓝[>] 0) (𝓝 0) :=
        tendsto_tsum_sq_eps_convGreenEpsPlaqZ4_zero hδ_l2
      have hsq0 : Tendsto (fun ε : ℝ => Real.sqrt (∑' p : PlaquetteZ4, (ε * u ε p) ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp h0
        rw [Real.sqrt_zero] at hcomp
        exact hcomp
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hsq0.const_mul 2)).add h0
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    have hε0 : 0 < ε := hε
    have hu_l2 : Summable (fun p => u ε p ^ 2) := summable_sq_convGreenEpsPlaqZ4 hε0 hδ_l2
    have heu_l2 : Summable (fun p => (ε * u ε p) ^ 2) := by
      simp_rw [mul_pow]; exact hu_l2.mul_left (ε ^ 2)
    have hw_l2 : Summable (fun p => (singlePlaq2 q p - ε * u ε p) ^ 2) :=
      summable_sq_sub hδ_l2 heu_l2
    have he_l2 : Summable (fun p => e ε p ^ 2) :=
      (tsum_d1Z4_mul_eq_l2 (summable_sq_d1StarZ4_of_l2 hu_l2) hδ_l2).1
    have hc_l2 : Summable (fun p => c ε p ^ 2) := summable_sq_sub hw_l2 he_l2
    have hc_eq_d2s : ∀ p : PlaquetteZ4, c ε p = d2StarZ4 (d2Z4 (u ε)) p := fun p => by
      have hpde := convGreenEpsPlaqZ4_pde hε0 hδ_l2 p
      have hhw := hodge_weitzenbock_plaqZ4 (u ε) p
      dsimp [c, e, u] at hpde hhw ⊢
      linarith
    have horth : (∑' p : PlaquetteZ4, e ε p * c ε p) = 0 :=
      tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero he_l2 hc_l2
        (d2Z4_d1Z4 _)
        (fun l => by
          have hfun : c ε = d2StarZ4 (d2Z4 (u ε)) := funext hc_eq_d2s
          rw [hfun]; exact d1StarZ4_d2StarZ4 _ l)
    have hpyth : (∑' p : PlaquetteZ4, (e ε p ^ 2 + c ε p ^ 2)) =
        ∑' p : PlaquetteZ4, (singlePlaq2 q p - ε * u ε p) ^ 2 := by
      have hpt : (fun p : PlaquetteZ4 => (singlePlaq2 q p - ε * u ε p) ^ 2) =
          fun p => (e ε p ^ 2 + c ε p ^ 2) + 2 * (e ε p * c ε p) := by
        funext p; dsimp [c]; ring
      have hprod_sum := (tsum_mul_abs_le_sqrt_tsum_sq he_l2 hc_l2).2.1
      rw [hpt, Summable.tsum_add (he_l2.add hc_l2) (hprod_sum.mul_left 2),
          tsum_mul_left, horth, mul_zero, add_zero]
    have hw_bound : (∑' p : PlaquetteZ4, (singlePlaq2 q p - ε * u ε p) ^ 2) ≤
        1 + 2 * Real.sqrt (∑' p : PlaquetteZ4, (ε * u ε p) ^ 2) +
          ∑' p : PlaquetteZ4, (ε * u ε p) ^ 2 := by
      have hcs := (tsum_mul_abs_le_sqrt_tsum_sq hδ_l2 heu_l2).2
      have hpt : (fun p : PlaquetteZ4 => (singlePlaq2 q p - ε * u ε p) ^ 2) =
          fun p => singlePlaq2 q p ^ 2 - 2 * (singlePlaq2 q p * (ε * u ε p)) + (ε * u ε p) ^ 2 := by
        funext p; ring
      rw [hpt,
          Summable.tsum_add (hδ_l2.sub (hcs.1.mul_left 2)) heu_l2,
          Summable.tsum_sub hδ_l2 (hcs.1.mul_left 2),
          tsum_mul_left, tsum_sq_singlePlaq2 q]
      have habs := hcs.2
      rw [tsum_sq_singlePlaq2 q, Real.sqrt_one, one_mul] at habs
      have hlow := (abs_le.mp habs).1
      linarith
    refine le_trans ((he_l2.add hc_l2).sum_le_tsum G
      (fun p _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
    rwa [hpyth]
  have hnot_in : q ∉ F.erase q := Finset.notMem_erase q F
  rw [Finset.sum_insert hnot_in] at hG_le_one
  have hqq : (singlePlaq2 q q - projPlaqZ4 q q) ^ 2 + projPlaqZ4 q q ^ 2 = 1 / 2 := by
    rw [projPlaqZ4_self q]; simp [singlePlaq2]; norm_num
  have hrest : (∑ p ∈ F.erase q, ((singlePlaq2 q p - projPlaqZ4 p q) ^ 2 + projPlaqZ4 p q ^ 2)) =
      2 * ∑ p ∈ F.erase q, projPlaqZ4 p q ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p ≠ q := (Finset.mem_erase.mp hp).1
    simp [singlePlaq2, hne]; ring
  rw [hqq, hrest] at hG_le_one
  linarith

theorem finset_sum_sq_projPlaqZ4_le_half (q : PlaquetteZ4) (F : Finset PlaquetteZ4) :
    (∑ p ∈ F, projPlaqZ4 p q ^ 2) ≤ 1 / 2 := by
  by_cases hq : q ∈ F
  · rw [← Finset.add_sum_erase F _ hq, projPlaqZ4_self q]
    have h := finset_sum_sq_projPlaqZ4_erase_le_quarter q F
    linarith
  · have her : F.erase q = F := Finset.erase_eq_of_notMem hq
    have h := finset_sum_sq_projPlaqZ4_erase_le_quarter q F
    rw [her] at h
    linarith

theorem summable_sq_projPlaqZ4 (q : PlaquetteZ4) :
    Summable (fun p : PlaquetteZ4 => projPlaqZ4 p q ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (finset_sum_sq_projPlaqZ4_le_half q)

theorem summable_sq_sub_projPlaqZ4 (q : PlaquetteZ4) :
    Summable (fun p : PlaquetteZ4 => (singlePlaq2 q p - projPlaqZ4 p q) ^ 2) :=
  summable_sq_sub (summable_sq_singlePlaq2 q) (summable_sq_projPlaqZ4 q)

/-- Matrix idempotence & symmetry: `∑' r, projPlaqZ4 r p * projPlaqZ4 r q = projPlaqZ4 p q`,
and hence `projPlaqZ4 p q = projPlaqZ4 q p` and `∑' r, projPlaqZ4 r q ^ 2 = 1 / 2`. -/
theorem tsum_projPlaqZ4_mul_projPlaqZ4 (p q : PlaquetteZ4) :
    (∑' r : PlaquetteZ4, projPlaqZ4 r p * projPlaqZ4 r q) = projPlaqZ4 p q := by
  have horth := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
    (summable_sq_sub_projPlaqZ4 p) (summable_sq_projPlaqZ4 q)
    (d2Z4_sub_projPlaqZ4_col p) (d1StarZ4_projPlaqZ4_col q)
  have hs1 := (tsum_mul_abs_le_sqrt_tsum_sq (summable_sq_singlePlaq2 p) (summable_sq_projPlaqZ4 q)).2.1
  have hs2 := (tsum_mul_abs_le_sqrt_tsum_sq (summable_sq_projPlaqZ4 p) (summable_sq_projPlaqZ4 q)).2.1
  have hsub : (fun r : PlaquetteZ4 => (singlePlaq2 p r - projPlaqZ4 r p) * projPlaqZ4 r q) =
      fun r => singlePlaq2 p r * projPlaqZ4 r q - projPlaqZ4 r p * projPlaqZ4 r q := by
    funext r; ring
  rw [hsub, Summable.tsum_sub hs1 hs2] at horth
  have hdelta : (∑' r : PlaquetteZ4, singlePlaq2 p r * projPlaqZ4 r q) = projPlaqZ4 p q := by
    rw [tsum_eq_single p fun r hr => by simp [singlePlaq2, hr]]
    simp [singlePlaq2]
  rw [hdelta] at horth
  -- Swap `p` and `q` to get symmetry first, wait: `horth` gives `projPlaqZ4 p q - ∑' r, P r p * P r q = 0`!
  linarith

theorem projPlaqZ4_symm (p q : PlaquetteZ4) :
    projPlaqZ4 p q = projPlaqZ4 q p := by
  have h1 := tsum_projPlaqZ4_mul_projPlaqZ4 p q
  have h2 := tsum_projPlaqZ4_mul_projPlaqZ4 q p
  have hcomm : (∑' r : PlaquetteZ4, projPlaqZ4 r p * projPlaqZ4 r q) =
      ∑' r : PlaquetteZ4, projPlaqZ4 r q * projPlaqZ4 r p :=
    tsum_congr fun r => mul_comm _ _
  linarith

theorem tsum_sq_projPlaqZ4_eq_half (q : PlaquetteZ4) :
    (∑' r : PlaquetteZ4, projPlaqZ4 r q ^ 2) = 1 / 2 := by
  have h := tsum_projPlaqZ4_mul_projPlaqZ4 q q
  simp_rw [← sq] at h
  rw [h, projPlaqZ4_self]

/-- Full position-space coexact Hodge projection `(P ω)(q) = ∑'_p P(p, q) ω(p)` on `ℓ²(P(ℤ⁴))`. -/
noncomputable def projOperatorPlaqZ4 (ω : PlaquetteZ4 → ℝ) (q : PlaquetteZ4) : ℝ :=
  ∑' p : PlaquetteZ4, projPlaqZ4 p q * ω p

/-- Complementary closed Hodge projection `(Q ω)(q) = ((I - P) ω)(q) = ω(q) - (P ω)(q)`. -/
noncomputable def closedProjOperatorPlaqZ4 (ω : PlaquetteZ4 → ℝ) (q : PlaquetteZ4) : ℝ :=
  ω q - projOperatorPlaqZ4 ω q

theorem summable_projOperatorPlaqZ4_term {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) (q : PlaquetteZ4) :
    Summable (fun p : PlaquetteZ4 => projPlaqZ4 p q * ω p) :=
  (tsum_mul_abs_le_sqrt_tsum_sq (summable_sq_projPlaqZ4 q) hω).2.1

theorem projOperatorPlaqZ4_finset_eq {ω : PlaquetteZ4 → ℝ} (S : Finset PlaquetteZ4)
    (hsupp : ∀ p ∉ S, ω p = 0) (q : PlaquetteZ4) :
    projOperatorPlaqZ4 ω q = ∑ p ∈ S, ω p * projPlaqZ4 q p := by
  unfold projOperatorPlaqZ4
  rw [tsum_eq_sum (s := S) fun p hp => by rw [hsupp p hp, mul_zero]]
  exact Finset.sum_congr rfl fun p _ => by rw [projPlaqZ4_symm p q, mul_comm]

theorem projOperatorPlaqZ4_eq_zero_of_d2Z4_eq_zero {θ : PlaquetteZ4 → ℝ}
    (hθ : Summable (fun p => θ p ^ 2)) (hd2 : ∀ c : Cube3Z4, d2Z4 θ c = 0)
    (q : PlaquetteZ4) :
    projOperatorPlaqZ4 θ q = 0 := by
  unfold projOperatorPlaqZ4
  have hcomm : (fun p : PlaquetteZ4 => projPlaqZ4 p q * θ p) =
      fun p => θ p * projPlaqZ4 p q := funext fun _ => mul_comm _ _
  rw [hcomm]
  exact tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero hθ
    (summable_sq_projPlaqZ4 q) hd2 (d1StarZ4_projPlaqZ4_col q)

theorem projOperatorPlaqZ4_eq_self_of_d1StarZ4_eq_zero {σ : PlaquetteZ4 → ℝ}
    (hσ : Summable (fun p => σ p ^ 2)) (hd1s : ∀ e : LinkZ4, d1StarZ4 σ e = 0)
    (q : PlaquetteZ4) :
    projOperatorPlaqZ4 σ q = σ q := by
  have horth := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
    (summable_sq_sub_projPlaqZ4 q) hσ (d2Z4_sub_projPlaqZ4_col q) hd1s
  have hs1 := (tsum_mul_abs_le_sqrt_tsum_sq (summable_sq_singlePlaq2 q) hσ).2.1
  have hs2 := summable_projOperatorPlaqZ4_term hσ q
  have hsub : (fun p : PlaquetteZ4 => (singlePlaq2 q p - projPlaqZ4 p q) * σ p) =
      fun p => singlePlaq2 q p * σ p - projPlaqZ4 p q * σ p := funext fun _ => by ring
  rw [hsub, Summable.tsum_sub hs1 hs2] at horth
  have hdelta : (∑' p : PlaquetteZ4, singlePlaq2 q p * σ p) = σ q := by
    rw [tsum_eq_single q fun p hp => by simp [singlePlaq2, hp]]
    simp [singlePlaq2]
  rw [hdelta] at horth
  unfold projOperatorPlaqZ4
  linarith

/-- Finite-rank orthogonal contraction: for any finite `F : Finset PlaquetteZ4` and `φ : PlaquetteZ4 → ℝ`,
`∑' p, (∑ q ∈ F, φ q * projPlaqZ4 p q) ^ 2 ≤ ∑ q ∈ F, φ q ^ 2`. -/
theorem tsum_sq_finset_projPlaqZ4_le (F : Finset PlaquetteZ4) (φ : PlaquetteZ4 → ℝ) :
    Summable (fun p : PlaquetteZ4 => (∑ q ∈ F, φ q * projPlaqZ4 p q) ^ 2) ∧
      (∑' p : PlaquetteZ4, (∑ q ∈ F, φ q * projPlaqZ4 p q) ^ 2) ≤ ∑ q ∈ F, φ q ^ 2 := by
  let indF (p : PlaquetteZ4) : ℝ := if p ∈ F then φ p else 0
  let pF (p : PlaquetteZ4) : ℝ := ∑ q ∈ F, φ q * projPlaqZ4 p q
  let eF (p : PlaquetteZ4) : ℝ := ∑ q ∈ F, φ q * (singlePlaq2 q p - projPlaqZ4 p q)
  have hind_eq : ∀ p : PlaquetteZ4, indF p = eF p + pF p := fun p => by
    dsimp [indF, eF, pF]
    rw [← Finset.sum_add_distrib]
    have hsum : (∑ q ∈ F, (φ q * (singlePlaq2 q p - projPlaqZ4 p q) + φ q * projPlaqZ4 p q)) =
        ∑ q ∈ F, φ q * singlePlaq2 q p :=
      Finset.sum_congr rfl fun q _ => by ring
    rw [hsum]
    by_cases hp : p ∈ F
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single p
        (fun q _ hqp => by simp [singlePlaq2, Ne.symm hqp])
        (fun h => absurd hp h)]
      simp [singlePlaq2]
    · simp only [hp, ↓reduceIte]
      exact (Finset.sum_eq_zero fun q hq => by
        have hne : p ≠ q := fun h => hp (h ▸ hq)
        simp [singlePlaq2, hne]).symm
  have hind_l2 : Summable (fun p => indF p ^ 2) :=
    summable_of_ne_finset_zero (s := F) fun p hp => by dsimp [indF]; simp [hp]
  -- Bound `(∑_{q ∈ F} ...)^2 ≤ |F| * ∑_{q ∈ F} (...)^2` for `pF` and `eF`:
  have hpF_l2 : Summable (fun p => pF p ^ 2) := by
    have hdom : Summable (fun p : PlaquetteZ4 =>
        (F.card : ℝ) * ∑ q ∈ F, φ q ^ 2 * projPlaqZ4 p q ^ 2) :=
      (summable_sum fun q _ => (summable_sq_projPlaqZ4 q).mul_left (φ q ^ 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hdom
    dsimp [pF]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun q => φ q * projPlaqZ4 p q)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
    exact hcs
  have heF_l2 : Summable (fun p => eF p ^ 2) := by
    have heq : eF = fun p => indF p - pF p := funext fun p => by rw [hind_eq p]; ring
    rw [heq]; exact summable_sq_sub hind_l2 hpF_l2
  have hd2_eF : ∀ c : Cube3Z4, d2Z4 eF c = 0 := fun c => by
    rw [d2Z4_eq_faces]; dsimp [eF]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hq := d2Z4_sub_projPlaqZ4_col q c
    rw [d2Z4_eq_faces] at hq
    linear_combination φ q * hq
  have hd1s_pF : ∀ e : LinkZ4, d1StarZ4 pF e = 0 := fun ⟨y, α⟩ => by
    unfold d1StarZ4; dsimp only
    have hext : ∀ z β, extPlaqZ4 pF z α β = ∑ q ∈ F, φ q * extPlaqZ4 (fun p => projPlaqZ4 p q) z α β := by
      intro z β
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · simp_rw [extPlaqZ4_of_lt _ _ hlt]; rfl
      · simp [extPlaqZ4_self]
      · simp_rw [extPlaqZ4_swap _ _ β α, extPlaqZ4_of_lt _ _ hgt]
        dsimp [pF]; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hext, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hq := d1StarZ4_projPlaqZ4_col q (y, α)
    unfold d1StarZ4 at hq; dsimp only at hq
    simp_rw [← mul_sub]
    rw [← Finset.mul_sum, hq, mul_zero]
  have horth := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero heF_l2 hpF_l2 hd2_eF hd1s_pF
  have hpyth : (∑' p : PlaquetteZ4, indF p ^ 2) =
      (∑' p : PlaquetteZ4, eF p ^ 2) + ∑' p : PlaquetteZ4, pF p ^ 2 := by
    have hpt : (fun p => indF p ^ 2) = fun p => (eF p ^ 2 + pF p ^ 2) + 2 * (eF p * pF p) := by
      funext p; rw [hind_eq p]; ring
    have hcs := (tsum_mul_abs_le_sqrt_tsum_sq heF_l2 hpF_l2).2.1
    rw [hpt, Summable.tsum_add (heF_l2.add hpF_l2) (hcs.mul_left 2),
        Summable.tsum_add heF_l2 hpF_l2, tsum_mul_left, horth, mul_zero, add_zero]
  have hind_eval : (∑' p : PlaquetteZ4, indF p ^ 2) = ∑ q ∈ F, φ q ^ 2 := by
    rw [tsum_eq_sum (s := F) fun p hp => by dsimp [indF]; simp [hp]]
    exact Finset.sum_congr rfl fun q hq => by dsimp [indF]; simp [hq]
  have he_nn : 0 ≤ ∑' p : PlaquetteZ4, eF p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  exact ⟨hpF_l2, by linarith⟩

/-- Boundedness and orthogonal Hodge decomposition of `projOperatorPlaqZ4` on all of `ℓ²(P(ℤ⁴))`. -/
theorem summable_sq_projOperatorPlaqZ4 {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) :
    Summable (fun q : PlaquetteZ4 => projOperatorPlaqZ4 ω q ^ 2) ∧
      (∑' q : PlaquetteZ4, projOperatorPlaqZ4 ω q ^ 2) ≤ ∑' p : PlaquetteZ4, ω p ^ 2 := by
  have hfin : ∀ F : Finset PlaquetteZ4,
      (∑ q ∈ F, projOperatorPlaqZ4 ω q ^ 2) ≤ ∑' p : PlaquetteZ4, ω p ^ 2 := by
    intro F
    let φ (q : PlaquetteZ4) : ℝ := projOperatorPlaqZ4 ω q
    let pF (p : PlaquetteZ4) : ℝ := ∑ q ∈ F, φ q * projPlaqZ4 p q
    have hpF := tsum_sq_finset_projPlaqZ4_le F φ
    have hpair : (∑ q ∈ F, φ q ^ 2) = ∑' p : PlaquetteZ4, pF p * ω p := by
      have hterm : ∀ q ∈ F, Summable (fun p : PlaquetteZ4 => (φ q * projPlaqZ4 p q) * ω p) :=
        fun q _ => by
          have h := (summable_projOperatorPlaqZ4_term hω q).mul_left (φ q)
          exact h.congr fun p => by ring
      have hpt : (fun p : PlaquetteZ4 => pF p * ω p) =
          fun p => ∑ q ∈ F, (φ q * projPlaqZ4 p q) * ω p := by
        funext p; dsimp [pF]; rw [Finset.sum_mul]
      rw [hpt, Summable.tsum_finsetSum hterm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hassoc : (fun p : PlaquetteZ4 => (φ q * projPlaqZ4 p q) * ω p) =
          fun p => φ q * (projPlaqZ4 p q * ω p) := funext fun _ => mul_assoc _ _ _
      rw [hassoc, tsum_mul_left]
      dsimp [φ, projOperatorPlaqZ4]; ring
    have hcs := (tsum_mul_abs_le_sqrt_tsum_sq hpF.1 hω).2.2
    rw [← hpair] at hcs
    have hnn_S : 0 ≤ ∑ q ∈ F, φ q ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg hnn_S] at hcs
    have hle_prod : (∑ q ∈ F, φ q ^ 2) ≤
        Real.sqrt (∑ q ∈ F, φ q ^ 2) * Real.sqrt (∑' p : PlaquetteZ4, ω p ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpF.2) (Real.sqrt_nonneg _))
    have hsq_both := pow_le_pow_left₀ hnn_S hle_prod 2
    rw [mul_pow, Real.sq_sqrt hnn_S, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)] at hsq_both
    by_cases h0 : (∑ q ∈ F, φ q ^ 2) = 0
    · dsimp [φ] at h0; rw [h0]; exact tsum_nonneg fun _ => sq_nonneg _
    · have hpos : 0 < ∑ q ∈ F, φ q ^ 2 := lt_of_le_of_ne hnn_S (Ne.symm h0)
      nlinarith
  have hsum : Summable (fun q : PlaquetteZ4 => projOperatorPlaqZ4 ω q ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

theorem summable_sq_closedProjOperatorPlaqZ4 {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) :
    Summable (fun q : PlaquetteZ4 => closedProjOperatorPlaqZ4 ω q ^ 2) :=
  summable_sq_sub hω (summable_sq_projOperatorPlaqZ4 hω).1

theorem d1StarZ4_projOperatorPlaqZ4 {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) (e : LinkZ4) :
    d1StarZ4 (projOperatorPlaqZ4 ω) e = 0 := by
  rcases e with ⟨y, α⟩
  unfold d1StarZ4
  dsimp only
  have hext : ∀ z β,
      Summable (fun p : PlaquetteZ4 => extPlaqZ4 (fun q => projPlaqZ4 p q) z α β * ω p) ∧
        extPlaqZ4 (projOperatorPlaqZ4 ω) z α β =
          ∑' p : PlaquetteZ4, extPlaqZ4 (fun q => projPlaqZ4 p q) z α β * ω p := by
    intro z β
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · simp_rw [extPlaqZ4_of_lt _ _ hlt]
      exact ⟨summable_projOperatorPlaqZ4_term hω _, rfl⟩
    · simp_rw [extPlaqZ4_self, zero_mul]
      exact ⟨summable_zero, tsum_zero.symm⟩
    · simp_rw [extPlaqZ4_swap _ _ β α, extPlaqZ4_of_lt _ _ hgt]
      have hs := (summable_projOperatorPlaqZ4_term hω ⟨(z, β, α), hgt⟩).neg
      refine ⟨hs.congr fun p => by ring, ?_⟩
      unfold projOperatorPlaqZ4
      rw [← tsum_neg]
      exact tsum_congr fun p => by ring
  have hsub_β : ∀ β : Fin 4,
      extPlaqZ4 (projOperatorPlaqZ4 ω) y α β -
        extPlaqZ4 (projOperatorPlaqZ4 ω) (unShiftSiteZ4 y β) α β =
      ∑' p : PlaquetteZ4,
        (extPlaqZ4 (fun q => projPlaqZ4 p q) y α β -
          extPlaqZ4 (fun q => projPlaqZ4 p q) (unShiftSiteZ4 y β) α β) * ω p := by
    intro β
    rw [(hext y β).2, (hext (unShiftSiteZ4 y β) β).2,
        ← Summable.tsum_sub (hext y β).1 (hext (unShiftSiteZ4 y β) β).1]
    exact tsum_congr fun p => by ring
  simp_rw [hsub_β]
  rw [← Summable.tsum_finsetSum fun β _ => by
    have h := (hext y β).1.sub (hext (unShiftSiteZ4 y β) β).1
    exact h.congr fun p => by ring]
  convert tsum_zero with p
  rw [← Finset.sum_mul]
  have hcol : d1StarZ4 (fun q => projPlaqZ4 p q) (y, α) = 0 := by
    have hsym : (fun q => projPlaqZ4 p q) = fun q => projPlaqZ4 q p :=
      funext fun q => projPlaqZ4_symm p q
    rw [hsym]; exact d1StarZ4_projPlaqZ4_col p (y, α)
  unfold d1StarZ4 at hcol; dsimp only at hcol
  rw [hcol, zero_mul]

theorem d2Z4_closedProjOperatorPlaqZ4 {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) (c : Cube3Z4) :
    d2Z4 (closedProjOperatorPlaqZ4 ω) c = 0 := by
  have hd2_P : d2Z4 (projOperatorPlaqZ4 ω) c = d2Z4 ω c := by
    rw [d2Z4_eq_faces (projOperatorPlaqZ4 ω)]
    unfold projOperatorPlaqZ4
    have s1 := summable_projOperatorPlaqZ4_term hω (cubeFace_bc_hi c)
    have s2 := summable_projOperatorPlaqZ4_term hω (cubeFace_bc_lo c)
    have s3 := summable_projOperatorPlaqZ4_term hω (cubeFace_ac_hi c)
    have s4 := summable_projOperatorPlaqZ4_term hω (cubeFace_ac_lo c)
    have s5 := summable_projOperatorPlaqZ4_term hω (cubeFace_ab_hi c)
    have s6 := summable_projOperatorPlaqZ4_term hω (cubeFace_ab_lo c)
    rw [← Summable.tsum_sub s1 s2, ← Summable.tsum_sub s3 s4, ← Summable.tsum_sub s5 s6,
        ← Summable.tsum_sub (s1.sub s2) (s3.sub s4),
        ← Summable.tsum_add ((s1.sub s2).sub (s3.sub s4)) (s5.sub s6)]
    have hpt : (fun p : PlaquetteZ4 =>
        ((projPlaqZ4 p (cubeFace_bc_hi c) * ω p - projPlaqZ4 p (cubeFace_bc_lo c) * ω p) -
         (projPlaqZ4 p (cubeFace_ac_hi c) * ω p - projPlaqZ4 p (cubeFace_ac_lo c) * ω p)) +
        (projPlaqZ4 p (cubeFace_ab_hi c) * ω p - projPlaqZ4 p (cubeFace_ab_lo c) * ω p)) =
        fun p => d2Z4 (singlePlaq2 p) c * ω p := by
      funext p
      have hsym_p : ∀ q, projPlaqZ4 p q = projPlaqZ4 q p := fun q => projPlaqZ4_symm p q
      simp_rw [hsym_p]
      have hd2p := d2Z4_projPlaqZ4_col p c
      rw [d2Z4_eq_faces] at hd2p
      linear_combination ω p * hd2p
    rw [hpt]
    -- `d2Z4 (singlePlaq2 p) c = 0` outside the 6 faces of `c`:
    let F6 : Finset PlaquetteZ4 :=
      {cubeFace_bc_hi c, cubeFace_bc_lo c, cubeFace_ac_hi c,
       cubeFace_ac_lo c, cubeFace_ab_hi c, cubeFace_ab_lo c}
    have hzero : ∀ p ∉ F6, d2Z4 (singlePlaq2 p) c * ω p = 0 := fun p hp => by
      simp only [F6, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [d2Z4_eq_faces]
      simp [singlePlaq2, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]
    rw [tsum_eq_sum (s := F6) hzero]
    -- Swap the 6-face `d2Z4` sum and `p ∈ F6`:
    simp_rw [d2Z4_eq_faces (singlePlaq2 _)]
    have hexp : (∑ p ∈ F6,
        ((singlePlaq2 p (cubeFace_bc_hi c) - singlePlaq2 p (cubeFace_bc_lo c)) -
         (singlePlaq2 p (cubeFace_ac_hi c) - singlePlaq2 p (cubeFace_ac_lo c)) +
         (singlePlaq2 p (cubeFace_ab_hi c) - singlePlaq2 p (cubeFace_ab_lo c))) * ω p) =
        ((∑ p ∈ F6, singlePlaq2 p (cubeFace_bc_hi c) * ω p) -
         (∑ p ∈ F6, singlePlaq2 p (cubeFace_bc_lo c) * ω p)) -
        ((∑ p ∈ F6, singlePlaq2 p (cubeFace_ac_hi c) * ω p) -
         (∑ p ∈ F6, singlePlaq2 p (cubeFace_ac_lo c) * ω p)) +
        ((∑ p ∈ F6, singlePlaq2 p (cubeFace_ab_hi c) * ω p) -
         (∑ p ∈ F6, singlePlaq2 p (cubeFace_ab_lo c) * ω p)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hexp]
    have heval : ∀ q ∈ F6, (∑ p ∈ F6, singlePlaq2 p q * ω p) = ω q := fun q hq => by
      rw [Finset.sum_eq_single q
        (fun p _ hpq => by simp [singlePlaq2, Ne.symm hpq])
        (fun h => absurd hq h)]
      simp [singlePlaq2]
    rw [heval _ (by simp [F6]), heval _ (by simp [F6]), heval _ (by simp [F6]),
        heval _ (by simp [F6]), heval _ (by simp [F6]), heval _ (by simp [F6]),
        ← d2Z4_eq_faces ω]
  unfold closedProjOperatorPlaqZ4
  rw [d2Z4_eq_faces] at hd2_P ⊢
  rw [d2Z4_eq_faces ω] at hd2_P
  linarith


/-! ## Section 5B2: Parallel Maximum Principle, Perpendicular Contact & 16-Orbit `1/24` Bound -/

private theorem l1NormSiteZ4_eq_zero_iff (z : SiteZ4) :
    l1NormSiteZ4 z = 0 ↔ z = originSiteZ4 := by
  unfold l1NormSiteZ4
  simp only [Fin.sum_univ_four]
  constructor
  · intro h
    ext κ
    fin_cases κ
    · change z 0 = 0; exact Int.natAbs_eq_zero.mp (by omega)
    · change z 1 = 0; exact Int.natAbs_eq_zero.mp (by omega)
    · change z 2 = 0; exact Int.natAbs_eq_zero.mp (by omega)
    · change z 3 = 0; exact Int.natAbs_eq_zero.mp (by omega)
  · rintro rfl; rfl

private theorem greenZ4_shift_unit_eq {α β : Fin 4} (hne : α ≠ β) :
    greenZ4 (shiftSiteZ4 (unitSiteZ4 α) β) = greenZ4 (diagSiteZ4 0 1) ∧
      greenZ4 (unShiftSiteZ4 (unitSiteZ4 α) β) = greenZ4 (diagSiteZ4 0 1) ∧
      greenZ4 (shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 α) β) = greenZ4 (diagSiteZ4 0 1) ∧
      greenZ4 (unShiftSiteZ4 (unShiftSiteZ4 originSiteZ4 α) β) = greenZ4 (diagSiteZ4 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact greenZ4_two_ones_eq (μ := α) (ν := β) hne
      (by simp [shiftSiteZ4, unitSiteZ4, originSiteZ4, hne])
      (by simp [shiftSiteZ4, unitSiteZ4, originSiteZ4, hne.symm])
      (fun κ h1 h2 => by simp [shiftSiteZ4, unitSiteZ4, originSiteZ4, h1, h2])
  · exact greenZ4_two_ones_eq (μ := α) (ν := β) hne
      (by simp [unShiftSiteZ4, unitSiteZ4, shiftSiteZ4, originSiteZ4, hne])
      (by simp [unShiftSiteZ4, unitSiteZ4, shiftSiteZ4, originSiteZ4, hne.symm])
      (fun κ h1 h2 => by simp [unShiftSiteZ4, unitSiteZ4, shiftSiteZ4, originSiteZ4, h1, h2])
  · exact greenZ4_two_ones_eq (μ := α) (ν := β) hne
      (by simp [shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hne])
      (by simp [shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hne.symm])
      (fun κ h1 h2 => by simp [shiftSiteZ4, unShiftSiteZ4, originSiteZ4, h1, h2])
  · exact greenZ4_two_ones_eq (μ := α) (ν := β) hne
      (by simp [unShiftSiteZ4, originSiteZ4, hne])
      (by simp [unShiftSiteZ4, originSiteZ4, hne.symm])
      (fun κ h1 h2 => by simp [unShiftSiteZ4, originSiteZ4, h1, h2])

/-- Exact values of `projPlaqZ4 p q` at all 8 nearest parallel neighbors (`l1NormSiteZ4 (p.1.1 - q.1.1) = 1`):
`+contactSZ4` along the 4 in-plane shifts `± e_μ, ± e_ν`, and `-contactSZ4` along the 4 transverse
shifts `± e_α` (`α ∉ {μ, ν}`), so `|projPlaqZ4 p q| = contactSZ4` on all 8 nearest parallel translates. -/
theorem projPlaqZ4_parallel_unit_eq {p q : PlaquetteZ4} (hpar : p.1.2 = q.1.2)
    (α : Fin 4)
    (hz : subSiteZ4 p.1.1 q.1.1 = unitSiteZ4 α ∨
      subSiteZ4 p.1.1 q.1.1 = unShiftSiteZ4 originSiteZ4 α) :
    projPlaqZ4 p q =
      if α = q.1.2.1 ∨ α = q.1.2.2 then contactSZ4 else -contactSZ4 := by
  rw [projPlaqZ4_parallel_eq hpar, hpar]
  have h1 : l1NormSiteZ4 (subSiteZ4 p.1.1 q.1.1) = 1 :=
    (l1NormSiteZ4_eq_one_iff _).mpr ⟨α, hz⟩
  have hne0 : subSiteZ4 p.1.1 q.1.1 ≠ originSiteZ4 := fun h0 => by
    rw [(l1NormSiteZ4_eq_zero_iff _).mpr h0] at h1; norm_num at h1
  simp only [hne0, ↓reduceIte]
  have hrel := greenZ4_origin_sub_doubleUnit
  have h01 := greenZ4_origin_sub_unit 0
  have hne_μν : q.1.2.1 ≠ q.1.2.2 := ne_of_lt q.2
  have hsec : ∀ β : Fin 4,
      2 * greenZ4 (subSiteZ4 p.1.1 q.1.1) -
        greenZ4 (shiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) β) -
        greenZ4 (unShiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) β) =
      if α = β then 6 * contactTZ4 - 3 / 4 else 1 / 4 - 2 * contactTZ4 := by
    intro β
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte]
      rcases hz with hzu | hzu <;> rw [hzu]
      · have hsh : shiftSiteZ4 (unitSiteZ4 α) α = doubleUnitSiteZ4 α := rfl
        have hun : unShiftSiteZ4 (unitSiteZ4 α) α = originSiteZ4 := unShiftSiteZ4_shiftSiteZ4 _ _
        rw [hsh, hun, (greenZ4_unit_eq α).1, (greenZ4_doubleUnit_eq α).1]
        linarith
      · have hsh : shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 α) α = originSiteZ4 :=
          shiftSiteZ4_unShiftSiteZ4 _ _
        rw [hsh, (greenZ4_unit_eq α).2, (greenZ4_doubleUnit_eq α).2]
        linarith
    · simp only [hαβ, ↓reduceIte]
      have hd := greenZ4_shift_unit_eq hαβ
      rcases hz with hzu | hzu <;> rw [hzu]
      · rw [(greenZ4_unit_eq α).1, hd.1, hd.2.1]
        unfold contactTZ4; linarith
      · rw [(greenZ4_unit_eq α).2, hd.2.2.1, hd.2.2.2]
        unfold contactTZ4; linarith
  rw [hsec q.1.2.1, hsec q.1.2.2]
  by_cases hα1 : α = q.1.2.1
  · subst hα1; simp only [true_or, ↓reduceIte, hne_μν]
    unfold contactSZ4; linarith
  · by_cases hα2 : α = q.1.2.2
    · subst hα2; simp only [or_true, ↓reduceIte, hα1]
      unfold contactSZ4; linarith
    · simp only [hα1, hα2, or_self, ↓reduceIte]
      unfold contactSZ4; linarith

theorem abs_projPlaqZ4_parallel_l1_eq_one {p q : PlaquetteZ4} (hpar : p.1.2 = q.1.2)
    (hl1 : l1NormSiteZ4 (subSiteZ4 p.1.1 q.1.1) = 1) :
    |projPlaqZ4 p q| = contactSZ4 := by
  obtain ⟨α, hz⟩ := (l1NormSiteZ4_eq_one_iff _).mp hl1
  rw [projPlaqZ4_parallel_unit_eq hpar α hz]
  have hs_nn : 0 ≤ contactSZ4 := by linarith [contactSZ4_bounds.1]
  split_ifs
  · exact abs_of_nonneg hs_nn
  · rw [abs_neg]; exact abs_of_nonneg hs_nn

private theorem l1NormSiteZ4_shift_ge (z : SiteZ4) (β : Fin 4) :
    l1NormSiteZ4 z ≤ l1NormSiteZ4 (shiftSiteZ4 z β) + 1 ∧
      l1NormSiteZ4 z ≤ l1NormSiteZ4 (unShiftSiteZ4 z β) + 1 := by
  unfold l1NormSiteZ4
  simp only [Fin.sum_univ_four]
  fin_cases β <;> dsimp [shiftSiteZ4, unShiftSiteZ4, Function.update] <;> omega

private theorem exists_neighbor_l1Norm_pred {z : SiteZ4} (hz : 1 ≤ l1NormSiteZ4 z) :
    ∃ β : Fin 4,
      (l1NormSiteZ4 (shiftSiteZ4 z β) + 1 = l1NormSiteZ4 z) ∨
        (l1NormSiteZ4 (unShiftSiteZ4 z β) + 1 = l1NormSiteZ4 z) := by
  have hne : z ≠ originSiteZ4 := fun h0 => by
    rw [(l1NormSiteZ4_eq_zero_iff z).mpr h0] at hz; omega
  have hex : ∃ β : Fin 4, z β ≠ 0 := by
    by_contra hall
    rw [not_exists] at hall
    exact hne (funext fun β => not_not.mp (hall β))
  obtain ⟨β, hβ⟩ := hex
  refine ⟨β, ?_⟩
  by_cases hneg : z β < 0
  · refine Or.inl ?_
    unfold l1NormSiteZ4
    simp only [Fin.sum_univ_four]
    fin_cases β <;> dsimp [shiftSiteZ4, Function.update] at hneg ⊢ <;> omega
  · have hpos : 0 < z β := lt_of_le_of_ne (not_lt.mp hneg) hβ.symm
    refine Or.inr ?_
    unfold l1NormSiteZ4
    simp only [Fin.sum_univ_four]
    fin_cases β <;> dsimp [unShiftSiteZ4, Function.update] at hpos ⊢ <;> omega

/-- Discrete maximum principle in the parallel plane: for all `p ≠ q` with `p.1.2 = q.1.2`,
`|projPlaqZ4 p q| ≤ contactSZ4`. -/
theorem abs_projPlaqZ4_parallel_le {p q : PlaquetteZ4} (hpar : p.1.2 = q.1.2) (hne : p ≠ q) :
    |projPlaqZ4 p q| ≤ contactSZ4 := by
  let μ := q.1.2.1
  let ν := q.1.2.2
  let mkP (z : SiteZ4) : PlaquetteZ4 := ⟨(fun κ => q.1.1 κ + z κ, μ, ν), q.2⟩
  let g (z : SiteZ4) : ℝ := projPlaqZ4 (mkP z) q
  have hmk_sub : ∀ z : SiteZ4, subSiteZ4 (mkP z).1.1 q.1.1 = z := fun z => by
    ext κ; dsimp [subSiteZ4, mkP]; omega
  have hmk_inj : Function.Injective mkP := fun z₁ z₂ h => by
    have h1 := congrArg (fun r : PlaquetteZ4 => subSiteZ4 r.1.1 q.1.1) h
    simpa [hmk_sub] using h1
  let z0 := subSiteZ4 p.1.1 q.1.1
  have hp_eq : mkP z0 = p := by
    rcases p with ⟨⟨x₁, μ₁, ν₁⟩, h₁⟩
    dsimp only at hpar z0
    rcases Prod.mk.inj hpar with ⟨hμ, hν⟩
    apply Subtype.ext
    dsimp [mkP, μ, ν]
    rw [← hμ, ← hν]
    congr 1
    ext κ; dsimp [z0, subSiteZ4]; omega
  change |projPlaqZ4 p q| ≤ contactSZ4
  rw [← hp_eq]
  change |g z0| ≤ contactSZ4
  have hz0_ne : z0 ≠ originSiteZ4 := fun h0 => by
    apply hne
    rw [← hp_eq, h0]
    rcases q with ⟨⟨y, a, b⟩, hq⟩
    apply Subtype.ext; dsimp [mkP, μ, ν]
    congr 1; ext κ; change y κ + 0 = y κ; omega
  have hl1_pos : 1 ≤ l1NormSiteZ4 z0 := by
    have h0 : l1NormSiteZ4 z0 ≠ 0 := fun h => hz0_ne ((l1NormSiteZ4_eq_zero_iff z0).mp h)
    omega
  by_cases hl1_one : l1NormSiteZ4 z0 = 1
  · have hg1 : |g z0| = contactSZ4 := by
      dsimp [g]
      exact abs_projPlaqZ4_parallel_l1_eq_one rfl (by simpa [hmk_sub] using hl1_one)
    exact le_of_eq hg1
  have hl1_ge2 : 2 ≤ l1NormSiteZ4 z0 := by omega
  -- Discrete harmonicity of `g` at every `z` with `2 ≤ l1NormSiteZ4 z`:
  have hharm : ∀ z : SiteZ4, 2 ≤ l1NormSiteZ4 z → laplacianSiteZ4 g z = 0 := by
    intro z hz2
    let f (w : SiteZ4) : ℝ :=
      -(2 * greenZ4 w - greenZ4 (shiftSiteZ4 w μ) - greenZ4 (unShiftSiteZ4 w μ)) -
       (2 * greenZ4 w - greenZ4 (shiftSiteZ4 w ν) - greenZ4 (unShiftSiteZ4 w ν))
    have hgf : ∀ w : SiteZ4, w ≠ originSiteZ4 → g w = f w := fun w hw => by
      dsimp [g]
      rw [projPlaqZ4_parallel_eq (p := mkP w) (q := q) rfl, hmk_sub]
      dsimp [mkP, f, μ, ν]
      simp only [hw, ↓reduceIte]; ring
    have hz_ne : z ≠ originSiteZ4 := fun h0 => by
      rw [(l1NormSiteZ4_eq_zero_iff z).mpr h0] at hz2; omega
    have hsh_ne : ∀ β : Fin 4, shiftSiteZ4 z β ≠ originSiteZ4 := fun β h0 => by
      have hle := (l1NormSiteZ4_shift_ge z β).1
      rw [(l1NormSiteZ4_eq_zero_iff _).mpr h0] at hle; omega
    have hun_ne : ∀ β : Fin 4, unShiftSiteZ4 z β ≠ originSiteZ4 := fun β h0 => by
      have hle := (l1NormSiteZ4_shift_ge z β).2
      rw [(l1NormSiteZ4_eq_zero_iff _).mpr h0] at hle; omega
    have hlap_eq : laplacianSiteZ4 g z = laplacianSiteZ4 f z := by
      unfold laplacianSiteZ4
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hgf z hz_ne, hgf _ (hsh_ne β), hgf _ (hun_ne β)]
    rw [hlap_eq]
    have hcomm_mix2 : ∀ α β : Fin 4, ∀ w : SiteZ4,
        unShiftSiteZ4 (shiftSiteZ4 w α) β = shiftSiteZ4 (unShiftSiteZ4 w β) α := fun α β w => by
      ext κ
      fin_cases α <;> fin_cases β <;> fin_cases κ <;>
        dsimp [shiftSiteZ4, unShiftSiteZ4, Function.update] <;> omega
    have hcomm_sh2 : ∀ α β : Fin 4, ∀ w : SiteZ4,
        shiftSiteZ4 (shiftSiteZ4 w α) β = shiftSiteZ4 (shiftSiteZ4 w β) α := fun α β w => by
      ext κ
      fin_cases α <;> fin_cases β <;> fin_cases κ <;>
        dsimp [shiftSiteZ4, Function.update]
    have hcomm_un2 : ∀ α β : Fin 4, ∀ w : SiteZ4,
        unShiftSiteZ4 (unShiftSiteZ4 w α) β = unShiftSiteZ4 (unShiftSiteZ4 w β) α := fun α β w => by
      ext κ
      fin_cases α <;> fin_cases β <;> fin_cases κ <;>
        dsimp [unShiftSiteZ4, Function.update]
    have hpde0 := greenZ4_pde z
    have hpde_sμ := greenZ4_pde (shiftSiteZ4 z μ)
    have hpde_uμ := greenZ4_pde (unShiftSiteZ4 z μ)
    have hpde_sν := greenZ4_pde (shiftSiteZ4 z ν)
    have hpde_uν := greenZ4_pde (unShiftSiteZ4 z ν)
    simp only [hz_ne, hsh_ne μ, hun_ne μ, hsh_ne ν, hun_ne ν, ↓reduceIte] at hpde0 hpde_sμ hpde_uμ hpde_sν hpde_uν
    unfold laplacianSiteZ4 at hpde0 hpde_sμ hpde_uμ hpde_sν hpde_uν ⊢
    dsimp [f]
    simp only [Fin.sum_univ_four] at hpde0 hpde_sμ hpde_uμ hpde_sν hpde_uν ⊢
    simp only [hcomm_sh2 μ, hcomm_sh2 ν, hcomm_un2 μ, hcomm_un2 ν, hcomm_mix2 μ, hcomm_mix2 ν,
      ← hcomm_mix2 _ μ, ← hcomm_mix2 _ ν] at hpde_sμ hpde_uμ hpde_sν hpde_uν
    linarith
  -- Maximum principle contradiction if `contactSZ4 < |g z0|`:
  by_contra hgt
  rw [not_le] at hgt
  let M0 := |g z0|
  have hs_ge : (1 / 16 : ℝ) ≤ contactSZ4 := contactSZ4_bounds.1
  have hM0_pos : (1 / 16 : ℝ) < M0 := lt_of_le_of_lt hs_ge hgt
  let S : Set SiteZ4 := {z : SiteZ4 | 2 ≤ l1NormSiteZ4 z ∧ M0 ≤ |g z|}
  have hz0_S : z0 ∈ S := ⟨hl1_ge2, le_refl _⟩
  have hS_fin : S.Finite := by
    by_contra hinf
    change S.Infinite at hinf
    obtain ⟨F, hFS, hcard⟩ := hinf.exists_subset_card_eq 129
    have hsum_le : (∑ z ∈ F, g z ^ 2) ≤ 1 / 2 := by
      have himg := finset_sum_sq_projPlaqZ4_le_half q (F.image mkP)
      rwa [Finset.sum_image fun a _ b _ h => hmk_inj h] at himg
    have hterm_ge : ∀ z ∈ F, (1 / 256 : ℝ) ≤ g z ^ 2 := fun z hzF => by
      have hMz : (1 / 16 : ℝ) ≤ |g z| := le_trans (le_of_lt hM0_pos) (hFS hzF).2
      have hsq := pow_le_pow_left₀ (by norm_num) hMz 2
      rw [sq_abs] at hsq; linarith
    have hlow : (129 : ℝ) * (1 / 256) ≤ ∑ z ∈ F, g z ^ 2 := by
      have h1 := Finset.sum_le_sum hterm_ge
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      exact h1
    linarith
  let B : Finset SiteZ4 := hS_fin.toFinset
  have hB_ne : B.Nonempty := ⟨z0, hS_fin.mem_toFinset.mpr hz0_S⟩
  obtain ⟨zMax, hzMaxB, hzMax_ge⟩ := B.exists_max_image (fun z => |g z|) hB_ne
  let M := |g zMax|
  have hM_ge_M0 : M0 ≤ M := hzMax_ge z0 (hS_fin.mem_toFinset.mpr hz0_S)
  have hM_gt_s : contactSZ4 < M := lt_of_lt_of_le hgt hM_ge_M0
  let Bmax : Finset SiteZ4 := B.filter (fun z => |g z| = M)
  have hBmax_ne : Bmax.Nonempty := ⟨zMax, Finset.mem_filter.mpr ⟨hzMaxB, rfl⟩⟩
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ := Bmax.exists_min_image l1NormSiteZ4 hBmax_ne
  have hzStar_B : zStar ∈ B := (Finset.mem_filter.mp hzStar_mem).1
  have hzStar_S : zStar ∈ S := hS_fin.mem_toFinset.mp hzStar_B
  have hzStar_val : |g zStar| = M := (Finset.mem_filter.mp hzStar_mem).2
  have hall_le : ∀ w : SiteZ4, 1 ≤ l1NormSiteZ4 w → |g w| ≤ M := by
    intro w hw1
    by_cases hw_one : l1NormSiteZ4 w = 1
    · have hw_eq : |g w| = contactSZ4 :=
        abs_projPlaqZ4_parallel_l1_eq_one rfl (by simpa [hmk_sub] using hw_one)
      rw [hw_eq]; exact le_of_lt hM_gt_s
    · have hw2 : 2 ≤ l1NormSiteZ4 w := by omega
      by_cases hwM0 : M0 ≤ |g w|
      · exact hzMax_ge w (hS_fin.mem_toFinset.mpr ⟨hw2, hwM0⟩)
      · rw [not_le] at hwM0; exact le_of_lt (lt_of_lt_of_le hwM0 hM_ge_M0)
  have hlap0 := hharm zStar hzStar_S.1
  unfold laplacianSiteZ4 at hlap0
  have h8 : 8 * g zStar =
      ∑ β : Fin 4, (g (shiftSiteZ4 zStar β) + g (unShiftSiteZ4 zStar β)) := by
    simp only [Fin.sum_univ_four] at hlap0 ⊢; linarith
  have h8M : 8 * M ≤
      ∑ β : Fin 4, (|g (shiftSiteZ4 zStar β)| + |g (unShiftSiteZ4 zStar β)|) := by
    calc 8 * M = |8 * g zStar| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), hzStar_val]
      _ = |∑ β : Fin 4, (g (shiftSiteZ4 zStar β) + g (unShiftSiteZ4 zStar β))| := by rw [h8]
      _ ≤ ∑ β : Fin 4, |g (shiftSiteZ4 zStar β) + g (unShiftSiteZ4 zStar β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β : Fin 4, (|g (shiftSiteZ4 zStar β)| + |g (unShiftSiteZ4 zStar β)|) :=
          Finset.sum_le_sum fun β _ => abs_add_le _ _
  have hsh_le : ∀ β : Fin 4, |g (shiftSiteZ4 zStar β)| ≤ M := fun β =>
    hall_le _ (by have := (l1NormSiteZ4_shift_ge zStar β).1; have := hzStar_S.1; omega)
  have hun_le : ∀ β : Fin 4, |g (unShiftSiteZ4 zStar β)| ≤ M := fun β =>
    hall_le _ (by have := (l1NormSiteZ4_shift_ge zStar β).2; have := hzStar_S.1; omega)
  have hpair_eq : ∀ β : Fin 4,
      |g (shiftSiteZ4 zStar β)| = M ∧ |g (unShiftSiteZ4 zStar β)| = M := by
    intro β
    simp only [Fin.sum_univ_four] at h8M
    have hs0 := hsh_le 0; have hu0 := hun_le 0
    have hs1 := hsh_le 1; have hu1 := hun_le 1
    have hs2 := hsh_le 2; have hu2 := hun_le 2
    have hs3 := hsh_le 3; have hu3 := hun_le 3
    fin_cases β <;> dsimp <;> constructor <;> linarith
  have hzStar_ge2 : 2 ≤ l1NormSiteZ4 zStar := hzStar_S.1
  obtain ⟨β₀, hpred | hpred⟩ := exists_neighbor_l1Norm_pred (le_trans (by norm_num) hzStar_ge2)
  · have hw_val : |g (shiftSiteZ4 zStar β₀)| = M := (hpair_eq β₀).1
    by_cases hw1 : l1NormSiteZ4 (shiftSiteZ4 zStar β₀) = 1
    · have hw_s : |g (shiftSiteZ4 zStar β₀)| = contactSZ4 :=
        abs_projPlaqZ4_parallel_l1_eq_one (p := mkP (shiftSiteZ4 zStar β₀)) (q := q) rfl
          (by simpa [hmk_sub] using hw1)
      linarith
    · have hw2 : 2 ≤ l1NormSiteZ4 (shiftSiteZ4 zStar β₀) := by omega
      have hw_Bmax : shiftSiteZ4 zStar β₀ ∈ Bmax := Finset.mem_filter.mpr
        ⟨hS_fin.mem_toFinset.mpr ⟨hw2, by rw [hw_val]; exact hM_ge_M0⟩, hw_val⟩
      have hmin_w := hzStar_min (shiftSiteZ4 zStar β₀) hw_Bmax
      omega
  · have hw_val : |g (unShiftSiteZ4 zStar β₀)| = M := (hpair_eq β₀).2
    by_cases hw1 : l1NormSiteZ4 (unShiftSiteZ4 zStar β₀) = 1
    · have hw_s : |g (unShiftSiteZ4 zStar β₀)| = contactSZ4 :=
        abs_projPlaqZ4_parallel_l1_eq_one (p := mkP (unShiftSiteZ4 zStar β₀)) (q := q) rfl
          (by simpa [hmk_sub] using hw1)
      linarith
    · have hw2 : 2 ≤ l1NormSiteZ4 (unShiftSiteZ4 zStar β₀) := by omega
      have hw_Bmax : unShiftSiteZ4 zStar β₀ ∈ Bmax := Finset.mem_filter.mpr
        ⟨hS_fin.mem_toFinset.mpr ⟨hw2, by rw [hw_val]; exact hM_ge_M0⟩, hw_val⟩
      have hmin_w := hzStar_min (unShiftSiteZ4 zStar β₀) hw_Bmax
      omega

/-- Explicit characterization of `plaqIncSignZ4 p e`: nonzero (`±1`) iff `e` is one of the 4 boundary
links of `p = ⟨(x, μ, ν), h⟩`. -/
theorem plaqIncSignZ4_eq (p : PlaquetteZ4) (e : LinkZ4) :
    plaqIncSignZ4 p e =
      if e = (p.1.1, p.1.2.1) then 1
      else if e = (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) then 1
      else if e = (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) then -1
      else if e = (p.1.1, p.1.2.2) then -1
      else 0 := by
  rcases p with ⟨⟨x, μ, ν⟩, h⟩
  have hne_μν : μ ≠ ν := ne_of_lt h
  have hsh_ne : ∀ α : Fin 4, shiftSiteZ4 x α ≠ x := fun α heq => by
    have hc := congrFun heq α; simp [shiftSiteZ4] at hc
  have hsh_μν : shiftSiteZ4 x μ ≠ shiftSiteZ4 x ν := fun heq => by
    have hc := congrFun heq μ; simp [shiftSiteZ4, hne_μν] at hc
  have hsingle : ∀ a b : LinkZ4, singleLink1 a b = if b = a then 1 else 0 := fun _ _ => rfl
  unfold plaqIncSignZ4 d1Z4
  dsimp only
  rw [hsingle, hsingle, hsingle, hsingle]
  by_cases h1 : e = (x, μ)
  · subst h1
    have n2 : ((x, μ) : LinkZ4) ≠ (shiftSiteZ4 x μ, ν) := fun k => hne_μν (Prod.mk.inj k).2
    have n3 : ((x, μ) : LinkZ4) ≠ (shiftSiteZ4 x ν, μ) := fun k => (hsh_ne ν) (Prod.mk.inj k).1.symm
    have n4 : ((x, μ) : LinkZ4) ≠ (x, ν) := fun k => hne_μν (Prod.mk.inj k).2
    simp only [↓reduceIte, n2.symm, n3.symm, n4.symm]; norm_num
  · simp only [h1, ↓reduceIte]
    by_cases h2 : e = (shiftSiteZ4 x μ, ν)
    · subst h2
      have n1 : ((x, μ) : LinkZ4) ≠ (shiftSiteZ4 x μ, ν) := fun k => hne_μν (Prod.mk.inj k).2
      have n3 : ((shiftSiteZ4 x μ, ν) : LinkZ4) ≠ (shiftSiteZ4 x ν, μ) :=
        fun k => hne_μν.symm (Prod.mk.inj k).2
      have n4 : ((shiftSiteZ4 x μ, ν) : LinkZ4) ≠ (x, ν) :=
        fun k => hsh_ne μ (Prod.mk.inj k).1
      simp only [↓reduceIte, n1, n3.symm, n4.symm]; norm_num
    · simp only [h2, ↓reduceIte]
      by_cases h3 : e = (shiftSiteZ4 x ν, μ)
      · subst h3
        have n1 : ((x, μ) : LinkZ4) ≠ (shiftSiteZ4 x ν, μ) := fun k => (hsh_ne ν) (Prod.mk.inj k).1.symm
        have n2 : ((shiftSiteZ4 x μ, ν) : LinkZ4) ≠ (shiftSiteZ4 x ν, μ) :=
          fun k => hne_μν.symm (Prod.mk.inj k).2
        have n4 : ((shiftSiteZ4 x ν, μ) : LinkZ4) ≠ (x, ν) :=
          fun k => hne_μν (Prod.mk.inj k).2
        simp only [↓reduceIte, n1, n2, n4.symm]; norm_num
      · simp only [h3, ↓reduceIte]
        by_cases h4 : e = (x, ν)
        · subst h4
          have n1 : ((x, μ) : LinkZ4) ≠ (x, ν) := fun k => hne_μν (Prod.mk.inj k).2
          have n2 : ((shiftSiteZ4 x μ, ν) : LinkZ4) ≠ (x, ν) := fun k => (hsh_ne μ) (Prod.mk.inj k).1
          have n3 : ((shiftSiteZ4 x ν, μ) : LinkZ4) ≠ (x, ν) := fun k => hne_μν (Prod.mk.inj k).2
          simp only [↓reduceIte, n1, n2, n3]; norm_num
        · simp only [↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h4]; norm_num

/-- Explicit mixed-plane formula when `p` (`{α, β₁}`) and `q` (`{α, β₂}`) share a single axis `α`
(`β₁ ≠ β₂`, `α ≠ β₁`, `α ≠ β₂`):
`projPlaqZ4 p q = - s₁ s₂ (G(z) - G(z + e_{β₁}) - G(z - e_{β₂}) + G(z + e_{β₁} - e_{β₂}))`
with `z = p.1.1 - q.1.1`, `s₁ = if p.1.2.1 = α then 1 else -1`, `s₂ = if q.1.2.1 = α then 1 else -1`. -/
theorem projPlaqZ4_mixed_eq {p q : PlaquetteZ4} {α β₁ β₂ : Fin 4}
    (hαβ1 : α ≠ β₁) (hαβ2 : α ≠ β₂) (hβ12 : β₁ ≠ β₂)
    (hp_axes : (p.1.2.1 = α ∧ p.1.2.2 = β₁) ∨ (p.1.2.1 = β₁ ∧ p.1.2.2 = α))
    (hq_axes : (q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α)) :
    projPlaqZ4 p q =
      -(if p.1.2.1 = α then (1 : ℝ) else -1) *
        (if q.1.2.1 = α then (1 : ℝ) else -1) *
        (greenZ4 (subSiteZ4 p.1.1 q.1.1) -
          greenZ4 (shiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) β₁) -
          greenZ4 (unShiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) β₂) +
          greenZ4 (unShiftSiteZ4 (shiftSiteZ4 (subSiteZ4 p.1.1 q.1.1) β₁) β₂)) := by
  rcases p with ⟨⟨x₁, μ₁, ν₁⟩, h₁⟩
  rcases q with ⟨⟨x₂, μ₂, ν₂⟩, h₂⟩
  dsimp only at hp_axes hq_axes ⊢
  have hlt1 : μ₁ ≠ ν₁ := ne_of_lt h₁
  have hpq : (⟨(x₁, μ₁, ν₁), h₁⟩ : PlaquetteZ4) ≠ ⟨(x₂, μ₂, ν₂), h₂⟩ := by
    intro h
    have hm : (μ₁, ν₁) = (μ₂, ν₂) := (Prod.mk.inj (Subtype.mk.inj h)).2
    rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
    rcases hp_axes with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases hq_axes with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact hβ12 (e2.symm.trans f2)
    · exact hlt1 (e1.trans f2.symm)
    · exact hlt1 (f1.trans e2.symm)
    · exact hβ12 (e1.symm.trans f1)
  unfold projPlaqZ4 singlePlaq2 d1Z4
  simp only [hpq, ↓reduceIte, d1StarZ4_greenSinglePlaqZ4_eq, subSiteZ4_shift_left]
  rcases hp_axes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hq_axes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [↓reduceIte, hαβ1.symm, hβ12]; ring
  · simp only [↓reduceIte, hαβ1.symm, hαβ2, hαβ2.symm, hβ12]; ring
  · simp only [↓reduceIte, hαβ1.symm, hβ12]; ring
  · simp only [↓reduceIte, hαβ1.symm, hαβ2, hαβ2.symm, hβ12]; ring

private theorem mixed_site_identities {β₁ β₂ : Fin 4} (hβ12 : β₁ ≠ β₂) :
    unShiftSiteZ4 (shiftSiteZ4 (unitSiteZ4 β₂) β₁) β₂ = unitSiteZ4 β₁ ∧
      shiftSiteZ4 (shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 β₁) β₂) β₁ = unitSiteZ4 β₂ := by
  constructor
  · ext κ
    fin_cases β₁ <;> fin_cases β₂ <;> fin_cases κ <;>
      revert hβ12 <;> dsimp [unShiftSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4, Function.update] <;>
      intros <;> omega
  · ext κ
    fin_cases β₁ <;> fin_cases β₂ <;> fin_cases κ <;>
      revert hβ12 <;> dsimp [unShiftSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4, Function.update] <;>
      intros <;> omega

/-- Perpendicular edge-sharing identity: whenever `p` and `q` lie in distinct planes (`p.1.2 ≠ q.1.2`)
and share an edge `e` (`plaqIncSignZ4 p e ≠ 0` and `plaqIncSignZ4 q e ≠ 0`),
`projPlaqZ4 p q = -(plaqIncSignZ4 p e * plaqIncSignZ4 q e) * contactTZ4`. -/
theorem projPlaqZ4_perp_share_edge {p q : PlaquetteZ4} {e : LinkZ4}
    (hperp : p.1.2 ≠ q.1.2)
    (hpe : plaqIncSignZ4 p e ≠ 0) (hqe : plaqIncSignZ4 q e ≠ 0) :
    projPlaqZ4 p q = -(plaqIncSignZ4 p e * plaqIncSignZ4 q e) * contactTZ4 := by
  let α := e.2
  have hp_cases :
      (e = (p.1.1, p.1.2.1) ∧ plaqIncSignZ4 p e = 1 ∧ p.1.2.1 = α) ∨
      (e = (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ∧ plaqIncSignZ4 p e = 1 ∧ p.1.2.2 = α) ∨
      (e = (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ∧ plaqIncSignZ4 p e = -1 ∧ p.1.2.1 = α) ∨
      (e = (p.1.1, p.1.2.2) ∧ plaqIncSignZ4 p e = -1 ∧ p.1.2.2 = α) := by
    have hs := plaqIncSignZ4_eq p e
    split_ifs at hs with c1 c2 c3 c4
    · exact Or.inl ⟨c1, hs, (congrArg Prod.snd c1).symm⟩
    · exact Or.inr (Or.inl ⟨c2, hs, (congrArg Prod.snd c2).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c3, hs, (congrArg Prod.snd c3).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c4, hs, (congrArg Prod.snd c4).symm⟩))
    · exact absurd hs hpe
  have hq_cases :
      (e = (q.1.1, q.1.2.1) ∧ plaqIncSignZ4 q e = 1 ∧ q.1.2.1 = α) ∨
      (e = (shiftSiteZ4 q.1.1 q.1.2.1, q.1.2.2) ∧ plaqIncSignZ4 q e = 1 ∧ q.1.2.2 = α) ∨
      (e = (shiftSiteZ4 q.1.1 q.1.2.2, q.1.2.1) ∧ plaqIncSignZ4 q e = -1 ∧ q.1.2.1 = α) ∨
      (e = (q.1.1, q.1.2.2) ∧ plaqIncSignZ4 q e = -1 ∧ q.1.2.2 = α) := by
    have hs := plaqIncSignZ4_eq q e
    split_ifs at hs with c1 c2 c3 c4
    · exact Or.inl ⟨c1, hs, (congrArg Prod.snd c1).symm⟩
    · exact Or.inr (Or.inl ⟨c2, hs, (congrArg Prod.snd c2).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c3, hs, (congrArg Prod.snd c3).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c4, hs, (congrArg Prod.snd c4).symm⟩))
    · exact absurd hs hqe
  let β₁ : Fin 4 := if p.1.2.1 = α then p.1.2.2 else p.1.2.1
  let β₂ : Fin 4 := if q.1.2.1 = α then q.1.2.2 else q.1.2.1
  have hp_ax : (p.1.2.1 = α ∧ p.1.2.2 = β₁) ∨ (p.1.2.1 = β₁ ∧ p.1.2.2 = α) := by
    rcases hp_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact Or.inl ⟨h, by simp [β₁, h]⟩
    · have hne : p.1.2.1 ≠ α := fun k => ne_of_lt p.2 (k.trans h.symm)
      exact Or.inr ⟨by simp [β₁, hne], h⟩
    · exact Or.inl ⟨h, by simp [β₁, h]⟩
    · have hne : p.1.2.1 ≠ α := fun k => ne_of_lt p.2 (k.trans h.symm)
      exact Or.inr ⟨by simp [β₁, hne], h⟩
  have hq_ax : (q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α) := by
    rcases hq_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact Or.inl ⟨h, by simp [β₂, h]⟩
    · have hne : q.1.2.1 ≠ α := fun k => ne_of_lt q.2 (k.trans h.symm)
      exact Or.inr ⟨by simp [β₂, hne], h⟩
    · exact Or.inl ⟨h, by simp [β₂, h]⟩
    · have hne : q.1.2.1 ≠ α := fun k => ne_of_lt q.2 (k.trans h.symm)
      exact Or.inr ⟨by simp [β₂, hne], h⟩
  have hαβ1 : α ≠ β₁ := by
    rcases hp_ax with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact ne_of_lt p.2
    · rw [← h2, ← h1]; exact (ne_of_lt p.2).symm
  have hαβ2 : α ≠ β₂ := by
    rcases hq_ax with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact ne_of_lt q.2
    · rw [← h2, ← h1]; exact (ne_of_lt q.2).symm
  have hβ12 : β₁ ≠ β₂ := by
    intro h12
    apply hperp
    have hp2 : p.1.2.1 < p.1.2.2 := p.2
    have hq2 : q.1.2.1 < q.1.2.2 := q.2
    rcases hp_ax with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
      rcases hq_ax with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact Prod.ext (p1.trans q1.symm) (p2.trans (h12.trans q2.symm))
    · rw [p1, p2, h12] at hp2; rw [q1, q2] at hq2; exact absurd hp2 (lt_asymm hq2)
    · rw [p1, p2, h12] at hp2; rw [q1, q2] at hq2; exact absurd hp2 (lt_asymm hq2)
    · exact Prod.ext (p1.trans (h12.trans q1.symm)) (p2.trans q2.symm)
  rw [projPlaqZ4_mixed_eq hαβ1 hαβ2 hβ12 hp_ax hq_ax]
  have hp_site :
      (e.1 = p.1.1 ∧ plaqIncSignZ4 p e = (if p.1.2.1 = α then 1 else -1)) ∨
      (e.1 = shiftSiteZ4 p.1.1 β₁ ∧ plaqIncSignZ4 p e = -(if p.1.2.1 = α then 1 else -1)) := by
    rcases hp_cases with ⟨he, hs, h⟩ | ⟨he, hs, h⟩ | ⟨he, hs, h⟩ | ⟨he, hs, h⟩
    · exact Or.inl ⟨congrArg Prod.fst he, by simp [hs, h]⟩
    · have hne : p.1.2.1 ≠ α := fun k => ne_of_lt p.2 (k.trans h.symm)
      exact Or.inr ⟨by simpa [β₁, hne] using congrArg Prod.fst he, by simp [hs, hne]⟩
    · exact Or.inr ⟨by simpa [β₁, h] using congrArg Prod.fst he, by simp [hs, h]⟩
    · have hne : p.1.2.1 ≠ α := fun k => ne_of_lt p.2 (k.trans h.symm)
      exact Or.inl ⟨congrArg Prod.fst he, by simp [hs, hne]⟩
  have hq_site :
      (e.1 = q.1.1 ∧ plaqIncSignZ4 q e = (if q.1.2.1 = α then 1 else -1)) ∨
      (e.1 = shiftSiteZ4 q.1.1 β₂ ∧ plaqIncSignZ4 q e = -(if q.1.2.1 = α then 1 else -1)) := by
    rcases hq_cases with ⟨he, hs, h⟩ | ⟨he, hs, h⟩ | ⟨he, hs, h⟩ | ⟨he, hs, h⟩
    · exact Or.inl ⟨congrArg Prod.fst he, by simp [hs, h]⟩
    · have hne : q.1.2.1 ≠ α := fun k => ne_of_lt q.2 (k.trans h.symm)
      exact Or.inr ⟨by simpa [β₂, hne] using congrArg Prod.fst he, by simp [hs, hne]⟩
    · exact Or.inr ⟨by simpa [β₂, h] using congrArg Prod.fst he, by simp [hs, h]⟩
    · have hne : q.1.2.1 ≠ α := fun k => ne_of_lt q.2 (k.trans h.symm)
      exact Or.inl ⟨congrArg Prod.fst he, by simp [hs, hne]⟩
  have hd_s1_u2 : greenZ4 (unShiftSiteZ4 (unitSiteZ4 β₁) β₂) = greenZ4 (diagSiteZ4 0 1) :=
    (greenZ4_shift_unit_eq hβ12).2.1
  have hd_u1_u2 : greenZ4 (unShiftSiteZ4 (unShiftSiteZ4 originSiteZ4 β₁) β₂) = greenZ4 (diagSiteZ4 0 1) :=
    (greenZ4_shift_unit_eq hβ12).2.2.2
  have hd_s2_s1 : greenZ4 (shiftSiteZ4 (unitSiteZ4 β₂) β₁) = greenZ4 (diagSiteZ4 0 1) :=
    (greenZ4_shift_unit_eq hβ12.symm).1
  have hd_u1_s2 : greenZ4 (shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 β₁) β₂) = greenZ4 (diagSiteZ4 0 1) :=
    (greenZ4_shift_unit_eq hβ12).2.2.1
  have hmids := mixed_site_identities hβ12
  rcases hp_site with ⟨hep, hsp⟩ | ⟨hep, hsp⟩ <;>
    rcases hq_site with ⟨heq, hsq⟩ | ⟨heq, hsq⟩
  · have hz : subSiteZ4 p.1.1 q.1.1 = originSiteZ4 := by
      have hxy : p.1.1 = q.1.1 := hep.symm.trans heq
      ext κ; change p.1.1 κ - q.1.1 κ = 0; rw [hxy]; omega
    rw [hz, hsp, hsq]
    have hs1 : shiftSiteZ4 originSiteZ4 β₁ = unitSiteZ4 β₁ := rfl
    rw [hs1, (greenZ4_unit_eq β₁).1, (greenZ4_unit_eq β₂).2, hd_s1_u2]
    unfold contactTZ4; ring
  · have hz : subSiteZ4 p.1.1 q.1.1 = unitSiteZ4 β₂ := by
      have hxy : p.1.1 = shiftSiteZ4 q.1.1 β₂ := hep.symm.trans heq
      ext κ; rw [hxy]
      by_cases hκ : κ = β₂
      · subst hκ; simp [subSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4]
      · simp [subSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4, hκ]
    rw [hz, hsp, hsq]
    have hu : unShiftSiteZ4 (unitSiteZ4 β₂) β₂ = originSiteZ4 := unShiftSiteZ4_shiftSiteZ4 _ _
    rw [hu, hmids.1, (greenZ4_unit_eq β₂).1, (greenZ4_unit_eq β₁).1, hd_s2_s1]
    unfold contactTZ4; ring
  · have hz : subSiteZ4 p.1.1 q.1.1 = unShiftSiteZ4 originSiteZ4 β₁ := by
      have hxy : shiftSiteZ4 p.1.1 β₁ = q.1.1 := hep.symm.trans heq
      ext κ; have hc := congrFun hxy κ
      by_cases hκ : κ = β₁
      · subst hκ; simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4] at hc ⊢; omega
      · simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ] at hc ⊢; omega
    rw [hz, hsp, hsq]
    have hs : shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 β₁) β₁ = originSiteZ4 :=
      shiftSiteZ4_unShiftSiteZ4 _ _
    rw [hs, (greenZ4_unit_eq β₁).2, (greenZ4_unit_eq β₂).2, hd_u1_u2]
    unfold contactTZ4; ring
  · have hz : subSiteZ4 p.1.1 q.1.1 = shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 β₁) β₂ := by
      have hxy : shiftSiteZ4 p.1.1 β₁ = shiftSiteZ4 q.1.1 β₂ := hep.symm.trans heq
      ext κ; have hc := congrFun hxy κ
      by_cases h1 : κ = β₁
      · subst h1
        simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, Function.update_self,
          Function.update_of_ne hβ12] at hc ⊢
        omega
      · by_cases h2 : κ = β₂
        · subst h2
          simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, Function.update_self,
            Function.update_of_ne h1] at hc ⊢
          omega
        · simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4,
            Function.update_of_ne h1, Function.update_of_ne h2] at hc ⊢
          omega
    rw [hz, hsp, hsq]
    have hu2 : unShiftSiteZ4 (shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 β₁) β₂) β₂ =
        unShiftSiteZ4 originSiteZ4 β₁ := unShiftSiteZ4_shiftSiteZ4 _ _
    have hboth : unShiftSiteZ4 (unitSiteZ4 β₂) β₂ = originSiteZ4 := unShiftSiteZ4_shiftSiteZ4 _ _
    rw [hmids.2, hu2, hboth, hd_u1_s2, (greenZ4_unit_eq β₂).1, (greenZ4_unit_eq β₁).2]
    unfold contactTZ4; ring

/-- Parallel edge-sharing identity: whenever `p ≠ q` lie in the same plane (`p.1.2 = q.1.2`)
and share an edge `e` (`plaqIncSignZ4 p e ≠ 0` and `plaqIncSignZ4 q e ≠ 0`),
`plaqIncSignZ4 p e * plaqIncSignZ4 q e = -1` and `projPlaqZ4 p q = contactSZ4`. -/
theorem projPlaqZ4_parallel_share_edge {p q : PlaquetteZ4} {e : LinkZ4}
    (hpar : p.1.2 = q.1.2) (hne : p ≠ q)
    (hpe : plaqIncSignZ4 p e ≠ 0) (hqe : plaqIncSignZ4 q e ≠ 0) :
    plaqIncSignZ4 p e * plaqIncSignZ4 q e = -1 ∧ projPlaqZ4 p q = contactSZ4 := by
  have hp_eq := plaqIncSignZ4_eq p e
  have hq_eq := plaqIncSignZ4_eq q e
  rw [hpar] at hp_eq
  have hne_μν : q.1.2.1 ≠ q.1.2.2 := ne_of_lt q.2
  have hpq_site : p.1.1 ≠ q.1.1 := fun hs =>
    hne (Subtype.ext (Prod.ext hs hpar))
  have hshift_inj : ∀ {x y : SiteZ4} {α : Fin 4}, shiftSiteZ4 x α = shiftSiteZ4 y α → x = y := by
    intro x y α h; ext κ; have hc := congrFun h κ
    by_cases hκ : κ = α
    · subst hκ; simp [shiftSiteZ4] at hc; omega
    · simp [shiftSiteZ4, hκ] at hc; exact hc
  split_ifs at hp_eq with p1 p2 p3 p4 <;>
    split_ifs at hq_eq with q1 q2 q3 q4
  all_goals try exact absurd hp_eq hpe
  all_goals try exact absurd hq_eq hqe
  all_goals try exact absurd (Prod.mk.inj (p1.symm.trans q1)).1 hpq_site
  all_goals try exact absurd (Prod.mk.inj (p4.symm.trans q4)).1 hpq_site
  all_goals try exact absurd (Prod.mk.inj (p1.symm.trans q2)).2 hne_μν
  all_goals try exact absurd (Prod.mk.inj (p1.symm.trans q4)).2 hne_μν
  all_goals try exact absurd (Prod.mk.inj (p2.symm.trans q1)).2 hne_μν.symm
  all_goals try exact absurd (Prod.mk.inj (p2.symm.trans q3)).2 hne_μν.symm
  all_goals try exact absurd (Prod.mk.inj (p3.symm.trans q2)).2 hne_μν
  all_goals try exact absurd (Prod.mk.inj (p3.symm.trans q4)).2 hne_μν
  all_goals try exact absurd (Prod.mk.inj (p4.symm.trans q1)).2 hne_μν.symm
  all_goals try exact absurd (Prod.mk.inj (p4.symm.trans q3)).2 hne_μν.symm
  all_goals try exact absurd (hshift_inj (Prod.mk.inj (p2.symm.trans q2)).1) hpq_site
  all_goals try exact absurd (hshift_inj (Prod.mk.inj (p3.symm.trans q3)).1) hpq_site
  · refine ⟨by rw [hp_eq, hq_eq]; ring, ?_⟩
    have hz : subSiteZ4 p.1.1 q.1.1 = unitSiteZ4 q.1.2.2 := by
      have hxy := (Prod.mk.inj (p1.symm.trans q3)).1
      ext κ; rw [hxy]
      by_cases hκ : κ = q.1.2.2 <;> simp [subSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4, hκ]
    rw [projPlaqZ4_parallel_unit_eq hpar q.1.2.2 (Or.inl hz)]; simp
  · refine ⟨by rw [hp_eq, hq_eq]; ring, ?_⟩
    have hz : subSiteZ4 p.1.1 q.1.1 = unShiftSiteZ4 originSiteZ4 q.1.2.1 := by
      have hxy := (Prod.mk.inj (p2.symm.trans q4)).1
      ext κ; have hc := congrFun hxy κ
      by_cases hκ : κ = q.1.2.1 <;>
        simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ] at hc ⊢ <;> omega
    rw [projPlaqZ4_parallel_unit_eq hpar q.1.2.1 (Or.inr hz)]; simp
  · refine ⟨by rw [hp_eq, hq_eq]; ring, ?_⟩
    have hz : subSiteZ4 p.1.1 q.1.1 = unShiftSiteZ4 originSiteZ4 q.1.2.2 := by
      have hxy := (Prod.mk.inj (p3.symm.trans q1)).1
      ext κ; have hc := congrFun hxy κ
      by_cases hκ : κ = q.1.2.2 <;>
        simp [subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4, hκ] at hc ⊢ <;> omega
    rw [projPlaqZ4_parallel_unit_eq hpar q.1.2.2 (Or.inr hz)]; simp
  · refine ⟨by rw [hp_eq, hq_eq]; ring, ?_⟩
    have hz : subSiteZ4 p.1.1 q.1.1 = unitSiteZ4 q.1.2.1 := by
      have hxy := (Prod.mk.inj (p4.symm.trans q2)).1
      ext κ; rw [hxy]
      by_cases hκ : κ = q.1.2.1 <;> simp [subSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4, hκ]
    rw [projPlaqZ4_parallel_unit_eq hpar q.1.2.1 (Or.inl hz)]; simp

private def compAxis1 (μ ν : Fin 4) : Fin 4 :=
  if μ ≠ 0 ∧ ν ≠ 0 then 0
  else if μ ≠ 1 ∧ ν ≠ 1 then 1
  else 2

private def compAxis2 (μ ν : Fin 4) : Fin 4 :=
  if μ ≠ 3 ∧ ν ≠ 3 then 3
  else if μ ≠ 2 ∧ ν ≠ 2 then 2
  else 1

private theorem compAxes_spec {μ ν : Fin 4} (h : μ < ν) :
    compAxis1 μ ν < compAxis2 μ ν ∧
      compAxis1 μ ν ≠ μ ∧ compAxis1 μ ν ≠ ν ∧
      compAxis2 μ ν ≠ μ ∧ compAxis2 μ ν ≠ ν ∧
      ∀ κ : Fin 4, κ = μ ∨ κ = ν ∨ κ = compAxis1 μ ν ∨ κ = compAxis2 μ ν := by
  fin_cases μ <;> fin_cases ν <;> revert h <;> decide

private theorem exists_fourth_axis {α β₁ β₂ : Fin 4}
    (h1 : α ≠ β₁) (h2 : α ≠ β₂) (h3 : β₁ ≠ β₂) :
    ∃ δ : Fin 4, α ≠ δ ∧ β₁ ≠ δ ∧ β₂ ≠ δ := by
  fin_cases α <;> fin_cases β₁ <;> fin_cases β₂ <;> revert h1 h2 h3 <;> decide

private theorem four_axes_cover {α β₁ β₂ δ : Fin 4}
    (hαβ1 : α ≠ β₁) (hαβ2 : α ≠ β₂) (hαδ : α ≠ δ)
    (hβ12 : β₁ ≠ β₂) (hβ1δ : β₁ ≠ δ) (hβ2δ : β₂ ≠ δ) (κ : Fin 4) :
    κ = α ∨ κ = β₁ ∨ κ = β₂ ∨ κ = δ := by
  fin_cases α <;> fin_cases β₁ <;> fin_cases β₂ <;> fin_cases δ <;> fin_cases κ <;>
    revert hαβ1 hαβ2 hαδ hβ12 hβ1δ hβ2δ <;> decide

private def mkUnorientedPlaqZ4 (x : SiteZ4) (α β : Fin 4) (h : α ≠ β) : PlaquetteZ4 :=
  if hlt : α < β then ⟨(x, α, β), hlt⟩
  else ⟨(x, β, α), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private theorem mkUnorientedPlaqZ4_axes (x : SiteZ4) (α β : Fin 4) (h : α ≠ β) :
    ((mkUnorientedPlaqZ4 x α β h).1.2.1 = α ∧ (mkUnorientedPlaqZ4 x α β h).1.2.2 = β) ∨
      ((mkUnorientedPlaqZ4 x α β h).1.2.1 = β ∧ (mkUnorientedPlaqZ4 x α β h).1.2.2 = α) := by
  unfold mkUnorientedPlaqZ4
  split_ifs with hlt
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem mkUnorientedPlaqZ4_site (x : SiteZ4) (α β : Fin 4) (h : α ≠ β) :
    (mkUnorientedPlaqZ4 x α β h).1.1 = x := by
  unfold mkUnorientedPlaqZ4; split_ifs <;> rfl

/-- Canonical 4-argument mixed-plane Green difference
`M(A, B, C, D) = G(A, B, C, D) - G(A, B + 1, C, D) - G(A, B, C - 1, D) + G(A, B + 1, C - 1, D)`. -/
private noncomputable def mixedKernelZ4 (A B C D : ℤ) : ℝ :=
  greenZ4 ![A, B, C, D] - greenZ4 ![A, B + 1, C, D] -
    greenZ4 ![A, B, C - 1, D] + greenZ4 ![A, B + 1, C - 1, D]

private theorem sq_projPlaqZ4_mixed_eq_mixedKernelZ4 {p q : PlaquetteZ4} {α β₁ β₂ δ : Fin 4}
    (hαβ1 : α ≠ β₁) (hαβ2 : α ≠ β₂) (hαδ : α ≠ δ)
    (hβ12 : β₁ ≠ β₂) (hβ1δ : β₁ ≠ δ) (hβ2δ : β₂ ≠ δ)
    (hp_axes : (p.1.2.1 = α ∧ p.1.2.2 = β₁) ∨ (p.1.2.1 = β₁ ∧ p.1.2.2 = α))
    (hq_axes : (q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α)) :
    projPlaqZ4 p q ^ 2 =
      mixedKernelZ4 (subSiteZ4 p.1.1 q.1.1 α) (subSiteZ4 p.1.1 q.1.1 β₁)
        (subSiteZ4 p.1.1 q.1.1 β₂) (subSiteZ4 p.1.1 q.1.1 δ) ^ 2 := by
  rw [projPlaqZ4_mixed_eq hαβ1 hαβ2 hβ12 hp_axes hq_axes]
  let f : Fin 4 → Fin 4 := ![α, β₁, β₂, δ]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> try rfl
    all_goals exfalso; first
      | exact hαβ1 hij | exact hαβ2 hij | exact hαδ hij
      | exact hαβ1 hij.symm | exact hβ12 hij | exact hβ1δ hij
      | exact hαβ2 hij.symm | exact hβ12 hij.symm | exact hβ2δ hij
      | exact hαδ hij.symm | exact hβ1δ hij.symm | exact hβ2δ hij.symm
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have hσ0 : σ 0 = α := rfl
  have hσ1 : σ 1 = β₁ := rfl
  have hσ2 : σ 2 = β₂ := rfl
  have hσ3 : σ 3 = δ := rfl
  let z := subSiteZ4 p.1.1 q.1.1
  have hg1 : greenZ4 z = greenZ4 ![z α, z β₁, z β₂, z δ] := by
    have hs := greenZ4_hypercube_symm σ (fun _ => false) z
    have heq : (fun κ => (if false then (-1 : ℤ) else 1) * z (σ κ)) = ![z α, z β₁, z β₂, z δ] := by
      ext κ; fin_cases κ <;> simp [hσ0, hσ1, hσ2, hσ3]
    rw [heq] at hs; exact hs.symm
  have hg2 : greenZ4 (shiftSiteZ4 z β₁) = greenZ4 ![z α, z β₁ + 1, z β₂, z δ] := by
    have hs := greenZ4_hypercube_symm σ (fun _ => false) (shiftSiteZ4 z β₁)
    have heq : (fun κ => (if false then (-1 : ℤ) else 1) * shiftSiteZ4 z β₁ (σ κ)) =
        ![z α, z β₁ + 1, z β₂, z δ] := by
      ext κ; fin_cases κ <;>
        simp [hσ0, hσ1, hσ2, hσ3, shiftSiteZ4, hαβ1, hβ12.symm, hβ1δ.symm]
    rw [heq] at hs; exact hs.symm
  have hg3 : greenZ4 (unShiftSiteZ4 z β₂) = greenZ4 ![z α, z β₁, z β₂ - 1, z δ] := by
    have hs := greenZ4_hypercube_symm σ (fun _ => false) (unShiftSiteZ4 z β₂)
    have heq : (fun κ => (if false then (-1 : ℤ) else 1) * unShiftSiteZ4 z β₂ (σ κ)) =
        ![z α, z β₁, z β₂ - 1, z δ] := by
      ext κ; fin_cases κ <;>
        simp [hσ0, hσ1, hσ2, hσ3, unShiftSiteZ4, hαβ2, hβ12, hβ2δ.symm]
    rw [heq] at hs; exact hs.symm
  have hg4 : greenZ4 (unShiftSiteZ4 (shiftSiteZ4 z β₁) β₂) =
      greenZ4 ![z α, z β₁ + 1, z β₂ - 1, z δ] := by
    have hs := greenZ4_hypercube_symm σ (fun _ => false) (unShiftSiteZ4 (shiftSiteZ4 z β₁) β₂)
    have heq : (fun κ => (if false then (-1 : ℤ) else 1) *
        unShiftSiteZ4 (shiftSiteZ4 z β₁) β₂ (σ κ)) =
        ![z α, z β₁ + 1, z β₂ - 1, z δ] := by
      ext κ; fin_cases κ <;>
        simp [hσ0, hσ1, hσ2, hσ3, unShiftSiteZ4, shiftSiteZ4,
          hαβ1, hαβ2, hβ12, hβ12.symm, hβ1δ.symm, hβ2δ.symm]
    rw [heq] at hs; exact hs.symm
  change (-(if p.1.2.1 = α then (1 : ℝ) else -1) * (if q.1.2.1 = α then (1 : ℝ) else -1) *
    (greenZ4 z - greenZ4 (shiftSiteZ4 z β₁) - greenZ4 (unShiftSiteZ4 z β₂) +
      greenZ4 (unShiftSiteZ4 (shiftSiteZ4 z β₁) β₂))) ^ 2 =
    mixedKernelZ4 (z α) (z β₁) (z β₂) (z δ) ^ 2
  rw [hg1, hg2, hg3, hg4]
  unfold mixedKernelZ4
  split_ifs <;> ring

private theorem mixedKernelZ4_flip_B (A B C D : ℤ) :
    mixedKernelZ4 A (-1 - B) C D = -mixedKernelZ4 A B C D := by
  unfold mixedKernelZ4
  let sgn : Fin 4 → Bool := ![false, true, false, false]
  have h1 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, -1 - B, C, D]
  have h2 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, -1 - B + 1, C, D]
  have h3 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, -1 - B, C - 1, D]
  have h4 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, -1 - B + 1, C - 1, D]
  have e1 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, -1 - B, C, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B + 1, C, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  have e2 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, -1 - B + 1, C, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B, C, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  have e3 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, -1 - B, C - 1, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B + 1, C - 1, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  have e4 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, -1 - B + 1, C - 1, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B, C - 1, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  linarith

private theorem mixedKernelZ4_flip_C (A B C D : ℤ) :
    mixedKernelZ4 A B (1 - C) D = -mixedKernelZ4 A B C D := by
  unfold mixedKernelZ4
  let sgn : Fin 4 → Bool := ![false, false, true, false]
  have h1 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, B, 1 - C, D]
  have h2 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, B + 1, 1 - C, D]
  have h3 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, B, 1 - C - 1, D]
  have h4 := greenZ4_hypercube_symm (Equiv.refl _) sgn ![A, B + 1, 1 - C - 1, D]
  have e1 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, B, 1 - C, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B, C - 1, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  have e2 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, B + 1, 1 - C, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B + 1, C - 1, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  have e3 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, B, 1 - C - 1, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B, C, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  have e4 : (fun κ => (if sgn κ then (-1 : ℤ) else 1) * (![A, B + 1, 1 - C - 1, D] : SiteZ4) ((Equiv.refl _) κ)) =
      ![A, B + 1, C, D] := by ext κ; fin_cases κ <;> dsimp [sgn] <;> omega
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  linarith

private theorem mixedKernelZ4_zero : mixedKernelZ4 0 0 0 0 = contactTZ4 := by
  unfold mixedKernelZ4
  have e0 : (![0, 0, 0, 0] : SiteZ4) = originSiteZ4 := by ext κ; fin_cases κ <;> rfl
  have e1 : (![0, (0 : ℤ) + 1, 0, 0] : SiteZ4) = unitSiteZ4 1 := by
    ext κ; fin_cases κ <;> decide
  have e2 : (![0, 0, (0 : ℤ) - 1, 0] : SiteZ4) = unShiftSiteZ4 originSiteZ4 2 := by
    ext κ; fin_cases κ <;> decide
  have e3 : greenZ4 ![0, (0 : ℤ) + 1, (0 : ℤ) - 1, 0] = greenZ4 (diagSiteZ4 0 1) :=
    greenZ4_two_ones_eq (μ := 1) (ν := 2) (by decide) (by decide) (by decide)
      (fun κ h1 h2 => by fin_cases κ <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
  rw [e0, e1, e2, e3, (greenZ4_unit_eq 1).1, (greenZ4_unit_eq 2).2]
  unfold contactTZ4; ring

/-- Helper record for the 4 distinct ordered axes `(α, β₁, β₂, δ)` of `mixedOrbitElem q`. -/
private theorem mixedOrbitAxes_ne (q : PlaquetteZ4) (b1 b2 : Bool) :
    let α : Fin 4 := if b1 then q.1.2.2 else q.1.2.1
    let β₂ : Fin 4 := if b1 then q.1.2.1 else q.1.2.2
    let β₁ : Fin 4 := if b2 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
    let δ : Fin 4 := if b2 then compAxis1 q.1.2.1 q.1.2.2 else compAxis2 q.1.2.1 q.1.2.2
    α ≠ β₁ ∧ α ≠ β₂ ∧ α ≠ δ ∧ β₁ ≠ β₂ ∧ β₁ ≠ δ ∧ β₂ ≠ δ ∧
      (α = q.1.2.1 ∧ β₂ = q.1.2.2 ∨ α = q.1.2.2 ∧ β₂ = q.1.2.1) ∧
      (β₁ = compAxis1 q.1.2.1 q.1.2.2 ∧ δ = compAxis2 q.1.2.1 q.1.2.2 ∨
        β₁ = compAxis2 q.1.2.1 q.1.2.2 ∧ δ = compAxis1 q.1.2.1 q.1.2.2) := by
  have hs := compAxes_spec q.2
  have hμν : q.1.2.1 ≠ q.1.2.2 := ne_of_lt q.2
  have hγ : compAxis1 q.1.2.1 q.1.2.2 ≠ compAxis2 q.1.2.1 q.1.2.2 := ne_of_lt hs.1
  rcases b1 <;> rcases b2 <;> dsimp only
  · exact ⟨hs.2.1.symm, hμν, hs.2.2.2.1.symm, hs.2.2.1, hγ, hs.2.2.2.2.1.symm,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hs.2.2.2.1.symm, hμν, hs.2.1.symm, hs.2.2.2.2.1, hγ.symm, hs.2.2.1.symm,
      Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨hs.2.2.1.symm, hμν.symm, hs.2.2.2.2.1.symm, hs.2.1, hγ, hs.2.2.2.1.symm,
      Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hs.2.2.2.2.1.symm, hμν.symm, hs.2.2.1.symm, hs.2.2.2.1, hγ.symm, hs.2.1.symm,
      Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The 16-element symmetry orbit in the 4 mixed planes of `q`, indexed by
`(bShared, bComp, bFlipB, bFlipC) : Bool × Bool × Bool × Bool`. -/
private def mixedOrbitElem (q : PlaquetteZ4) (A B C D : ℤ)
    (idx : Bool × Bool × Bool × Bool) : PlaquetteZ4 :=
  let α : Fin 4 := if idx.1 then q.1.2.2 else q.1.2.1
  let β₂ : Fin 4 := if idx.1 then q.1.2.1 else q.1.2.2
  let β₁ : Fin 4 := if idx.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
  let B' : ℤ := if idx.2.2.1 then -1 - B else B
  let C' : ℤ := if idx.2.2.2 then 1 - C else C
  let x : SiteZ4 := fun κ =>
    q.1.1 κ + (if κ = α then A else if κ = β₁ then B' else if κ = β₂ then C' else D)
  mkUnorientedPlaqZ4 x α β₁ (mixedOrbitAxes_ne q idx.1 idx.2.1).1

private theorem mixedOrbitElem_same_plane {q : PlaquetteZ4}
    {A1 B1 C1 D1 A2 B2 C2 D2 : ℤ}
    {idx1 idx2 : Bool × Bool × Bool × Bool}
    (hplane : (mixedOrbitElem q A1 B1 C1 D1 idx1).1.2 =
      (mixedOrbitElem q A2 B2 C2 D2 idx2).1.2) :
    idx1.1 = idx2.1 ∧ idx1.2.1 = idx2.2.1 := by
  have hs := compAxes_spec q.2
  have hne_μν : q.1.2.1 ≠ q.1.2.2 := ne_of_lt q.2
  have hne_γ : compAxis1 q.1.2.1 q.1.2.2 ≠ compAxis2 q.1.2.1 q.1.2.2 := ne_of_lt hs.1
  have ha1 := mixedOrbitAxes_ne q idx1.1 idx1.2.1
  have ha2 := mixedOrbitAxes_ne q idx2.1 idx2.2.1
  let α1 : Fin 4 := if idx1.1 then q.1.2.2 else q.1.2.1
  let β1_1 : Fin 4 := if idx1.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
  let α2 : Fin 4 := if idx2.1 then q.1.2.2 else q.1.2.1
  let β1_2 : Fin 4 := if idx2.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
  have hp1 : ((mixedOrbitElem q A1 B1 C1 D1 idx1).1.2.1 = α1 ∧
        (mixedOrbitElem q A1 B1 C1 D1 idx1).1.2.2 = β1_1) ∨
      ((mixedOrbitElem q A1 B1 C1 D1 idx1).1.2.1 = β1_1 ∧
        (mixedOrbitElem q A1 B1 C1 D1 idx1).1.2.2 = α1) := by
    unfold mixedOrbitElem
    exact mkUnorientedPlaqZ4_axes _ α1 β1_1 ha1.1
  have hp2 : ((mixedOrbitElem q A2 B2 C2 D2 idx2).1.2.1 = α2 ∧
        (mixedOrbitElem q A2 B2 C2 D2 idx2).1.2.2 = β1_2) ∨
      ((mixedOrbitElem q A2 B2 C2 D2 idx2).1.2.1 = β1_2 ∧
        (mixedOrbitElem q A2 B2 C2 D2 idx2).1.2.2 = α2) := by
    unfold mixedOrbitElem
    exact mkUnorientedPlaqZ4_axes _ α2 β1_2 ha2.1
  rcases idx1 with ⟨b1_1, b2_1, b3_1, b4_1⟩
  rcases idx2 with ⟨b1_2, b2_2, b3_2, b4_2⟩
  have hα1_ne_β2 : α1 ≠ β1_2 := by
    dsimp only [α1, β1_2]
    rcases b1_1 <;> rcases b2_2
    · exact hs.2.1.symm
    · exact hs.2.2.2.1.symm
    · exact hs.2.2.1.symm
    · exact hs.2.2.2.2.1.symm
  have hβ1_ne_α2 : β1_1 ≠ α2 := by
    dsimp only [β1_1, α2]
    rcases b2_1 <;> rcases b1_2
    · exact hs.2.1
    · exact hs.2.2.1
    · exact hs.2.2.2.1
    · exact hs.2.2.2.2.1
  rw [hplane] at hp1
  have hα_eq : α1 = α2 := by
    rcases hp1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hp2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e1.symm.trans f1
    · exfalso; exact hα1_ne_β2 (e1.symm.trans f1)
    · exfalso; exact hα1_ne_β2 (e2.symm.trans f2)
    · exact e2.symm.trans f2
  have hβ_eq : β1_1 = β1_2 := by
    rcases hp1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hp2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e2.symm.trans f2
    · exfalso; exact hβ1_ne_α2 (e2.symm.trans f2)
    · exfalso; exact hβ1_ne_α2 (e1.symm.trans f1)
    · exact e1.symm.trans f1
  have hb1 : b1_1 = b1_2 := by
    dsimp only [α1, α2] at hα_eq
    rcases b1_1 <;> rcases b1_2
    · rfl
    · exact absurd hα_eq hne_μν
    · exact absurd hα_eq hne_μν.symm
    · rfl
  have hb2 : b2_1 = b2_2 := by
    dsimp only [β1_1, β1_2] at hβ_eq
    rcases b2_1 <;> rcases b2_2
    · rfl
    · exact absurd hβ_eq hne_γ
    · exact absurd hβ_eq hne_γ.symm
    · rfl
  exact ⟨hb1, hb2⟩

private theorem mixedOrbitElem_spec (q : PlaquetteZ4) (A B C D : ℤ) :
    Function.Injective (mixedOrbitElem q A B C D) ∧
      (∀ idx, (mixedOrbitElem q A B C D idx).1.2 ≠ q.1.2) ∧
      (∀ idx, projPlaqZ4 (mixedOrbitElem q A B C D idx) q ^ 2 = mixedKernelZ4 A B C D ^ 2) := by
  have hs := compAxes_spec q.2
  refine ⟨?_, ?_, ?_⟩
  · intro idx1 idx2 heq
    obtain ⟨hb1, hb2⟩ := mixedOrbitElem_same_plane (congrArg (fun r => r.1.2) heq)
    have hsite_eq : (mixedOrbitElem q A B C D idx1).1.1 =
        (mixedOrbitElem q A B C D idx2).1.1 := congrArg (fun r => r.1.1) heq
    unfold mixedOrbitElem at hsite_eq
    rw [mkUnorientedPlaqZ4_site, mkUnorientedPlaqZ4_site] at hsite_eq
    simp only [hb1, hb2] at hsite_eq
    have ha2 := mixedOrbitAxes_ne q idx2.1 idx2.2.1
    let α2 : Fin 4 := if idx2.1 then q.1.2.2 else q.1.2.1
    let β2_2 : Fin 4 := if idx2.1 then q.1.2.1 else q.1.2.2
    let β1_2 : Fin 4 := if idx2.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
    have h12 : β1_2 ≠ α2 := ha2.1.symm
    have h21 : β2_2 ≠ α2 := ha2.2.1.symm
    have h22 : β2_2 ≠ β1_2 := ha2.2.2.2.1.symm
    have hx_β1 := congrFun hsite_eq β1_2
    dsimp only [α2, β1_2] at h12 hx_β1
    simp [h12] at hx_β1
    have hb3 : idx1.2.2.1 = idx2.2.2.1 := by
      rcases h1 : idx1.2.2.1 <;> rcases h2 : idx2.2.2.1 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hx_β1 <;>
        first | rfl | omega
    have hx_β2 := congrFun hsite_eq β2_2
    dsimp only [α2, β1_2, β2_2] at h21 h22 hx_β2
    simp [h21, h22] at hx_β2
    have hb4 : idx1.2.2.2 = idx2.2.2.2 := by
      rcases h1 : idx1.2.2.2 <;> rcases h2 : idx2.2.2.2 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hx_β2 <;>
        first | rfl | omega
    rcases idx1 with ⟨a1, b1, c1, d1⟩
    rcases idx2 with ⟨a2, b2, c2, d2⟩
    dsimp only at hb1 hb2 hb3 hb4
    subst hb1 hb2 hb3 hb4; rfl
  · intro idx
    have ha := mixedOrbitAxes_ne q idx.1 idx.2.1
    let α : Fin 4 := if idx.1 then q.1.2.2 else q.1.2.1
    let β₁ : Fin 4 := if idx.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
    intro hpeq
    have hax : ((mixedOrbitElem q A B C D idx).1.2.1 = α ∧
          (mixedOrbitElem q A B C D idx).1.2.2 = β₁) ∨
        ((mixedOrbitElem q A B C D idx).1.2.1 = β₁ ∧
          (mixedOrbitElem q A B C D idx).1.2.2 = α) := by
      unfold mixedOrbitElem
      exact mkUnorientedPlaqZ4_axes _ α β₁ ha.1
    rw [hpeq] at hax
    rcases hax with ⟨_, hβ⟩ | ⟨hβ, _⟩
    · rcases ha.2.2.2.2.2.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hs.2.2.1 (h1.symm.trans hβ.symm)
      · exact hs.2.2.2.2.1 (h1.symm.trans hβ.symm)
    · rcases ha.2.2.2.2.2.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hs.2.1 (h1.symm.trans hβ.symm)
      · exact hs.2.2.2.1 (h1.symm.trans hβ.symm)
  · intro idx
    have ha := mixedOrbitAxes_ne q idx.1 idx.2.1
    let α : Fin 4 := if idx.1 then q.1.2.2 else q.1.2.1
    let β₂ : Fin 4 := if idx.1 then q.1.2.1 else q.1.2.2
    let β₁ : Fin 4 := if idx.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
    let δ : Fin 4 := if idx.2.1 then compAxis1 q.1.2.1 q.1.2.2 else compAxis2 q.1.2.1 q.1.2.2
    let B' : ℤ := if idx.2.2.1 then -1 - B else B
    let C' : ℤ := if idx.2.2.2 then 1 - C else C
    have hp_ax : ((mixedOrbitElem q A B C D idx).1.2.1 = α ∧
          (mixedOrbitElem q A B C D idx).1.2.2 = β₁) ∨
        ((mixedOrbitElem q A B C D idx).1.2.1 = β₁ ∧
          (mixedOrbitElem q A B C D idx).1.2.2 = α) := by
      unfold mixedOrbitElem
      exact mkUnorientedPlaqZ4_axes _ α β₁ ha.1
    have hq_ax : (q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α) :=
      ha.2.2.2.2.2.2.1.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩)
    rw [sq_projPlaqZ4_mixed_eq_mixedKernelZ4 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1
      hp_ax hq_ax]
    have n_β1_α : β₁ ≠ α := ha.1.symm
    have n_β2_α : β₂ ≠ α := ha.2.1.symm
    have n_β2_β1 : β₂ ≠ β₁ := ha.2.2.2.1.symm
    have n_δ_α : δ ≠ α := ha.2.2.1.symm
    have n_δ_β1 : δ ≠ β₁ := ha.2.2.2.2.1.symm
    have n_δ_β2 : δ ≠ β₂ := ha.2.2.2.2.2.1.symm
    have hzα : subSiteZ4 (mixedOrbitElem q A B C D idx).1.1 q.1.1 α = A := by
      unfold mixedOrbitElem; rw [mkUnorientedPlaqZ4_site]
      change (q.1.1 α + (if α = α then A else _)) - q.1.1 α = A
      simp only [↓reduceIte]; omega
    have hzβ1 : subSiteZ4 (mixedOrbitElem q A B C D idx).1.1 q.1.1 β₁ = B' := by
      unfold mixedOrbitElem; rw [mkUnorientedPlaqZ4_site]
      change (q.1.1 β₁ + (if β₁ = α then A else if β₁ = β₁ then B' else _)) - q.1.1 β₁ = B'
      simp only [n_β1_α, ↓reduceIte]; omega
    have hzβ2 : subSiteZ4 (mixedOrbitElem q A B C D idx).1.1 q.1.1 β₂ = C' := by
      unfold mixedOrbitElem; rw [mkUnorientedPlaqZ4_site]
      change (q.1.1 β₂ + (if β₂ = α then A else if β₂ = β₁ then B' else if β₂ = β₂ then C' else D)) -
        q.1.1 β₂ = C'
      simp only [n_β2_α, n_β2_β1, ↓reduceIte]; omega
    have hzδ : subSiteZ4 (mixedOrbitElem q A B C D idx).1.1 q.1.1 δ = D := by
      unfold mixedOrbitElem; rw [mkUnorientedPlaqZ4_site]
      change (q.1.1 δ + (if δ = α then A else if δ = β₁ then B' else if δ = β₂ then C' else D)) -
        q.1.1 δ = D
      simp only [n_δ_α, n_δ_β1, n_δ_β2, ↓reduceIte]; omega
    rw [hzα, hzβ1, hzβ2, hzδ]
    dsimp only [B', C']
    rcases idx.2.2.1 <;> rcases idx.2.2.2 <;>
      simp [mixedKernelZ4_flip_B, mixedKernelZ4_flip_C]

/-- Every mixed-plane non-contact plaquette pair (`p.1.2 ≠ q.1.2`, sharing no boundary edge)
satisfies `|projPlaqZ4 p q| ≤ 1 / 24`. -/
theorem abs_projPlaqZ4_mixed_noncontact_le {p q : PlaquetteZ4}
    (hperp : p.1.2 ≠ q.1.2)
    (hno_edge : ∀ e : LinkZ4, plaqIncSignZ4 p e = 0 ∨ plaqIncSignZ4 q e = 0) :
    |projPlaqZ4 p q| ≤ 1 / 24 := by
  by_cases hshare :
      p.1.2.1 = q.1.2.1 ∨ p.1.2.1 = q.1.2.2 ∨ p.1.2.2 = q.1.2.1 ∨ p.1.2.2 = q.1.2.2
  · obtain ⟨α, β₁, β₂, δ, hαβ1, hαβ2, hαδ, hβ12, hβ1δ, hβ2δ, hp_ax, hq_ax⟩ :
        ∃ α β₁ β₂ δ : Fin 4,
          α ≠ β₁ ∧ α ≠ β₂ ∧ α ≠ δ ∧ β₁ ≠ β₂ ∧ β₁ ≠ δ ∧ β₂ ≠ δ ∧
          ((p.1.2.1 = α ∧ p.1.2.2 = β₁) ∨ (p.1.2.1 = β₁ ∧ p.1.2.2 = α)) ∧
          ((q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α)) := by
      let α : Fin 4 := if p.1.2.1 = q.1.2.1 ∨ p.1.2.1 = q.1.2.2 then p.1.2.1 else p.1.2.2
      let β₁ : Fin 4 := if p.1.2.1 = q.1.2.1 ∨ p.1.2.1 = q.1.2.2 then p.1.2.2 else p.1.2.1
      have hp_ax : (p.1.2.1 = α ∧ p.1.2.2 = β₁) ∨ (p.1.2.1 = β₁ ∧ p.1.2.2 = α) := by
        dsimp [α, β₁]; split_ifs <;> simp
      have hα_in_q : α = q.1.2.1 ∨ α = q.1.2.2 := by
        dsimp [α]; split_ifs with h
        · exact h
        · rcases hshare with h1 | h2 | h3 | h4
          · exact absurd (Or.inl h1) h
          · exact absurd (Or.inr h2) h
          · exact Or.inl h3
          · exact Or.inr h4
      let β₂ : Fin 4 := if q.1.2.1 = α then q.1.2.2 else q.1.2.1
      have hq_ax : (q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α) := by
        rcases hα_in_q with h | h
        · exact Or.inl ⟨h.symm, by simp [β₂, h.symm]⟩
        · have hne : q.1.2.1 ≠ α := fun k => ne_of_lt q.2 (k.trans h)
          exact Or.inr ⟨by simp [β₂, hne], h.symm⟩
      have hαβ1 : α ≠ β₁ := by
        rcases hp_ax with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [← e1, ← e2]; exact ne_of_lt p.2
        · rw [← e2, ← e1]; exact (ne_of_lt p.2).symm
      have hαβ2 : α ≠ β₂ := by
        rcases hq_ax with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [← e1, ← e2]; exact ne_of_lt q.2
        · rw [← e2, ← e1]; exact (ne_of_lt q.2).symm
      have hβ12 : β₁ ≠ β₂ := by
        intro h12; apply hperp
        have hp2 : p.1.2.1 < p.1.2.2 := p.2
        have hq2 : q.1.2.1 < q.1.2.2 := q.2
        rcases hp_ax with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hq_ax with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact Prod.ext (p1.trans q1.symm) (p2.trans (h12.trans q2.symm))
        · rw [p1, p2, h12] at hp2; rw [q1, q2] at hq2; exact absurd hp2 (lt_asymm hq2)
        · rw [p1, p2, h12] at hp2; rw [q1, q2] at hq2; exact absurd hp2 (lt_asymm hq2)
        · exact Prod.ext (p1.trans (h12.trans q1.symm)) (p2.trans q2.symm)
      obtain ⟨δ, hαδ, hβ1δ, hβ2δ⟩ := exists_fourth_axis hαβ1 hαβ2 hβ12
      exact ⟨α, β₁, β₂, δ, hαβ1, hαβ2, hαδ, hβ12, hβ1δ, hβ2δ, hp_ax, hq_ax⟩
    let z := subSiteZ4 p.1.1 q.1.1
    let A := z α; let B := z β₁; let C := z β₂; let D := z δ
    have hp_sq : projPlaqZ4 p q ^ 2 = mixedKernelZ4 A B C D ^ 2 :=
      sq_projPlaqZ4_mixed_eq_mixedKernelZ4 hαβ1 hαβ2 hαδ hβ12 hβ1δ hβ2δ hp_ax hq_ax
    have hnot_contact : ¬(A = 0 ∧ (B = 0 ∨ B = -1) ∧ (C = 0 ∨ C = 1) ∧ D = 0) := by
      rintro ⟨hA, hB, hC, hD⟩
      let ep : SiteZ4 := if B = 0 then p.1.1 else shiftSiteZ4 p.1.1 β₁
      let eqs : SiteZ4 := if C = 0 then q.1.1 else shiftSiteZ4 q.1.1 β₂
      have hsite : ep = eqs := by
        ext κ
        have hall := four_axes_cover hαβ1 hαβ2 hαδ hβ12 hβ1δ hβ2δ κ
        dsimp [ep, eqs]
        rcases hall with hκ | hκ | hκ | hκ <;> rw [hκ]
        · have hc : p.1.1 α - q.1.1 α = 0 := hA
          rcases hB with hB_eq | hB_eq <;> rcases hC with hC_eq | hC_eq <;>
            simp [hB_eq, hC_eq, shiftSiteZ4, hαβ1, hαβ2] <;> omega
        · have hc : p.1.1 β₁ - q.1.1 β₁ = B := rfl
          rcases hB with hB_eq | hB_eq <;> rcases hC with hC_eq | hC_eq <;>
            simp [hB_eq, hC_eq, shiftSiteZ4, hβ12] <;> omega
        · have hc : p.1.1 β₂ - q.1.1 β₂ = C := rfl
          rcases hB with hB_eq | hB_eq <;> rcases hC with hC_eq | hC_eq <;>
            simp [hB_eq, hC_eq, shiftSiteZ4, hβ12.symm] <;> omega
        · have hc : p.1.1 δ - q.1.1 δ = 0 := hD
          rcases hB with hB_eq | hB_eq <;> rcases hC with hC_eq | hC_eq <;>
            simp [hB_eq, hC_eq, shiftSiteZ4, hβ1δ.symm, hβ2δ.symm] <;> omega
      let e : LinkZ4 := (ep, α)
      have hpe_nz : plaqIncSignZ4 p e ≠ 0 := by
        rw [plaqIncSignZ4_eq]
        dsimp [e, ep]
        rcases hp_ax with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hB with hB_eq | hB_eq <;>
          (simp only [e1, e2, hB_eq, ↓reduceIte, Prod.mk.injEq];
           try split_ifs) <;>
          simp_all
      have hqe_nz : plaqIncSignZ4 q e ≠ 0 := by
        have he_eq : e = (eqs, α) := Prod.ext hsite rfl
        rw [he_eq, plaqIncSignZ4_eq]
        dsimp [eqs]
        rcases hq_ax with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hC with hC_eq | hC_eq <;>
          (simp only [e1, e2, hC_eq, ↓reduceIte, Prod.mk.injEq];
           try split_ifs) <;>
          simp_all
      rcases hno_edge e with h0 | h0
      · exact hpe_nz h0
      · exact hqe_nz h0
    let parElem (s : Bool × Fin 4) : PlaquetteZ4 :=
      ⟨(if s.1 then shiftSiteZ4 q.1.1 s.2 else unShiftSiteZ4 q.1.1 s.2, q.1.2.1, q.1.2.2), q.2⟩
    have hpar_inj : Function.Injective parElem := by
      intro ⟨b1, α1⟩ ⟨b2, α2⟩ h
      have hs := (Prod.mk.inj (Subtype.mk.inj h)).1
      rcases b1 <;> rcases b2 <;> dsimp at hs
      · by_cases hα : α1 = α2
        · subst hα; rfl
        · exfalso; have hc := congrFun hs α1; simp [unShiftSiteZ4, hα] at hc
      · exfalso; have hc := congrFun hs α1
        by_cases hα : α1 = α2
        · subst hα; simp [unShiftSiteZ4, shiftSiteZ4] at hc; omega
        · simp [unShiftSiteZ4, shiftSiteZ4, hα] at hc
      · exfalso; have hc := congrFun hs α1
        by_cases hα : α1 = α2
        · subst hα; simp [unShiftSiteZ4, shiftSiteZ4] at hc; omega
        · simp [unShiftSiteZ4, shiftSiteZ4, hα] at hc
      · by_cases hα : α1 = α2
        · subst hα; rfl
        · exfalso; have hc := congrFun hs α1; simp [shiftSiteZ4, hα] at hc
    let F_diag : Finset PlaquetteZ4 := {q}
    let F_par8 : Finset PlaquetteZ4 := Finset.univ.image parElem
    let F_c16 : Finset PlaquetteZ4 := Finset.univ.image (mixedOrbitElem q 0 0 0 0)
    let F_nc16 : Finset PlaquetteZ4 := Finset.univ.image (mixedOrbitElem q A B C D)
    have hspec_c := mixedOrbitElem_spec q 0 0 0 0
    have hspec_nc := mixedOrbitElem_spec q A B C D
    have hpar_l1 : ∀ s : Bool × Fin 4, l1NormSiteZ4 (subSiteZ4 (parElem s).1.1 q.1.1) = 1 := by
      intro s
      rcases s with ⟨b, κ⟩
      rw [l1NormSiteZ4_eq_one_iff]
      refine ⟨κ, ?_⟩
      rcases b
      · refine Or.inr ?_
        ext i; by_cases hi : i = κ <;>
          simp [parElem, subSiteZ4, unShiftSiteZ4, originSiteZ4, hi]
      · refine Or.inl ?_
        ext i; by_cases hi : i = κ <;>
          simp [parElem, subSiteZ4, shiftSiteZ4, unitSiteZ4, originSiteZ4, hi]
    have hdisj_diag_par : Disjoint F_diag F_par8 := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_singleton] at hr1
      obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.mp hr2
      have hl1 := hpar_l1 s
      rw [hs_eq, hr1] at hl1
      have h0 : subSiteZ4 q.1.1 q.1.1 = originSiteZ4 := by
        ext i; change _ - _ = 0; omega
      rw [h0, (l1NormSiteZ4_eq_zero_iff _).mpr rfl] at hl1; norm_num at hl1
    have hdisj_par_mixed : Disjoint (F_diag ∪ F_par8) (F_c16 ∪ F_nc16) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have hplane1 : r.1.2 = q.1.2 := by
        rcases Finset.mem_union.mp hr1 with h | h
        · rw [Finset.mem_singleton.mp h]
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h; rfl
      have hplane2 : r.1.2 ≠ q.1.2 := by
        rcases Finset.mem_union.mp hr2 with h | h
        · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp h; exact hspec_c.2.1 idx
        · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp h; exact hspec_nc.2.1 idx
      exact hplane2 hplane1
    have hdisj_c_nc : Disjoint F_c16 F_nc16 := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨idx1, _, heq1⟩ := Finset.mem_image.mp hr1
      obtain ⟨idx2, _, heq2⟩ := Finset.mem_image.mp hr2
      have heq : mixedOrbitElem q 0 0 0 0 idx1 = mixedOrbitElem q A B C D idx2 :=
        heq1.trans heq2.symm
      obtain ⟨hb1, hb2⟩ := mixedOrbitElem_same_plane (congrArg (fun x => x.1.2) heq)
      have hsite : (mixedOrbitElem q 0 0 0 0 idx1).1.1 = (mixedOrbitElem q A B C D idx2).1.1 :=
        congrArg (fun x => x.1.1) heq
      unfold mixedOrbitElem at hsite
      rw [mkUnorientedPlaqZ4_site, mkUnorientedPlaqZ4_site] at hsite
      simp only [hb1, hb2] at hsite
      have ha2 := mixedOrbitAxes_ne q idx2.1 idx2.2.1
      let α2 : Fin 4 := if idx2.1 then q.1.2.2 else q.1.2.1
      let β2_2 : Fin 4 := if idx2.1 then q.1.2.1 else q.1.2.2
      let β1_2 : Fin 4 := if idx2.2.1 then compAxis2 q.1.2.1 q.1.2.2 else compAxis1 q.1.2.1 q.1.2.2
      let δ2 : Fin 4 := if idx2.2.1 then compAxis1 q.1.2.1 q.1.2.2 else compAxis2 q.1.2.1 q.1.2.2
      have n_β1_α : β1_2 ≠ α2 := ha2.1.symm
      have n_β2_α : β2_2 ≠ α2 := ha2.2.1.symm
      have n_β2_β1 : β2_2 ≠ β1_2 := ha2.2.2.2.1.symm
      have n_δ_α : δ2 ≠ α2 := ha2.2.2.1.symm
      have n_δ_β1 : δ2 ≠ β1_2 := ha2.2.2.2.2.1.symm
      have n_δ_β2 : δ2 ≠ β2_2 := ha2.2.2.2.2.2.1.symm
      have hA0 : A = 0 := by
        have hc := congrFun hsite α2
        change q.1.1 α2 + (if α2 = α2 then (0 : ℤ) else _) =
          q.1.1 α2 + (if α2 = α2 then A else _) at hc
        simp only [↓reduceIte] at hc; omega
      have hB0 : B = 0 ∨ B = -1 := by
        have hc := congrFun hsite β1_2
        change q.1.1 β1_2 + (if β1_2 = α2 then 0 else if β1_2 = β1_2 then _ else _) =
          q.1.1 β1_2 + (if β1_2 = α2 then A else if β1_2 = β1_2 then _ else _) at hc
        simp only [n_β1_α, ↓reduceIte] at hc
        rcases idx1.2.2.1 <;> rcases idx2.2.2.1 <;> simp at hc <;> omega
      have hC0 : C = 0 ∨ C = 1 := by
        have hc := congrFun hsite β2_2
        change q.1.1 β2_2 + (if β2_2 = α2 then 0 else if β2_2 = β1_2 then _ else if β2_2 = β2_2 then _ else 0) =
          q.1.1 β2_2 + (if β2_2 = α2 then A else if β2_2 = β1_2 then _ else if β2_2 = β2_2 then _ else D) at hc
        simp only [n_β2_α, n_β2_β1, ↓reduceIte] at hc
        rcases idx1.2.2.2 <;> rcases idx2.2.2.2 <;> simp at hc <;> omega
      have hD0 : D = 0 := by
        have hc := congrFun hsite δ2
        change q.1.1 δ2 + (if δ2 = α2 then 0 else if δ2 = β1_2 then _ else if δ2 = β2_2 then _ else 0) =
          q.1.1 δ2 + (if δ2 = α2 then A else if δ2 = β1_2 then _ else if δ2 = β2_2 then _ else D) at hc
        simp only [n_δ_α, n_δ_β1, n_δ_β2, ↓reduceIte] at hc
        omega
      exact hnot_contact ⟨hA0, hB0, hC0, hD0⟩
    let F41 := (F_diag ∪ F_par8) ∪ (F_c16 ∪ F_nc16)
    have hbessel := finset_sum_sq_projPlaqZ4_le_half q F41
    rw [Finset.sum_union hdisj_par_mixed,
        Finset.sum_union hdisj_diag_par,
        Finset.sum_union hdisj_c_nc] at hbessel
    have hsum_diag : (∑ r ∈ F_diag, projPlaqZ4 r q ^ 2) = 1 / 4 := by
      simp [F_diag, projPlaqZ4_self]; norm_num
    have hsum_par : (∑ r ∈ F_par8, projPlaqZ4 r q ^ 2) = 8 * contactSZ4 ^ 2 := by
      dsimp [F_par8]
      rw [Finset.sum_image fun a _ b _ h => hpar_inj h]
      have hval : ∀ s : Bool × Fin 4, projPlaqZ4 (parElem s) q ^ 2 = contactSZ4 ^ 2 := fun s => by
        rw [← sq_abs, abs_projPlaqZ4_parallel_l1_eq_one (p := parElem s) (q := q) rfl (hpar_l1 s)]
      simp_rw [hval, Finset.sum_const, Finset.card_univ]
      have hcard8 : Fintype.card (Bool × Fin 4) = 8 := by decide
      rw [hcard8]; simp [nsmul_eq_mul]
    have hcard16 : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by decide
    have hsum_c16 : (∑ r ∈ F_c16, projPlaqZ4 r q ^ 2) = 16 * contactTZ4 ^ 2 := by
      dsimp [F_c16]
      rw [Finset.sum_image fun a _ b _ h => hspec_c.1 h]
      simp_rw [hspec_c.2.2, mixedKernelZ4_zero, Finset.sum_const, Finset.card_univ, hcard16]
      simp [nsmul_eq_mul]
    have hsum_nc16 : (∑ r ∈ F_nc16, projPlaqZ4 r q ^ 2) = 16 * projPlaqZ4 p q ^ 2 := by
      dsimp [F_nc16]
      rw [Finset.sum_image fun a _ b _ h => hspec_nc.1 h]
      simp_rw [hspec_nc.2.2, ← hp_sq, Finset.sum_const, Finset.card_univ, hcard16]
      simp [nsmul_eq_mul]
    rw [hsum_diag, hsum_par, hsum_c16, hsum_nc16] at hbessel
    unfold contactSZ4 at hbessel
    have hsq_le : projPlaqZ4 p q ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (12 * contactTZ4 - 4 / 3)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by norm_num))
  · rw [not_or, not_or, not_or] at hshare
    rw [projPlaqZ4_complementary_eq_zero hshare.1 hshare.2.1 hshare.2.2.1 hshare.2.2.2]
    norm_num

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
