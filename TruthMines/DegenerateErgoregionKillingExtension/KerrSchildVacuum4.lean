module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.DegenerateErgoregionKillingExtension.Calculus4

/-!
# Global Cartesian Kerr–Schild Geometry, Inverse Metric, Lorentzian Signature, and `Ric(g) = 0`

Establishes the smooth four-dimensional differential-geometric properties of the global Cartesian
Kerr–Schild metric `kerrSchildKerrMetric4 M a` across `kerrSchildRegDomain4 a` and
`stationaryCylinder4 (extremalKerrAmbient3 M)` (`M > 0`, `|a| = M`):
* Oblate spheroidal radius `r = kerrSchildRadius4 a x`: strict positivity `r > M / √2 > 0` and
  discriminant positivity `ρ₂² + 4 a² x₃² > M⁴ / 16 > 0` across `extremalKerrAmbient3 M`,
  exact level-set identity `r² (x₁² + x₂²) + (r² + a²) x₃² = r² (r² + a²)`, `C^∞` smoothness, and
  explicit partial derivatives `∂_μ r`.
* Null covector normalization `ℓ₁² + ℓ₂² + ℓ₃² = 1`, exact determinant `det(g_KS x) = -1`,
  exact inverse `(g_KS x)⁻¹ = kerrSchildInvMat4 M a x`, and `IsLorentzianMatrix4 (g_KS x)`.
* Exact pure-vacuum Einstein equations `ricci4 (kerrSchildKerrMetric4 M a) x μ ν = 0` across all
  of `kerrSchildRegDomain4 a` (and hence `stationaryCylinder4 (extremalKerrAmbient3 M)`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Oblate spheroidal regularity domain, radius identity, smoothness, and derivatives -/

/-- Discriminant `ρ₂² + 4 a² x₃²` inside `kerrSchildRadiusSq4 a x`. -/
def kerrSchildDisc4 (a : ℝ) (x : Vec4) : ℝ :=
  let ρ2 := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2

/-- Maximal smooth Kerr–Schild oblate-spheroidal domain `{x ∈ ℝ⁴ | disc(a, x) > 0 ∧ r_KS(a, x)² > 0}`
(complement of the closed equatorial disk `{x₃ = 0 ∧ x₁² + x₂² ≤ a²}`). -/
def kerrSchildRegDomain4 (a : ℝ) : Set Vec4 :=
  {x : Vec4 | 0 < kerrSchildDisc4 a x ∧ 0 < kerrSchildRadiusSq4 a x}

/-- Kerr–Schild scalar `Σ(a, x) = r² + a² x₃² / r² = (r⁴ + a² x₃²) / r²`. -/
def kerrSchildSigma4 (a : ℝ) (x : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  (r ^ 4 + a ^ 2 * (x 3) ^ 2) / r ^ 2

/-- Contravariant Kerr–Schild null vector `ℓ^μ = η^{μν} ℓ_ν = (-1, ℓ₁, ℓ₂, ℓ₃)`. -/
def kerrSchildNullVec4 (a : ℝ) (x : Vec4) : Vec4 :=
  let l := kerrSchildNullCov4 a x
  mkVec4 (-l 0) (l 1) (l 2) (l 3)

/-- Explicit inverse Kerr–Schild matrix `(g⁻¹)^{μν}(M, a, x) = η^{μν} - H(M, a, x) ℓ^μ ℓ^ν`. -/
def kerrSchildInvMat4 (M a : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let H := kerrSchildProfile4 M a x
  let lup := kerrSchildNullVec4 a x
  Matrix.of fun μ ν => minkowskiMat4 μ ν - H * lup μ * lup ν

lemma contDiff_kerrSchildDisc4 (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kerrSchildDisc4 a) := by
  unfold kerrSchildDisc4
  dsimp only
  have h1 := contDiff_coord4 (n := (⊤ : ℕ∞)) 1
  have h2 := contDiff_coord4 (n := (⊤ : ℕ∞)) 2
  have h3 := contDiff_coord4 (n := (⊤ : ℕ∞)) 3
  exact ((((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).sub contDiff_const).pow 2 |>.add
    (contDiff_const.mul (h3.pow 2))

lemma isOpen_kerrSchildRegDomain4 (a : ℝ) :
    IsOpen (kerrSchildRegDomain4 a) := by
  have hc_disc : Continuous (kerrSchildDisc4 a) := (contDiff_kerrSchildDisc4 a).continuous
  have hc_rho : Continuous (fun x : Vec4 => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2) :=
    ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2)).sub continuous_const
  have hc_rsq : Continuous (kerrSchildRadiusSq4 a) := by
    unfold kerrSchildRadiusSq4
    exact (hc_rho.add (Real.continuous_sqrt.comp hc_disc)).div_const 2
  exact (isOpen_Ioi.preimage hc_disc).inter (isOpen_Ioi.preimage hc_rsq)

lemma contDiffOn_kerrSchildRadiusSq4 (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadiusSq4 a) (kerrSchildRegDomain4 a) := by
  intro x hx
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 - a ^ 2) x :=
    ((((contDiffAt_coord4 1 x).pow 2).add ((contDiffAt_coord4 2 x).pow 2)).add
      ((contDiffAt_coord4 3 x).pow 2)).sub contDiffAt_const
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.sqrt (kerrSchildDisc4 a z)) x :=
    (Real.contDiffAt_sqrt (ne_of_gt hx.1)).comp x (contDiff_kerrSchildDisc4 a).contDiffAt
  exact ((h1.add hsqrt).div_const 2).contDiffWithinAt

lemma contDiffOn_kerrSchildRadius4 (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a) (kerrSchildRegDomain4 a) := by
  intro x hx
  have hrsq : ContDiffAt ℝ (⊤ : ℕ∞) (kerrSchildRadiusSq4 a) x :=
    (contDiffOn_kerrSchildRadiusSq4 a).contDiffAt ((isOpen_kerrSchildRegDomain4 a).mem_nhds hx)
  exact ((Real.contDiffAt_sqrt (ne_of_gt hx.2)).comp x hrsq).contDiffWithinAt

lemma kerrSchildRadius4_pos {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    0 < kerrSchildRadius4 a x :=
  Real.sqrt_pos.mpr hx.2

lemma kerrSchildRadius4_sq {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    (kerrSchildRadius4 a x) ^ 2 = kerrSchildRadiusSq4 a x :=
  Real.sq_sqrt (le_of_lt hx.2)

/-- Exact quartic oblate-spheroidal defining equation
`r² (x₁² + x₂²) + (r² + a²) x₃² = r² (r² + a²)` for `r = kerrSchildRadius4 a x`
whenever `0 ≤ kerrSchildRadiusSq4 a x`. -/
lemma kerrSchildRadius4_ellipsoid_eq (a : ℝ) (x : Vec4)
    (hrsq : 0 ≤ kerrSchildRadiusSq4 a x) :
    let r := kerrSchildRadius4 a x
    r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 =
      r ^ 2 * (r ^ 2 + a ^ 2) := by
  intro r
  have hr2 : r ^ 2 = kerrSchildRadiusSq4 a x := Real.sq_sqrt hrsq
  have hdisc_nn : 0 ≤ kerrSchildDisc4 a x := by
    unfold kerrSchildDisc4; positivity
  let ρ2 := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  have h2r2 : 2 * r ^ 2 - ρ2 = Real.sqrt (kerrSchildDisc4 a x) := by
    rw [hr2]
    unfold kerrSchildRadiusSq4 kerrSchildDisc4
    dsimp only [ρ2]
    ring
  have hsq : (2 * r ^ 2 - ρ2) ^ 2 = kerrSchildDisc4 a x := by
    rw [h2r2, Real.sq_sqrt hdisc_nn]
  unfold kerrSchildDisc4 at hsq
  dsimp only [ρ2] at hsq
  nlinarith

lemma kerrSchildDenom_pos {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    0 < (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 := by
  have hr : 0 < kerrSchildRadius4 a x := kerrSchildRadius4_pos hx
  positivity

lemma kerrSchildSigma4_pos {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    0 < kerrSchildSigma4 a x := by
  unfold kerrSchildSigma4
  have hr : 0 < kerrSchildRadius4 a x := kerrSchildRadius4_pos hx
  have hden : 0 < (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 := kerrSchildDenom_pos hx
  exact div_pos hden (sq_pos_of_pos hr)

/-- Ambient extremal Kerr domain `stationaryCylinder4 (extremalKerrAmbient3 M)` lies strictly inside
`kerrSchildRegDomain4 a` whenever `0 < M` and `|a| = M`, with `r_KS > M / √2 > 0`. -/
lemma extremalKerrAmbient_sub_kerrSchildRegDomain4 {M a : ℝ}
    (hM : 0 < M) (ha : |a| = M) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (extremalKerrAmbient3 M)) :
    x ∈ kerrSchildRegDomain4 a ∧ (M ^ 2 / 2 < (kerrSchildRadius4 a x) ^ 2) := by
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have h_amb : (3 / 4 : ℝ) < ((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2 := hx
  let u := (x 1) ^ 2 + (x 2) ^ 2
  let v := (x 3) ^ 2
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := sq_nonneg (x 3)
  have huv : (3 / 2 : ℝ) * M ^ 2 < u + 2 * v := by
    have hmul := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * M ^ 2)).mpr h_amb
    have hrhs : (((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2) * (2 * M ^ 2) =
        u + 2 * v := by
      dsimp [u, v]; field_simp [ne_of_gt hM]
    linarith
  have hdisc_pos : 0 < kerrSchildDisc4 a x := by
    unfold kerrSchildDisc4
    dsimp only
    rw [ha2]
    change 0 < (u + v - M ^ 2) ^ 2 + 4 * M ^ 2 * v
    by_cases hv8 : (1 / 8 : ℝ) * M ^ 2 < v
    · nlinarith [sq_nonneg (u + v - M ^ 2)]
    · have hu_gt : (5 / 4 : ℝ) * M ^ 2 < u := by linarith
      have hrho_pos : (1 / 4 : ℝ) * M ^ 2 < u + v - M ^ 2 := by linarith
      nlinarith
  have hrsq_gt : M ^ 2 / 2 < kerrSchildRadiusSq4 a x := by
    unfold kerrSchildRadiusSq4
    dsimp only
    rw [ha2]
    change M ^ 2 / 2 < ((u + v - M ^ 2) + Real.sqrt ((u + v - M ^ 2) ^ 2 + 4 * M ^ 2 * v)) / 2
    suffices h : 2 * M ^ 2 - u - v < Real.sqrt ((u + v - M ^ 2) ^ 2 + 4 * M ^ 2 * v) by linarith
    by_cases hneg : 2 * M ^ 2 - u - v ≤ 0
    · exact lt_of_le_of_lt hneg (Real.sqrt_pos.mpr (by
        unfold kerrSchildDisc4 at hdisc_pos; rw [ha2] at hdisc_pos; exact hdisc_pos))
    · push Not at hneg
      rw [← Real.sqrt_sq (le_of_lt hneg)]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      nlinarith
  have hrsq_pos : 0 < kerrSchildRadiusSq4 a x := lt_trans (by positivity) hrsq_gt
  refine ⟨⟨hdisc_pos, hrsq_pos⟩, ?_⟩
  rwa [kerrSchildRadius4_sq ⟨hdisc_pos, hrsq_pos⟩]

/-- Comparison between the oblate spheroidal radius `kerrSchildRadius4 a x` and any threshold
`R > 0`: for `x ∈ kerrSchildRegDomain4 a`,
* `(x₁² + x₂²) / (R² + a²) + x₃² / R² = 1 ↔ kerrSchildRadius4 a x = R`,
* `(x₁² + x₂²) / (R² + a²) + x₃² / R² > 1 ↔ kerrSchildRadius4 a x > R`. -/
lemma kerrSchildRadius4_cmp_ellipsoid {a R : ℝ} (hR : 0 < R) {x : Vec4}
    (hx : x ∈ kerrSchildRegDomain4 a) :
    let r := kerrSchildRadius4 a x
    let E_R := ((x 1) ^ 2 + (x 2) ^ 2) / (R ^ 2 + a ^ 2) + (x 3) ^ 2 / R ^ 2
    (E_R = 1 ↔ r = R) ∧ (1 < E_R ↔ R < r) := by
  intro r E_R
  have hr : 0 < r := kerrSchildRadius4_pos hx
  have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx.2)
  dsimp only at hF
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hRa2 : 0 < R ^ 2 + a ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hra2 : 0 < r ^ 2 + a ^ 2 := by positivity
  -- Exact difference `(E_R - 1) * R² (R² + a²) = (r² - R²) * (r² R² + a² x₃²) / ...`!
  -- Wait: multiply `(E_R - 1)` by `R² (R² + a²)`:
  -- `(E_R - 1) * R² (R² + a²) = R² (x₁² + x₂²) + (R² + a²) x₃² - R² (R² + a²)`.
  -- Subtract `0 = r² (x₁² + x₂²) + (r² + a²) x₃² - r² (r² + a²)`? Better: eliminate `x₁² + x₂²` by multiplying by `r²`!
  have hkey :
      (E_R - 1) * (r ^ 2 * R ^ 2 * (R ^ 2 + a ^ 2)) =
        (r ^ 2 - R ^ 2) * (r ^ 2 * R ^ 2 + a ^ 2 * (x 3) ^ 2) := by
    have h1 : E_R * (R ^ 2 * (R ^ 2 + a ^ 2)) =
        R ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (R ^ 2 + a ^ 2) * (x 3) ^ 2 := by
      dsimp only [E_R]
      field_simp [ne_of_gt hR2, ne_of_gt hRa2]
    dsimp only [r] at hF h1 ⊢
    linear_combination (kerrSchildRadius4 a x) ^ 2 * h1 + R ^ 2 * hF
  have hpos1 : 0 < r ^ 2 * R ^ 2 * (R ^ 2 + a ^ 2) := by positivity
  have hpos2 : 0 < r ^ 2 * R ^ 2 + a ^ 2 * (x 3) ^ 2 := by positivity
  constructor
  · constructor
    · intro hE
      have h0 : (r ^ 2 - R ^ 2) * (r ^ 2 * R ^ 2 + a ^ 2 * (x 3) ^ 2) = 0 := by
        rw [← hkey, hE]; ring
      have hrR2 : r ^ 2 = R ^ 2 := by
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · linarith
      nlinarith
    · intro hrR
      have h0 : (E_R - 1) * (r ^ 2 * R ^ 2 * (R ^ 2 + a ^ 2)) = 0 := by
        rw [hkey, hrR]; ring
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · linarith
  · constructor
    · intro hE
      have hlhs : 0 < (r ^ 2 - R ^ 2) * (r ^ 2 * R ^ 2 + a ^ 2 * (x 3) ^ 2) := by
        rw [← hkey]; exact mul_pos (by linarith) hpos1
      have hrR2 : R ^ 2 < r ^ 2 := by
        have := (mul_pos_iff_of_pos_right hpos2).mp hlhs
        linarith
      nlinarith
    · intro hRr
      have hrR2 : R ^ 2 < r ^ 2 := by nlinarith
      have hrhs : 0 < (E_R - 1) * (r ^ 2 * R ^ 2 * (R ^ 2 + a ^ 2)) := by
        rw [hkey]; exact mul_pos (by linarith) hpos2
      have := (mul_pos_iff_of_pos_right hpos1).mp hrhs
      linarith

/-- Explicit partial derivatives `∂_μ r_KS(a, x)` on `kerrSchildRegDomain4 a`. -/
lemma pderiv4_kerrSchildRadius4 {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    let r := kerrSchildRadius4 a x
    let D := r ^ 4 + a ^ 2 * (x 3) ^ 2
    pderiv4 0 (kerrSchildRadius4 a) x = 0 ∧
    pderiv4 1 (kerrSchildRadius4 a) x = r ^ 3 * x 1 / D ∧
    pderiv4 2 (kerrSchildRadius4 a) x = r ^ 3 * x 2 / D ∧
    pderiv4 3 (kerrSchildRadius4 a) x = r * (r ^ 2 + a ^ 2) * x 3 / D := by
  intro r D
  have hr_diff : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    (((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildRegDomain4 a).mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hD_pos : 0 < D := kerrSchildDenom_pos hx
  have hr_pos : 0 < r := kerrSchildRadius4_pos hx
  have hp0 : pderiv4 0 (kerrSchildRadius4 a) x = 0 := by
    refine pderiv4_eq_zero_of_indep hr_diff fun t => ?_
    unfold kerrSchildRadius4 kerrSchildRadiusSq4
    simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  -- Differentiate `G(z) = r(z)² (z₁² + z₂²) + (r(z)² + a²) z₃² - r(z)² (r(z)² + a²) = 0` near `x`!
  let G : Vec4 → ℝ := fun z =>
    ((kerrSchildRadius4 a z) ^ 2 * ((z 1) ^ 2 + (z 2) ^ 2) +
      ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) * (z 3) ^ 2) -
      (kerrSchildRadius4 a z) ^ 2 * ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)
  have hG_ev : G =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_kerrSchildRegDomain4 a).mem_nhds hx] with z hz
    dsimp only [G]
    linarith [kerrSchildRadius4_ellipsoid_eq a z (le_of_lt hz.2)]
  have hF_x := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx.2)
  dsimp only at hF_x
  have hr2_diff : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 2) x :=
    (hr_diff.hasFDerivAt.pow 2).differentiableAt
  have hc1 : DifferentiableAt ℝ (fun z : Vec4 => z 1) x := differentiableAt_coord4 1 x
  have hc2 : DifferentiableAt ℝ (fun z : Vec4 => z 2) x := differentiableAt_coord4 2 x
  have hc3 : DifferentiableAt ℝ (fun z : Vec4 => z 3) x := differentiableAt_coord4 3 x
  have hc1_sq : DifferentiableAt ℝ (fun z : Vec4 => (z 1) ^ 2) x :=
    (hc1.hasFDerivAt.pow 2).differentiableAt
  have hc2_sq : DifferentiableAt ℝ (fun z : Vec4 => (z 2) ^ 2) x :=
    (hc2.hasFDerivAt.pow 2).differentiableAt
  have hc3_sq : DifferentiableAt ℝ (fun z : Vec4 => (z 3) ^ 2) x :=
    (hc3.hasFDerivAt.pow 2).differentiableAt
  have hdG : ∀ μ : Fin 4,
      (2 * D / r) * pderiv4 μ (kerrSchildRadius4 a) x =
        r ^ 2 * pderiv4 μ (fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2) x +
        (r ^ 2 + a ^ 2) * pderiv4 μ (fun z : Vec4 => (z 3) ^ 2) x := by
    intro μ
    have h0 : pderiv4 μ G x = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hG_ev μ, pderiv4_const]
    have hdr2 : pderiv4 μ (fun z => (kerrSchildRadius4 a z) ^ 2) x =
        2 * r * pderiv4 μ (kerrSchildRadius4 a) x := by
      have hp := pderiv4_pow hr_diff 2 μ
      dsimp only [r] at hp ⊢
      norm_num at hp
      linarith
    have hu_diff : DifferentiableAt ℝ (fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2) x :=
      hc1_sq.fun_add hc2_sq
    have hv_diff : DifferentiableAt ℝ (fun z : Vec4 => (z 3) ^ 2) x := hc3_sq
    have hra_diff : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2) x :=
      hr2_diff.fun_add (differentiableAt_const _)
    change pderiv4 μ (fun z =>
      ((kerrSchildRadius4 a z) ^ 2 * ((z 1) ^ 2 + (z 2) ^ 2) +
        ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) * (z 3) ^ 2) -
        (kerrSchildRadius4 a z) ^ 2 * ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x = 0 at h0
    rw [pderiv4_sub ((hr2_diff.fun_mul hu_diff).fun_add (hra_diff.fun_mul hv_diff))
          (hr2_diff.fun_mul hra_diff) μ,
        pderiv4_add (hr2_diff.fun_mul hu_diff) (hra_diff.fun_mul hv_diff) μ,
        pderiv4_mul hr2_diff hu_diff μ,
        pderiv4_mul hra_diff hv_diff μ,
        pderiv4_mul hr2_diff hra_diff μ,
        pderiv4_add hr2_diff (differentiableAt_const (a ^ 2)) μ,
        pderiv4_const, add_zero, hdr2] at h0
    dsimp only [r, D] at h0 hF_x hr_pos ⊢
    have hcoef :
        2 * kerrSchildRadius4 a x * ((x 1) ^ 2 + (x 2) ^ 2) +
        2 * kerrSchildRadius4 a x * (x 3) ^ 2 -
        (2 * kerrSchildRadius4 a x * ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) +
         (kerrSchildRadius4 a x) ^ 2 * (2 * kerrSchildRadius4 a x)) =
        -(2 * ((kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2) / kerrSchildRadius4 a x) := by
      rw [eq_neg_iff_add_eq_zero]
      field_simp [ne_of_gt hr_pos]
      linarith [hF_x]
    linear_combination -h0 + pderiv4 μ (kerrSchildRadius4 a) x * hcoef
  refine ⟨hp0, ?_, ?_, ?_⟩
  · have h1 := hdG 1
    rw [pderiv4_add hc1_sq hc2_sq 1, pderiv4_pow hc1 2 1, pderiv4_pow hc2 2 1,
        pderiv4_pow hc3 2 1, pderiv4_coord 1 1 x, pderiv4_coord 1 2 x, pderiv4_coord 1 3 x] at h1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h1
    norm_num at h1
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hsolve : (2 * D / r) * (r ^ 3 * x 1 / D) = 2 * r ^ 2 * x 1 := by
      field_simp [hD_ne, hr_ne]
    have h2D_ne : 2 * D / r ≠ 0 := div_ne_zero (by positivity) hr_ne
    apply mul_left_cancel₀ h2D_ne
    linarith
  · have h2 := hdG 2
    rw [pderiv4_add hc1_sq hc2_sq 2, pderiv4_pow hc1 2 2, pderiv4_pow hc2 2 2,
        pderiv4_pow hc3 2 2, pderiv4_coord 2 1 x, pderiv4_coord 2 2 x, pderiv4_coord 2 3 x] at h2
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h2
    norm_num at h2
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hsolve : (2 * D / r) * (r ^ 3 * x 2 / D) = 2 * r ^ 2 * x 2 := by
      field_simp [hD_ne, hr_ne]
    have h2D_ne : 2 * D / r ≠ 0 := div_ne_zero (by positivity) hr_ne
    apply mul_left_cancel₀ h2D_ne
    linarith
  · have h3 := hdG 3
    rw [pderiv4_add hc1_sq hc2_sq 3, pderiv4_pow hc1 2 3, pderiv4_pow hc2 2 3,
        pderiv4_pow hc3 2 3, pderiv4_coord 3 1 x, pderiv4_coord 3 2 x, pderiv4_coord 3 3 x] at h3
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h3
    norm_num at h3
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hsolve : (2 * D / r) * (r * (r ^ 2 + a ^ 2) * x 3 / D) =
        2 * (r ^ 2 + a ^ 2) * x 3 := by
      field_simp [hD_ne, hr_ne]
    have h2D_ne : 2 * D / r ≠ 0 := div_ne_zero (by positivity) hr_ne
    apply mul_left_cancel₀ h2D_ne
    linarith

/-! ### 2. Null covector normalization, `det = -1`, exact inverse, and Lorentzian signature -/

def tab4 {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α :=
  ![x₀, x₁, x₂, x₃]

@[simp] lemma tab4_zero {α : Type*} (x₀ x₁ x₂ x₃ : α) : tab4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma tab4_one {α : Type*} (x₀ x₁ x₂ x₃ : α) : tab4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma tab4_two {α : Type*} (x₀ x₁ x₂ x₃ : α) : tab4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma tab4_three {α : Type*} (x₀ x₁ x₂ x₃ : α) : tab4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

private lemma minkowskiMat4_eq_tab4 (μ ν : Fin 4) :
    minkowskiMat4 μ ν =
      tab4 (tab4 (-1) 0 0 0) (tab4 0 1 0 0) (tab4 0 0 1 0) (tab4 0 0 0 1) μ ν := by
  fin_cases μ <;> fin_cases ν <;> rfl

private lemma det_fin4_eq (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 *
        (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
         A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
         A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 *
        (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
         A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
         A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 *
        (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
         A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
         A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 *
        (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
         A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
         A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply]
  change (-1 : ℝ) ^ (0 : ℕ) * A 0 0 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 1 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 2 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 2) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 2 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 1) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 3 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 1)) +
    (-1 : ℝ) ^ (1 : ℕ) * A 0 1 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 0 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 2 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 2) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 2 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 0) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 3 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 0)) +
    (-1 : ℝ) ^ (2 : ℕ) * A 0 2 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 0 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 1) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 1 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 0) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 3 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 1 + (-1 : ℝ) ^ (1 : ℕ) * A 2 1 * A 3 0)) +
    (-1 : ℝ) ^ (3 : ℕ) * A 0 3 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 0 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 1) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 1 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 0) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 2 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 1 + (-1 : ℝ) ^ (1 : ℕ) * A 2 1 * A 3 0)) = _
  norm_num
  ring

lemma kerrSchildNullCov4_spatial_normSq {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    let l := kerrSchildNullCov4 a x
    (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 1 := by
  intro l
  have hr : 0 < kerrSchildRadius4 a x := kerrSchildRadius4_pos hx
  have hr_ne : kerrSchildRadius4 a x ≠ 0 := ne_of_gt hr
  have hra_pos : 0 < (kerrSchildRadius4 a x) ^ 2 + a ^ 2 := by positivity
  have hra_ne : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 := ne_of_gt hra_pos
  have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx.2)
  dsimp only at hF
  dsimp only [l, kerrSchildNullCov4, mkVec4_one, mkVec4_two, mkVec4_three]
  field_simp [hr_ne, hra_ne]
  linear_combination ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) * hF

lemma isSymm_kerrSchildKerrMetric4 (M a : ℝ) (x : Vec4) :
    (kerrSchildKerrMetric4 M a x).IsSymm := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [kerrSchildKerrMetric4, minkowskiMat4, mul_comm, mul_left_comm]

lemma det_kerrSchildKerrMetric4 {M a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    (kerrSchildKerrMetric4 M a x).det = -1 := by
  have hl := kerrSchildNullCov4_spatial_normSq hx
  dsimp only at hl
  have h0 : kerrSchildNullCov4 a x 0 = 1 := rfl
  rw [det_fin4_eq]
  simp only [kerrSchildKerrMetric4, Matrix.of_apply, minkowskiMat4_eq_tab4,
    tab4_zero, tab4_one, tab4_two, tab4_three, h0]
  linear_combination -kerrSchildProfile4 M a x * hl

lemma mul_kerrSchildInvMat4 {M a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    kerrSchildKerrMetric4 M a x * kerrSchildInvMat4 M a x = 1 := by
  have hl := kerrSchildNullCov4_spatial_normSq hx
  dsimp only at hl
  have h0 : kerrSchildNullCov4 a x 0 = 1 := rfl
  ext μ ν
  simp only [Matrix.mul_apply, Fin.sum_univ_four, kerrSchildKerrMetric4, kerrSchildInvMat4,
    kerrSchildNullVec4, Matrix.of_apply, minkowskiMat4_eq_tab4, Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      h0, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      tab4_zero, tab4_one, tab4_two, tab4_three]
  · linear_combination (kerrSchildProfile4 M a x) ^ 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 1 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 3 * hl
  · linear_combination (kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 1 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * (kerrSchildNullCov4 a x 1) ^ 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 1 *
      kerrSchildNullCov4 a x 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 1 *
      kerrSchildNullCov4 a x 3 * hl
  · linear_combination (kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 2 *
      kerrSchildNullCov4 a x 1 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * (kerrSchildNullCov4 a x 2) ^ 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 2 *
      kerrSchildNullCov4 a x 3 * hl
  · linear_combination (kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 3 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 3 *
      kerrSchildNullCov4 a x 1 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * kerrSchildNullCov4 a x 3 *
      kerrSchildNullCov4 a x 2 * hl
  · linear_combination -(kerrSchildProfile4 M a x) ^ 2 * (kerrSchildNullCov4 a x 3) ^ 2 * hl

lemma inv_kerrSchildKerrMetric4 {M a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    (kerrSchildKerrMetric4 M a x)⁻¹ = kerrSchildInvMat4 M a x :=
  Matrix.inv_eq_right_inv (mul_kerrSchildInvMat4 hx)

lemma isLorentzianMatrix4_kerrSchildKerrMetric4 {M a : ℝ} {x : Vec4}
    (hx : x ∈ kerrSchildRegDomain4 a) :
    IsLorentzianMatrix4 (kerrSchildKerrMetric4 M a x) := by
  have hl := kerrSchildNullCov4_spatial_normSq hx
  dsimp only at hl
  have h0 : kerrSchildNullCov4 a x 0 = 1 := rfl
  refine
    { symm := isSymm_kerrSchildKerrMetric4 M a x
      det_neg := by rw [det_kerrSchildKerrMetric4 hx]; norm_num
      timelike_split := ?_ }
  let H := kerrSchildProfile4 M a x
  let l := kerrSchildNullCov4 a x
  let t : Vec4 := mkVec4 (1 + H / 2) (-(H / 2) * l 1) (-(H / 2) * l 2) (-(H / 2) * l 3)
  refine ⟨t, ?_, ?_⟩
  · unfold quadForm4 bilinForm4 kerrSchildKerrMetric4
    simp only [Fin.sum_univ_four, Matrix.of_apply, minkowskiMat4_eq_tab4,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      t, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    dsimp only [H, l] at *
    rw [h0]
    linear_combination
      (-3 * (kerrSchildProfile4 M a x) ^ 2 / 4 +
        (kerrSchildProfile4 M a x) ^ 3 / 4 *
          ((kerrSchildNullCov4 a x 1) ^ 2 + (kerrSchildNullCov4 a x 2) ^ 2 +
            (kerrSchildNullCov4 a x 3) ^ 2 - 1)) * hl
  · intro u htu hu_ne
    let s : ℝ := u 0 + l 1 * u 1 + l 2 * u 2 + l 3 * u 3
    have hbilin :
        bilinForm4 (kerrSchildKerrMetric4 M a x) t u = -u 0 + (H / 2) * s := by
      unfold bilinForm4 kerrSchildKerrMetric4
      simp only [Fin.sum_univ_four, Matrix.of_apply, minkowskiMat4_eq_tab4,
        tab4_zero, tab4_one, tab4_two, tab4_three,
        t, s, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      dsimp only [H, l] at *
      rw [h0]
      linear_combination
        (-(kerrSchildProfile4 M a x) ^ 2 / 2 *
          (u 0 + kerrSchildNullCov4 a x 1 * u 1 + kerrSchildNullCov4 a x 2 * u 2 +
           kerrSchildNullCov4 a x 3 * u 3)) * hl
    have hu0 : u 0 = (H / 2) * s := by linarith
    have hlsp : l 1 * u 1 + l 2 * u 2 + l 3 * u 3 = (1 - H / 2) * s := by
      dsimp only [s] at hu0 ⊢
      linarith
    have hquad :
        quadForm4 (kerrSchildKerrMetric4 M a x) u =
          s ^ 2 + (l 2 * u 3 - l 3 * u 2) ^ 2 +
          (l 3 * u 1 - l 1 * u 3) ^ 2 + (l 1 * u 2 - l 2 * u 1) ^ 2 := by
      unfold quadForm4 bilinForm4 kerrSchildKerrMetric4
      simp only [Fin.sum_univ_four, Matrix.of_apply, minkowskiMat4_eq_tab4,
        tab4_zero, tab4_one, tab4_two, tab4_three]
      dsimp only [H, l, s] at *
      rw [h0]
      linear_combination
        -((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) * hl -
        2 * (u 0 + kerrSchildNullCov4 a x 1 * u 1 + kerrSchildNullCov4 a x 2 * u 2 +
          kerrSchildNullCov4 a x 3 * u 3) * hu0
    rw [hquad]
    by_contra hnot
    push Not at hnot
    have hnn1 := sq_nonneg s
    have hnn2 := sq_nonneg (l 2 * u 3 - l 3 * u 2)
    have hnn3 := sq_nonneg (l 3 * u 1 - l 1 * u 3)
    have hnn4 := sq_nonneg (l 1 * u 2 - l 2 * u 1)
    have hs0 : s = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn1)
    have hc1 : l 2 * u 3 - l 3 * u 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn2)
    have hc2 : l 3 * u 1 - l 1 * u 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn3)
    have hc3 : l 1 * u 2 - l 2 * u 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hnn4)
    have hu0_z : u 0 = 0 := by rw [hu0, hs0, mul_zero]
    have hlsp_z : l 1 * u 1 + l 2 * u 2 + l 3 * u 3 = 0 := by rw [hlsp, hs0, mul_zero]
    have hlag : (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 = 0 := by
      have hid : ((l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) =
          (l 1 * u 1 + l 2 * u 2 + l 3 * u 3) ^ 2 +
          (l 2 * u 3 - l 3 * u 2) ^ 2 + (l 3 * u 1 - l 1 * u 3) ^ 2 +
          (l 1 * u 2 - l 2 * u 1) ^ 2 := by ring
      dsimp only [l] at hid hlsp_z hc1 hc2 hc3
      rw [hl, one_mul, hlsp_z, hc1, hc2, hc3] at hid
      linarith
    have hu1_z : u 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 2), sq_nonneg (u 3)]) (sq_nonneg (u 1)))
    have hu2_z : u 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 1), sq_nonneg (u 3)]) (sq_nonneg (u 2)))
    have hu3_z : u 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 1), sq_nonneg (u 2)]) (sq_nonneg (u 3)))
    apply hu_ne
    ext μ
    fin_cases μ <;> simp [hu0_z, hu1_z, hu2_z, hu3_z]

lemma contDiffOn_kerrSchildNullCov4 (a : ℝ) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildNullCov4 a x μ) (kerrSchildRegDomain4 a) := by
  have hr := contDiffOn_kerrSchildRadius4 a
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 1) (kerrSchildRegDomain4 a) :=
    contDiffOn_coord4 1 _
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 2) (kerrSchildRegDomain4 a) :=
    contDiffOn_coord4 2 _
  have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 3) (kerrSchildRegDomain4 a) :=
    contDiffOn_coord4 3 _
  have hra : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (kerrSchildRadius4 a x) ^ 2 + a ^ 2) (kerrSchildRegDomain4 a) :=
    (hr.pow 2).add contDiffOn_const
  have hra_ne : ∀ x ∈ kerrSchildRegDomain4 a, (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 := by
    intro x hx
    have hrp := kerrSchildRadius4_pos hx
    positivity
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kerrSchildNullCov4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact contDiffOn_const
  · exact ((hr.mul hc1).sub (contDiffOn_const.mul hc2)).div hra hra_ne
  · exact ((hr.mul hc2).add (contDiffOn_const.mul hc1)).div hra hra_ne
  · exact hc3.div hr fun x hx => ne_of_gt (kerrSchildRadius4_pos hx)

lemma contDiffOn_kerrSchildProfile4 (M a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildProfile4 M a) (kerrSchildRegDomain4 a) := by
  unfold kerrSchildProfile4
  have hr := contDiffOn_kerrSchildRadius4 a
  have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 3) (kerrSchildRegDomain4 a) :=
    contDiffOn_coord4 3 _
  exact (contDiffOn_const.mul (hr.pow 3)).div
    ((hr.pow 4).add (contDiffOn_const.mul (hc3.pow 2)))
    fun x hx => ne_of_gt (kerrSchildDenom_pos hx)

lemma contDiffOn_kerrSchildKerrMetric4 (M a : ℝ) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildKerrMetric4 M a x μ ν) (kerrSchildRegDomain4 a) := by
  unfold kerrSchildKerrMetric4
  dsimp only [Matrix.of_apply]
  exact contDiffOn_const.add
    (((contDiffOn_kerrSchildProfile4 M a).mul (contDiffOn_kerrSchildNullCov4 a μ)).mul
      (contDiffOn_kerrSchildNullCov4 a ν))

lemma isSmoothLorentzianMetric4_kerrSchildKerrMetric4 (M a : ℝ) :
    IsSmoothLorentzianMetric4 (kerrSchildKerrMetric4 M a) (kerrSchildRegDomain4 a) :=
  { open_domain := isOpen_kerrSchildRegDomain4 a
    smooth := contDiffOn_kerrSchildKerrMetric4 M a
    lorentzian := fun _ hx => isLorentzianMatrix4_kerrSchildKerrMetric4 hx }

/-! ### 3. Ingoing Eddington–Finkelstein pullback and `Ric(g_KS) = 0` on `kerrSchildRegDomain4 a` -/

/-- Open ingoing Eddington–Finkelstein chart domain `U_EF = {z ∈ ℝ⁴ | r > 0 ∧ |y| < 1}`. -/
def ingoingEFDomain4 : Set Vec4 :=
  {z : Vec4 | 0 < z 1 ∧ |z 2| < 1}

lemma isOpen_ingoingEFDomain4 : IsOpen ingoingEFDomain4 :=
  (isOpen_Ioi.preimage (continuous_apply 1)).inter
    (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 2)))

lemma one_sub_sq_pos_of_ingoingEF {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    0 < 1 - (z 2) ^ 2 := by
  have h : (z 2) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [hz.2, abs_nonneg (z 2)]
  linarith

lemma sigma_pos_of_ingoingEF (a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    0 < (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 := by
  have hr : 0 < z 1 := hz.1
  positivity

/-- Ingoing Eddington–Finkelstein to Cartesian Kerr–Schild diffeomorphism
`Φ_EF(v, r, y, φ) = (v - r, √(1 - y²)(r cos φ + a sin φ), √(1 - y²)(r sin φ - a cos φ), r y)`. -/
def efToKerrSchild4 (a : ℝ) (z : Vec4) : Vec4 :=
  let v := z 0
  let r := z 1
  let y := z 2
  let φ := z 3
  let s := Real.sqrt (1 - y ^ 2)
  mkVec4 (v - r)
    (s * (r * Real.cos φ + a * Real.sin φ))
    (s * (r * Real.sin φ - a * Real.cos φ))
    (r * y)

lemma contDiffOn_efToKerrSchild4 (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (efToKerrSchild4 a) ingoingEFDomain4 := by
  rw [contDiffOn_pi]
  intro μ
  have hc0 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 ingoingEFDomain4
  have hc1 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 ingoingEFDomain4
  have hc2 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 ingoingEFDomain4
  have hc3 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 ingoingEFDomain4
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.sqrt (1 - (z 2) ^ 2)) ingoingEFDomain4 := by
    intro z hz
    have hpos := one_sub_sq_pos_of_ingoingEF hz
    have hsub : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - (w 2) ^ 2) z :=
      contDiffAt_const.sub ((contDiffAt_coord4 2 z).pow 2)
    exact ((Real.contDiffAt_sqrt (ne_of_gt hpos)).comp z hsub).contDiffWithinAt
  have hcos : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.cos (z 3)) ingoingEFDomain4 :=
    Real.contDiff_cos.comp_contDiffOn hc3
  have hsin : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.sin (z 3)) ingoingEFDomain4 :=
    Real.contDiff_sin.comp_contDiffOn hc3
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, efToKerrSchild4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact hc0.sub hc1
  · exact hs.mul ((hc1.mul hcos).add (contDiffOn_const.mul hsin))
  · exact hs.mul ((hc1.mul hsin).sub (contDiffOn_const.mul hcos))
  · exact hc1.mul hc2

lemma kerrSchildRadius4_efToKerrSchild4 (a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    efToKerrSchild4 a z ∈ kerrSchildRegDomain4 a ∧
    kerrSchildRadius4 a (efToKerrSchild4 a z) = z 1 := by
  have hr : 0 < z 1 := hz.1
  have hom : 0 < 1 - (z 2) ^ 2 := one_sub_sq_pos_of_ingoingEF hz
  have hs2 : (Real.sqrt (1 - (z 2) ^ 2)) ^ 2 = 1 - (z 2) ^ 2 := Real.sq_sqrt (le_of_lt hom)
  have hcs : (Real.cos (z 3)) ^ 2 + (Real.sin (z 3)) ^ 2 = 1 := Real.cos_sq_add_sin_sq (z 3)
  have hx12 :
      (efToKerrSchild4 a z 1) ^ 2 + (efToKerrSchild4 a z 2) ^ 2 =
        (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2) := by
    simp only [efToKerrSchild4, mkVec4_one, mkVec4_two]
    calc
      (Real.sqrt (1 - (z 2) ^ 2) * (z 1 * Real.cos (z 3) + a * Real.sin (z 3))) ^ 2 +
        (Real.sqrt (1 - (z 2) ^ 2) * (z 1 * Real.sin (z 3) - a * Real.cos (z 3))) ^ 2
          = (Real.sqrt (1 - (z 2) ^ 2)) ^ 2 *
              (((z 1) ^ 2 + a ^ 2) * ((Real.cos (z 3)) ^ 2 + (Real.sin (z 3)) ^ 2)) := by ring
      _ = (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2) := by rw [hs2, hcs, mul_one]
  have hx3 : efToKerrSchild4 a z 3 = z 1 * z 2 := rfl
  have hrho :
      (efToKerrSchild4 a z 1) ^ 2 + (efToKerrSchild4 a z 2) ^ 2 +
        (efToKerrSchild4 a z 3) ^ 2 - a ^ 2 =
        (z 1) ^ 2 - a ^ 2 * (z 2) ^ 2 := by
    rw [hx12, hx3]; ring
  have hdisc :
      kerrSchildDisc4 a (efToKerrSchild4 a z) = ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ 2 := by
    unfold kerrSchildDisc4
    dsimp only
    rw [hrho, hx3]
    ring
  have hsig_pos : 0 < (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 := sigma_pos_of_ingoingEF a hz
  have hdisc_pos : 0 < kerrSchildDisc4 a (efToKerrSchild4 a z) := by
    rw [hdisc]; exact sq_pos_of_pos hsig_pos
  have hrsq : kerrSchildRadiusSq4 a (efToKerrSchild4 a z) = (z 1) ^ 2 := by
    unfold kerrSchildRadiusSq4
    dsimp only
    change ((efToKerrSchild4 a z 1) ^ 2 + (efToKerrSchild4 a z 2) ^ 2 +
      (efToKerrSchild4 a z 3) ^ 2 - a ^ 2 +
      Real.sqrt (kerrSchildDisc4 a (efToKerrSchild4 a z))) / 2 = (z 1) ^ 2
    rw [hrho, hdisc, Real.sqrt_sq (le_of_lt hsig_pos)]
    ring
  refine ⟨⟨hdisc_pos, by rw [hrsq]; exact sq_pos_of_pos hr⟩, ?_⟩
  unfold kerrSchildRadius4
  rw [hrsq, Real.sqrt_sq (le_of_lt hr)]

lemma mapsTo_efToKerrSchild4 (a : ℝ) :
    MapsTo (efToKerrSchild4 a) ingoingEFDomain4 (kerrSchildRegDomain4 a) :=
  fun _ hz => (kerrSchildRadius4_efToKerrSchild4 a hz).1

lemma jacobianMat4_efToKerrSchild4 (a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    let r := z 1
    let y := z 2
    let φ := z 3
    let s := Real.sqrt (1 - y ^ 2)
    let c := Real.cos φ
    let sn := Real.sin φ
    jacobianMat4 (efToKerrSchild4 a) z =
      Matrix.of (tab4
        (tab4 (1 : ℝ) (-1) 0 0)
        (tab4 0 (s * c) (-y / s * (r * c + a * sn)) (s * (-r * sn + a * c)))
        (tab4 0 (s * sn) (-y / s * (r * sn - a * c)) (s * (r * c + a * sn)))
        (tab4 0 y r 0)) := by
  intro r y φ s c sn
  have hom : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_ingoingEF hz
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hom)
  have hΦ_diff : ∀ p : Fin 4, DifferentiableAt ℝ (fun w => efToKerrSchild4 a w p) z := fun p =>
    ((((coordCLM4 p).contDiff.comp_contDiffOn (contDiffOn_efToKerrSchild4 a)).contDiffAt
      (isOpen_ingoingEFDomain4.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hid : ∀ u : ℝ, HasDerivAt (fun t : ℝ => u + t) 1 0 :=
    fun u => by simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add u
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (y + t) ^ 2)) (-y / s) 0 := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - (y + t) ^ 2) (-2 * y) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hid y).pow 2) using 1
      norm_num
    convert hsub.sqrt (by simpa using ne_of_gt hom) using 1
    dsimp only [s] at hs_ne ⊢
    simp only [add_zero]
    field_simp [hs_ne]
  have hc' : HasDerivAt (fun t : ℝ => Real.cos (φ + t)) (-sn) 0 := by
    dsimp only [sn]; convert (hid φ).cos using 1; simp
  have hs' : HasDerivAt (fun t : ℝ => Real.sin (φ + t)) c 0 := by
    dsimp only [c]; convert (hid φ).sin using 1; simp
  ext p q
  simp only [jacobianMat4, Matrix.of_apply]
  fin_cases p <;> fin_cases q <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three];
     refine pderiv4_eq_of_hasDerivAt (hΦ_diff _) ?_;
     simp only [efToKerrSchild4, shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
       add_zero, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three])
  · exact (hid (z 0)).sub_const (z 1)
  · convert (hasDerivAt_const (0 : ℝ) (z 0)).sub (hid (z 1)) using 1; ring
  · exact hasDerivAt_const (0 : ℝ) _
  · exact hasDerivAt_const (0 : ℝ) _
  · exact hasDerivAt_const (0 : ℝ) _
  · dsimp only [r, y, φ, s, c, sn]
    convert ((((hid (z 1)).mul_const (Real.cos (z 3))).add_const
      (a * Real.sin (z 3))).const_mul (Real.sqrt (1 - (z 2) ^ 2))) using 1; ring
  · exact hsq.mul_const (r * c + a * sn)
  · dsimp only [r, s]
    convert ((hc'.const_mul (z 1)).add (hs'.const_mul a)).const_mul (Real.sqrt (1 - y ^ 2)) using 1; ring
  · exact hasDerivAt_const (0 : ℝ) _
  · dsimp only [r, y, φ, s, c, sn]
    convert ((((hid (z 1)).mul_const (Real.sin (z 3))).sub_const
      (a * Real.cos (z 3))).const_mul (Real.sqrt (1 - (z 2) ^ 2))) using 1; ring
  · exact hsq.mul_const (r * sn - a * c)
  · dsimp only [r, s]
    convert ((hs'.const_mul (z 1)).sub (hc'.const_mul a)).const_mul (Real.sqrt (1 - y ^ 2)) using 1; ring
  · exact hasDerivAt_const (0 : ℝ) _
  · simpa only [one_mul] using (hid (z 1)).mul_const (z 2)
  · simpa only [mul_one] using (hid (z 2)).const_mul (z 1)
  · exact hasDerivAt_const (0 : ℝ) _

lemma det_jacobianMat4_efToKerrSchild4 (a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    (jacobianMat4 (efToKerrSchild4 a) z).det = -((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) := by
  have hom : 0 < 1 - (z 2) ^ 2 := one_sub_sq_pos_of_ingoingEF hz
  have hs_ne : Real.sqrt (1 - (z 2) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hom)
  have hs2 : (Real.sqrt (1 - (z 2) ^ 2)) ^ 2 = 1 - (z 2) ^ 2 := Real.sq_sqrt (le_of_lt hom)
  have hs3 : (Real.sqrt (1 - (z 2) ^ 2)) ^ 3 =
      (1 - (z 2) ^ 2) * Real.sqrt (1 - (z 2) ^ 2) := by
    calc (Real.sqrt (1 - (z 2) ^ 2)) ^ 3
        = (Real.sqrt (1 - (z 2) ^ 2)) ^ 2 * Real.sqrt (1 - (z 2) ^ 2) := by ring
      _ = (1 - (z 2) ^ 2) * Real.sqrt (1 - (z 2) ^ 2) := by rw [hs2]
  have hc2 : (Real.cos (z 3)) ^ 2 = 1 - (Real.sin (z 3)) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (z 3)]
  rw [jacobianMat4_efToKerrSchild4 a hz, det_fin4_eq]
  simp only [Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
  field_simp [hs_ne]
  ring_nf
  rw [hs3, hc2]
  ring

/-- Every off-axis `x ∈ kerrSchildRegDomain4 a` (`x₁² + x₂² ≠ 0`) lies in the image of
`efToKerrSchild4 a` on `ingoingEFDomain4`. -/
lemma efToKerrSchild4_surj_off_axis (a : ℝ) {x : Vec4}
    (hx : x ∈ kerrSchildRegDomain4 a) (hx12 : (x 1) ^ 2 + (x 2) ^ 2 ≠ 0) :
    ∃ z ∈ ingoingEFDomain4, efToKerrSchild4 a z = x := by
  let r := kerrSchildRadius4 a x
  have hr : 0 < r := kerrSchildRadius4_pos hx
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := ne_of_gt hra_pos
  have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx.2)
  let y := x 3 / r
  have hom_eq : 1 - y ^ 2 = ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a ^ 2) := by
    dsimp only [y, r] at hr_ne hra_ne ⊢
    field_simp [hr_ne, hra_ne]
    linarith [hF]
  have hx12_pos : 0 < (x 1) ^ 2 + (x 2) ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hx12)
  have hom_pos : 0 < 1 - y ^ 2 := by
    rw [hom_eq]; exact div_pos hx12_pos hra_pos
  have hy_abs : |y| < 1 := by
    have hy2 : y ^ 2 < 1 := by linarith
    rw [← sq_abs] at hy2
    nlinarith [abs_nonneg y]
  let s := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hom_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs2 : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (le_of_lt hom_pos)
  let c₀ := (r * x 1 - a * x 2) / (s * (r ^ 2 + a ^ 2))
  let s₀ := (r * x 2 + a * x 1) / (s * (r ^ 2 + a ^ 2))
  have hunit : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    dsimp only [c₀, s₀]
    have hnum : (r * x 1 - a * x 2) ^ 2 + (r * x 2 + a * x 1) ^ 2 =
        (r ^ 2 + a ^ 2) * ((x 1) ^ 2 + (x 2) ^ 2) := by ring
    field_simp [hs_ne, hra_ne]
    rw [hs2, hom_eq]
    field_simp [hra_ne]
    ring
  have hc_le1 : c₀ ≤ 1 := by nlinarith [sq_nonneg s₀, sq_nonneg (c₀ - 1)]
  have hm1_le_c : -1 ≤ c₀ := by nlinarith [sq_nonneg s₀, sq_nonneg (c₀ + 1)]
  have hex_phi : ∃ φ : ℝ, Real.cos φ = c₀ ∧ Real.sin φ = s₀ := by
    by_cases hs0 : 0 ≤ s₀
    · refine ⟨Real.arccos c₀, Real.cos_arccos hm1_le_c hc_le1, ?_⟩
      rw [Real.sin_arccos, show 1 - c₀ ^ 2 = s₀ ^ 2 by linarith, Real.sqrt_sq hs0]
    · push Not at hs0
      refine ⟨-Real.arccos c₀, by rw [Real.cos_neg, Real.cos_arccos hm1_le_c hc_le1], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos, show 1 - c₀ ^ 2 = (-s₀) ^ 2 by linarith,
        Real.sqrt_sq (by linarith)]
      ring
  rcases hex_phi with ⟨φ, hcos, hsin⟩
  refine ⟨mkVec4 (x 0 + r) r y φ, ⟨hr, hy_abs⟩, ?_⟩
  ext μ
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, efToKerrSchild4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · ring
  · change s * (r * Real.cos φ + a * Real.sin φ) = x 1
    rw [hcos, hsin]
    dsimp only [c₀, s₀]
    field_simp [hs_ne, hra_ne]
    ring
  · change s * (r * Real.sin φ - a * Real.cos φ) = x 2
    rw [hcos, hsin]
    dsimp only [c₀, s₀]
    field_simp [hs_ne, hra_ne]
    ring
  · dsimp only [y]
    exact mul_div_cancel₀ (x 3) hr_ne

/-- Rational denominator `(1 - y²)^b (r² + a² y²)^c` in ingoing Eddington–Finkelstein coordinates. -/
def efDen (a : ℝ) (b c : ℕ) (r y : ℝ) : ℝ :=
  (1 - y ^ 2) ^ b * (r ^ 2 + a ^ 2 * y ^ 2) ^ c

lemma efDen_ne_zero (a : ℝ) (b c : ℕ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    efDen a b c (z 1) (z 2) ≠ 0 :=
  mul_ne_zero (pow_ne_zero b (ne_of_gt (one_sub_sq_pos_of_ingoingEF hz)))
    (pow_ne_zero c (ne_of_gt (sigma_pos_of_ingoingEF a hz)))

/-- Explicit `(r, y)`-rational ingoing Eddington–Finkelstein Kerr metric `g_EF(M, a)`. -/
def ingoingEFKerrMetric4 (M a : ℝ) : Sym2Field4 :=
  fun z =>
    let r := z 1
    let y := z 2
    let sig := r ^ 2 + a ^ 2 * y ^ 2
    let om := 1 - y ^ 2
    let g00 := (-r ^ 2 - a ^ 2 * y ^ 2 + 2 * M * r) / sig
    let g03 := 2 * M * a * r * om / sig
    let g13 := a * om
    let g22 := sig / om
    let g33 := om * ((r ^ 2 + a ^ 2) * sig + 2 * M * a ^ 2 * r * om) / sig
    Matrix.of (tab4
      (tab4 g00 1 0 g03)
      (tab4 1 0 0 g13)
      (tab4 0 0 g22 0)
      (tab4 g03 g13 0 g33))

/-- Explicit inverse `(g_EF(M, a))⁻¹` on `ingoingEFDomain4`. -/
def ingoingEFKerrInvMat4 (M a : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := z 1
  let y := z 2
  let sig := r ^ 2 + a ^ 2 * y ^ 2
  let om := 1 - y ^ 2
  Matrix.of (tab4
    (tab4 (a ^ 2 * om / sig) ((r ^ 2 + a ^ 2) / sig) 0 (-a / sig))
    (tab4 ((r ^ 2 + a ^ 2) / sig) ((r ^ 2 - 2 * M * r + a ^ 2) / sig) 0 (-a / sig))
    (tab4 0 0 (om / sig) 0)
    (tab4 (-a / sig) (-a / sig) 0 (1 / (om * sig))))

lemma pullback_efToKerrSchild4_eq (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    pullbackSym2_4 (efToKerrSchild4 a) (kerrSchildKerrMetric4 M a) z =
      ingoingEFKerrMetric4 M a z := by
  rcases kerrSchildRadius4_efToKerrSchild4 a hz with ⟨_, hr_eq⟩
  have hr : 0 < z 1 := hz.1
  have hr_ne : z 1 ≠ 0 := ne_of_gt hr
  have hra_ne : (z 1) ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hom : 0 < 1 - (z 2) ^ 2 := one_sub_sq_pos_of_ingoingEF hz
  have hs_ne : Real.sqrt (1 - (z 2) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hom)
  have hs2 : (Real.sqrt (1 - (z 2) ^ 2)) ^ 2 = 1 - (z 2) ^ 2 := Real.sq_sqrt (le_of_lt hom)
  have hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0 := ne_of_gt (sigma_pos_of_ingoingEF a hz)
  have hcs : (Real.cos (z 3)) ^ 2 + (Real.sin (z 3)) ^ 2 = 1 := Real.cos_sq_add_sin_sq (z 3)
  have hl_eq :
      kerrSchildNullCov4 a (efToKerrSchild4 a z) =
        mkVec4 1 (Real.sqrt (1 - (z 2) ^ 2) * Real.cos (z 3))
          (Real.sqrt (1 - (z 2) ^ 2) * Real.sin (z 3)) (z 2) := by
    unfold kerrSchildNullCov4
    dsimp only
    rw [hr_eq]
    ext μ
    fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, efToKerrSchild4,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · field_simp [hra_ne]; try ring
    · field_simp [hra_ne]; try ring
    · exact mul_div_cancel_left₀ (z 2) hr_ne
  have hH_eq :
      kerrSchildProfile4 M a (efToKerrSchild4 a z) =
        (2 * M * z 1) / ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) := by
    unfold kerrSchildProfile4
    dsimp only
    rw [hr_eq, show efToKerrSchild4 a z 3 = z 1 * z 2 from rfl]
    field_simp [hr_ne, hsig_ne]
  have hs3 : (Real.sqrt (1 - (z 2) ^ 2)) ^ 3 =
      (1 - (z 2) ^ 2) * Real.sqrt (1 - (z 2) ^ 2) := by
    calc (Real.sqrt (1 - (z 2) ^ 2)) ^ 3
        = (Real.sqrt (1 - (z 2) ^ 2)) ^ 2 * Real.sqrt (1 - (z 2) ^ 2) := by ring
      _ = (1 - (z 2) ^ 2) * Real.sqrt (1 - (z 2) ^ 2) := by rw [hs2]
  have hs4 : (Real.sqrt (1 - (z 2) ^ 2)) ^ 4 = (1 - (z 2) ^ 2) ^ 2 := by
    calc (Real.sqrt (1 - (z 2) ^ 2)) ^ 4 = ((Real.sqrt (1 - (z 2) ^ 2)) ^ 2) ^ 2 := by ring
      _ = (1 - (z 2) ^ 2) ^ 2 := by rw [hs2]
  have hc2 : (Real.cos (z 3)) ^ 2 = 1 - (Real.sin (z 3)) ^ 2 := by linarith
  have hc4 : (Real.cos (z 3)) ^ 4 = (1 - (Real.sin (z 3)) ^ 2) ^ 2 := by
    calc (Real.cos (z 3)) ^ 4 = ((Real.cos (z 3)) ^ 2) ^ 2 := by ring
      _ = (1 - (Real.sin (z 3)) ^ 2) ^ 2 := by rw [hc2]
  ext i j
  rw [pullbackSym2_4_apply, jacobianMat4_efToKerrSchild4 a hz]
  simp only [Fin.sum_univ_four, kerrSchildKerrMetric4, minkowskiMat4_eq_tab4, Matrix.of_apply,
    hl_eq, hH_eq, ingoingEFKerrMetric4]
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      tab4_zero, tab4_one, tab4_two, tab4_three]
    field_simp [hs_ne, hsig_ne]
    ring_nf
    (repeat' rw [hs2]); (repeat' rw [hs3]); (repeat' rw [hs4])
    (repeat' rw [hc2]); (repeat' rw [hc4])
    try ring

lemma mul_ingoingEFKerrInvMat4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    ingoingEFKerrMetric4 M a z * ingoingEFKerrInvMat4 M a z = 1 := by
  have hom_ne : 1 - (z 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_ingoingEF hz)
  have hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0 := ne_of_gt (sigma_pos_of_ingoingEF a hz)
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, ingoingEFKerrMetric4, ingoingEFKerrInvMat4,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

lemma inv_ingoingEFKerrMetric4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4) :
    (ingoingEFKerrMetric4 M a z)⁻¹ = ingoingEFKerrInvMat4 M a z :=
  Matrix.inv_eq_right_inv (mul_ingoingEFKerrInvMat4 M a hz)

private def efPoly7 (c0 c1 c2 c3 c4 c5 c6 c7 s : ℝ) : ℝ :=
  c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 + c6 * s ^ 6 + c7 * s ^ 7

private def efPoly7' (c1 c2 c3 c4 c5 c6 c7 s : ℝ) : ℝ :=
  c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * c4 * s ^ 3 + 5 * c5 * s ^ 4 + 6 * c6 * s ^ 5 +
    7 * c7 * s ^ 6

private lemma hasDerivAt_efPoly7 (c0 c1 c2 c3 c4 c5 c6 c7 s : ℝ) :
    HasDerivAt (efPoly7 c0 c1 c2 c3 c4 c5 c6 c7) (efPoly7' c1 c2 c3 c4 c5 c6 c7 s) s := by
  unfold efPoly7 efPoly7'
  have h1 := (hasDerivAt_id s).const_mul c1
  have h2 := (hasDerivAt_pow 2 s).const_mul c2
  have h3 := (hasDerivAt_pow 3 s).const_mul c3
  have h4 := (hasDerivAt_pow 4 s).const_mul c4
  have h5 := (hasDerivAt_pow 5 s).const_mul c5
  have h6 := (hasDerivAt_pow 6 s).const_mul c6
  have h7 := (hasDerivAt_pow 7 s).const_mul c7
  convert (((((((hasDerivAt_const s c0).fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add
    h5).fun_add h6).fun_add h7 using 1
  norm_num; ring

private lemma differentiableAt_efRat {a : ℝ} {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (b c : ℕ) (P : ℝ → ℝ → ℝ) (hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2)) :
    DifferentiableAt ℝ (fun w : Vec4 => P (w 1) (w 2) / efDen a b c (w 1) (w 2)) z := by
  have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, w 2)) z :=
    (contDiffAt_coord4 1 z).prodMk (contDiffAt_coord4 2 z)
  have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => P (w 1) (w 2)) z :=
    hP.contDiffAt.comp z hpair
  have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => efDen a b c (w 1) (w 2)) z := by
    unfold efDen
    have hc1 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 1 z
    have hc2 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 2 z
    exact ((contDiffAt_const.sub (hc2.pow 2)).pow b).mul
      (((hc1.pow 2).add (contDiffAt_const.mul (hc2.pow 2))).pow c)
  exact ((hnum.div hden (efDen_ne_zero a b c hz)).of_le (by simp)).differentiableAt one_ne_zero

private lemma pderiv4_zero_ry {F : ℝ → ℝ → ℝ} {z : Vec4}
    (hdiff : DifferentiableAt ℝ (fun w : Vec4 => F (w 1) (w 2)) z) :
    pderiv4 0 (fun w : Vec4 => F (w 1) (w 2)) z = 0 := by
  refine pderiv4_eq_zero_of_indep hdiff fun t => ?_
  simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]

private lemma pderiv4_three_ry {F : ℝ → ℝ → ℝ} {z : Vec4}
    (hdiff : DifferentiableAt ℝ (fun w : Vec4 => F (w 1) (w 2)) z) :
    pderiv4 3 (fun w : Vec4 => F (w 1) (w 2)) z = 0 := by
  refine pderiv4_eq_zero_of_indep hdiff fun t => ?_
  simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]

private lemma pderiv4_one_efRat {a : ℝ} {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (b c : ℕ) (P : ℝ → ℝ → ℝ) (hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2))
    (PR : ℝ) (hPR : HasDerivAt (fun r => P r (z 2)) PR (z 1)) :
    pderiv4 1 (fun w : Vec4 => P (w 1) (w 2) / efDen a b c (w 1) (w 2)) z =
      (PR * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - P (z 1) (z 2) * (2 * (c : ℝ) * z 1)) /
        efDen a b (c + 1) (z 1) (z 2) := by
  have hden_ne : efDen a b c (z 1) (z 2) ≠ 0 := efDen_ne_zero a b c hz
  refine pderiv4_eq_of_hasDerivAt (differentiableAt_efRat hz b c P hP) ?_
  have hsh : (fun t : ℝ => P ((z + t • basisVec4 1) 1) ((z + t • basisVec4 1) 2) /
      efDen a b c ((z + t • basisVec4 1) 1) ((z + t • basisVec4 1) 2)) =
      fun t : ℝ => P (z 1 + t) (z 2) / efDen a b c (z 1 + t) (z 2) := by
    ext t; simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  rw [hsh]
  have hr_hd : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have hPR' : HasDerivAt (fun r => P r (z 2)) PR (z 1 + 0) := by simpa only [add_zero] using hPR
  have hnum_hd : HasDerivAt (fun t : ℝ => P (z 1 + t) (z 2)) PR 0 := by
    convert (HasDerivAt.comp (0 : ℝ) hPR' hr_hd) using 1
    · rfl
    · ring
  have hsig_hd : HasDerivAt (fun r : ℝ => (r ^ 2 + a ^ 2 * (z 2) ^ 2) ^ c)
      ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * z 1)) (z 1 + 0) := by
    rw [add_zero]
    have hbase : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2 * (z 2) ^ 2) (2 * z 1) (z 1) := by
      convert (hasDerivAt_pow 2 (z 1)).add_const (a ^ 2 * (z 2) ^ 2) using 1; norm_num
    convert hbase.pow c using 1
  have hden_hd : HasDerivAt (fun t : ℝ => efDen a b c (z 1 + t) (z 2))
      ((1 - (z 2) ^ 2) ^ b * ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * z 1))) 0 := by
    unfold efDen
    convert ((HasDerivAt.comp (0 : ℝ) hsig_hd hr_hd).const_mul ((1 - (z 2) ^ 2) ^ b)) using 1
    · rfl
    · ring
  convert hnum_hd.div hden_hd (by simpa only [add_zero] using hden_ne) using 1
  simp only [add_zero]
  rw [div_eq_div_iff (efDen_ne_zero a b (c + 1) hz) (pow_ne_zero 2 hden_ne)]
  simp only [efDen]
  cases c with
  | zero =>
      simp only [CharP.cast_eq_zero, pow_zero, zero_add, pow_one]
      ring
  | succ c' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

private lemma pderiv4_two_efRat {a : ℝ} {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (b c : ℕ) (P : ℝ → ℝ → ℝ) (hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2))
    (PY : ℝ) (hPY : HasDerivAt (fun y => P (z 1) y) PY (z 2)) :
    pderiv4 2 (fun w : Vec4 => P (w 1) (w 2) / efDen a b c (w 1) (w 2)) z =
      (PY * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        P (z 1) (z 2) *
          (-2 * (b : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
           (1 - (z 2) ^ 2) * (2 * (c : ℝ) * a ^ 2 * z 2))) /
        efDen a (b + 1) (c + 1) (z 1) (z 2) := by
  have hden_ne : efDen a b c (z 1) (z 2) ≠ 0 := efDen_ne_zero a b c hz
  refine pderiv4_eq_of_hasDerivAt (differentiableAt_efRat hz b c P hP) ?_
  have hsh : (fun t : ℝ => P ((z + t • basisVec4 2) 1) ((z + t • basisVec4 2) 2) /
      efDen a b c ((z + t • basisVec4 2) 1) ((z + t • basisVec4 2) 2)) =
      fun t : ℝ => P (z 1) (z 2 + t) / efDen a b c (z 1) (z 2 + t) := by
    ext t; simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  rw [hsh]
  have hy_hd : HasDerivAt (fun t : ℝ => z 2 + t) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add (z 2)
  have hPY' : HasDerivAt (fun y => P (z 1) y) PY (z 2 + 0) := by simpa only [add_zero] using hPY
  have hnum_hd : HasDerivAt (fun t : ℝ => P (z 1) (z 2 + t)) PY 0 := by
    convert (HasDerivAt.comp (0 : ℝ) hPY' hy_hd) using 1
    · rfl
    · ring
  have hom_hd : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ b)
      ((b : ℝ) * (1 - (z 2) ^ 2) ^ (b - 1) * (-2 * z 2)) (z 2) := by
    have hbase : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * z 2) (z 2) := by
      convert (hasDerivAt_const (z 2) (1 : ℝ)).sub (hasDerivAt_pow 2 (z 2)) using 1
      norm_num
    convert hbase.pow b using 1
  have hsig_hd : HasDerivAt (fun y : ℝ => ((z 1) ^ 2 + a ^ 2 * y ^ 2) ^ c)
      ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * a ^ 2 * z 2)) (z 2) := by
    have hbase : HasDerivAt (fun y : ℝ => (z 1) ^ 2 + a ^ 2 * y ^ 2) (2 * a ^ 2 * z 2) (z 2) := by
      convert ((hasDerivAt_pow 2 (z 2)).const_mul (a ^ 2)).const_add ((z 1) ^ 2) using 1
      norm_num; ring
    convert hbase.pow c using 1
  have hden_y : HasDerivAt (fun y : ℝ => efDen a b c (z 1) y)
      (((b : ℝ) * (1 - (z 2) ^ 2) ^ (b - 1) * (-2 * z 2)) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ c +
       (1 - (z 2) ^ 2) ^ b *
         ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * a ^ 2 * z 2))) (z 2 + 0) := by
    rw [add_zero]; unfold efDen; exact hom_hd.mul hsig_hd
  have hden_hd : HasDerivAt (fun t : ℝ => efDen a b c (z 1) (z 2 + t))
      (((b : ℝ) * (1 - (z 2) ^ 2) ^ (b - 1) * (-2 * z 2)) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ c +
       (1 - (z 2) ^ 2) ^ b *
         ((c : ℝ) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) ^ (c - 1) * (2 * a ^ 2 * z 2))) 0 := by
    convert (HasDerivAt.comp (0 : ℝ) hden_y hy_hd) using 1
    · rfl
    · ring
  convert hnum_hd.div hden_hd (by simpa only [add_zero] using hden_ne) using 1
  simp only [add_zero]
  rw [div_eq_div_iff (efDen_ne_zero a (b + 1) (c + 1) hz) (pow_ne_zero 2 hden_ne)]
  simp only [efDen]
  cases b <;> cases c <;>
  · simp only [Nat.add_sub_cancel, CharP.cast_eq_zero, pow_succ, pow_zero, zero_add]
    push_cast
    ring

/-- Closed-form Christoffel symbols `Γ^σ_{μν}(g_EF)` of `ingoingEFKerrMetric4 M a`. -/
def efChristoffel4_00 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((M*r ^ 4 - M*r ^ 2*y ^ 2*a ^ 2 + M*r ^ 2*a ^ 2 - M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y) (0) ((2*M*r*y*a ^ 2 : ℝ) / efDen a 0 2 r y) ((-M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_01 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) (0) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((r*y ^ 2*a - r*a : ℝ) / efDen a 0 1 r y)

def efChristoffel4_02 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((2*M*r*y*a ^ 2 : ℝ) / efDen a 0 2 r y) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((-r ^ 3 - r*a ^ 2 : ℝ) / efDen a 1 1 r y) ((-2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 2 r y)

def efChristoffel4_03 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y) ((r*y ^ 2*a - r*a : ℝ) / efDen a 0 1 r y) ((-2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 2 r y) ((M*r ^ 4*y ^ 4*a ^ 2 - 2*M*r ^ 4*y ^ 2*a ^ 2 + M*r ^ 4*a ^ 2 - M*r ^ 2*y ^ 6*a ^ 4 + 3*M*r ^ 2*y ^ 4*a ^ 4 - 3*M*r ^ 2*y ^ 2*a ^ 4 + M*r ^ 2*a ^ 4 - M*y ^ 6*a ^ 6 + 2*M*y ^ 4*a ^ 6 - M*y ^ 2*a ^ 6 + r ^ 7*y ^ 2 - r ^ 7 + 2*r ^ 5*y ^ 4*a ^ 2 - r ^ 5*y ^ 2*a ^ 2 - r ^ 5*a ^ 2 + r ^ 3*y ^ 6*a ^ 4 + r ^ 3*y ^ 4*a ^ 4 - 2*r ^ 3*y ^ 2*a ^ 4 + r*y ^ 6*a ^ 6 - r*y ^ 4*a ^ 6 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_0 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_00 M a r y) (efChristoffel4_01 M a r y)
    (efChristoffel4_02 M a r y) (efChristoffel4_03 M a r y)

def efChristoffel4_10 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M ^ 2*r ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 2 + M*r ^ 4 - M*r ^ 2*y ^ 2*a ^ 2 + M*r ^ 2*a ^ 2 - M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y) ((-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ) / efDen a 0 2 r y) (0) ((2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_11 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ) / efDen a 0 2 r y) (0) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ) / efDen a 0 2 r y)

def efChristoffel4_12 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) ((y*a ^ 2 : ℝ) / efDen a 0 1 r y) ((2*M*r ^ 2 - r ^ 3 - r*a ^ 2 : ℝ) / efDen a 1 1 r y) (0)

def efChristoffel4_13 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ) / efDen a 0 3 r y) ((M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ) / efDen a 0 2 r y) (0) ((-2*M ^ 2*r ^ 3*y ^ 4*a ^ 2 + 4*M ^ 2*r ^ 3*y ^ 2*a ^ 2 - 2*M ^ 2*r ^ 3*a ^ 2 + 2*M ^ 2*r*y ^ 6*a ^ 4 - 4*M ^ 2*r*y ^ 4*a ^ 4 + 2*M ^ 2*r*y ^ 2*a ^ 4 - 2*M*r ^ 6*y ^ 2 + 2*M*r ^ 6 - 3*M*r ^ 4*y ^ 4*a ^ 2 + 2*M*r ^ 4*y ^ 2*a ^ 2 + M*r ^ 4*a ^ 2 - 3*M*r ^ 2*y ^ 6*a ^ 4 + 5*M*r ^ 2*y ^ 4*a ^ 4 - 3*M*r ^ 2*y ^ 2*a ^ 4 + M*r ^ 2*a ^ 4 - M*y ^ 6*a ^ 6 + 2*M*y ^ 4*a ^ 6 - M*y ^ 2*a ^ 6 + r ^ 7*y ^ 2 - r ^ 7 + 2*r ^ 5*y ^ 4*a ^ 2 - r ^ 5*y ^ 2*a ^ 2 - r ^ 5*a ^ 2 + r ^ 3*y ^ 6*a ^ 4 + r ^ 3*y ^ 4*a ^ 4 - 2*r ^ 3*y ^ 2*a ^ 4 + r*y ^ 6*a ^ 6 - r*y ^ 4*a ^ 6 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_1 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_10 M a r y) (efChristoffel4_11 M a r y)
    (efChristoffel4_12 M a r y) (efChristoffel4_13 M a r y)

def efChristoffel4_20 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M*r*y ^ 3*a ^ 2 + 2*M*r*y*a ^ 2 : ℝ) / efDen a 0 3 r y) (0) (0) ((-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_21 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) (0) ((r : ℝ) / efDen a 0 1 r y) ((-y ^ 3*a + y*a : ℝ) / efDen a 0 1 r y)

def efChristoffel4_22 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) ((r : ℝ) / efDen a 0 1 r y) ((r ^ 2*y + y*a ^ 2 : ℝ) / efDen a 1 1 r y) (0)

def efChristoffel4_23 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ) / efDen a 0 3 r y) ((-y ^ 3*a + y*a : ℝ) / efDen a 0 1 r y) (0) ((4*M*r ^ 3*y ^ 5*a ^ 2 - 8*M*r ^ 3*y ^ 3*a ^ 2 + 4*M*r ^ 3*y*a ^ 2 + 2*M*r*y ^ 7*a ^ 4 - 2*M*r*y ^ 5*a ^ 4 - 2*M*r*y ^ 3*a ^ 4 + 2*M*r*y*a ^ 4 - r ^ 6*y ^ 3 + r ^ 6*y - 2*r ^ 4*y ^ 5*a ^ 2 + r ^ 4*y ^ 3*a ^ 2 + r ^ 4*y*a ^ 2 - r ^ 2*y ^ 7*a ^ 4 - r ^ 2*y ^ 5*a ^ 4 + 2*r ^ 2*y ^ 3*a ^ 4 - y ^ 7*a ^ 6 + y ^ 5*a ^ 6 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_2 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_20 M a r y) (efChristoffel4_21 M a r y)
    (efChristoffel4_22 M a r y) (efChristoffel4_23 M a r y)

def efChristoffel4_30 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-M*r ^ 2*a + M*y ^ 2*a ^ 3 : ℝ) / efDen a 0 3 r y) (0) ((-2*M*r*y*a : ℝ) / efDen a 1 2 r y) ((M*r ^ 2*y ^ 2*a ^ 2 - M*r ^ 2*a ^ 2 - M*y ^ 4*a ^ 4 + M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_31 (_M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 (0) (0) ((-y*a : ℝ) / efDen a 1 1 r y) ((r : ℝ) / efDen a 0 1 r y)

def efChristoffel4_32 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((-2*M*r*y*a : ℝ) / efDen a 1 2 r y) ((-y*a : ℝ) / efDen a 1 1 r y) ((r*a : ℝ) / efDen a 1 1 r y) ((2*M*r*y ^ 3*a ^ 2 - 2*M*r*y*a ^ 2 - r ^ 4*y - 2*r ^ 2*y ^ 3*a ^ 2 - y ^ 5*a ^ 4 : ℝ) / efDen a 1 2 r y)

def efChristoffel4_33 (M a r y : ℝ) : Fin 4 → ℝ :=
  tab4 ((M*r ^ 2*y ^ 2*a ^ 2 - M*r ^ 2*a ^ 2 - M*y ^ 4*a ^ 4 + M*y ^ 2*a ^ 4 : ℝ) / efDen a 0 3 r y) ((r : ℝ) / efDen a 0 1 r y) ((2*M*r*y ^ 3*a ^ 2 - 2*M*r*y*a ^ 2 - r ^ 4*y - 2*r ^ 2*y ^ 3*a ^ 2 - y ^ 5*a ^ 4 : ℝ) / efDen a 1 2 r y) ((-M*r ^ 2*y ^ 4*a ^ 3 + 2*M*r ^ 2*y ^ 2*a ^ 3 - M*r ^ 2*a ^ 3 + M*y ^ 6*a ^ 5 - 2*M*y ^ 4*a ^ 5 + M*y ^ 2*a ^ 5 - r ^ 5*y ^ 2*a + r ^ 5*a - 2*r ^ 3*y ^ 4*a ^ 3 + 2*r ^ 3*y ^ 2*a ^ 3 - r*y ^ 6*a ^ 5 + r*y ^ 4*a ^ 5 : ℝ) / efDen a 0 3 r y)

def efChristoffel4_3 (M a r y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_30 M a r y) (efChristoffel4_31 M a r y)
    (efChristoffel4_32 M a r y) (efChristoffel4_33 M a r y)

def efChristoffel4 (M a r y : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  tab4 (efChristoffel4_0 M a r y) (efChristoffel4_1 M a r y)
    (efChristoffel4_2 M a r y) (efChristoffel4_3 M a r y)

lemma contDiffOn_ingoingEFKerrMetric4 (M a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ingoingEFKerrMetric4 M a w i j) ingoingEFDomain4 := by
  have hr := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 ingoingEFDomain4
  have hy := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 ingoingEFDomain4
  have hsig : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => (w 1) ^ 2 + a ^ 2 * (w 2) ^ 2) ingoingEFDomain4 :=
    (hr.pow 2).add (contDiffOn_const.mul (hy.pow 2))
  have hom : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - (w 2) ^ 2) ingoingEFDomain4 :=
    contDiffOn_const.sub (hy.pow 2)
  have hsig_ne : ∀ w ∈ ingoingEFDomain4, (w 1) ^ 2 + a ^ 2 * (w 2) ^ 2 ≠ 0 :=
    fun _ hw => ne_of_gt (sigma_pos_of_ingoingEF a hw)
  have hom_ne : ∀ w ∈ ingoingEFDomain4, 1 - (w 2) ^ 2 ≠ 0 :=
    fun _ hw => ne_of_gt (one_sub_sq_pos_of_ingoingEF hw)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ingoingEFKerrMetric4,
      Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
  · exact (((hr.pow 2).neg.sub (contDiffOn_const.mul (hy.pow 2))).add
      ((contDiffOn_const.mul hr))).div hsig hsig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (((contDiffOn_const.mul hr).mul hom)).div hsig hsig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul hom
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hsig.div hom hom_ne
  · exact contDiffOn_const
  · exact (((contDiffOn_const.mul hr).mul hom)).div hsig hsig_ne
  · exact contDiffOn_const.mul hom
  · exact contDiffOn_const
  · exact (hom.mul ((((hr.pow 2).add contDiffOn_const).mul hsig).add
      ((contDiffOn_const.mul hr).mul hom))).div hsig hsig_ne

private lemma ingoingEFKerrMetric4_eq_efRat (M a : ℝ) (w : Vec4) (i j : Fin 4) :
    ingoingEFKerrMetric4 M a w i j =
      tab4 (tab4 ((2*M*(w 1) - (w 1) ^ 2 - (w 2) ^ 2*a ^ 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) (1) (0 : ℝ) ((-2*M*(w 1)*(w 2) ^ 2*a + 2*M*(w 1)*a : ℝ) / efDen a 0 1 (w 1) (w 2))) (tab4 (1) (0 : ℝ) (0 : ℝ) ((-(w 2) ^ 2*a + a : ℝ) / efDen a 0 0 (w 1) (w 2))) (tab4 (0 : ℝ) (0 : ℝ) (((w 1) ^ 2 + (w 2) ^ 2*a ^ 2 : ℝ) / efDen a 1 0 (w 1) (w 2)) (0 : ℝ)) (tab4 ((-2*M*(w 1)*(w 2) ^ 2*a + 2*M*(w 1)*a : ℝ) / efDen a 0 1 (w 1) (w 2)) ((-(w 2) ^ 2*a + a : ℝ) / efDen a 0 0 (w 1) (w 2)) (0 : ℝ) ((2*M*(w 1)*(w 2) ^ 4*a ^ 2 - 4*M*(w 1)*(w 2) ^ 2*a ^ 2 + 2*M*(w 1)*a ^ 2 - (w 1) ^ 4*(w 2) ^ 2 + (w 1) ^ 4 - (w 1) ^ 2*(w 2) ^ 4*a ^ 2 + (w 1) ^ 2*a ^ 2 - (w 2) ^ 4*a ^ 4 + (w 2) ^ 2*a ^ 4 : ℝ) / efDen a 0 1 (w 1) (w 2))) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ingoingEFKerrMetric4, efDen,
      Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three, pow_zero, pow_one,
      one_mul, mul_one, div_one] <;>
    ring


private def efMetricD1_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1) - (z 1) ^ 2 - (z 2) ^ 2*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) (0 : ℝ) (0 : ℝ) ((efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))

private def efMetricD1_1 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (2 * (0 : ℝ) * z 1)) / efDen a 0 1 (z 1) (z 2))

private def efMetricD1_2 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) ^ 2 + (z 2) ^ 2*a ^ 2 : ℝ) * (2 * (0 : ℝ) * z 1)) / efDen a 1 1 (z 1) (z 2)) (0 : ℝ)

private def efMetricD1_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (2 * (0 : ℝ) * z 1)) / efDen a 0 1 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (2*M*(z 2) ^ 4*a ^ 2 - 4*M*(z 2) ^ 2*a ^ 2 + 2*M*a ^ 2 : ℝ) (-(z 2) ^ 4*a ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (1 - (z 2) ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1)*(z 2) ^ 4*a ^ 2 - 4*M*(z 1)*(z 2) ^ 2*a ^ 2 + 2*M*(z 1)*a ^ 2 - (z 1) ^ 4*(z 2) ^ 2 + (z 1) ^ 4 - (z 1) ^ 2*(z 2) ^ 4*a ^ 2 + (z 1) ^ 2*a ^ 2 - (z 2) ^ 4*a ^ 4 + (z 2) ^ 2*a ^ 4 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))

private def efMetricD1 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efMetricD1_0 M a z) (efMetricD1_1 M a z) (efMetricD1_2 M a z) (efMetricD1_3 M a z)


private def efMetricD2_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (0 : ℝ) (-a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1) - (z 1) ^ 2 - (z 2) ^ 2*a ^ 2 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))

private def efMetricD2_1 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (0 : ℝ) * a ^ 2 * z 2))) / efDen a 1 1 (z 1) (z 2))

private def efMetricD2_2 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) ^ 2 + (z 2) ^ 2*a ^ 2 : ℝ) * (-2 * (1 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (0 : ℝ) * a ^ 2 * z 2))) / efDen a 2 1 (z 1) (z 2)) (0 : ℝ)

private def efMetricD2_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 2*a + 2*M*(z 1)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) ((efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 2*a + a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (0 : ℝ) * a ^ 2 * z 2))) / efDen a 1 1 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (0 : ℝ) (-4*M*(z 1)*a ^ 2 - (z 1) ^ 4 + a ^ 4 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 2 - (z 1) ^ 2*a ^ 2 - a ^ 4 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1)*(z 2) ^ 4*a ^ 2 - 4*M*(z 1)*(z 2) ^ 2*a ^ 2 + 2*M*(z 1)*a ^ 2 - (z 1) ^ 4*(z 2) ^ 2 + (z 1) ^ 4 - (z 1) ^ 2*(z 2) ^ 4*a ^ 2 + (z 1) ^ 2*a ^ 2 - (z 2) ^ 4*a ^ 4 + (z 2) ^ 2*a ^ 4 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))

private def efMetricD2 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efMetricD2_0 M a z) (efMetricD2_1 M a z) (efMetricD2_2 M a z) (efMetricD2_3 M a z)

private lemma christoffel4_ef_alg_0 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 0 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 0 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma christoffel4_ef_alg_1 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 1 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 1 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma christoffel4_ef_alg_2 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 2 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 2 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma christoffel4_ef_alg_3 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ingoingEFKerrInvMat4 M a z 3 ρ *
      ((tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) μ ν ρ) +
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ν μ ρ) -
       (tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) ρ μ ν)) =
    efChristoffel4 M a (z 1) (z 2) 3 μ ν := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ingoingEFKerrInvMat4, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efPoly7', efDen,
      Matrix.of_apply, efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

lemma christoffel4_ingoingEFKerrMetric4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (σ μ ν : Fin 4) :
    christoffel4 (ingoingEFKerrMetric4 M a) z σ μ ν = efChristoffel4 M a (z 1) (z 2) σ μ ν := by
  have hom_ne : 1 - (z 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_ingoingEF hz)
  have hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0 := ne_of_gt (sigma_pos_of_ingoingEF a hz)
  have hg_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun w => ingoingEFKerrMetric4 M a w i j) z :=
    fun i j => (((contDiffOn_ingoingEFKerrMetric4 M a i j).contDiffAt
      (isOpen_ingoingEFDomain4.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hd0 : ∀ i j : Fin 4, pderiv4 0 (fun w => ingoingEFKerrMetric4 M a w i j) z = 0 := by
    intro i j
    refine pderiv4_eq_zero_of_indep (hg_diff i j) fun t => ?_
    simp only [ingoingEFKerrMetric4, shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  have hd3 : ∀ i j : Fin 4, pderiv4 3 (fun w => ingoingEFKerrMetric4 M a w i j) z = 0 := by
    intro i j
    refine pderiv4_eq_zero_of_indep (hg_diff i j) fun t => ?_
    simp only [ingoingEFKerrMetric4, shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  have hd1 : ∀ i j : Fin 4,
      pderiv4 1 (fun w => ingoingEFKerrMetric4 M a w i j) z =
        efMetricD1 M a z i j := by
    intro i j
    simp_rw [ingoingEFKerrMetric4_eq_efRat M a _ i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        efMetricD1, efMetricD1_0, efMetricD1_1, efMetricD1_2, efMetricD1_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (2*M*r - r ^ 2 - y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 2*a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 1 z
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (0 : ℝ) (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 1 z
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 2*a + a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 0 z
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 1 0 (fun r y => (r ^ 2 + y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 ((z 2) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (0 : ℝ) (-2*M*(z 2) ^ 2*a + 2*M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact (pderiv4_one_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 2*a + a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 1 0 z
    · exact (pderiv4_one_efRat hz 0 1 (fun r y => (2*M*r*y ^ 4*a ^ 2 - 4*M*r*y ^ 2*a ^ 2 + 2*M*r*a ^ 2 - r ^ 4*y ^ 2 + r ^ 4 - r ^ 2*y ^ 4*a ^ 2 + r ^ 2*a ^ 2 - y ^ 4*a ^ 4 + y ^ 2*a ^ 4 : ℝ))
        (by fun_prop) (efPoly7' (2*M*(z 2) ^ 4*a ^ 2 - 4*M*(z 2) ^ 2*a ^ 2 + 2*M*a ^ 2 : ℝ) (-(z 2) ^ 4*a ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (1 - (z 2) ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
        (by convert hasDerivAt_efPoly7 (-(z 2) ^ 4*a ^ 4 + (z 2) ^ 2*a ^ 4 : ℝ) (2*M*(z 2) ^ 4*a ^ 2 - 4*M*(z 2) ^ 2*a ^ 2 + 2*M*a ^ 2 : ℝ) (-(z 2) ^ 4*a ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (1 - (z 2) ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  have hd2 : ∀ i j : Fin 4,
      pderiv4 2 (fun w => ingoingEFKerrMetric4 M a w i j) z =
        efMetricD2 M a z i j := by
    intro i j
    simp_rw [ingoingEFKerrMetric4_eq_efRat M a _ i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        efMetricD2, efMetricD2_0, efMetricD2_1, efMetricD2_2, efMetricD2_3, tab4_zero, tab4_one, tab4_two, tab4_three]
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (2*M*r - r ^ 2 - y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1) - (z 1) ^ 2 : ℝ) (0 : ℝ) (-a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 1 z
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1)*a : ℝ) (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 1 z
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 0 z
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 1 0 (fun r y => (r ^ 2 + y ^ 2*a ^ 2 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 ((z 1) ^ 2 : ℝ) (0 : ℝ) (a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-2*M*r*y ^ 2*a + 2*M*r*a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1)*a : ℝ) (0 : ℝ) (-2*M*(z 1)*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact (pderiv4_two_efRat hz 0 0 (fun r y => (-y ^ 2*a + a : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
    · exact pderiv4_const 2 0 z
    · exact (pderiv4_two_efRat hz 0 1 (fun r y => (2*M*r*y ^ 4*a ^ 2 - 4*M*r*y ^ 2*a ^ 2 + 2*M*r*a ^ 2 - r ^ 4*y ^ 2 + r ^ 4 - r ^ 2*y ^ 4*a ^ 2 + r ^ 2*a ^ 2 - y ^ 4*a ^ 4 + y ^ 2*a ^ 4 : ℝ))
        (by fun_prop) (efPoly7' (0 : ℝ) (-4*M*(z 1)*a ^ 2 - (z 1) ^ 4 + a ^ 4 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 2 - (z 1) ^ 2*a ^ 2 - a ^ 4 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
        (by convert hasDerivAt_efPoly7 (2*M*(z 1)*a ^ 2 + (z 1) ^ 4 + (z 1) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (-4*M*(z 1)*a ^ 2 - (z 1) ^ 4 + a ^ 4 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 2 - (z 1) ^ 2*a ^ 2 - a ^ 4 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  have hd_all : ∀ k i j : Fin 4,
      pderiv4 k (fun w => ingoingEFKerrMetric4 M a w i j) z =
        tab4 (fun _ _ => 0) (efMetricD1 M a z) (efMetricD2 M a z) (fun _ _ => 0) k i j := by
    intro k i j
    fin_cases k
    · exact hd0 i j
    · exact hd1 i j
    · exact hd2 i j
    · exact hd3 i j
  unfold christoffel4
  rw [inv_ingoingEFKerrMetric4 M a hz]
  simp_rw [hd_all]
  fin_cases σ
  · exact christoffel4_ef_alg_0 M a hom_ne hsig_ne μ ν
  · exact christoffel4_ef_alg_1 M a hom_ne hsig_ne μ ν
  · exact christoffel4_ef_alg_2 M a hom_ne hsig_ne μ ν
  · exact christoffel4_ef_alg_3 M a hom_ne hsig_ne μ ν

private lemma efChristoffel4_trace_eq (M a r y : ℝ) (h1 : 1 - y ^ 2 ≠ 0)
    (hs : r ^ 2 + a ^ 2 * y ^ 2 ≠ 0) (μ : Fin 4) :
    (∑ σ : Fin 4, efChristoffel4 M a r y σ σ μ) =
      tab4 0 ((2 * r : ℝ) / efDen a 0 1 r y) ((2 * a ^ 2 * y : ℝ) / efDen a 0 1 r y) 0 μ := by
  simp only [Fin.sum_univ_four]
  fin_cases μ <;>
  · dsimp only [efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3,
      efChristoffel4_00, efChristoffel4_11, efChristoffel4_22, efChristoffel4_33, efDen]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - y ^ 2 = om at h1 ⊢
    generalize hS : r ^ 2 + a ^ 2 * y ^ 2 = sig at hs ⊢
    field_simp [h1, hs]
    subst hO hS
    ring


private def efChris1D1_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M ^ 2*(z 2) ^ 2*a ^ 2 : ℝ) (-M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (-2*M ^ 2 : ℝ) (M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M ^ 2*(z 1) ^ 3 + 2*M ^ 2*(z 1)*(z 2) ^ 2*a ^ 2 + M*(z 1) ^ 4 - M*(z 1) ^ 2*(z 2) ^ 2*a ^ 2 + M*(z 1) ^ 2*a ^ 2 - M*(z 2) ^ 2*a ^ 4 : ℝ) * (2 * (3 : ℝ) * z 1)) / efDen a 0 4 (z 1) (z 2)) ((efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-M*(z 1) ^ 2 + M*(z 2) ^ 2*a ^ 2 : ℝ) * (2 * (2 : ℝ) * z 1)) / efDen a 0 3 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M ^ 2*(z 1) ^ 3*(z 2) ^ 2*a - 2*M ^ 2*(z 1) ^ 3*a - 2*M ^ 2*(z 1)*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 1)*(z 2) ^ 2*a ^ 3 - M*(z 1) ^ 4*(z 2) ^ 2*a + M*(z 1) ^ 4*a + M*(z 1) ^ 2*(z 2) ^ 4*a ^ 3 - 2*M*(z 1) ^ 2*(z 2) ^ 2*a ^ 3 + M*(z 1) ^ 2*a ^ 3 + M*(z 2) ^ 4*a ^ 5 - M*(z 2) ^ 2*a ^ 5 : ℝ) * (2 * (3 : ℝ) * z 1)) / efDen a 0 4 (z 1) (z 2))

private def efChris1D1_1 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-M*(z 1) ^ 2 + M*(z 2) ^ 2*a ^ 2 : ℝ) * (2 * (2 : ℝ) * z 1)) / efDen a 0 3 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 2)*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) ((efPoly7' ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (M*(z 1) ^ 2*(z 2) ^ 2*a - M*(z 1) ^ 2*a - M*(z 2) ^ 4*a ^ 3 + M*(z 2) ^ 2*a ^ 3 + (z 1) ^ 3*(z 2) ^ 2*a - (z 1) ^ 3*a + (z 1)*(z 2) ^ 4*a ^ 3 - (z 1)*(z 2) ^ 2*a ^ 3 : ℝ) * (2 * (2 : ℝ) * z 1)) / efDen a 0 3 (z 1) (z 2))

private def efChris1D1_2 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 2)*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2)) ((efPoly7' (-a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2*M*(z 1) ^ 2 - (z 1) ^ 3 - (z 1)*a ^ 2 : ℝ) * (2 * (1 : ℝ) * z 1)) / efDen a 1 2 (z 1) (z 2)) (0 : ℝ)

private def efChris1D1_33_p (M a : ℝ) (z : Vec4) : ℝ :=
  efPoly7'
    (2*M ^ 2*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 2) ^ 2*a ^ 4 + (z 2) ^ 6*a ^ 6 - (z 2) ^ 4*a ^ 6)
    (-3*M*(z 2) ^ 6*a ^ 4 + 5*M*(z 2) ^ 4*a ^ 4 - 3*M*(z 2) ^ 2*a ^ 4 + M*a ^ 4)
    (-2*M ^ 2*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*a ^ 2 + (z 2) ^ 6*a ^ 4 + (z 2) ^ 4*a ^ 4 - 2*(z 2) ^ 2*a ^ 4)
    (-3*M*(z 2) ^ 4*a ^ 2 + 2*M*(z 2) ^ 2*a ^ 2 + M*a ^ 2)
    (2*(z 2) ^ 4*a ^ 2 - (z 2) ^ 2*a ^ 2 - a ^ 2)
    (-2*M*(z 2) ^ 2 + 2*M)
    ((z 2) ^ 2 - 1) (z 1)

private def efChris1D1_33_q (M a : ℝ) (z : Vec4) : ℝ :=
  (-2*M ^ 2*(z 1) ^ 3*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 1) ^ 3*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*(z 1) ^ 3*a ^ 2 + 2*M ^ 2*(z 1)*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 1)*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 1)*(z 2) ^ 2*a ^ 4 - 2*M*(z 1) ^ 6*(z 2) ^ 2 + 2*M*(z 1) ^ 6 - 3*M*(z 1) ^ 4*(z 2) ^ 4*a ^ 2 + 2*M*(z 1) ^ 4*(z 2) ^ 2*a ^ 2 + M*(z 1) ^ 4*a ^ 2) +
  (-3*M*(z 1) ^ 2*(z 2) ^ 6*a ^ 4 + 5*M*(z 1) ^ 2*(z 2) ^ 4*a ^ 4 - 3*M*(z 1) ^ 2*(z 2) ^ 2*a ^ 4 + M*(z 1) ^ 2*a ^ 4 - M*(z 2) ^ 6*a ^ 6 + 2*M*(z 2) ^ 4*a ^ 6 - M*(z 2) ^ 2*a ^ 6 + (z 1) ^ 7*(z 2) ^ 2 - (z 1) ^ 7 + 2*(z 1) ^ 5*(z 2) ^ 4*a ^ 2 - (z 1) ^ 5*(z 2) ^ 2*a ^ 2 - (z 1) ^ 5*a ^ 2 + (z 1) ^ 3*(z 2) ^ 6*a ^ 4 + (z 1) ^ 3*(z 2) ^ 4*a ^ 4 - 2*(z 1) ^ 3*(z 2) ^ 2*a ^ 4 + (z 1)*(z 2) ^ 6*a ^ 6 - (z 1)*(z 2) ^ 4*a ^ 6)

private def efChris1D1_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (efChris1D1_0 M a z 3) (efChris1D1_1 M a z 3) (0 : ℝ)
    ((efChris1D1_33_p M a z * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
      efChris1D1_33_q M a z * (2 * (3 : ℝ) * z 1)) / efDen a 0 4 (z 1) (z 2))

private def efChris1D1 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChris1D1_0 M a z) (efChris1D1_1 M a z) (efChris1D1_2 M a z) (efChris1D1_3 M a z)


private def efChris2D2_0 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (-2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1)*(z 2) ^ 3*a ^ 2 + 2*M*(z 1)*(z 2)*a ^ 2 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2)) (0 : ℝ) (0 : ℝ) ((efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1) ^ 3*(z 2) ^ 3*a + 2*M*(z 1) ^ 3*(z 2)*a - 2*M*(z 1)*(z 2) ^ 3*a ^ 3 + 2*M*(z 1)*(z 2)*a ^ 3 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2))

private def efChris2D2_1 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) ((efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 3*a + (z 2)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))

private def efChris2D2_2 (_M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 (0 : ℝ) ((efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) ((efPoly7' ((z 1) ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - ((z 1) ^ 2*(z 2) + (z 2)*a ^ 2 : ℝ) * (-2 * (1 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 2 2 (z 1) (z 2)) (0 : ℝ)

private def efChris2D2_3 (M a : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  tab4 ((efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-2*M*(z 1) ^ 3*(z 2) ^ 3*a + 2*M*(z 1) ^ 3*(z 2)*a - 2*M*(z 1)*(z 2) ^ 3*a ^ 3 + 2*M*(z 1)*(z 2)*a ^ 3 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2)) ((efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (-(z 2) ^ 3*a + (z 2)*a : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2)) (0 : ℝ) ((efPoly7' (4*M*(z 1) ^ 3*a ^ 2 + 2*M*(z 1)*a ^ 4 + (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 : ℝ) (0 : ℝ) (-8*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 + 2*(z 1) ^ 2*a ^ 4 : ℝ) (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - 2*(z 1) ^ 4*a ^ 2 - (z 1) ^ 2*a ^ 4 + a ^ 6 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 4 - (z 1) ^ 2*a ^ 4 - a ^ 6 : ℝ) (z 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (4*M*(z 1) ^ 3*(z 2) ^ 5*a ^ 2 - 8*M*(z 1) ^ 3*(z 2) ^ 3*a ^ 2 + 4*M*(z 1) ^ 3*(z 2)*a ^ 2 + 2*M*(z 1)*(z 2) ^ 7*a ^ 4 - 2*M*(z 1)*(z 2) ^ 5*a ^ 4 - 2*M*(z 1)*(z 2) ^ 3*a ^ 4 + 2*M*(z 1)*(z 2)*a ^ 4 - (z 1) ^ 6*(z 2) ^ 3 + (z 1) ^ 6*(z 2) - 2*(z 1) ^ 4*(z 2) ^ 5*a ^ 2 + (z 1) ^ 4*(z 2) ^ 3*a ^ 2 + (z 1) ^ 4*(z 2)*a ^ 2 - (z 1) ^ 2*(z 2) ^ 7*a ^ 4 - (z 1) ^ 2*(z 2) ^ 5*a ^ 4 + 2*(z 1) ^ 2*(z 2) ^ 3*a ^ 4 - (z 2) ^ 7*a ^ 6 + (z 2) ^ 5*a ^ 6 : ℝ) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) + (1 - (z 2) ^ 2) * (2 * (3 : ℝ) * a ^ 2 * z 2))) / efDen a 1 4 (z 1) (z 2))

private def efChris2D2 (M a : ℝ) (z : Vec4) : Fin 4 → Fin 4 → ℝ :=
  tab4 (efChris2D2_0 M a z) (efChris2D2_1 M a z) (efChris2D2_2 M a z) (efChris2D2_3 M a z)

private lemma ricci4_ef_alg_0 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) :
    efChris1D1 M a z ν 0 +
    efChris2D2 M a z ν 0 -
    tab4 0
      (tab4 0
        ((2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        ((0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      (tab4 0
        ((0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        (((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      0 0 +
    ∑ σ : Fin 4, ∑ τ : Fin 4,
      (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν 0 -
       efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ 0) = 0 := by
  simp only [Fin.sum_univ_four]
  fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efDen]
    dsimp only [efChris1D1, efChris1D1_0, efChris1D1_1, efChris1D1_2, efChris1D1_3, efChris1D1_33_p, efChris1D1_33_q, efChris2D2, efChris2D2_0, efChris2D2_1, efChris2D2_2, efChris2D2_3, efPoly7', efDen]
    simp only [tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma ricci4_ef_alg_1 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) :
    efChris1D1 M a z ν 1 +
    efChris2D2 M a z ν 1 -
    tab4 0
      (tab4 0
        ((2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        ((0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      (tab4 0
        ((0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        (((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      0 1 +
    ∑ σ : Fin 4, ∑ τ : Fin 4,
      (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν 1 -
       efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ 1) = 0 := by
  simp only [Fin.sum_univ_four]
  fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efDen]
    dsimp only [efChris1D1, efChris1D1_0, efChris1D1_1, efChris1D1_2, efChris1D1_3, efChris1D1_33_p, efChris1D1_33_q, efChris2D2, efChris2D2_0, efChris2D2_1, efChris2D2_2, efChris2D2_3, efPoly7', efDen]
    simp only [tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

private lemma ricci4_ef_alg_2 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) :
    efChris1D1 M a z ν 2 +
    efChris2D2 M a z ν 2 -
    tab4 0
      (tab4 0
        ((2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        ((0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      (tab4 0
        ((0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        (((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      0 2 +
    ∑ σ : Fin 4, ∑ τ : Fin 4,
      (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν 2 -
       efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ 2) = 0 := by
  simp only [Fin.sum_univ_four]
  fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efDen]
    dsimp only [efChris1D1, efChris1D1_0, efChris1D1_1, efChris1D1_2, efChris1D1_3, efChris1D1_33_p, efChris1D1_33_q, efChris2D2, efChris2D2_0, efChris2D2_1, efChris2D2_2, efChris2D2_3, efPoly7', efDen]
    simp only [tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

set_option maxHeartbeats 800000 in
private lemma ricci4_ef_alg_3 (M a : ℝ) {z : Vec4}
    (hom_ne : 1 - (z 2) ^ 2 ≠ 0) (hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0)
    (ν : Fin 4) :
    efChris1D1 M a z ν 3 +
    efChris2D2 M a z ν 3 -
    tab4 0
      (tab4 0
        ((2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        ((0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      (tab4 0
        ((0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
        (((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
          (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
            (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
        0 ν)
      0 3 +
    ∑ σ : Fin 4, ∑ τ : Fin 4,
      (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν 3 -
       efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ 3) = 0 := by
  simp only [Fin.sum_univ_four]
  fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33, efDen]
    dsimp only [efChris1D1, efChris1D1_0, efChris1D1_1, efChris1D1_2, efChris1D1_3, efChris1D1_33_p, efChris1D1_33_q, efChris2D2, efChris2D2_0, efChris2D2_1, efChris2D2_2, efChris2D2_3, efPoly7', efDen]
    simp only [tab4_zero, tab4_one, tab4_two, tab4_three]
    generalize hO : 1 - (z 2) ^ 2 = om at hom_ne ⊢
    generalize hS : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 = sig at hsig_ne ⊢
    field_simp [hom_ne, hsig_ne]
    subst hO hS
    ring

set_option maxHeartbeats 600000 in
private lemma pderiv4_one_efChristoffel4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (p q : Fin 4) :
    pderiv4 1 (fun w => efChristoffel4 M a (w 1) (w 2) 1 p q) z =
      efChris1D1 M a z p q := by
  fin_cases p <;> fin_cases q <;>
    (dsimp only [efChristoffel4, efChristoffel4_1, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13,
      efChris1D1, efChris1D1_0, efChris1D1_1, efChris1D1_2, efChris1D1_3, efChris1D1_33_p, efChris1D1_33_q];
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three])
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (-2*M ^ 2*r ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 2 + M*r ^ 4 - M*r ^ 2*y ^ 2*a ^ 2 + M*r ^ 2*a ^ 2 - M*y ^ 2*a ^ 4 : ℝ))
      (by fun_prop) (efPoly7' (2*M ^ 2*(z 2) ^ 2*a ^ 2 : ℝ) (-M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (-2*M ^ 2 : ℝ) (M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 2*a ^ 4 : ℝ) (2*M ^ 2*(z 2) ^ 2*a ^ 2 : ℝ) (-M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (-2*M ^ 2 : ℝ) (M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ))
      (by fun_prop) (efPoly7' (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 4*a ^ 5 - M*(z 2) ^ 2*a ^ 5 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (-M*r ^ 2 + M*y ^ 2*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 2*a ^ 2 : ℝ) (0 : ℝ) (-M : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 1 (fun r y => (y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 ((z 2)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 4*a ^ 3 + M*(z 2) ^ 2*a ^ 3 : ℝ) ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 1 (fun r y => (y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 ((z 2)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 1 1 (fun r y => (2*M*r ^ 2 - r ^ 3 - r*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (-a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (-a ^ 2 : ℝ) (2*M : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (2*M ^ 2*r ^ 3*y ^ 2*a - 2*M ^ 2*r ^ 3*a - 2*M ^ 2*r*y ^ 4*a ^ 3 + 2*M ^ 2*r*y ^ 2*a ^ 3 - M*r ^ 4*y ^ 2*a + M*r ^ 4*a + M*r ^ 2*y ^ 4*a ^ 3 - 2*M*r ^ 2*y ^ 2*a ^ 3 + M*r ^ 2*a ^ 3 + M*y ^ 4*a ^ 5 - M*y ^ 2*a ^ 5 : ℝ))
      (by fun_prop) (efPoly7' (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (M*(z 2) ^ 4*a ^ 5 - M*(z 2) ^ 2*a ^ 5 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 3 + 2*M ^ 2*(z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 4*a ^ 3 - 2*M*(z 2) ^ 2*a ^ 3 + M*a ^ 3 : ℝ) (2*M ^ 2*(z 2) ^ 2*a - 2*M ^ 2*a : ℝ) (-M*(z 2) ^ 2*a + M*a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_one_efRat hz 0 2 (fun r y => (M*r ^ 2*y ^ 2*a - M*r ^ 2*a - M*y ^ 4*a ^ 3 + M*y ^ 2*a ^ 3 + r ^ 3*y ^ 2*a - r ^ 3*a + r*y ^ 4*a ^ 3 - r*y ^ 2*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 4*a ^ 3 + M*(z 2) ^ 2*a ^ 3 : ℝ) ((z 2) ^ 4*a ^ 3 - (z 2) ^ 2*a ^ 3 : ℝ) (M*(z 2) ^ 2*a - M*a : ℝ) ((z 2) ^ 2*a - a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 1 0 z
  · exact (pderiv4_one_efRat hz 0 3 (fun r y => (-2*M ^ 2*r ^ 3*y ^ 4*a ^ 2 + 4*M ^ 2*r ^ 3*y ^ 2*a ^ 2 - 2*M ^ 2*r ^ 3*a ^ 2 + 2*M ^ 2*r*y ^ 6*a ^ 4 - 4*M ^ 2*r*y ^ 4*a ^ 4 + 2*M ^ 2*r*y ^ 2*a ^ 4 - 2*M*r ^ 6*y ^ 2 + 2*M*r ^ 6 - 3*M*r ^ 4*y ^ 4*a ^ 2 + 2*M*r ^ 4*y ^ 2*a ^ 2 + M*r ^ 4*a ^ 2 - 3*M*r ^ 2*y ^ 6*a ^ 4 + 5*M*r ^ 2*y ^ 4*a ^ 4 - 3*M*r ^ 2*y ^ 2*a ^ 4 + M*r ^ 2*a ^ 4 - M*y ^ 6*a ^ 6 + 2*M*y ^ 4*a ^ 6 - M*y ^ 2*a ^ 6 + r ^ 7*y ^ 2 - r ^ 7 + 2*r ^ 5*y ^ 4*a ^ 2 - r ^ 5*y ^ 2*a ^ 2 - r ^ 5*a ^ 2 + r ^ 3*y ^ 6*a ^ 4 + r ^ 3*y ^ 4*a ^ 4 - 2*r ^ 3*y ^ 2*a ^ 4 + r*y ^ 6*a ^ 6 - r*y ^ 4*a ^ 6 : ℝ))
      (by fun_prop) (efPoly7' (2*M ^ 2*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 2) ^ 2*a ^ 4 + (z 2) ^ 6*a ^ 6 - (z 2) ^ 4*a ^ 6 : ℝ) (-3*M*(z 2) ^ 6*a ^ 4 + 5*M*(z 2) ^ 4*a ^ 4 - 3*M*(z 2) ^ 2*a ^ 4 + M*a ^ 4 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*a ^ 2 + (z 2) ^ 6*a ^ 4 + (z 2) ^ 4*a ^ 4 - 2*(z 2) ^ 2*a ^ 4 : ℝ) (-3*M*(z 2) ^ 4*a ^ 2 + 2*M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (2*(z 2) ^ 4*a ^ 2 - (z 2) ^ 2*a ^ 2 - a ^ 2 : ℝ) (-2*M*(z 2) ^ 2 + 2*M : ℝ) ((z 2) ^ 2 - 1 : ℝ) (z 1))
      (by convert hasDerivAt_efPoly7 (-M*(z 2) ^ 6*a ^ 6 + 2*M*(z 2) ^ 4*a ^ 6 - M*(z 2) ^ 2*a ^ 6 : ℝ) (2*M ^ 2*(z 2) ^ 6*a ^ 4 - 4*M ^ 2*(z 2) ^ 4*a ^ 4 + 2*M ^ 2*(z 2) ^ 2*a ^ 4 + (z 2) ^ 6*a ^ 6 - (z 2) ^ 4*a ^ 6 : ℝ) (-3*M*(z 2) ^ 6*a ^ 4 + 5*M*(z 2) ^ 4*a ^ 4 - 3*M*(z 2) ^ 2*a ^ 4 + M*a ^ 4 : ℝ) (-2*M ^ 2*(z 2) ^ 4*a ^ 2 + 4*M ^ 2*(z 2) ^ 2*a ^ 2 - 2*M ^ 2*a ^ 2 + (z 2) ^ 6*a ^ 4 + (z 2) ^ 4*a ^ 4 - 2*(z 2) ^ 2*a ^ 4 : ℝ) (-3*M*(z 2) ^ 4*a ^ 2 + 2*M*(z 2) ^ 2*a ^ 2 + M*a ^ 2 : ℝ) (2*(z 2) ^ 4*a ^ 2 - (z 2) ^ 2*a ^ 2 - a ^ 2 : ℝ) (-2*M*(z 2) ^ 2 + 2*M : ℝ) ((z 2) ^ 2 - 1 : ℝ) (z 1) using 1; ext r; unfold efPoly7; ring)).trans (by push_cast; ring)

set_option maxHeartbeats 600000 in
private lemma pderiv4_two_efChristoffel4 (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (p q : Fin 4) :
    pderiv4 2 (fun w => efChristoffel4 M a (w 1) (w 2) 2 p q) z =
      efChris2D2 M a z p q := by
  fin_cases p <;> fin_cases q <;>
    (dsimp only [efChristoffel4, efChristoffel4_2, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23,
      efChris2D2, efChris2D2_0, efChris2D2_1, efChris2D2_2, efChris2D2_3];
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tab4_zero, tab4_one, tab4_two, tab4_three])
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (-2*M*r*y ^ 3*a ^ 2 + 2*M*r*y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' (2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (-2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (-2*M*(z 1)*a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (r : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 ((z 1) : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-y ^ 3*a + y*a : ℝ))
      (by fun_prop) (efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (r : ℝ))
      (by fun_prop) (efPoly7' (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 ((z 1) : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_two_efRat hz 1 1 (fun r y => (r ^ 2*y + y*a ^ 2 : ℝ))
      (by fun_prop) (efPoly7' ((z 1) ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) ((z 1) ^ 2 + a ^ 2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (-2*M*r ^ 3*y ^ 3*a + 2*M*r ^ 3*y*a - 2*M*r*y ^ 3*a ^ 3 + 2*M*r*y*a ^ 3 : ℝ))
      (by fun_prop) (efPoly7' (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (2*M*(z 1) ^ 3*a + 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (-2*M*(z 1) ^ 3*a - 2*M*(z 1)*a ^ 3 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact (pderiv4_two_efRat hz 0 1 (fun r y => (-y ^ 3*a + y*a : ℝ))
      (by fun_prop) (efPoly7' (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (a : ℝ) (0 : ℝ) (-a : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)
  · exact pderiv4_const 2 0 z
  · exact (pderiv4_two_efRat hz 0 3 (fun r y => (4*M*r ^ 3*y ^ 5*a ^ 2 - 8*M*r ^ 3*y ^ 3*a ^ 2 + 4*M*r ^ 3*y*a ^ 2 + 2*M*r*y ^ 7*a ^ 4 - 2*M*r*y ^ 5*a ^ 4 - 2*M*r*y ^ 3*a ^ 4 + 2*M*r*y*a ^ 4 - r ^ 6*y ^ 3 + r ^ 6*y - 2*r ^ 4*y ^ 5*a ^ 2 + r ^ 4*y ^ 3*a ^ 2 + r ^ 4*y*a ^ 2 - r ^ 2*y ^ 7*a ^ 4 - r ^ 2*y ^ 5*a ^ 4 + 2*r ^ 2*y ^ 3*a ^ 4 - y ^ 7*a ^ 6 + y ^ 5*a ^ 6 : ℝ))
      (by fun_prop) (efPoly7' (4*M*(z 1) ^ 3*a ^ 2 + 2*M*(z 1)*a ^ 4 + (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 : ℝ) (0 : ℝ) (-8*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 + 2*(z 1) ^ 2*a ^ 4 : ℝ) (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - 2*(z 1) ^ 4*a ^ 2 - (z 1) ^ 2*a ^ 4 + a ^ 6 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 4 - (z 1) ^ 2*a ^ 4 - a ^ 6 : ℝ) (z 2))
      (by convert hasDerivAt_efPoly7 (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 + 2*M*(z 1)*a ^ 4 + (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 : ℝ) (0 : ℝ) (-8*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - (z 1) ^ 6 + (z 1) ^ 4*a ^ 2 + 2*(z 1) ^ 2*a ^ 4 : ℝ) (0 : ℝ) (4*M*(z 1) ^ 3*a ^ 2 - 2*M*(z 1)*a ^ 4 - 2*(z 1) ^ 4*a ^ 2 - (z 1) ^ 2*a ^ 4 + a ^ 6 : ℝ) (0 : ℝ) (2*M*(z 1)*a ^ 4 - (z 1) ^ 2*a ^ 4 - a ^ 6 : ℝ) (z 2) using 1; ext y; unfold efPoly7; ring)).trans (by push_cast; ring)

set_option maxHeartbeats 600000 in
lemma ricci4_ingoingEFKerrMetric4_eq_zero (M a : ℝ) {z : Vec4} (hz : z ∈ ingoingEFDomain4)
    (μ ν : Fin 4) :
    ricci4 (ingoingEFKerrMetric4 M a) z μ ν = 0 := by
  have hom_ne : 1 - (z 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_ingoingEF hz)
  have hsig_ne : (z 1) ^ 2 + a ^ 2 * (z 2) ^ 2 ≠ 0 := ne_of_gt (sigma_pos_of_ingoingEF a hz)
  have hev : ∀ s p q : Fin 4,
      (fun w => christoffel4 (ingoingEFKerrMetric4 M a) w s p q) =ᶠ[nhds z]
      (fun w => efChristoffel4 M a (w 1) (w 2) s p q) := by
    intro s p q
    filter_upwards [isOpen_ingoingEFDomain4.mem_nhds hz] with w hw
    exact christoffel4_ingoingEFKerrMetric4 M a hw s p q
  have hdiv_diff : ∀ (b c : ℕ) (f : Vec4 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      DifferentiableAt ℝ (fun w => f w / efDen a b c (w 1) (w 2)) z := by
    intro b c f hf
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => efDen a b c (w 1) (w 2)) z := by
      unfold efDen
      have hc1 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 1 z
      have hc2 := contDiffAt_coord4 (n := (⊤ : ℕ∞)) 2 z
      exact ((contDiffAt_const.sub (hc2.pow 2)).pow b).mul
        (((hc1.pow 2).add (contDiffAt_const.mul (hc2.pow 2))).pow c)
    exact ((hf.contDiffAt.div hden (efDen_ne_zero a b c hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hc_diff : ∀ s p q : Fin 4,
      DifferentiableAt ℝ (fun w => efChristoffel4 M a (w 1) (w 2) s p q) z := by
    intro s p q
    fin_cases s <;> fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, efChristoffel4, efChristoffel4_0, efChristoffel4_1, efChristoffel4_2, efChristoffel4_3, efChristoffel4_00, efChristoffel4_01, efChristoffel4_02, efChristoffel4_03, efChristoffel4_10, efChristoffel4_11, efChristoffel4_12, efChristoffel4_13, efChristoffel4_20, efChristoffel4_21, efChristoffel4_22, efChristoffel4_23, efChristoffel4_30, efChristoffel4_31, efChristoffel4_32, efChristoffel4_33,
        tab4_zero, tab4_one, tab4_two, tab4_three] <;>
      first
      | exact differentiableAt_const (0 : ℝ)
      | exact hdiv_diff _ _ _ (by fun_prop)
  have hdc0 : ∀ p q : Fin 4,
      pderiv4 0 (fun w => efChristoffel4 M a (w 1) (w 2) 0 p q) z = 0 :=
    fun p q => pderiv4_zero_ry (F := fun r y => efChristoffel4 M a r y 0 p q) (hc_diff 0 p q)
  have hdc3 : ∀ p q : Fin 4,
      pderiv4 3 (fun w => efChristoffel4 M a (w 1) (w 2) 3 p q) z = 0 :=
    fun p q => pderiv4_three_ry (F := fun r y => efChristoffel4 M a r y 3 p q) (hc_diff 3 p q)
  have htr_ev : ∀ m : Fin 4,
      (fun w => ∑ σ : Fin 4, efChristoffel4 M a (w 1) (w 2) σ σ m) =ᶠ[nhds z]
      (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 m) := by
    intro m
    filter_upwards [isOpen_ingoingEFDomain4.mem_nhds hz] with w hw
    exact efChristoffel4_trace_eq M a (w 1) (w 2)
      (ne_of_gt (one_sub_sq_pos_of_ingoingEF hw))
      (ne_of_gt (sigma_pos_of_ingoingEF a hw)) m
  have hd_sum : ∀ m r_idx : Fin 4,
      (∑ σ : Fin 4, pderiv4 r_idx (fun w => efChristoffel4 M a (w 1) (w 2) σ σ m) z) =
      pderiv4 r_idx (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 m) z := by
    intro m r_idx
    rw [← pderiv4_sum univ (fun σ _ => hc_diff σ σ m) r_idx]
    exact pderiv4_eq_of_eventuallyEq (htr_ev m) r_idx
  -- Rewrite ricci4 directly in terms of ∂_1 Γ^1_{νμ} + ∂_2 Γ^2_{νμ} - ∂_ν (Trace_μ) + Γ*Γ:
  unfold ricci4 riemann4
  have h1 :
      (∑ σ : Fin 4,
        (pderiv4 σ (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ ν μ) z -
         pderiv4 ν (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ σ μ) z +
         ∑ τ : Fin 4,
           (christoffel4 (ingoingEFKerrMetric4 M a) z σ σ τ *
              christoffel4 (ingoingEFKerrMetric4 M a) z τ ν μ -
            christoffel4 (ingoingEFKerrMetric4 M a) z σ ν τ *
              christoffel4 (ingoingEFKerrMetric4 M a) z τ σ μ))) =
      pderiv4 1 (fun w => efChristoffel4 M a (w 1) (w 2) 1 ν μ) z +
      pderiv4 2 (fun w => efChristoffel4 M a (w 1) (w 2) 2 ν μ) z -
      pderiv4 ν (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 μ) z +
      ∑ σ : Fin 4, ∑ τ : Fin 4,
        (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
         efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ) := by
    have hrew : ∀ σ : Fin 4,
        pderiv4 σ (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ ν μ) z =
        pderiv4 σ (fun w => efChristoffel4 M a (w 1) (w 2) σ ν μ) z ∧
        pderiv4 ν (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ σ μ) z =
        pderiv4 ν (fun w => efChristoffel4 M a (w 1) (w 2) σ σ μ) z :=
      fun σ => ⟨pderiv4_eq_of_eventuallyEq (hev σ ν μ) σ,
                pderiv4_eq_of_eventuallyEq (hev σ σ μ) ν⟩
    simp_rw [christoffel4_ingoingEFKerrMetric4 M a hz]
    calc
      (∑ σ : Fin 4,
        (pderiv4 σ (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ ν μ) z -
         pderiv4 ν (fun y => christoffel4 (ingoingEFKerrMetric4 M a) y σ σ μ) z +
         ∑ τ : Fin 4,
           (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
            efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ)))
        = (∑ σ : Fin 4, pderiv4 σ (fun w => efChristoffel4 M a (w 1) (w 2) σ ν μ) z) -
          (∑ σ : Fin 4, pderiv4 ν (fun w => efChristoffel4 M a (w 1) (w 2) σ σ μ) z) +
          ∑ σ : Fin 4, ∑ τ : Fin 4,
            (efChristoffel4 M a (z 1) (z 2) σ σ τ * efChristoffel4 M a (z 1) (z 2) τ ν μ -
             efChristoffel4 M a (z 1) (z 2) σ ν τ * efChristoffel4 M a (z 1) (z 2) τ σ μ) := by
          simp_rw [(hrew _).1, (hrew _).2]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = _ := by
          rw [hd_sum μ ν]
          simp only [Fin.sum_univ_four, hdc0, hdc3, zero_add, add_zero]
  rw [h1, pderiv4_one_efChristoffel4 M a hz ν μ, pderiv4_two_efChristoffel4 M a hz ν μ]
  have hd_tr1_0 : pderiv4 0 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_zero_ry (F := fun r y => (2 * r : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop))
  have hd_tr1_3 : pderiv4 3 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_three_ry (F := fun r y => (2 * r : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop))
  have hd_tr1_1 : pderiv4 1 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      (2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) /
        efDen a 0 2 (z 1) (z 2) :=
    (pderiv4_one_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop) 2
      (by
        convert (hasDerivAt_id (z 1)).const_mul (2 : ℝ) using 1
        · ext r; dsimp only [id_eq]
        · ring)).trans (by push_cast; ring)
  have hd_tr1_2 : pderiv4 2 (fun w => (2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      (0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
          (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) /
        efDen a 1 2 (z 1) (z 2) :=
    (pderiv4_two_efRat hz 0 1 (fun r _ => 2 * r) (by fun_prop) 0 (hasDerivAt_const (z 2) _)).trans (by push_cast; ring)
  have hd_tr2_0 : pderiv4 0 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_zero_ry (F := fun r y => (2 * a ^ 2 * y : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop))
  have hd_tr2_3 : pderiv4 3 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z = 0 :=
    pderiv4_three_ry (F := fun r y => (2 * a ^ 2 * y : ℝ) / efDen a 0 1 r y)
      (differentiableAt_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop))
  have hd_tr2_1 : pderiv4 1 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      (0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2) :=
    (pderiv4_one_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop) 0 (hasDerivAt_const (z 1) _)).trans (by push_cast; ring)
  have hd_tr2_2 : pderiv4 2 (fun w => (2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) z =
      ((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
        (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
          (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) /
        efDen a 1 2 (z 1) (z 2) :=
    (pderiv4_two_efRat hz 0 1 (fun _ y => 2 * a ^ 2 * y) (by fun_prop) (2 * a ^ 2)
      (by
        convert (hasDerivAt_id (z 2)).const_mul (2 * a ^ 2) using 1
        · ext y; dsimp only [id_eq]
        · ring)).trans (by push_cast; ring)
  have hd_tr : ∀ ν_idx μ_idx : Fin 4,
      pderiv4 ν_idx (fun w => tab4 0 ((2 * w 1 : ℝ) / efDen a 0 1 (w 1) (w 2)) ((2 * a ^ 2 * w 2 : ℝ) / efDen a 0 1 (w 1) (w 2)) 0 μ_idx) z =
      tab4 0
        (tab4 0
          ((2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) - (2 * z 1) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
          ((0 * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
            (2 * z 1) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
              (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
          0 ν_idx)
        (tab4 0
          ((0 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
            (2 * a ^ 2 * z 2) * (2 * (1 : ℝ) * z 1)) / efDen a 0 2 (z 1) (z 2))
          (((2 * a ^ 2) * (1 - (z 2) ^ 2) * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) -
            (2 * a ^ 2 * z 2) * (-2 * (0 : ℝ) * z 2 * ((z 1) ^ 2 + a ^ 2 * (z 2) ^ 2) +
              (1 - (z 2) ^ 2) * (2 * (1 : ℝ) * a ^ 2 * z 2))) / efDen a 1 2 (z 1) (z 2))
          0 ν_idx)
        0 μ_idx := by
    intro ν_idx μ_idx
    fin_cases μ_idx <;> fin_cases ν_idx <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tab4_zero, tab4_one, tab4_two, tab4_three,
        pderiv4_const, hd_tr1_0, hd_tr1_1, hd_tr1_2, hd_tr1_3,
        hd_tr2_0, hd_tr2_1, hd_tr2_2, hd_tr2_3]
  rw [hd_tr ν μ]
  fin_cases μ
  · exact ricci4_ef_alg_0 M a hom_ne hsig_ne ν
  · exact ricci4_ef_alg_1 M a hom_ne hsig_ne ν
  · exact ricci4_ef_alg_2 M a hom_ne hsig_ne ν
  · exact ricci4_ef_alg_3 M a hom_ne hsig_ne ν

private lemma ricci4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ w ∈ U, g₁ w = g₂ w) {z : Vec4} (hz : z ∈ U) (i j : Fin 4) :
    ricci4 g₁ z i j = ricci4 g₂ z i j := by
  have hchris : ∀ w ∈ U, ∀ σ μ ν : Fin 4, christoffel4 g₁ w σ μ ν = christoffel4 g₂ w σ μ ν := by
    intro w hw σ μ ν
    unfold christoffel4
    rw [heq w hw]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun ρ _ => ?_)
    have hev : ∀ a b : Fin 4, (fun y => g₁ y a b) =ᶠ[nhds w] (fun y => g₂ y a b) := by
      intro a b
      filter_upwards [hU.mem_nhds hw] with y hy
      exact congr_fun (congr_fun (heq y hy) a) b
    rw [pderiv4_eq_of_eventuallyEq (hev ν ρ) μ,
        pderiv4_eq_of_eventuallyEq (hev μ ρ) ν,
        pderiv4_eq_of_eventuallyEq (hev μ ν) ρ]
  unfold ricci4 riemann4
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hevc : ∀ a b c : Fin 4,
      (fun y => christoffel4 g₁ y a b c) =ᶠ[nhds z] (fun y => christoffel4 g₂ y a b c) := by
    intro a b c
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hchris w hw a b c
  rw [pderiv4_eq_of_eventuallyEq (hevc σ j i) σ,
      pderiv4_eq_of_eventuallyEq (hevc σ σ i) j]
  simp_rw [hchris z hz]

/-- Exact 4D Einstein pure-vacuum equations `Ric(g_KS) = 0` across `kerrSchildRegDomain4 a`. -/
theorem ricci4_kerrSchildKerrMetric4_eq_zero (M a : ℝ) {x : Vec4}
    (hx : x ∈ kerrSchildRegDomain4 a) (μ ν : Fin 4) :
    ricci4 (kerrSchildKerrMetric4 M a) x μ ν = 0 := by
  have hcont : ContinuousOn (fun w => ricci4 (kerrSchildKerrMetric4 M a) w μ ν)
      (kerrSchildRegDomain4 a) :=
    (contDiffOn_ricci4 (isOpen_kerrSchildRegDomain4 a) (contDiffOn_kerrSchildKerrMetric4 M a)
      (fun _ hw => ne_of_eq_of_ne (det_kerrSchildKerrMetric4 hw) (by norm_num)) μ ν).continuousOn
  refine eq_zero_on_of_eq_zero_off_coord_zero4 1 (isOpen_kerrSchildRegDomain4 a) hcont ?_ x hx
  intro y hy hy1
  rcases efToKerrSchild4_surj_off_axis a hy
    (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy1) (sq_nonneg _))) with ⟨z, hz, rfl⟩
  refine ricci4_eq_zero_of_pullback_eq_zero
    isOpen_ingoingEFDomain4 (isOpen_kerrSchildRegDomain4 a) (mapsTo_efToKerrSchild4 a)
    ((contDiffOn_efToKerrSchild4 a).of_le (by simp))
    (fun p q => (contDiffOn_kerrSchildKerrMetric4 M a p q).of_le (by simp))
    (fun w _ => isSymm_kerrSchildKerrMetric4 M a w)
    hz
    (isUnit_iff_ne_zero.mpr (by
      rw [det_jacobianMat4_efToKerrSchild4 a hz]
      exact neg_ne_zero.mpr (ne_of_gt (sigma_pos_of_ingoingEF a hz))))
    (isUnit_iff_ne_zero.mpr (by
      rw [det_kerrSchildKerrMetric4 hy]
      norm_num))
    (fun i j => ?_) μ ν
  rw [ricci4_congr_open isOpen_ingoingEFDomain4
    (fun w hw => pullback_efToKerrSchild4_eq M a hw) hz i j]
  exact ricci4_ingoingEFKerrMetric4_eq_zero M a hz i j

/-- `kerrSchildKerrMetric4 M a` satisfies the smooth 4D pure-vacuum Einstein field equations
(`Ric(g) = 0`, `Λ = 0`) on `kerrSchildRegDomain4 a`. -/
theorem satisfiesEinsteinVacuum4_kerrSchildKerrMetric4 (M a : ℝ) :
    SatisfiesEinsteinVacuum4 (kerrSchildKerrMetric4 M a) (kerrSchildRegDomain4 a) :=
  { toIsSmoothLorentzianMetric4 := isSmoothLorentzianMetric4_kerrSchildKerrMetric4 M a
    ricci_zero := fun _ hx μ ν => ricci4_kerrSchildKerrMetric4_eq_zero M a hx μ ν }

/-- Restriction of `satisfiesEinsteinVacuum4_kerrSchildKerrMetric4` to any open subset
`U ⊆ kerrSchildRegDomain4 a`. -/
lemma satisfiesEinsteinVacuum4_kerrSchild_on_open (M a : ℝ) {U : Set Vec4}
    (hU : IsOpen U) (hsub : U ⊆ kerrSchildRegDomain4 a) :
    SatisfiesEinsteinVacuum4 (kerrSchildKerrMetric4 M a) U :=
  { open_domain := hU
    smooth := fun μ ν => (contDiffOn_kerrSchildKerrMetric4 M a μ ν).mono hsub
    lorentzian := fun _ hx => isLorentzianMatrix4_kerrSchildKerrMetric4 (hsub hx)
    ricci_zero := fun _ hx μ ν => ricci4_kerrSchildKerrMetric4_eq_zero M a (hsub hx) μ ν }

end TruthMines.DegenerateErgoregionKillingExtension
