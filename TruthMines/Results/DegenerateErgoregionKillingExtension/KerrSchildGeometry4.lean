module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.Results.DegenerateErgoregionKillingExtension.Calculus4

/-!
# Cartesian Kerr–Schild geometry and its ingoing coordinate chart

Establishes the smooth four-dimensional differential-geometric properties of the global Cartesian
Kerr–Schild metric `kerrSchildKerrMetric4 M a` across `kerrSchildRegDomain4 a` and
`stationaryCylinder4 (extremalKerrAmbient3 M)` (`M > 0`, `|a| = M`):
* Oblate spheroidal radius `r = kerrSchildRadius4 a x`: strict positivity `r > M / √2 > 0` and
  discriminant positivity `ρ₂² + 4 a² x₃² > M⁴ / 16 > 0` across `extremalKerrAmbient3 M`,
  exact level-set identity `r² (x₁² + x₂²) + (r² + a²) x₃² = r² (r² + a²)`, `C^∞` smoothness, and
  explicit partial derivatives `∂_μ r`.
* Null covector normalization `ℓ₁² + ℓ₂² + ℓ₃² = 1`, exact determinant `det(g_KS x) = -1`,
  exact inverse `(g_KS x)⁻¹ = kerrSchildInvMat4 M a x`, and `IsLorentzianMatrix4 (g_KS x)`.
* The ingoing Eddington–Finkelstein pullback and inverse metric off the axis.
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
  -- Eliminate `x₁² + x₂²` between the `R`-ellipsoid definition `E_R` and the `r_KS` identity `hF`:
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

/-! ### 3. Ingoing Eddington–Finkelstein pullback on `kerrSchildRegDomain4 a` -/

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

/-- Smooth local diffeomorphism from ingoing Eddington–Finkelstein coordinates `ingoingEFDomain4`
(`φ ∈ ℝ` unrestricted) covering the off-axis region `{x₁² + x₂² ≠ 0}` of Cartesian Kerr–Schild
space `kerrSchildRegDomain4 a`:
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

end TruthMines.DegenerateErgoregionKillingExtension
