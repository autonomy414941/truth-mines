/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FiveDimSingularCarleman

/-!
# 5D Asymptotically Flat Black-Ring & Intra-Collar Null-Trapping No-Go Theorems

Establishes exact 5D asymptotically flat (`ℝ^{4,1}`) pure-vacuum (`Ric₅(g) = 0`) structural No-Go
theorems on doubly-spinning Pomeransky–Sen'kov black rings (`S¹ × S²` horizon, `hep-th/0612005`,
`arXiv:0812.0235`) in both the strictly non-degenerate bifurcate (`κ > 0`) unpinched (`λ < 1 - ν`,
`(E)`-regular) regime and the universal extremal (`κ = 0`, `λ = 2√ν`) horizon-collar limit,
together with complete intra-collar Carter-constant confinement (`0 < r̃₁ < r̃₂ < r̃₃ < ε`) on
Lorentz-boosted extremal Kerr black strings.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Degree-6 polynomial derivative helper & Pomeransky–Sen'kov Cauchy–Binet cancellation -/

lemma hasDerivAt_poly6 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ t : ℝ) :
    HasDerivAt
      (fun z : ℝ => c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)
      (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 + 5 * c₅ * t ^ 4 + 6 * c₆ * t ^ 5) t := by
  have d0 : HasDerivAt (fun _ : ℝ => c₀) 0 t := hasDerivAt_const t c₀
  have d1 : HasDerivAt (fun z : ℝ => c₁ * z) c₁ t := by
    simpa using (hasDerivAt_id t).const_mul c₁
  have d2 : HasDerivAt (fun z : ℝ => c₂ * z ^ 2) (2 * c₂ * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul c₂ using 1; ring
  have d3 : HasDerivAt (fun z : ℝ => c₃ * z ^ 3) (3 * c₃ * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul c₃ using 1; ring
  have d4 : HasDerivAt (fun z : ℝ => c₄ * z ^ 4) (4 * c₄ * t ^ 3) t := by
    convert (hasDerivAt_pow 4 t).const_mul c₄ using 1; ring
  have d5 : HasDerivAt (fun z : ℝ => c₅ * z ^ 5) (5 * c₅ * t ^ 4) t := by
    convert (hasDerivAt_pow 5 t).const_mul c₅ using 1; ring
  have d6 : HasDerivAt (fun z : ℝ => c₆ * z ^ 6) (6 * c₆ * t ^ 5) t := by
    convert (hasDerivAt_pow 6 t).const_mul c₆ using 1; ring
  exact ((((((d0.add d1).add d2).add d3).add d4).add d5).add d6).congr_deriv (by ring)

/-- Pomeransky–Sen'kov structure quartic `G(u; λ, ν) = (1 - u²)(1 + λ u + ν u²)`. -/
def psG (l n u : ℝ) : ℝ :=
  (1 - u ^ 2) * (1 + l * u + n * u ^ 2)

/-- Pomeransky–Sen'kov denominator/ergosurface polynomial `H(u, v; λ, ν)`. -/
def psH (l n u v : ℝ) : ℝ :=
  1 + l ^ 2 - n ^ 2 + 2 * l * n * (1 - u ^ 2) * v +
    2 * l * u * (1 - v ^ 2 * n ^ 2) + u ^ 2 * v ^ 2 * n * (1 - l ^ 2 - n ^ 2)

/-- Cleared-denominator cross-metric polynomial `J_num(u, v) = (u - v)(1 - ν)² J(u, v)`. -/
def psJNum (qs l n u v : ℝ) : ℝ :=
  2 * (1 - u ^ 2) * (1 - v ^ 2) * l * qs *
    (1 + l ^ 2 - n ^ 2 + 2 * (u + v) * l * n - u * v * n * (1 - l ^ 2 - n ^ 2))

/-- Cleared-denominator diagonal-metric polynomial `Z_num(u, v) = (u - v)² (1 - ν)² Z(u, v)`. -/
def psZNum (l n u v : ℝ) : ℝ :=
  let q := (1 - n) ^ 2 - l ^ 2
  2 * (psG l n u * (1 - v ^ 2) * (q * (1 + n) + v * l * (1 - l ^ 2 + 2 * n - 3 * n ^ 2)) +
    psG l n v * (2 * l ^ 2 + u * l * ((1 - n) ^ 2 + l ^ 2) + u ^ 2 * q * (1 + n) +
      u ^ 3 * l * (1 - l ^ 2 - 3 * n ^ 2 + 2 * n ^ 3) -
      u ^ 4 * (1 - n) * n * (-1 + l ^ 2 + n ^ 2)))

/-- Cleared-denominator numerator of the exact `T`-orthogonal null-geodesic effective potential
`V_eff(x, y; m₁, m₂)` on the 5D asymptotically flat pure-vacuum Pomeransky–Sen'kov black ring. -/
def psNullPotNum (qs l n m₁ m₂ x y : ℝ) : ℝ :=
  -(x - y) ^ 2 *
    (psZNum l n y x * m₁ ^ 2 + 2 * (x - y) * psJNum qs l n x y * m₁ * m₂ - psZNum l n x y * m₂ ^ 2)

/-- Cleared-denominator denominator `4 H(x, y) G(x) G(y)` of `V_eff(x, y; m₁, m₂)`. -/
def psNullPotDen (l n x y : ℝ) : ℝ :=
  4 * psH l n x y * psG l n x * psG l n y

/-- Exact `T`-orthogonal null-geodesic effective potential `V_eff(x, y; m₁, m₂)` on the 5D
asymptotically flat pure-vacuum Pomeransky–Sen'kov doubly-spinning black ring. -/
def psNullPot (qs l n m₁ m₂ x y : ℝ) : ℝ :=
  psNullPotNum qs l n m₁ m₂ x y / psNullPotDen l n x y

private lemma adm_cauchy_binet_id
    {f b₀ b₁ h₀₀ h₀₁ h₁₁ det_h L m₁ m₂ : ℝ}
    (hdet_ne : det_h ≠ 0) (hL_ne : L ≠ 0)
    (hdet_def : det_h = h₀₀ * h₁₁ - h₀₁ ^ 2)
    (hL_def : L = f + (b₀ * ((h₁₁ / det_h) * b₀ + (-h₀₁ / det_h) * b₁) +
                       b₁ * ((-h₀₁ / det_h) * b₀ + (h₀₀ / det_h) * b₁))) :
    (L * det_h) *
      (((h₁₁ / det_h) * m₁ ^ 2 + 2 * (-h₀₁ / det_h) * m₁ * m₂ + (h₀₀ / det_h) * m₂ ^ 2) -
        (((h₁₁ / det_h) * b₀ + (-h₀₁ / det_h) * b₁) * m₁ +
         ((-h₀₁ / det_h) * b₀ + (h₀₀ / det_h) * b₁) * m₂) ^ 2 / L) =
    f * (h₁₁ * m₁ ^ 2 - 2 * h₀₁ * m₁ * m₂ + h₀₀ * m₂ ^ 2) + (b₀ * m₂ - b₁ * m₁) ^ 2 := by
  have h1 :
      (L * det_h) *
        (((h₁₁ / det_h) * m₁ ^ 2 + 2 * (-h₀₁ / det_h) * m₁ * m₂ + (h₀₀ / det_h) * m₂ ^ 2) -
          (((h₁₁ / det_h) * b₀ + (-h₀₁ / det_h) * b₁) * m₁ +
           ((-h₀₁ / det_h) * b₀ + (h₀₀ / det_h) * b₁) * m₂) ^ 2 / L) =
      L * (h₁₁ * m₁ ^ 2 - 2 * h₀₁ * m₁ * m₂ + h₀₀ * m₂ ^ 2) -
        ((h₁₁ * b₀ - h₀₁ * b₁) * m₁ + (-h₀₁ * b₀ + h₀₀ * b₁) * m₂) ^ 2 / det_h := by
    field_simp [hdet_ne, hL_ne]
    ring
  rw [h1, hL_def]
  field_simp [hdet_ne]
  rw [hdet_def]
  ring

private lemma ps_frame_dragging_cancel_id
    {Z_xy Z_yx J_xy O₀ O₁ H_xy H_yx m₁ m₂ : ℝ}
    (hHxy : H_xy ≠ 0) (hHyx : H_yx ≠ 0) :
    let f := H_yx / H_xy
    let b₀ := -f * O₀
    let b₁ := -f * O₁
    let h₀₀ := -f * O₀ ^ 2 - Z_xy / H_yx
    let h₀₁ := -f * O₀ * O₁ - J_xy / H_yx
    let h₁₁ := -f * O₁ ^ 2 + Z_yx / H_yx
    f * (h₁₁ * m₁ ^ 2 - 2 * h₀₁ * m₁ * m₂ + h₀₀ * m₂ ^ 2) + (b₀ * m₂ - b₁ * m₁) ^ 2 =
      (Z_yx * m₁ ^ 2 + 2 * J_xy * m₁ * m₂ - Z_xy * m₂ ^ 2) / H_xy := by
  dsimp
  field_simp [hHxy, hHyx]
  ring

/-- **Exact Cauchy–Binet Cancellation Identity for the 5D Pomeransky–Sen'kov Null Potential**:
In the ADM slice variables `(f, β, h, X = h⁻¹ β, L = f + β · X)` satisfying
`L * det(h) = -4 G(x) G(y) / ((x - y)⁴ (1 - ν)²)`, the frame-dragging square-root terms `(O₀, O₁)`
cancel identically in `mᵀ h⁻¹ m - (X · m)² / L = psNullPot qs l n m₁ m₂ x y`. -/
theorem pomeransky_senkov_null_potential_closed_form
    {qs l n x y m₁ m₂ O₀ O₁ det_h L : ℝ}
    (hxy : x - y ≠ 0) (hn1 : 1 - n ≠ 0)
    (hHxy : psH l n x y ≠ 0) (hHyx : psH l n y x ≠ 0)
    (hGx : psG l n x ≠ 0) (hGy : psG l n y ≠ 0)
    (hdet_ne : det_h ≠ 0) (hL_ne : L ≠ 0)
    (hL_det : L * det_h = -4 * psG l n x * psG l n y / ((x - y) ^ 4 * (1 - n) ^ 2)) :
    let f := psH l n y x / psH l n x y
    let Z_xy := psZNum l n x y / ((x - y) ^ 2 * (1 - n) ^ 2)
    let Z_yx := psZNum l n y x / ((x - y) ^ 2 * (1 - n) ^ 2)
    let J_xy := psJNum qs l n x y / ((x - y) * (1 - n) ^ 2)
    let b₀ := -f * O₀
    let b₁ := -f * O₁
    let h₀₀ := -f * O₀ ^ 2 - Z_xy / psH l n y x
    let h₀₁ := -f * O₀ * O₁ - J_xy / psH l n y x
    let h₁₁ := -f * O₁ ^ 2 + Z_yx / psH l n y x
    let hi₀₀ := h₁₁ / det_h
    let hi₀₁ := -h₀₁ / det_h
    let hi₁₁ := h₀₀ / det_h
    let X₀ := hi₀₀ * b₀ + hi₀₁ * b₁
    let X₁ := hi₀₁ * b₀ + hi₁₁ * b₁
    det_h = h₀₀ * h₁₁ - h₀₁ ^ 2 →
    L = f + (b₀ * X₀ + b₁ * X₁) →
    (hi₀₀ * m₁ ^ 2 + 2 * hi₀₁ * m₁ * m₂ + hi₁₁ * m₂ ^ 2) - (X₀ * m₁ + X₁ * m₂) ^ 2 / L =
      psNullPot qs l n m₁ m₂ x y := by
  intro f Z_xy Z_yx J_xy b₀ b₁ h₀₀ h₀₁ h₁₁ hi₀₀ hi₀₁ hi₁₁ X₀ X₁ hdet_def hL_def
  unfold psNullPot psNullPotNum psNullPotDen
  have hCB :
      (L * det_h) *
        ((hi₀₀ * m₁ ^ 2 + 2 * hi₀₁ * m₁ * m₂ + hi₁₁ * m₂ ^ 2) - (X₀ * m₁ + X₁ * m₂) ^ 2 / L) =
      f * (h₁₁ * m₁ ^ 2 - 2 * h₀₁ * m₁ * m₂ + h₀₀ * m₂ ^ 2) + (b₀ * m₂ - b₁ * m₁) ^ 2 :=
    adm_cauchy_binet_id hdet_ne hL_ne hdet_def hL_def
  have hO_cancel :
      f * (h₁₁ * m₁ ^ 2 - 2 * h₀₁ * m₁ * m₂ + h₀₀ * m₂ ^ 2) + (b₀ * m₂ - b₁ * m₁) ^ 2 =
        (Z_yx * m₁ ^ 2 + 2 * J_xy * m₁ * m₂ - Z_xy * m₂ ^ 2) / psH l n x y :=
    ps_frame_dragging_cancel_id hHxy hHyx
  rw [hO_cancel, hL_det] at hCB
  dsimp [Z_xy, Z_yx, J_xy] at hCB
  have hLd_ne : -4 * psG l n x * psG l n y / ((x - y) ^ 4 * (1 - n) ^ 2) ≠ 0 := by
    rw [← hL_det]; exact mul_ne_zero hL_ne hdet_ne
  apply mul_left_cancel₀ hLd_ne
  rw [hCB]
  field_simp [hxy, hn1, hHxy, hGx, hGy]

/-! ### 2. Sub-extremal (`κ > 0`) unpinched (`λ < 1 - ν`, `(E)`-regular) 2D trapping No-Go -/

/-- **Ergosurface Non-Degeneracy `(E)` & Bifurcate Sub-Extremality at `(ν, λ) = (1/16, 10001/20000)`**:
`2√ν = 1/2 < λ < 15/16 = 1 - ν`, `H(x, y) > 0` and `∂_y H(y, x) > 0` across all `[-1, 1] × [-4, -1]`,
and `H(-1, x) > 0` on `[-1, 1]`, guaranteeing that `∂ℰ = {H(y, x) = 0}` is smooth, unpinched, and
satisfies `∂_y (-g(T, T)) = ∂_y(H(y, x) / H(x, y)) > 0` (`d(g(T, T)) ≠ 0`, condition `(E)`) everywhere. -/
theorem subextremal_unpinched_pomeransky_senkov_ergosurface_regularity :
    let n₀ : ℝ := 1 / 16
    let l₀ : ℝ := 10001 / 20000
    (2 * (1 / 4 : ℝ) < l₀ ∧ l₀ < 1 - n₀) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-4 : ℝ) (-1), 0 < psH l₀ n₀ x y) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-4 : ℝ) (-1),
      0 < deriv (fun z => psH l₀ n₀ z x) y) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 < psH l₀ n₀ (-1) x) := by
  intro n₀ l₀
  refine ⟨⟨by dsimp [l₀]; norm_num, by dsimp [l₀, n₀]; norm_num⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    let A1 : ℝ := 1 - x
    let B1 : ℝ := x + 1
    let A2 : ℝ := -1 - y
    let B2 : ℝ := y + 4
    have hA1 : 0 ≤ A1 := sub_nonneg.mpr hx.2
    have hB1 : 0 ≤ B1 := by linarith [hx.1]
    have hA2 : 0 ≤ A2 := by linarith [hy.2]
    have hB2 : 0 ≤ B2 := by linarith [hy.1]
    have hid : (36 * 6400000000 : ℝ) * psH l₀ n₀ x y = 720072 + (14649355013 * A1 ^ 0 * B1 ^ 2 * A2 ^ 0 * B2 ^ 2 + 30939200020 * A1 ^ 0 * B1 ^ 2 * A2 ^ 1 * B2 ^ 1 + 18750579998 * A1 ^ 0 * B1 ^ 2 * A2 ^ 2 * B2 ^ 0 + 13753605030 * A1 ^ 1 * B1 ^ 1 * A2 ^ 0 * B2 ^ 2 + 19125720072 * A1 ^ 1 * B1 ^ 1 * A2 ^ 1 * B2 ^ 1 + 600060 * A1 ^ 1 * B1 ^ 1 * A2 ^ 2 * B2 ^ 0 + 1898080013 * A1 ^ 2 * B1 ^ 0 * A2 ^ 0 * B2 ^ 2 + 5736680020 * A1 ^ 2 * B1 ^ 0 * A2 ^ 1 * B2 ^ 1 + 6749379998 * A1 ^ 2 * B1 ^ 0 * A2 ^ 2 * B2 ^ 0) := by
      dsimp [psH, l₀, n₀, A1, B1, A2, B2]; ring
    have hrem : 0 ≤ 14649355013 * A1 ^ 0 * B1 ^ 2 * A2 ^ 0 * B2 ^ 2 + 30939200020 * A1 ^ 0 * B1 ^ 2 * A2 ^ 1 * B2 ^ 1 + 18750579998 * A1 ^ 0 * B1 ^ 2 * A2 ^ 2 * B2 ^ 0 + 13753605030 * A1 ^ 1 * B1 ^ 1 * A2 ^ 0 * B2 ^ 2 + 19125720072 * A1 ^ 1 * B1 ^ 1 * A2 ^ 1 * B2 ^ 1 + 600060 * A1 ^ 1 * B1 ^ 1 * A2 ^ 2 * B2 ^ 0 + 1898080013 * A1 ^ 2 * B1 ^ 0 * A2 ^ 0 * B2 ^ 2 + 5736680020 * A1 ^ 2 * B1 ^ 0 * A2 ^ 1 * B2 ^ 1 + 6749379998 * A1 ^ 2 * B1 ^ 0 * A2 ^ 2 * B2 ^ 0 := by positivity
    have hmul : 0 < (36 * 6400000000 : ℝ) * psH l₀ n₀ x y := by rw [hid]; linarith
    exact pos_of_mul_pos_right hmul (by norm_num)
  · intro x hx y hy
    have hd : HasDerivAt (fun z : ℝ => psH l₀ n₀ z x)
        (2 * l₀ * (1 - x ^ 2 * n₀ ^ 2) +
          2 * (-2 * l₀ * n₀ * x + x ^ 2 * n₀ * (1 - l₀ ^ 2 - n₀ ^ 2)) * y) y := by
      have hfn : (fun z : ℝ => psH l₀ n₀ z x) =
          (fun z : ℝ => (1 + l₀ ^ 2 - n₀ ^ 2 + 2 * l₀ * n₀ * x) +
            (2 * l₀ * (1 - x ^ 2 * n₀ ^ 2)) * z +
            (-2 * l₀ * n₀ * x + x ^ 2 * n₀ * (1 - l₀ ^ 2 - n₀ ^ 2)) * z ^ 2 +
            0 * z ^ 3 + 0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6) := by
        funext z; dsimp [psH]; ring
      rw [hfn]
      convert hasDerivAt_poly6 _ _ _ 0 0 0 0 y using 1; ring
    rw [hd.deriv]
    let A1 : ℝ := 1 - x
    let B1 : ℝ := x + 1
    let A2 : ℝ := -1 - y
    let B2 : ℝ := y + 4
    have hA1 : 0 ≤ A1 := sub_nonneg.mpr hx.2
    have hB1 : 0 ≤ B1 := by linarith [hx.1]
    have hA2 : 0 ≤ A2 := by linarith [hy.2]
    have hB2 : 0 ≤ B2 := by linarith [hy.1]
    have hid : (12 * 6400000000 : ℝ) *
        (2 * l₀ * (1 - x ^ 2 * n₀ ^ 2) +
          2 * (-2 * l₀ * n₀ * x + x ^ 2 * n₀ * (1 - l₀ ^ 2 - n₀ ^ 2)) * y) =
        590983128 + (6529633908 * A1 ^ 0 * B1 ^ 2 * A2 ^ 0 * B2 ^ 1 + 7139368914 * A1 ^ 0 * B1 ^ 2 * A2 ^ 1 * B2 ^ 0 + 13946457808 * A1 ^ 1 * B1 ^ 1 * A2 ^ 0 * B2 ^ 1 + 17527467796 * A1 ^ 1 * B1 ^ 1 * A2 ^ 1 * B2 ^ 0 + 4929473908 * A1 ^ 2 * B1 ^ 0 * A2 ^ 0 * B2 ^ 1 + 738728914 * A1 ^ 2 * B1 ^ 0 * A2 ^ 1 * B2 ^ 0) := by
      dsimp [l₀, n₀, A1, B1, A2, B2]; ring
    have hrem : 0 ≤ 6529633908 * A1 ^ 0 * B1 ^ 2 * A2 ^ 0 * B2 ^ 1 + 7139368914 * A1 ^ 0 * B1 ^ 2 * A2 ^ 1 * B2 ^ 0 + 13946457808 * A1 ^ 1 * B1 ^ 1 * A2 ^ 0 * B2 ^ 1 + 17527467796 * A1 ^ 1 * B1 ^ 1 * A2 ^ 1 * B2 ^ 0 + 4929473908 * A1 ^ 2 * B1 ^ 0 * A2 ^ 0 * B2 ^ 1 + 738728914 * A1 ^ 2 * B1 ^ 0 * A2 ^ 1 * B2 ^ 0 := by positivity
    have hmul : 0 < (12 * 6400000000 : ℝ) *
        (2 * l₀ * (1 - x ^ 2 * n₀ ^ 2) +
          2 * (-2 * l₀ * n₀ * x + x ^ 2 * n₀ * (1 - l₀ ^ 2 - n₀ ^ 2)) * y) := by
      rw [hid]; linarith
    exact pos_of_mul_pos_right hmul (by norm_num)
  · intro x _
    have hid : psH l₀ n₀ (-1) x = 11249 * (28751 * x ^ 2 + 139984) / 6400000000 := by
      dsimp [psH, l₀, n₀]; ring
    rw [hid]; positivity

/-- **Simultaneous Refutation of Radu's `NT` Under Smooth Bifurcate `κ > 0` AND Alexakis's `(E)`
in 5D Asymptotically Flat Pure Vacuum**:
On the sub-extremal (`κ > 0`) unpinched (`λ < 1 - ν`, `(E)`-regular) 5D asymptotically flat
Pomeransky–Sen'kov black ring `(ν, λ) = (1/16, 10001/20000)` at integer angular momenta
`(m₁, m₂) = (170, -81)`, the compact box `B = [-49/50, 4/5] × [-394318/100000, -13/10]` lies
strictly inside the exterior domain of outer communications `(-1, 1) × (y_+, -1)`, satisfies
`V_eff(x, y; 170, -81) > 0` on all four boundary edges of `B`, and has `V_eff(-1/4, -316/100) < 0`
(with `-g(T, T)(-1/4, -316/100) < 0` inside the ergoregion). Consequently, every continuous
`T`-orthogonal null trajectory through `(-1/4, -316/100)` (`V_eff(γ(τ)) ≤ 0`) is trapped forever
inside `B° = (-49/50, 4/5) × (-394318/100000, -13/10)`. -/
theorem subextremal_unpinched_pomeransky_senkov_2d_trapping_no_go :
    let q₀ : ℝ := 1 / 4
    let n₀ : ℝ := 1 / 16
    let l₀ : ℝ := 10001 / 20000
    let y_plus : ℝ := (-l₀ + Real.sqrt (l₀ ^ 2 - 4 * n₀)) / (2 * n₀)
    let x_lo : ℝ := -49 / 50
    let x_hi : ℝ := 4 / 5
    let y_lo : ℝ := -394318 / 100000
    let y_hi : ℝ := -13 / 10
    y_plus < y_lo ∧
    (∀ x ∈ Icc x_lo x_hi, ∀ y ∈ Icc y_lo y_hi,
      0 < psG l₀ n₀ x ∧ psG l₀ n₀ y < 0 ∧ 0 < psH l₀ n₀ x y) ∧
    (∀ x ∈ Icc x_lo x_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x y_lo) ∧
    (∀ x ∈ Icc x_lo x_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x y_hi) ∧
    (∀ y ∈ Icc y_lo y_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x_lo y) ∧
    (∀ y ∈ Icc y_lo y_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x_hi y) ∧
    psNullPot q₀ l₀ n₀ 170 (-81) (-1 / 4) (-316 / 100) < 0 ∧
    psH l₀ n₀ (-316 / 100) (-1 / 4) / psH l₀ n₀ (-1 / 4) (-316 / 100) < 0 ∧
    (∀ γ : ℝ → ℝ × ℝ, Continuous γ →
      γ 0 = (-1 / 4, -316 / 100) →
      (∀ τ : ℝ, psNullPot q₀ l₀ n₀ 170 (-81) (γ τ).1 (γ τ).2 ≤ 0) →
      ∀ τ : ℝ, (γ τ).1 ∈ Ioo x_lo x_hi ∧ (γ τ).2 ∈ Ioo y_lo y_hi) := by
  intro q₀ n₀ l₀ y_plus x_lo x_hi y_lo y_hi
  have hy_plus_lt : y_plus < y_lo := by
    dsimp [y_plus, l₀, n₀, y_lo]
    have hsq : Real.sqrt ((10001 / 20000 : ℝ) ^ 2 - 4 * (1 / 16)) < 708 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlin : (-(10001 / 20000 : ℝ) + Real.sqrt ((10001 / 20000 : ℝ) ^ 2 - 4 * (1 / 16))) /
        (2 * (1 / 16)) =
        8 * Real.sqrt ((10001 / 20000 : ℝ) ^ 2 - 4 * (1 / 16)) - 10001 / 2500 := by ring
    rw [hlin]
    linarith
  have hH_box : ∀ x ∈ Icc x_lo x_hi, ∀ y ∈ Icc y_lo y_hi, 0 < psH l₀ n₀ x y := by
    intro x hx y hy
    exact subextremal_unpinched_pomeransky_senkov_ergosurface_regularity.2.1
      x ⟨by dsimp [x_lo] at hx; linarith [hx.1], by dsimp [x_hi] at hx; linarith [hx.2]⟩
      y ⟨by dsimp [y_lo] at hy; linarith [hy.1], by dsimp [y_hi] at hy; linarith [hy.2]⟩
  have hGx_box : ∀ x ∈ Icc x_lo x_hi, 0 < psG l₀ n₀ x := by
    intro x hx
    dsimp [psG, l₀, n₀]
    dsimp [x_lo, x_hi] at hx
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 < 1 + (10001 / 20000 : ℝ) * x + (1 / 16 : ℝ) * x ^ 2 := by
      nlinarith [sq_nonneg (x + 4), hx.1, hx.2]
    exact mul_pos h1 h2
  have hGy_box : ∀ y ∈ Icc y_lo y_hi, psG l₀ n₀ y < 0 := by
    intro y hy
    dsimp [psG, l₀, n₀]
    dsimp [y_lo, y_hi] at hy
    have h1 : 1 - y ^ 2 < 0 := by nlinarith [hy.1, hy.2]
    have h2 : 0 < 1 + (10001 / 20000 : ℝ) * y + (1 / 16 : ℝ) * y ^ 2 := by
      -- On [-3.94318, -1.3], 16*10000*quad = (100*y + 40004/100)^2 - 16008/10000 > 0:
      have hid : 1 + (10001 / 20000 : ℝ) * y + (1 / 16 : ℝ) * y ^ 2 =
          ((y + 10001 / 2500) ^ 2 - (10001 ^ 2 - 10000 ^ 2) / 2500 ^ 2) / 16 := by ring
      rw [hid]
      have hdist : 5722 / 100000 ≤ y + 10001 / 2500 := by linarith [hy.1]
      have hsq : (5722 / 100000 : ℝ) ^ 2 ≤ (y + 10001 / 2500) ^ 2 := by nlinarith [hdist]
      have hcmp : ((10001 ^ 2 - 10000 ^ 2 : ℝ) / 2500 ^ 2) < (5722 / 100000 : ℝ) ^ 2 := by
        norm_num
      linarith
    exact mul_neg_of_neg_of_pos h1 h2
  have hDen_neg : ∀ x ∈ Icc x_lo x_hi, ∀ y ∈ Icc y_lo y_hi, psNullPotDen l₀ n₀ x y < 0 := by
    intro x hx y hy
    unfold psNullPotDen
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) (hH_box x hx y hy)) (hGx_box x hx)) (hGy_box y hy)
  have hBot : ∀ x ∈ Icc x_lo x_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x y_lo := by
    intro x hx
    unfold psNullPot
    let A : ℝ := x_hi - x
    let B : ℝ := x - x_lo
    have hA : 0 ≤ A := sub_nonneg.mpr hx.2
    have hB : 0 ≤ B := sub_nonneg.mpr hx.1
    have hid : (63613605243008000000000000000000000000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x y_lo) =
        (27413169568521361922237115484736446604160270876948285732713 / 7812500000 : ℝ) + (71058949680046718095821186929430252897221098873934 * A ^ 0 * B ^ 6 + 248425998510678979263559217099421370298386618716804 * A ^ 1 * B ^ 5 + 298641712796963829791846751530654691358132819579890 * A ^ 2 * B ^ 4 + 218843106183225460556258181214507295557506010856164 * A ^ 3 * B ^ 3 + 122968293255146500924472834828366981152027548960807 * A ^ 4 * B ^ 2 + 40034462468998955690430153121984302576919528582266 * A ^ 5 * B ^ 1 + 4302430021480347840241391649447136048131315740603 * A ^ 6 * B ^ 0) := by
      dsimp [psNullPotNum, psZNum, psJNum, psG, q₀, l₀, n₀, x_lo, x_hi, y_lo, A, B]; ring
    have hrem : 0 ≤ 71058949680046718095821186929430252897221098873934 * A ^ 0 * B ^ 6 + 248425998510678979263559217099421370298386618716804 * A ^ 1 * B ^ 5 + 298641712796963829791846751530654691358132819579890 * A ^ 2 * B ^ 4 + 218843106183225460556258181214507295557506010856164 * A ^ 3 * B ^ 3 + 122968293255146500924472834828366981152027548960807 * A ^ 4 * B ^ 2 + 40034462468998955690430153121984302576919528582266 * A ^ 5 * B ^ 1 + 4302430021480347840241391649447136048131315740603 * A ^ 6 * B ^ 0 := by positivity
    have hmul : 0 < (63613605243008000000000000000000000000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x y_lo) := by
      rw [hid]; linarith
    have hnum_neg : psNullPotNum q₀ l₀ n₀ 170 (-81) x y_lo < 0 := by
      have hp := pos_of_mul_pos_right hmul (by norm_num); linarith
    exact div_pos_of_neg_of_neg hnum_neg (hDen_neg x hx y_lo ⟨le_rfl, by dsimp [y_lo, y_hi]; norm_num⟩)
  have hTop : ∀ x ∈ Icc x_lo x_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x y_hi := by
    intro x hx
    unfold psNullPot
    let A : ℝ := x_hi - x
    let B : ℝ := x - x_lo
    have hA : 0 ≤ A := sub_nonneg.mpr hx.2
    have hB : 0 ≤ B := sub_nonneg.mpr hx.1
    have hid : (127227210486016000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x y_hi) =
        (1705480855150545828481557224540275766899 / 3906250000 : ℝ) + (197688262819381376698765880386964 * A ^ 0 * B ^ 6 + 1105384535068616126257577424559284 * A ^ 1 * B ^ 5 + 1328992411990732748577784666424460 * A ^ 2 * B ^ 4 + 728683585948435165903313446831405 * A ^ 3 * B ^ 3 + 168120241273517291774735785139310 * A ^ 4 * B ^ 2 + 16367513889714425660289434938104 * A ^ 5 * B ^ 1 + 535342110945507386454106408436 * A ^ 6 * B ^ 0) := by
      dsimp [psNullPotNum, psZNum, psJNum, psG, q₀, l₀, n₀, x_lo, x_hi, y_hi, A, B]; ring
    have hrem : 0 ≤ 197688262819381376698765880386964 * A ^ 0 * B ^ 6 + 1105384535068616126257577424559284 * A ^ 1 * B ^ 5 + 1328992411990732748577784666424460 * A ^ 2 * B ^ 4 + 728683585948435165903313446831405 * A ^ 3 * B ^ 3 + 168120241273517291774735785139310 * A ^ 4 * B ^ 2 + 16367513889714425660289434938104 * A ^ 5 * B ^ 1 + 535342110945507386454106408436 * A ^ 6 * B ^ 0 := by positivity
    have hmul : 0 < (127227210486016000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x y_hi) := by
      rw [hid]; linarith
    have hnum_neg : psNullPotNum q₀ l₀ n₀ 170 (-81) x y_hi < 0 := by
      have hp := pos_of_mul_pos_right hmul (by norm_num); linarith
    exact div_pos_of_neg_of_neg hnum_neg (hDen_neg x hx y_hi ⟨by dsimp [y_lo, y_hi]; norm_num, le_rfl⟩)
  have hLft : ∀ y ∈ Icc y_lo y_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x_lo y := by
    intro y hy
    unfold psNullPot
    let A : ℝ := y_hi - y
    let B : ℝ := y - y_lo
    have hA : 0 ≤ A := sub_nonneg.mpr hy.2
    have hB : 0 ≤ B := sub_nonneg.mpr hy.1
    have hid : (682009513349901886857802249093248000000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x_lo y) =
        (293900060614164658672201691858007941720887911058718392525439779083896903155353 / 7812500000000000000000000000 : ℝ) + (274424097150991471313894532744988534973124838057934 * A ^ 0 * B ^ 6 + 7798228276635893937933820793183672009838749028347604 * A ^ 1 * B ^ 5 + 78692261187404425561004779430341478878876872570869010 * A ^ 2 * B ^ 4 + 323357246788456196980499118108140679571869847761158680 * A ^ 3 * B ^ 3 + 422383100831640126012030581634024289149121202997869010 * A ^ 4 * B ^ 2 + 18056186275353966130344237016420271312031620176820604 * A ^ 5 * B ^ 1 + 4302430021480347840241391649447136048131315740603 * A ^ 6 * B ^ 0) := by
      dsimp [psNullPotNum, psZNum, psJNum, psG, q₀, l₀, n₀, x_lo, y_lo, y_hi, A, B]; ring
    have hrem : 0 ≤ 274424097150991471313894532744988534973124838057934 * A ^ 0 * B ^ 6 + 7798228276635893937933820793183672009838749028347604 * A ^ 1 * B ^ 5 + 78692261187404425561004779430341478878876872570869010 * A ^ 2 * B ^ 4 + 323357246788456196980499118108140679571869847761158680 * A ^ 3 * B ^ 3 + 422383100831640126012030581634024289149121202997869010 * A ^ 4 * B ^ 2 + 18056186275353966130344237016420271312031620176820604 * A ^ 5 * B ^ 1 + 4302430021480347840241391649447136048131315740603 * A ^ 6 * B ^ 0 := by positivity
    have hmul : 0 < (682009513349901886857802249093248000000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x_lo y) := by
      rw [hid]; linarith
    have hnum_neg : psNullPotNum q₀ l₀ n₀ 170 (-81) x_lo y < 0 := by
      have hp := pos_of_mul_pos_right hmul (by norm_num); linarith
    exact div_pos_of_neg_of_neg hnum_neg (hDen_neg x_lo ⟨le_rfl, by dsimp [x_lo, x_hi]; norm_num⟩ y hy)
  have hRgt : ∀ y ∈ Icc y_lo y_hi, 0 < psNullPot q₀ l₀ n₀ 170 (-81) x_hi y := by
    intro y hy
    unfold psNullPot
    let A : ℝ := y_hi - y
    let B : ℝ := y - y_lo
    have hA : 0 ≤ A := sub_nonneg.mpr hy.2
    have hB : 0 ≤ B := sub_nonneg.mpr hy.1
    have hid : (42625594584368867928612640568328000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x_hi y) =
        (592506324535657406611100448602594169333212282538096277767504859927001313687 / 15625000000000000000000000000 : ℝ) + (6178075971148591373013337001695436809815743599593 * A ^ 0 * B ^ 6 + 66183514164295581781054359796303870858894461597558 * A ^ 1 * B ^ 5 + 273186605946144166422982927127570984022236153993895 * A ^ 2 * B ^ 4 + 509475492108672586349137197550743228001814871991860 * A ^ 3 * B ^ 3 + 366936416322200022113589946535383667312108828993895 * A ^ 4 * B ^ 2 + 18201388757715388435256550287932013382958005087558 * A ^ 5 * B ^ 1 + 4336877293036409927464480752964417185999615894 * A ^ 6 * B ^ 0) := by
      dsimp [psNullPotNum, psZNum, psJNum, psG, q₀, l₀, n₀, x_hi, y_lo, y_hi, A, B]; ring
    have hrem : 0 ≤ 6178075971148591373013337001695436809815743599593 * A ^ 0 * B ^ 6 + 66183514164295581781054359796303870858894461597558 * A ^ 1 * B ^ 5 + 273186605946144166422982927127570984022236153993895 * A ^ 2 * B ^ 4 + 509475492108672586349137197550743228001814871991860 * A ^ 3 * B ^ 3 + 366936416322200022113589946535383667312108828993895 * A ^ 4 * B ^ 2 + 18201388757715388435256550287932013382958005087558 * A ^ 5 * B ^ 1 + 4336877293036409927464480752964417185999615894 * A ^ 6 * B ^ 0 := by positivity
    have hmul : 0 < (42625594584368867928612640568328000000000000000 / 1 : ℝ) * (-psNullPotNum q₀ l₀ n₀ 170 (-81) x_hi y) := by
      rw [hid]; linarith
    have hnum_neg : psNullPotNum q₀ l₀ n₀ 170 (-81) x_hi y < 0 := by
      have hp := pos_of_mul_pos_right hmul (by norm_num); linarith
    exact div_pos_of_neg_of_neg hnum_neg (hDen_neg x_hi ⟨by dsimp [x_lo, x_hi]; norm_num, le_rfl⟩ y hy)
  have hIn_neg : psNullPot q₀ l₀ n₀ 170 (-81) (-1 / 4) (-316 / 100) < 0 := by
    unfold psNullPot
    have hnum_pos : 0 < psNullPotNum q₀ l₀ n₀ 170 (-81) (-1 / 4) (-316 / 100) := by
      dsimp [psNullPotNum, psZNum, psJNum, psG, q₀, l₀, n₀]; norm_num
    have hden_in : psNullPotDen l₀ n₀ (-1 / 4) (-316 / 100) < 0 :=
      hDen_neg (-1 / 4) ⟨by dsimp [x_lo]; norm_num, by dsimp [x_hi]; norm_num⟩
        (-316 / 100) ⟨by dsimp [y_lo]; norm_num, by dsimp [y_hi]; norm_num⟩
    exact div_neg_of_pos_of_neg hnum_pos hden_in
  have hf_neg : psH l₀ n₀ (-316 / 100) (-1 / 4) / psH l₀ n₀ (-1 / 4) (-316 / 100) < 0 := by
    have hn : psH l₀ n₀ (-316 / 100) (-1 / 4) < 0 := by dsimp [psH, l₀, n₀]; norm_num
    have hd : 0 < psH l₀ n₀ (-1 / 4) (-316 / 100) :=
      hH_box (-1 / 4) ⟨by dsimp [x_lo]; norm_num, by dsimp [x_hi]; norm_num⟩
        (-316 / 100) ⟨by dsimp [y_lo]; norm_num, by dsimp [y_hi]; norm_num⟩
    exact div_neg_of_neg_of_pos hn hd
  refine ⟨hy_plus_lt,
    fun x hx y hy => ⟨hGx_box x hx, hGy_box y hy, hH_box x hx y hy⟩,
    hBot, hTop, hLft, hRgt, hIn_neg, hf_neg, ?_⟩
  -- Topological/Hamiltonian global confinement inside B° via scalar box-gauge IVT:
  intro γ hγ_cont hγ0 hγ_allow τ
  let ρ : ℝ → ℝ := fun s =>
    max (max (x_lo - (γ s).1) ((γ s).1 - x_hi))
        (max (y_lo - (γ s).2) ((γ s).2 - y_hi))
  have hρ_cont : Continuous ρ := by
    dsimp [ρ]
    exact ((continuous_const.sub hγ_cont.fst).max (hγ_cont.fst.sub continuous_const)).max
      ((continuous_const.sub hγ_cont.snd).max (hγ_cont.snd.sub continuous_const))
  have hρ0 : ρ 0 < 0 := by
    dsimp [ρ, x_lo, x_hi, y_lo, y_hi]; rw [hγ0]; norm_num
  have hρ_ne_zero : ∀ s : ℝ, ρ s ≠ 0 := by
    intro s hs0
    have hle0 : ρ s ≤ 0 := le_of_eq hs0
    have hm1 : max (x_lo - (γ s).1) ((γ s).1 - x_hi) ≤ 0 := le_trans (le_max_left _ _) hle0
    have hm2 : max (y_lo - (γ s).2) ((γ s).2 - y_hi) ≤ 0 := le_trans (le_max_right _ _) hle0
    have hx_mem : (γ s).1 ∈ Icc x_lo x_hi :=
      ⟨by linarith [le_trans (le_max_left _ _) hm1], by linarith [le_trans (le_max_right _ _) hm1]⟩
    have hy_mem : (γ s).2 ∈ Icc y_lo y_hi :=
      ⟨by linarith [le_trans (le_max_left _ _) hm2], by linarith [le_trans (le_max_right _ _) hm2]⟩
    have hV_pos : 0 < psNullPot q₀ l₀ n₀ 170 (-81) (γ s).1 (γ s).2 := by
      rcases max_choice (max (x_lo - (γ s).1) ((γ s).1 - x_hi))
          (max (y_lo - (γ s).2) ((γ s).2 - y_hi)) with hcx | hcy
      · have hx0 : max (x_lo - (γ s).1) ((γ s).1 - x_hi) = 0 := by dsimp [ρ] at hs0; linarith
        rcases max_choice (x_lo - (γ s).1) ((γ s).1 - x_hi) with hxl | hxh
        · have heq : (γ s).1 = x_lo := by linarith
          rw [heq]; exact hLft (γ s).2 hy_mem
        · have heq : (γ s).1 = x_hi := by linarith
          rw [heq]; exact hRgt (γ s).2 hy_mem
      · have hy0 : max (y_lo - (γ s).2) ((γ s).2 - y_hi) = 0 := by dsimp [ρ] at hs0; linarith
        rcases max_choice (y_lo - (γ s).2) ((γ s).2 - y_hi) with hyl | hyh
        · have heq : (γ s).2 = y_lo := by linarith
          rw [heq]; exact hBot (γ s).1 hx_mem
        · have heq : (γ s).2 = y_hi := by linarith
          rw [heq]; exact hTop (γ s).1 hx_mem
    linarith [hγ_allow s]
  have hρ_neg : ρ τ < 0 := by
    by_contra hnot
    have hge0 : 0 ≤ ρ τ := not_lt.mp hnot
    rcases le_total 0 τ with h0τ | hτ0
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc h0τ hρ_cont.continuousOn ⟨hρ0.le, hge0⟩
      exact hρ_ne_zero s hs0
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' hτ0 hρ_cont.continuousOn ⟨hρ0.le, hge0⟩
      exact hρ_ne_zero s hs0
  have hm1 : max (x_lo - (γ τ).1) ((γ τ).1 - x_hi) < 0 := lt_of_le_of_lt (le_max_left _ _) hρ_neg
  have hm2 : max (y_lo - (γ τ).2) ((γ τ).2 - y_hi) < 0 := lt_of_le_of_lt (le_max_right _ _) hρ_neg
  exact ⟨⟨by linarith [lt_of_le_of_lt (le_max_left _ _) hm1],
          by linarith [lt_of_le_of_lt (le_max_right _ _) hm1]⟩,
         ⟨by linarith [lt_of_le_of_lt (le_max_left _ _) hm2],
          by linarith [lt_of_le_of_lt (le_max_right _ _) hm2]⟩⟩

/-! ### 3. Universal extremal (`λ = 2 q_s`, `∀ q_s ∈ (0, 1)`) horizon-collar trapping No-Go -/

private def psExtPolyValRem (qs u eta : ℝ) : ℝ :=
  eta ^ 5 * ((-2 * qs ^ 4 * (qs - 1) ^ 2 * (qs + 1) ^ 2 * (qs ^ 2 - 3) * (qs ^ 2 + 5)) * u ^ 6) +
  eta ^ 4 * ((4 * qs ^ 4 * (qs - 1) ^ 4 * (qs + 1) ^ 4 * (qs ^ 2 + 5)) * u ^ 6 +
    (4 * qs ^ 2 * (qs - 1) ^ 3 * (qs + 1) ^ 3 * (qs ^ 8 + qs ^ 6 - 26 * qs ^ 4 + 37 * qs ^ 2 - 1)) * u ^ 5) +
  eta ^ 3 * ((-2 * qs ^ 4 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 2 + 3)) * u ^ 6 +
    (-8 * qs ^ 2 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 6 + 4 * qs ^ 4 - 12 * qs ^ 2 + 1)) * u ^ 5 +
    (-2 * qs ^ 2 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 2 - 3) * (qs ^ 6 + 4 * qs ^ 4 - 46 * qs ^ 2 + 3)) * u ^ 4) +
  eta ^ 2 * ((4 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (qs ^ 4 + 3 * qs ^ 2 - 1)) * u ^ 5 +
    (4 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (qs ^ 6 + 4 * qs ^ 4 - 38 * qs ^ 2 + 11)) * u ^ 4 +
    (-8 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (7 * qs ^ 4 - 32 * qs ^ 2 + 5)) * u ^ 3) +
  eta * ((-2 * qs ^ 2 * (qs - 1) ^ 9 * (qs + 1) ^ 9 * (qs ^ 4 + 3 * qs ^ 2 - 5)) * u ^ 4 +
    (16 * qs ^ 2 * (qs - 1) ^ 9 * (qs + 1) ^ 9 * (6 * qs ^ 2 - 5)) * u ^ 3 +
    (2 * qs ^ 2 * (qs - 1) ^ 9 * (qs + 1) ^ 9 * (5 * qs ^ 4 - 54 * qs ^ 2 + 25)) * u ^ 2) +
  ((-8 * qs ^ 2 * (qs - 1) ^ 11 * (qs + 1) ^ 11) * u ^ 3 +
    (-20 * qs ^ 2 * (qs - 1) ^ 11 * (qs + 1) ^ 11 * (qs ^ 2 - 3)) * u ^ 2 +
    (16 * qs ^ 2 * (qs - 1) ^ 11 * (qs + 1) ^ 11 * (qs ^ 2 - 2)) * u)

private def psExtPolyDerivRem (qs u eta : ℝ) : ℝ :=
  eta ^ 5 * ((-12 * qs ^ 4 * (qs - 1) ^ 2 * (qs + 1) ^ 2 * (qs ^ 2 - 3) * (qs ^ 2 + 5)) * u ^ 5) +
  eta ^ 4 * ((24 * qs ^ 4 * (qs - 1) ^ 4 * (qs + 1) ^ 4 * (qs ^ 2 + 5)) * u ^ 5 +
    (20 * qs ^ 2 * (qs - 1) ^ 3 * (qs + 1) ^ 3 * (qs ^ 8 + qs ^ 6 - 26 * qs ^ 4 + 37 * qs ^ 2 - 1)) * u ^ 4) +
  eta ^ 3 * ((-12 * qs ^ 4 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 2 + 3)) * u ^ 5 +
    (-40 * qs ^ 2 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 6 + 4 * qs ^ 4 - 12 * qs ^ 2 + 1)) * u ^ 4 +
    (-8 * qs ^ 2 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 2 - 3) * (qs ^ 6 + 4 * qs ^ 4 - 46 * qs ^ 2 + 3)) * u ^ 3) +
  eta ^ 2 * ((20 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (qs ^ 4 + 3 * qs ^ 2 - 1)) * u ^ 4 +
    (16 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (qs ^ 6 + 4 * qs ^ 4 - 38 * qs ^ 2 + 11)) * u ^ 3 +
    (-24 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (7 * qs ^ 4 - 32 * qs ^ 2 + 5)) * u ^ 2) +
  eta * ((-8 * qs ^ 2 * (qs - 1) ^ 9 * (qs + 1) ^ 9 * (qs ^ 4 + 3 * qs ^ 2 - 5)) * u ^ 3 +
    (48 * qs ^ 2 * (qs - 1) ^ 9 * (qs + 1) ^ 9 * (6 * qs ^ 2 - 5)) * u ^ 2 +
    (4 * qs ^ 2 * (qs - 1) ^ 9 * (qs + 1) ^ 9 * (5 * qs ^ 4 - 54 * qs ^ 2 + 25)) * u) +
  ((-24 * qs ^ 2 * (qs - 1) ^ 11 * (qs + 1) ^ 11) * u ^ 2 +
    (-40 * qs ^ 2 * (qs - 1) ^ 11 * (qs + 1) ^ 11 * (qs ^ 2 - 3)) * u +
    (16 * qs ^ 2 * (qs - 1) ^ 11 * (qs + 1) ^ 11 * (qs ^ 2 - 2)))

private def psExtNormNum (qs eta dy : ℝ) : ℝ :=
  ((8 * qs ^ 2 * (qs - 1) ^ 7 * (qs + 1) ^ 7) * eta ^ 2) +
  ((-16 * qs ^ 3 * (qs - 1) ^ 6 * (qs + 1) ^ 6 * (qs ^ 2 - 2)) * eta ^ 2 +
    (16 * qs ^ 3 * (qs - 1) ^ 8 * (qs + 1) ^ 8) * eta) * dy +
  ((2 * qs ^ 4 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (5 * qs ^ 4 - 54 * qs ^ 2 + 25)) * eta ^ 2 +
    (-20 * qs ^ 4 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (qs ^ 2 - 3)) * eta +
    (2 * qs ^ 4 * (qs - 1) ^ 9 * (qs + 1) ^ 9)) * dy ^ 2 +
  ((8 * qs ^ 5 * (qs - 1) ^ 4 * (qs + 1) ^ 4 * (7 * qs ^ 4 - 32 * qs ^ 2 + 5)) * eta ^ 2 +
    (-16 * qs ^ 5 * (qs - 1) ^ 6 * (qs + 1) ^ 6 * (6 * qs ^ 2 - 5)) * eta +
    (8 * qs ^ 5 * (qs - 1) ^ 8 * (qs + 1) ^ 8)) * dy ^ 3 +
  ((-2 * qs ^ 6 * (qs - 1) ^ 3 * (qs + 1) ^ 3 * (qs ^ 2 - 3) * (qs ^ 6 + 4 * qs ^ 4 - 46 * qs ^ 2 + 3)) * eta ^ 2 +
    (4 * qs ^ 6 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 6 + 4 * qs ^ 4 - 38 * qs ^ 2 + 11)) * eta +
    (-2 * qs ^ 6 * (qs - 1) ^ 7 * (qs + 1) ^ 7 * (qs ^ 4 + 3 * qs ^ 2 - 5))) * dy ^ 4 +
  ((-4 * qs ^ 7 * (qs - 1) ^ 2 * (qs + 1) ^ 2 * (qs ^ 8 + qs ^ 6 - 26 * qs ^ 4 + 37 * qs ^ 2 - 1)) * eta ^ 2 +
    (8 * qs ^ 7 * (qs - 1) ^ 4 * (qs + 1) ^ 4 * (qs ^ 6 + 4 * qs ^ 4 - 12 * qs ^ 2 + 1)) * eta +
    (-4 * qs ^ 7 * (qs - 1) ^ 6 * (qs + 1) ^ 6 * (qs ^ 4 + 3 * qs ^ 2 - 1))) * dy ^ 5 +
  ((-2 * qs ^ 10 * (qs - 1) ^ 2 * (qs + 1) ^ 2 * (qs ^ 2 - 3) * (qs ^ 2 + 5)) * eta ^ 2 +
    (4 * qs ^ 10 * (qs - 1) ^ 4 * (qs + 1) ^ 4 * (qs ^ 2 + 5)) * eta +
    (-2 * qs ^ 10 * (qs - 1) ^ 5 * (qs + 1) ^ 5 * (qs ^ 2 + 3))) * dy ^ 6

private def psExtPosDen (qs dy : ℝ) : ℝ :=
  (0) + (0) * dy + (-4*qs ^ 20 + 28*qs ^ 18 - 84*qs ^ 16 + 140*qs ^ 14 - 140*qs ^ 12 + 84*qs ^ 10 - 28*qs ^ 8 + 4*qs ^ 6) * dy ^ 2 +
  (8*qs ^ 21 - 56*qs ^ 19 + 168*qs ^ 17 - 280*qs ^ 15 + 280*qs ^ 13 - 168*qs ^ 11 + 56*qs ^ 9 - 8*qs ^ 7) * dy ^ 3 + (-4*qs ^ 22 + 36*qs ^ 20 - 124*qs ^ 18 + 220*qs ^ 16 - 220*qs ^ 14 + 124*qs ^ 12 - 36*qs ^ 10 + 4*qs ^ 8) * dy ^ 4 + (-16*qs ^ 21 + 64*qs ^ 19 - 96*qs ^ 17 + 64*qs ^ 15 - 16*qs ^ 13) * dy ^ 5 +
  (4*qs ^ 22 - 12*qs ^ 20 + 8*qs ^ 18 + 8*qs ^ 16 - 12*qs ^ 14 + 4*qs ^ 12) * dy ^ 6

private lemma psExtPosDen_pos {qs dy : ℝ}
    (hqs0 : 0 < qs) (hqs1 : qs < 1) (hdy0 : 0 < dy) (hdy_hi : dy < (1 - qs) / qs) :
    0 < psExtPosDen qs dy := by
  have h1q : 0 < 1 - qs := sub_pos.mpr hqs1
  have hq1_pos : 0 < 1 + qs := by linarith
  have hfac : psExtPosDen qs dy =
      4 * dy ^ 2 * qs ^ 6 * (1 - qs) ^ 4 * (1 + qs) ^ 4 *
      (1 + qs - dy * qs) * (1 - qs - dy * qs) *
      ((dy * qs ^ 3 - qs ^ 2 + 1) ^ 2 + dy ^ 2 * qs ^ 4) := by
    unfold psExtPosDen; ring
  rw [hfac]
  have hdyq : dy * qs < 1 - qs := (lt_div_iff₀ hqs0).mp hdy_hi
  have hf1 : 0 < 1 - qs - dy * qs := by linarith
  have hf2 : 0 < 1 + qs - dy * qs := by linarith
  positivity

private lemma exists_hasDerivAt_psExtPosDen (qs dy : ℝ) :
    ∃ d : ℝ, HasDerivAt (psExtPosDen qs) d dy :=
  ⟨_, by unfold psExtPosDen; exact hasDerivAt_poly6 _ _ _ _ _ _ _ dy⟩

private lemma psExtNormNum_edge_pos {qs : ℝ} (hqs0 : 0 < qs) (hqs1 : qs < 1) :
    0 < psExtNormNum qs 0 ((1 - qs) / qs) := by
  have h1q : 0 < 1 - qs := sub_pos.mpr hqs1
  have hq1_pos : 0 < 1 + qs := by linarith
  have hid : psExtNormNum qs 0 ((1 - qs) / qs) =
      2 * qs ^ 4 * (1 - qs) ^ 11 * (1 + qs) ^ 5 * (qs ^ 2 + 1) ^ 2 := by
    unfold psExtNormNum
    field_simp [hqs0.ne']
    ring
  rw [hid]; positivity

private lemma continuous_psExtNormNum2 (qs : ℝ) :
    Continuous (fun p : ℝ × ℝ => psExtNormNum qs p.1 p.2) := by
  unfold psExtNormNum; fun_prop

private lemma continuous_psExtNormNum1 (qs eta : ℝ) :
    Continuous (psExtNormNum qs eta) := by
  unfold psExtNormNum; fun_prop

private lemma continuous_abs_psExtPolyValRem (qs : ℝ) :
    Continuous (fun p : ℝ × ℝ => |psExtPolyValRem qs p.1 p.2|) :=
  continuous_abs.comp (by unfold psExtPolyValRem; fun_prop)

private lemma continuous_abs_psExtPolyDerivRem (qs : ℝ) :
    Continuous (fun p : ℝ × ℝ => |psExtPolyDerivRem qs p.1 p.2|) :=
  continuous_abs.comp (by unfold psExtPolyDerivRem; fun_prop)

private lemma psNullPotDen_extremal_eq {qs dy : ℝ} (hqs0 : 0 < qs) :
    -qs ^ 6 * psNullPotDen (2 * qs) (qs ^ 2) (-qs) (-1 / qs + dy) = psExtPosDen qs dy := by
  unfold psNullPotDen psH psG psExtPosDen
  field_simp [hqs0.ne']
  ring

private lemma psNullPotNum_extremal_eq {qs m₁ m₂ eta dy : ℝ}
    (hqs0 : 0 < qs) (heta_form : m₁ = -m₂ * (qs ^ 2 + 1 - eta) / (2 * qs)) :
    -qs ^ 6 * psNullPotNum qs (2 * qs) (qs ^ 2) m₁ m₂ (-qs) (-1 / qs + dy) =
      m₂ ^ 2 / 4 * psExtNormNum qs eta dy := by
  rw [heta_form]
  unfold psNullPotNum psZNum psJNum psG psExtNormNum
  field_simp [hqs0.ne']
  ring

private lemma psNullPot_extremal_eq {qs m₁ m₂ eta dy : ℝ}
    (hqs0 : 0 < qs) (hqs1 : qs < 1) (hdy0 : 0 < dy) (hdy_hi : dy < (1 - qs) / qs)
    (heta_form : m₁ = -m₂ * (qs ^ 2 + 1 - eta) / (2 * qs)) :
    psNullPot qs (2 * qs) (qs ^ 2) m₁ m₂ (-qs) (-1 / qs + dy) =
      (m₂ ^ 2 / 4 * psExtNormNum qs eta dy) / psExtPosDen qs dy := by
  have hD_pos := psExtPosDen_pos hqs0 hqs1 hdy0 hdy_hi
  have hden_eq := psNullPotDen_extremal_eq (dy := dy) hqs0
  have hnum_eq := psNullPotNum_extremal_eq (dy := dy) hqs0 heta_form
  have hden_orig_ne : psNullPotDen (2 * qs) (qs ^ 2) (-qs) (-1 / qs + dy) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hden_eq; exact hD_pos.ne hden_eq
  unfold psNullPot
  rw [div_eq_div_iff hden_orig_ne hD_pos.ne']
  have hq6_ne : -qs ^ 6 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 6 hqs0.ne')
  apply mul_left_cancel₀ hq6_ne
  calc
    -qs ^ 6 * (psNullPotNum qs (2 * qs) (qs ^ 2) m₁ m₂ (-qs) (-1 / qs + dy) * psExtPosDen qs dy) =
        (-qs ^ 6 * psNullPotNum qs (2 * qs) (qs ^ 2) m₁ m₂ (-qs) (-1 / qs + dy)) *
          psExtPosDen qs dy := by ring
    _ = (m₂ ^ 2 / 4 * psExtNormNum qs eta dy) *
          (-qs ^ 6 * psNullPotDen (2 * qs) (qs ^ 2) (-qs) (-1 / qs + dy)) := by
        rw [hnum_eq, hden_eq]
    _ = -qs ^ 6 * (m₂ ^ 2 / 4 * psExtNormNum qs eta dy *
          psNullPotDen (2 * qs) (qs ^ 2) (-qs) (-1 / qs + dy)) := by ring

private lemma psExtNormNum_scale_id {qs eta u : ℝ}
    (hqs0 : 0 < qs) (h1q2 : 1 - qs ^ 2 ≠ 0) :
    (1 - qs ^ 2) ^ 6 * psExtNormNum qs eta (u * eta / (qs * (1 - qs ^ 2))) =
      eta ^ 2 * ((2 * qs ^ 2 * (1 - qs ^ 2) ^ 13) * (-4 + 8 * u - u ^ 2) +
        eta * psExtPolyValRem qs u eta) := by
  unfold psExtNormNum psExtPolyValRem
  field_simp [hqs0.ne', h1q2]
  ring

private lemma hasDerivAt_psExtNormNum_scale {qs eta u : ℝ}
    (hqs0 : 0 < qs) (h1q2 : 1 - qs ^ 2 ≠ 0) :
    HasDerivAt (psExtNormNum qs eta)
      ((eta * qs / (1 - qs ^ 2) ^ 5) *
        ((2 * qs ^ 2 * (1 - qs ^ 2) ^ 13) * (8 - 2 * u) + eta * psExtPolyDerivRem qs u eta))
      (u * eta / (qs * (1 - qs ^ 2))) := by
  unfold psExtNormNum
  refine (hasDerivAt_poly6 _ _ _ _ _ _ _ (u * eta / (qs * (1 - qs ^ 2)))).congr_deriv ?_
  unfold psExtPolyDerivRem
  field_simp [hqs0.ne', h1q2]
  ring

attribute [local irreducible] psExtPolyValRem psExtPolyDerivRem psExtNormNum psExtPosDen

/-- **Universal Horizon-Collar Null-Trapping & Differential (`τ = 0`) Pseudoconvexity Breakdown
Across All 5D Asymptotically Flat Extremal Pomeransky–Sen'kov Black Rings (`∀ q_s ∈ (0, 1)`)**:
For every `q_s = √ν ∈ (0, 1)` (`λ = 2 q_s`, `y_h = -1 / q_s`, spanning every rational,
Diophantine, and Liouville horizon frequency ratio `Ω₂ / Ω₁ = (q_s² + 1) / (2 q_s) ∈ (1, ∞)`)
and every collar width `ε > 0`, along the smooth interior horizon latitude `x = -q_s ∈ (-1, 0)`
there exist nonzero integer angular momenta `(m₁, m₂) ∈ ℤ²` (`m₁ > 0`, `m₂ < 0`) and strictly
ordered exterior radial turning points `0 < δy₁ < δy_bar < δy₂ < ε` and
`δy₂ < δy_well < δy₃ < (1 - q_s) / q_s` (`y_h + δy_i ∈ (y_h, -1)`) such that:
1. `V_eff(-q_s, y_h + δy₁) = 0`, `V_eff(-q_s, y_h + δy₂) = 0`, `V_eff(-q_s, y_h + δy₃) = 0`;
2. Inner forbidden barrier `0 < V_eff(-q_s, y_h + δy_bar)` separating `H = {y = y_h}` from `δy₂`;
3. Failure of Hörmander differential (`τ = 0`) pseudoconvexity inside `(y_h, y_h + ε)`:
   `deriv (fun dy => V_eff(-q_s, y_h + dy)) δy₂ < 0`;
4. Outer trapping potential well `V_eff(-q_s, y_h + δy_well) < 0`. -/
theorem extremal_pomeransky_senkov_universal_horizon_collar_trapping_no_go
    {qs ε : ℝ} (hqs0 : 0 < qs) (hqs1 : qs < 1) (hε : 0 < ε) :
    let l := 2 * qs
    let n := qs ^ 2
    let y_h := -1 / qs
    ∃ (m₁ m₂ : ℤ) (dy₁ dy₂ dy₃ dy_bar dy_well : ℝ),
      0 < m₁ ∧ m₂ < 0 ∧
      0 < dy₁ ∧ dy₁ < dy_bar ∧ dy_bar < dy₂ ∧ dy₂ < ε ∧
      dy₂ < dy_well ∧ dy_well < dy₃ ∧ dy₃ < (1 - qs) / qs ∧
      psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy₁) = 0 ∧
      psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy₂) = 0 ∧
      psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy₃) = 0 ∧
      0 < psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy_bar) ∧
      psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy_well) < 0 ∧
      deriv (fun dy => psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy)) dy₂ < 0 := by
  intro l n y_h
  have h1q : 0 < 1 - qs := sub_pos.mpr hqs1
  have h1q2 : 0 < 1 - qs ^ 2 := by nlinarith [hqs0, hqs1]
  have hden_pos : ∀ dy : ℝ, 0 < dy → dy < (1 - qs) / qs → 0 < psExtPosDen qs dy :=
    fun _ hdy0 hdy_hi => psExtPosDen_pos hqs0 hqs1 hdy0 hdy_hi
  -- Outer anchor dy_out ∈ ((1 - qs)/(2 qs), (1 - qs)/qs) where psExtNormNum(qs, 0, dy_out) > 0:
  have hP_edge : 0 < psExtNormNum qs 0 ((1 - qs) / qs) := psExtNormNum_edge_pos hqs0 hqs1
  have hP_cont2 : Continuous (fun p : ℝ × ℝ => psExtNormNum qs p.1 p.2) :=
    continuous_psExtNormNum2 qs
  have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, (1 - qs) / qs), 0 < psExtNormNum qs p.1 p.2 :=
    hP_cont2.continuousAt.eventually (lt_mem_nhds hP_edge)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ_out, hδ_out_pos, hδ_out⟩
  let step_out : ℝ := min (δ_out / 3) ((1 - qs) / (2 * qs))
  have hstep_pos : 0 < step_out := lt_min (by positivity) (by positivity)
  let dy_out : ℝ := (1 - qs) / qs - step_out
  have hdy_out_pos : 0 < dy_out := by
    have h1 : step_out ≤ (1 - qs) / (2 * qs) := min_le_right _ _
    have h2 : (1 - qs) / (2 * qs) < (1 - qs) / qs := by
      have hd : 0 < (1 - qs) / qs := div_pos h1q hqs0
      linarith [show (1 - qs) / (2 * qs) = ((1 - qs) / qs) / 2 by ring]
    dsimp [dy_out]; linarith
  have hdy_out_lt : dy_out < (1 - qs) / qs := by dsimp [dy_out]; linarith
  have hP_dy_out : ∀ eta : ℝ, |eta| ≤ step_out → 0 < psExtNormNum qs eta dy_out := by
    intro eta heta
    refine @hδ_out (eta, dy_out) ?_
    rw [Prod.dist_eq]
    have hd1 : dist eta 0 < δ_out := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt heta (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hd2 : dist dy_out ((1 - qs) / qs) < δ_out := by
      rw [Real.dist_eq]
      have heq : |dy_out - (1 - qs) / qs| = step_out := by
        dsimp [dy_out]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hstep_pos]
      rw [heq]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact max_lt hd1 hd2
  -- Uniform bounds M_val, M_der for psExtPolyValRem and psExtPolyDerivRem on [0, 8] × [0, 1]:
  have hK_comp : IsCompact (Icc (0 : ℝ) 8 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_val, hM_val⟩ :=
    hK_comp.exists_bound_of_continuousOn (continuous_abs_psExtPolyValRem qs).continuousOn
  obtain ⟨M_der, hM_der⟩ :=
    hK_comp.exists_bound_of_continuousOn (continuous_abs_psExtPolyDerivRem qs).continuousOn
  let C_lead : ℝ := 2 * qs ^ 2 * (1 - qs ^ 2) ^ 13
  have hC_lead_pos : 0 < C_lead := by dsimp [C_lead]; positivity
  let M_big : ℝ := max 1 (max M_val M_der)
  have hM_big_pos : 0 < M_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Choose target small η₀ > 0:
  let η₀ : ℝ :=
    min (min 1 step_out)
      (min (qs ^ 2 + 1)
        (min (C_lead / M_big)
          (min (qs * (1 - qs ^ 2) * ε / 8)
               (qs * (1 - qs ^ 2) * dy_out / 16))))
  have hη0_pos : 0 < η₀ :=
    lt_min (lt_min zero_lt_one hstep_pos)
      (lt_min (by positivity)
        (lt_min (div_pos hC_lead_pos hM_big_pos)
          (lt_min (by positivity) (by positivity))))
  -- Rational approximation: pick rational q_rat = m₁ / (-m₂) ∈ ((qs² + 1 - η₀)/(2 qs), (qs² + 1 - η₀/2)/(2 qs)):
  let lo_r : ℝ := (qs ^ 2 + 1 - η₀) / (2 * qs)
  let hi_r : ℝ := (qs ^ 2 + 1 - η₀ / 2) / (2 * qs)
  have hlo_lt_hi : lo_r < hi_r :=
    (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * qs)).mpr (by linarith)
  obtain ⟨q_rat, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hlo_nn : 0 ≤ lo_r := div_nonneg (sub_nonneg.mpr (le_trans (min_le_right _ _) (min_le_left _ _))) (by positivity)
  have hq_pos_r : (0 : ℝ) < (q_rat : ℝ) := lt_of_le_of_lt hlo_nn hq_lo
  have hq_pos_q : (0 : ℚ) < q_rat := Rat.cast_pos.mp hq_pos_r
  let m₁ : ℤ := q_rat.num
  let m₂ : ℤ := -(q_rat.den : ℤ)
  have hm₁_pos : 0 < m₁ := Rat.num_pos.mpr hq_pos_q
  have hm₂_neg : m₂ < 0 := by
    dsimp [m₂]; exact neg_lt_zero.mpr (by exact_mod_cast q_rat.pos)
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂_neg.ne
  have hrat_eq : (q_rat : ℝ) = (m₁ : ℝ) / -(m₂ : ℝ) := by
    dsimp [m₁, m₂]; push_cast; rw [neg_neg]; exact Rat.cast_def q_rat
  let eta : ℝ := (2 * qs * (m₁ : ℝ) + (qs ^ 2 + 1) * (m₂ : ℝ)) / (m₂ : ℝ)
  have heta_form : (m₁ : ℝ) = -(m₂ : ℝ) * (qs ^ 2 + 1 - eta) / (2 * qs) := by
    dsimp [eta]; field_simp [hm₂_ne, hqs0.ne']; ring
  have heta_q : eta = (qs ^ 2 + 1) - 2 * qs * (q_rat : ℝ) := by
    rw [hrat_eq]; dsimp [eta]; field_simp [hm₂_ne]; ring
  have heta_pos : 0 < eta := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * qs)).mp hq_hi
    rw [heta_q]; linarith
  have heta_lt : eta < η₀ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * qs)).mp hq_lo
    rw [heta_q]; linarith
  have heta_le1 : eta ≤ 1 :=
    le_trans heta_lt.le (le_trans (min_le_left _ _) (min_le_left _ _))
  have heta_le_step : |eta| ≤ step_out := by
    rw [abs_of_pos heta_pos]
    exact le_trans heta_lt.le (le_trans (min_le_left _ _) (min_le_right _ _))
  have heta_M : eta * M_big < C_lead := by
    have h1 : eta < C_lead / M_big :=
      lt_of_lt_of_le heta_lt
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    exact (lt_div_iff₀ hM_big_pos).mp h1
  -- Exact link between psNullPot(-qs, y_h + dy) and psExtNormNum / psExtPosDen:
  have hV_link : ∀ dy : ℝ, 0 < dy → dy < (1 - qs) / qs →
      psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy) =
        ((m₂ : ℝ) ^ 2 / 4 * psExtNormNum qs eta dy) / psExtPosDen qs dy :=
    fun _ hdy0 hdy_hi => psNullPot_extremal_eq hqs0 hqs1 hdy0 hdy_hi heta_form
  -- Exact scaling identities for psExtNormNum and its derivative at dy(u) = u * eta / (qs * (1 - qs²)):
  let dy_of : ℝ → ℝ := fun u => u * eta / (qs * (1 - qs ^ 2))
  have hP_scale : ∀ u : ℝ,
      (1 - qs ^ 2) ^ 6 * psExtNormNum qs eta (dy_of u) =
        eta ^ 2 * (C_lead * (-4 + 8 * u - u ^ 2) + eta * psExtPolyValRem qs u eta) :=
    fun u => psExtNormNum_scale_id hqs0 h1q2.ne'
  have hdP_scale : ∀ u : ℝ,
      HasDerivAt (psExtNormNum qs eta)
        ((eta * qs / (1 - qs ^ 2) ^ 5) *
          (C_lead * (8 - 2 * u) + eta * psExtPolyDerivRem qs u eta)) (dy_of u) :=
    fun u => hasDerivAt_psExtNormNum_scale hqs0 h1q2.ne'
  have hrem_val_bd : ∀ u ∈ Icc (0 : ℝ) 8, |eta * psExtPolyValRem qs u eta| < C_lead := by
    intro u hu
    have hb := hM_val (u, eta) ⟨hu, ⟨heta_pos.le, heta_le1⟩⟩
    dsimp only at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    have hle_M : |psExtPolyValRem qs u eta| ≤ M_big :=
      le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [abs_mul, abs_of_pos heta_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle_M heta_pos.le) heta_M
  have hrem_der_bd : ∀ u ∈ Icc (0 : ℝ) 8, |eta * psExtPolyDerivRem qs u eta| < C_lead := by
    intro u hu
    have hb := hM_der (u, eta) ⟨hu, ⟨heta_pos.le, heta_le1⟩⟩
    dsimp only at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    have hle_M : |psExtPolyDerivRem qs u eta| ≤ M_big :=
      le_trans hb (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [abs_mul, abs_of_pos heta_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle_M heta_pos.le) heta_M
  -- Check signs of psExtNormNum at u = 0, 4 (dy_bar), 6 (dy_mid), 8 (dy_well), and dy_out:
  let dy_bar : ℝ := dy_of 4
  let dy_mid : ℝ := dy_of 6
  let dy_well : ℝ := dy_of 8
  have hdy_bar_pos : 0 < dy_bar := by dsimp [dy_bar, dy_of]; positivity
  have hdy_bar_lt_mid : dy_bar < dy_mid := by
    dsimp [dy_bar, dy_mid, dy_of]
    exact (div_lt_div_iff_of_pos_right (mul_pos hqs0 h1q2)).mpr (by linarith)
  have hdy_mid_lt_well : dy_mid < dy_well := by
    dsimp [dy_mid, dy_well, dy_of]
    exact (div_lt_div_iff_of_pos_right (mul_pos hqs0 h1q2)).mpr (by linarith)
  have hdy_well_lt_eps : dy_well < ε := by
    have h1 : eta < qs * (1 - qs ^ 2) * ε / 8 :=
      lt_of_lt_of_le heta_lt
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have h2 : 8 * eta < qs * (1 - qs ^ 2) * ε := by linarith
    dsimp [dy_well, dy_of]
    exact (div_lt_iff₀ (mul_pos hqs0 h1q2)).mpr (by linarith)
  have hdy_well_lt_out : dy_well < dy_out := by
    have h1 : eta < qs * (1 - qs ^ 2) * dy_out / 16 :=
      lt_of_lt_of_le heta_lt
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have h2 : 8 * eta < qs * (1 - qs ^ 2) * dy_out := by
      have hpos : 0 < qs * (1 - qs ^ 2) * dy_out := by positivity
      linarith
    dsimp [dy_well, dy_of]
    exact (div_lt_iff₀ (mul_pos hqs0 h1q2)).mpr (by linarith)
  have hP_sign : ∀ u ∈ Icc (0 : ℝ) 8,
      (1 ≤ -4 + 8 * u - u ^ 2 → 0 < psExtNormNum qs eta (dy_of u)) ∧
      (-4 + 8 * u - u ^ 2 ≤ -1 → psExtNormNum qs eta (dy_of u) < 0) := by
    intro u hu
    have hsc := hP_scale u
    have hbd := abs_lt.mp (hrem_val_bd u hu)
    have h1q6 : 0 < (1 - qs ^ 2) ^ 6 := by positivity
    have heta2 : 0 < eta ^ 2 := sq_pos_of_pos heta_pos
    constructor
    · intro hge1
      have h1 : C_lead ≤ C_lead * (-4 + 8 * u - u ^ 2) :=
        le_mul_of_one_le_right hC_lead_pos.le hge1
      have h2 : 0 < C_lead * (-4 + 8 * u - u ^ 2) + eta * psExtPolyValRem qs u eta := by linarith [hbd.1]
      have h3 : 0 < (1 - qs ^ 2) ^ 6 * psExtNormNum qs eta (dy_of u) := by
        rw [hsc]; exact mul_pos heta2 h2
      exact pos_of_mul_pos_right h3 h1q6.le
    · intro hle_neg1
      have h1 : C_lead * (-4 + 8 * u - u ^ 2) ≤ -C_lead :=
        (mul_le_mul_of_nonneg_left hle_neg1 hC_lead_pos.le).trans_eq (by ring)
      have h2 : C_lead * (-4 + 8 * u - u ^ 2) + eta * psExtPolyValRem qs u eta < 0 := by linarith [hbd.2]
      have h3 : 0 < (1 - qs ^ 2) ^ 6 * (-psExtNormNum qs eta (dy_of u)) := by
        have h3' : (1 - qs ^ 2) ^ 6 * psExtNormNum qs eta (dy_of u) < 0 := by
          rw [hsc]; exact mul_neg_of_pos_of_neg heta2 h2
        linarith
      have h4 := pos_of_mul_pos_right h3 h1q6.le
      linarith
  have hP0_neg : psExtNormNum qs eta 0 < 0 := by
    have h0 : dy_of 0 = 0 := by dsimp [dy_of]; ring
    simpa only [h0] using (hP_sign 0 ⟨le_rfl, by norm_num⟩).2 (by norm_num)
  have hP_bar_pos : 0 < psExtNormNum qs eta dy_bar :=
    (hP_sign 4 ⟨by norm_num, by norm_num⟩).1 (by norm_num)
  have hP_mid_pos : 0 < psExtNormNum qs eta dy_mid :=
    (hP_sign 6 ⟨by norm_num, by norm_num⟩).1 (by norm_num)
  have hP_well_neg : psExtNormNum qs eta dy_well < 0 :=
    (hP_sign 8 ⟨by norm_num, le_rfl⟩).2 (by norm_num)
  have hP_out_pos : 0 < psExtNormNum qs eta dy_out := hP_dy_out eta heta_le_step
  have hP_cont1 : Continuous (psExtNormNum qs eta) := continuous_psExtNormNum1 qs eta
  -- Extract the three turning points dy₁ ∈ (0, dy_bar), dy₂ ∈ (dy_mid, dy_well), dy₃ ∈ (dy_well, dy_out):
  obtain ⟨dy₁, hdy₁_mem, hP_dy₁⟩ := intermediate_value_Icc hdy_bar_pos.le hP_cont1.continuousOn
    ⟨hP0_neg.le, hP_bar_pos.le⟩
  have hdy₁_pos : 0 < dy₁ := lt_of_le_of_ne hdy₁_mem.1 fun h => by
    rw [← h] at hP_dy₁; exact hP0_neg.ne hP_dy₁
  have hdy₁_lt_bar : dy₁ < dy_bar := lt_of_le_of_ne hdy₁_mem.2 fun h => by
    rw [h] at hP_dy₁; exact hP_bar_pos.ne' hP_dy₁
  obtain ⟨dy₂, hdy₂_mem, hP_dy₂⟩ := intermediate_value_Icc' hdy_mid_lt_well.le hP_cont1.continuousOn
    ⟨hP_well_neg.le, hP_mid_pos.le⟩
  have hdy₂_gt_mid : dy_mid < dy₂ := lt_of_le_of_ne hdy₂_mem.1 fun h => by
    rw [← h] at hP_dy₂; exact hP_mid_pos.ne' hP_dy₂
  have hdy₂_lt_well : dy₂ < dy_well := lt_of_le_of_ne hdy₂_mem.2 fun h => by
    rw [h] at hP_dy₂; exact hP_well_neg.ne hP_dy₂
  obtain ⟨dy₃, hdy₃_mem, hP_dy₃⟩ := intermediate_value_Icc hdy_well_lt_out.le hP_cont1.continuousOn
    ⟨hP_well_neg.le, hP_out_pos.le⟩
  have hdy₃_gt_well : dy_well < dy₃ := lt_of_le_of_ne hdy₃_mem.1 fun h => by
    rw [← h] at hP_dy₃; exact hP_well_neg.ne hP_dy₃
  have hdy₃_lt_edge : dy₃ < (1 - qs) / qs := lt_of_le_of_lt hdy₃_mem.2 hdy_out_lt
  have hdy₂_gt_bar : dy_bar < dy₂ := lt_trans hdy_bar_lt_mid hdy₂_gt_mid
  have hdy₂_pos : 0 < dy₂ := lt_trans hdy_bar_pos hdy₂_gt_bar
  have hdy_well_pos : 0 < dy_well := lt_trans hdy₂_pos hdy₂_lt_well
  have hdy₃_pos : 0 < dy₃ := lt_trans hdy_well_pos hdy₃_gt_well
  have hdy_well_lt_edge : dy_well < (1 - qs) / qs := lt_trans hdy_well_lt_out hdy_out_lt
  have hdy₂_lt_edge : dy₂ < (1 - qs) / qs := lt_trans hdy₂_lt_well hdy_well_lt_edge
  have hdy_bar_lt_edge : dy_bar < (1 - qs) / qs := lt_trans hdy₂_gt_bar hdy₂_lt_edge
  have hdy₁_lt_edge : dy₁ < (1 - qs) / qs := lt_trans hdy₁_lt_bar hdy_bar_lt_edge
  have hm₂_sq_pos : 0 < (m₂ : ℝ) ^ 2 / 4 := by
    have : 0 < (m₂ : ℝ) ^ 2 := sq_pos_of_ne_zero hm₂_ne
    linarith
  -- Prove ∂_dy V_eff(-qs, y_h + dy)|_{dy = dy₂} < 0:
  have hderiv_neg : deriv (fun dy => psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy)) dy₂ < 0 := by
    let u₂ : ℝ := dy₂ * qs * (1 - qs ^ 2) / eta
    have hdy_u₂ : dy_of u₂ = dy₂ := by
      dsimp [dy_of, u₂]; field_simp [heta_pos.ne', hqs0.ne', h1q2.ne']
    have hu₂_mem : u₂ ∈ Icc (6 : ℝ) 8 := by
      have hq12_pos : 0 < qs * (1 - qs ^ 2) := mul_pos hqs0 h1q2
      constructor
      · have h1 : 6 * eta / (qs * (1 - qs ^ 2)) ≤ dy₂ := hdy₂_mem.1
        have h2 := (div_le_iff₀ hq12_pos).mp h1
        dsimp [u₂]
        exact (le_div_iff₀ heta_pos).mpr (by linarith)
      · have h1 : dy₂ ≤ 8 * eta / (qs * (1 - qs ^ 2)) := hdy₂_mem.2
        have h2 := (le_div_iff₀ hq12_pos).mp h1
        dsimp [u₂]
        exact (div_le_iff₀ heta_pos).mpr (by linarith)
    have hdP_u₂ := hdP_scale u₂
    rw [hdy_u₂] at hdP_u₂
    have hdP_neg :
        ((eta * qs / (1 - qs ^ 2) ^ 5) *
          (C_lead * (8 - 2 * u₂) + eta * psExtPolyDerivRem qs u₂ eta)) < 0 := by
      have hbd := (abs_lt.mp (hrem_der_bd u₂ ⟨by linarith [hu₂_mem.1], hu₂_mem.2⟩)).2
      have h8u : 8 - 2 * u₂ ≤ -4 := by linarith [hu₂_mem.1]
      have h1 : C_lead * (8 - 2 * u₂) ≤ -4 * C_lead :=
        (mul_le_mul_of_nonneg_left h8u hC_lead_pos.le).trans_eq (by ring)
      have h2 : C_lead * (8 - 2 * u₂) + eta * psExtPolyDerivRem qs u₂ eta < 0 := by
        linarith [h1, hbd, hC_lead_pos]
      exact mul_neg_of_pos_of_neg (by positivity) h2
    have hdNum : HasDerivAt (fun dy => (m₂ : ℝ) ^ 2 / 4 * psExtNormNum qs eta dy)
        ((m₂ : ℝ) ^ 2 / 4 *
          ((eta * qs / (1 - qs ^ 2) ^ 5) *
            (C_lead * (8 - 2 * u₂) + eta * psExtPolyDerivRem qs u₂ eta))) dy₂ :=
      hdP_u₂.const_mul ((m₂ : ℝ) ^ 2 / 4)
    rcases exists_hasDerivAt_psExtPosDen qs dy₂ with ⟨dDen, hdDen⟩
    have hD₂_pos : 0 < psExtPosDen qs dy₂ := hden_pos dy₂ hdy₂_pos hdy₂_lt_edge
    have hev_eq :
        (fun dy => psNullPot qs l n (m₁ : ℝ) (m₂ : ℝ) (-qs) (y_h + dy)) =ᶠ[𝓝 dy₂]
          (fun dy => ((m₂ : ℝ) ^ 2 / 4 * psExtNormNum qs eta dy) / psExtPosDen qs dy) := by
      filter_upwards [Ioo_mem_nhds hdy₂_pos hdy₂_lt_edge] with dy hdy
      exact hV_link dy hdy.1 hdy.2
    rw [hev_eq.deriv_eq, (hdNum.fun_div hdDen hD₂_pos.ne').deriv, hP_dy₂, mul_zero, zero_mul, sub_zero]
    have hnum_neg :
        ((m₂ : ℝ) ^ 2 / 4 *
          ((eta * qs / (1 - qs ^ 2) ^ 5) *
            (C_lead * (8 - 2 * u₂) + eta * psExtPolyDerivRem qs u₂ eta))) *
          psExtPosDen qs dy₂ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm₂_sq_pos hdP_neg) hD₂_pos
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hD₂_pos)
  refine ⟨m₁, m₂, dy₁, dy₂, dy₃, dy_bar, dy_well,
    hm₁_pos, hm₂_neg, hdy₁_pos, hdy₁_lt_bar, hdy₂_gt_bar,
    lt_trans hdy₂_lt_well hdy_well_lt_eps, hdy₂_lt_well, hdy₃_gt_well, hdy₃_lt_edge,
    ?_, ?_, ?_, ?_, ?_, hderiv_neg⟩
  · rw [hV_link dy₁ hdy₁_pos hdy₁_lt_edge, hP_dy₁, mul_zero, zero_div]
  · rw [hV_link dy₂ hdy₂_pos hdy₂_lt_edge, hP_dy₂, mul_zero, zero_div]
  · rw [hV_link dy₃ hdy₃_pos hdy₃_lt_edge, hP_dy₃, mul_zero, zero_div]
  · rw [hV_link dy_bar hdy_bar_pos hdy_bar_lt_edge]
    exact div_pos (mul_pos hm₂_sq_pos hP_bar_pos) (hden_pos dy_bar hdy_bar_pos hdy_bar_lt_edge)
  · rw [hV_link dy_well hdy_well_pos hdy_well_lt_edge]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm₂_sq_pos hP_well_neg)
      (hden_pos dy_well hdy_well_pos hdy_well_lt_edge)

/-! ### 4. Complete intra-collar Carter-constant trapping (`0 < r̃₁ < r̃₂ < r̃₃ < ε`) on Boosted Kerr Strings -/

/-- Separated radial Carter potential `W_rad(r̃; K_y)` (`r̃² p_r² + W_rad(r̃; K_y) = 0`, classically
allowed region `W_rad ≤ 0`) on the exact 5D pure-vacuum Lorentz-boosted extremal Kerr black string
with rapidity `(ch, sh)` (`ch² - sh² = 1`), circle radius `R₁ > 0`, integer momenta `(m₁, m₂)`, and
Carter separation constant `K_y = (1 - y²) p_y² + m₂² / (1 - y²) + (m₁ / R₁)² y² ≥ m₂²`. -/
def boostedKerrStringCarterRadialPot (sh R₁ m₁ m₂ K_y r_tilde : ℝ) : ℝ :=
  let q₁ := m₁ / R₁
  K_y + (-m₂ ^ 2 + 4 * sh * q₁ * m₂ * (r_tilde + 1) +
    q₁ ^ 2 * (r_tilde ^ 4 - 2 * (sh ^ 2 - 1) * r_tilde ^ 3 -
      (6 * sh ^ 2 - 1) * r_tilde ^ 2 - 8 * sh ^ 2 * r_tilde - 4 * sh ^ 2)) / r_tilde ^ 2

/-- **Complete Intra-Collar Carter Trapping (`0 < r̃₁ < r̃₂ < r̃₃ < ε`) on 5D Pure-Vacuum Boosted
Extremal Kerr Black Strings**:
At `(ch, sh) = (5/4, 3/4)` (`ch² - sh² = 1`, `2 ch² = 25/8 > 3`, `sh² = 9/16 < 1`), for every
circle radius `R₁ > 0` (spanning every nonzero rational, Diophantine, and Liouville horizon
frequency ratio `Ω₂ / Ω₁ = -2 R₁ / 3`) and every arbitrarily small horizon collar width `ε > 0`,
there exist integer angular momenta `(m₁, m₂) ∈ ℤ²` (`m₁ > 0`), an admissible Carter constant
`K_y > (m₂ : ℝ)²` (attained at `y = 0` with `p_y = ±√(K_y - m₂²) ≠ 0`), and **three radial turning
points `0 < r̃₁ < r̃₂ < r̃₃ < ε` ALL strictly inside `(0, ε)`** together with barrier/well witnesses
`r̃_bar ∈ (r̃₁, r̃₂)`, `r̃_well ∈ (r̃₂, r̃₃)`, and `r̃_out ∈ (r̃₃, ε)` such that:
* `W_rad(r̃₁) = W_rad(r̃₂) = W_rad(r̃₃) = 0`;
* `0 < W_rad(r̃_bar)` (inner barrier separating from `H = {r̃ = 0}`);
* `W_rad(r̃_well) < 0` (allowed interior potential well inside `(r̃₂, r̃₃) ⊂ (0, ε)`); and
* `0 < W_rad(r̃_out)` (outer barrier strictly inside `(r̃₃, ε)` confining the trajectory inside `(0, ε)`!). -/
theorem boosted_kerr_string_compact_collar_carter_trapping_no_go
    {R₁ ε : ℝ} (hR₁ : 0 < R₁) (hε : 0 < ε) :
    let ch : ℝ := 5 / 4
    let sh : ℝ := 3 / 4
    ch ^ 2 - sh ^ 2 = 1 ∧ 3 < 2 * ch ^ 2 ∧
    ∃ (m₁ m₂ : ℤ) (K_y r₁ r₂ r₃ r_bar r_well r_out : ℝ),
      0 < m₁ ∧
      (m₂ : ℝ) ^ 2 < K_y ∧
      0 < r₁ ∧ r₁ < r_bar ∧ r_bar < r₂ ∧ r₂ < r_well ∧ r_well < r₃ ∧ r₃ < r_out ∧ r_out < ε ∧
      boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r₁ = 0 ∧
      boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r₂ = 0 ∧
      boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r₃ = 0 ∧
      0 < boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r_bar ∧
      boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r_well < 0 ∧
      0 < boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r_out := by
  intro ch sh
  refine ⟨by dsimp [ch, sh]; norm_num, by dsimp [ch]; norm_num, ?_⟩
  -- Choose small parameter e₀ ∈ (0, min (1/16) ((7/16) * ε)) so r_out = (3/2) * e₀ < ε:
  let e₀ : ℝ := min (1 / 16) (ε / 2)
  have he₀_pos : 0 < e₀ := lt_min (by norm_num) (half_pos hε)
  have he₀_le : e₀ ≤ 1 / 16 := min_le_left _ _
  have he₀_lt_eps : (3 / 2 : ℝ) * e₀ < ε := by
    have h1 : e₀ ≤ ε / 2 := min_le_right _ _
    linarith
  -- Choose rational m₂ / m₁ such that δ := R₁ * (m₂ / m₁) - 3/2 ∈ (e₀² / 40, e₀² / 20):
  let lo_q : ℝ := (3 / 2 + e₀ ^ 2 / 40) / R₁
  let hi_q : ℝ := (3 / 2 + e₀ ^ 2 / 20) / R₁
  have hlo_lt_hi : lo_q < hi_q := by
    have he2 : 0 < e₀ ^ 2 := sq_pos_of_pos he₀_pos
    exact (div_lt_div_iff_of_pos_right hR₁).mpr (by linarith)
  obtain ⟨q_rat, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  let m₁ : ℤ := (q_rat.den : ℤ)
  let m₂ : ℤ := q_rat.num
  have hm₁_pos_z : 0 < m₁ := by dsimp [m₁]; exact_mod_cast q_rat.pos
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁_pos_z
  have hrat_eq : (q_rat : ℝ) = (m₂ : ℝ) / (m₁ : ℝ) := by dsimp [m₁, m₂]; exact Rat.cast_def q_rat
  let q₁ : ℝ := (m₁ : ℝ) / R₁
  have hq₁_pos : 0 < q₁ := div_pos hm₁_pos hR₁
  let δ : ℝ := (m₂ : ℝ) / q₁ - 3 / 2
  have hδ_eq : (m₂ : ℝ) = (3 / 2 + δ) * q₁ := by dsimp [δ]; field_simp [hq₁_pos.ne']; ring
  have hq_q1 : (q_rat : ℝ) * R₁ = 3 / 2 + δ := by
    rw [hrat_eq]; dsimp [δ, q₁]; field_simp [hm₁_pos.ne', hR₁.ne']; ring
  have hδ_lo : e₀ ^ 2 / 40 < δ := by
    have h1 := (div_lt_iff₀ hR₁).mp hq_lo; linarith [hq_q1]
  have hδ_hi : δ < e₀ ^ 2 / 20 := by
    have h1 := (lt_div_iff₀ hR₁).mp hq_hi; linarith [hq_q1]
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_lo
  have he2_le : e₀ ^ 2 ≤ (1 / 16 : ℝ) * e₀ := by nlinarith [he₀_pos, he₀_le]
  have hd_small : δ < 1 / 5120 := by linarith [hδ_hi, he2_le, he₀_le]
  -- Set Carter constant K_y := (6 sh² - 1 - e₀) q₁² = (19/8 - e₀) q₁² > m₂²:
  let K_y : ℝ := (19 / 8 - e₀) * q₁ ^ 2
  have hKy_gt : (m₂ : ℝ) ^ 2 < K_y := by
    rw [hδ_eq, mul_pow]; dsimp [K_y]
    have h1 : (3 / 2 + δ) ^ 2 < 19 / 8 - e₀ := by
      have hd2 : δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hd_small]
      linarith [he₀_le, hd_small, hd2]
    exact mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hq₁_pos)
  -- Exact quartic numerator Q(r) := -δ² + 3 δ r - e₀ r² + (7/8) r³ + r⁴:
  let Q : ℝ → ℝ := fun r => -δ ^ 2 + 3 * δ * r - e₀ * r ^ 2 + (7 / 8 : ℝ) * r ^ 3 + r ^ 4
  have hW_eq : ∀ r : ℝ, r ≠ 0 →
      boostedKerrStringCarterRadialPot sh R₁ (m₁ : ℝ) (m₂ : ℝ) K_y r = q₁ ^ 2 * Q r / r ^ 2 := by
    intro r hr
    unfold boostedKerrStringCarterRadialPot
    dsimp [sh, K_y, Q]
    change (19 / 8 - e₀) * q₁ ^ 2 + (-(m₂ : ℝ) ^ 2 + 4 * (3 / 4) * q₁ * (m₂ : ℝ) * (r + 1) +
      q₁ ^ 2 * (r ^ 4 - 2 * ((3 / 4) ^ 2 - 1) * r ^ 3 - (6 * (3 / 4) ^ 2 - 1) * r ^ 2 -
        8 * (3 / 4) ^ 2 * r - 4 * (3 / 4) ^ 2)) / r ^ 2 =
      q₁ ^ 2 * (-δ ^ 2 + 3 * δ * r - e₀ * r ^ 2 + 7 / 8 * r ^ 3 + r ^ 4) / r ^ 2
    rw [hδ_eq]
    field_simp [hr]
    ring
  -- Test points 0 < r_bar = δ < r_well = (1/2) e₀ < r_out = (3/2) e₀ < ε:
  let r_bar : ℝ := δ
  let r_well : ℝ := (1 / 2 : ℝ) * e₀
  let r_out : ℝ := (3 / 2 : ℝ) * e₀
  have hr_bar_lt_well : r_bar < r_well := by
    dsimp [r_bar, r_well]; linarith [hδ_hi, he2_le, he₀_pos]
  have hr_well_lt_out : r_well < r_out := by dsimp [r_well, r_out]; linarith
  have hQ0_neg : Q 0 < 0 := by
    have h0 : Q 0 = -δ ^ 2 := by dsimp [Q]; ring
    rw [h0]; exact neg_lt_zero.mpr (sq_pos_of_pos hδ_pos)
  have hQ_bar_pos : 0 < Q r_bar := by
    have hbar : Q r_bar = δ ^ 2 * (2 - e₀) + (7 / 8 : ℝ) * δ ^ 3 + δ ^ 4 := by
      dsimp [Q, r_bar]; ring
    rw [hbar]
    have h2e : 0 < 2 - e₀ := by linarith [he₀_le]
    positivity
  have hQ_well_neg : Q r_well < 0 := by
    have hwell : Q r_well =
        -δ ^ 2 + (3 / 2 : ℝ) * e₀ * (δ - e₀ ^ 2 / 20) +
          (1 / 16 : ℝ) * e₀ ^ 3 * (e₀ - 1 / 16) - (79 / 1280 : ℝ) * e₀ ^ 3 := by
      dsimp [Q, r_well]; ring
    rw [hwell]
    have he3 : 0 < e₀ ^ 3 := by positivity
    have ht1 : (3 / 2 : ℝ) * e₀ * (δ - e₀ ^ 2 / 20) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hδ_hi)
    have ht2 : (1 / 16 : ℝ) * e₀ ^ 3 * (e₀ - 1 / 16) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he₀_le)
    have ht0 : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    linarith
  have hQ_out_pos : 0 < Q r_out := by
    have hout : Q r_out =
        ((9 / 4 : ℝ) * e₀ ^ 2 - δ) * ((9 / 4 : ℝ) * e₀ ^ 2 + δ) +
          (9 / 2 : ℝ) * δ * e₀ + (45 / 64 : ℝ) * e₀ ^ 3 := by
      dsimp [Q, r_out]; ring
    rw [hout]
    have he2_pos : 0 < e₀ ^ 2 := sq_pos_of_pos he₀_pos
    have h1 : 0 < (9 / 4 : ℝ) * e₀ ^ 2 - δ := by linarith [hδ_hi, he2_pos]
    have h2 : 0 < (9 / 4 : ℝ) * e₀ ^ 2 + δ := by positivity
    positivity
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  obtain ⟨r₁, hr₁_mem, hQr₁⟩ := intermediate_value_Icc hδ_pos.le hQ_cont.continuousOn
    ⟨hQ0_neg.le, hQ_bar_pos.le⟩
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h => by rw [← h] at hQr₁; exact hQ0_neg.ne hQr₁
  have hr₁_lt_bar : r₁ < r_bar := lt_of_le_of_ne hr₁_mem.2 fun h => by rw [h] at hQr₁; exact hQ_bar_pos.ne' hQr₁
  obtain ⟨r₂, hr₂_mem, hQr₂⟩ := intermediate_value_Icc' hr_bar_lt_well.le hQ_cont.continuousOn
    ⟨hQ_well_neg.le, hQ_bar_pos.le⟩
  have hr₂_gt_bar : r_bar < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h => by rw [← h] at hQr₂; exact hQ_bar_pos.ne' hQr₂
  have hr₂_lt_well : r₂ < r_well := lt_of_le_of_ne hr₂_mem.2 fun h => by rw [h] at hQr₂; exact hQ_well_neg.ne hQr₂
  obtain ⟨r₃, hr₃_mem, hQr₃⟩ := intermediate_value_Icc hr_well_lt_out.le hQ_cont.continuousOn
    ⟨hQ_well_neg.le, hQ_out_pos.le⟩
  have hr₃_gt_well : r_well < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h => by rw [← h] at hQr₃; exact hQ_well_neg.ne hQr₃
  have hr₃_lt_out : r₃ < r_out := lt_of_le_of_ne hr₃_mem.2 fun h => by rw [h] at hQr₃; exact hQ_out_pos.ne' hQr₃
  have hr₂_pos : 0 < r₂ := lt_trans hδ_pos hr₂_gt_bar
  have hr_well_pos : 0 < r_well := lt_trans hr₂_pos hr₂_lt_well
  have hr₃_pos : 0 < r₃ := lt_trans hr_well_pos hr₃_gt_well
  have hr_out_pos : 0 < r_out := lt_trans hr₃_pos hr₃_lt_out
  refine ⟨m₁, m₂, K_y, r₁, r₂, r₃, r_bar, r_well, r_out,
    hm₁_pos_z, hKy_gt, hr₁_pos, hr₁_lt_bar, hr₂_gt_bar, hr₂_lt_well, hr₃_gt_well, hr₃_lt_out, he₀_lt_eps,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW_eq r₁ hr₁_pos.ne', hQr₁, mul_zero, zero_div]
  · rw [hW_eq r₂ hr₂_pos.ne', hQr₂, mul_zero, zero_div]
  · rw [hW_eq r₃ hr₃_pos.ne', hQr₃, mul_zero, zero_div]
  · rw [hW_eq r_bar hδ_pos.ne']; exact div_pos (mul_pos (sq_pos_of_pos hq₁_pos) hQ_bar_pos) (sq_pos_of_pos hδ_pos)
  · rw [hW_eq r_well hr_well_pos.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq₁_pos) hQ_well_neg) (sq_pos_of_pos hr_well_pos)
  · rw [hW_eq r_out hr_out_pos.ne']
    exact div_pos (mul_pos (sq_pos_of_pos hq₁_pos) hQ_out_pos) (sq_pos_of_pos hr_out_pos)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
