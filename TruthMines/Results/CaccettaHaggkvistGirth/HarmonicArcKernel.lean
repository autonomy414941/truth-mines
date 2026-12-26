module

public import TruthMines.Results.CaccettaHaggkvistGirth.FeedbackArcNonedges
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Pointwise Continuous Harmonic Cut Kernel and Sum-of-Squares Positivity

Algebraic kernel supporting the `(2063 / 2500) γ(D)` feedback arc bound on `3`-free digraphs:

* `harmonicProb x y`: continuous harmonic cut probability `y / (x + y)` (or `1 / 2` at `(0, 0)`).
* `harmonicVertexSurplus x y`: single-vertex completed-square surplus
  `(1 / 2) x y - (p x + (1 - p) y) + 1 / 2 = (1 / 2) (1 - p) (y - 1)² + (1 / 2) p (x - 1)² ≥ 0`,
  together with `2 (p - 1 / 2)² ≤ harmonicVertexSurplus x y`.
* `harmonic_nonedge_kernel_nonneg`: pairwise nonnegativity on non-adjacent pairs inside `C(v)`.
* `harmonic_arc_kernel_nonneg`: global four-quadrant exact rational Sum-of-Squares positivity of
  the `C₃`-exclusion arc kernel for all `x₁, y₁, x₂, y₂ ≥ 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth

namespace Digraph

section HarmonicArcKernel

/-- Continuous harmonic cut probability `y / (x + y)`, defaulting to `1 / 2` when `x + y = 0`. -/
noncomputable def harmonicProb (x y : ℝ) : ℝ :=
  if x + y = 0 then (1 : ℝ) / 2 else y / (x + y)

theorem harmonicProb_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ harmonicProb x y ∧ harmonicProb x y ≤ 1 := by
  unfold harmonicProb
  split_ifs with h0
  · constructor <;> norm_num
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h0)
    constructor
    · exact div_nonneg hy (le_of_lt hpos)
    · rw [div_le_one hpos]; linarith

theorem harmonicProb_balance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    harmonicProb x y * x = (1 - harmonicProb x y) * y := by
  unfold harmonicProb
  split_ifs with h0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · field_simp
    ring

/-- Single-vertex completed-square surplus `(1 / 2) x y - (p x + (1 - p) y) + 1 / 2`. -/
noncomputable def harmonicVertexSurplus (x y : ℝ) : ℝ :=
  (1 : ℝ) / 2 * x * y - (harmonicProb x y * x + (1 - harmonicProb x y) * y) + (1 : ℝ) / 2

theorem harmonicVertexSurplus_eq_squares {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    harmonicVertexSurplus x y =
      (1 : ℝ) / 2 * (1 - harmonicProb x y) * (y - 1) ^ 2 +
      (1 : ℝ) / 2 * harmonicProb x y * (x - 1) ^ 2 := by
  have hbal := harmonicProb_balance hx hy
  have hzero : harmonicProb x y * x + harmonicProb x y * y - y = 0 := by linarith
  unfold harmonicVertexSurplus
  have hid :
      ((1 : ℝ) / 2 * (1 - harmonicProb x y) * (y - 1) ^ 2 +
        (1 : ℝ) / 2 * harmonicProb x y * (x - 1) ^ 2) -
      ((1 : ℝ) / 2 * x * y - (harmonicProb x y * x + (1 - harmonicProb x y) * y) + (1 : ℝ) / 2) =
      (x - y) * (harmonicProb x y * x + harmonicProb x y * y - y) / 2 := by ring
  rw [hzero] at hid
  linarith

theorem harmonicVertexSurplus_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ harmonicVertexSurplus x y := by
  rw [harmonicVertexSurplus_eq_squares hx hy]
  obtain ⟨hp0, hp1⟩ := harmonicProb_bounds hx hy
  have hq0 : 0 ≤ 1 - harmonicProb x y := by linarith
  positivity

theorem harmonicVertexSurplus_ge_two_mul_dev_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (harmonicProb x y - (1 : ℝ) / 2) ^ 2 ≤ harmonicVertexSurplus x y := by
  have hbal := harmonicProb_balance hx hy
  have hzero : harmonicProb x y * x + harmonicProb x y * y - y = 0 := by linarith
  obtain ⟨hp0, hp1⟩ := harmonicProb_bounds hx hy
  have hq0 : 0 ≤ 1 - harmonicProb x y := by linarith
  unfold harmonicVertexSurplus
  have hid :
      ((1 : ℝ) / 2 * x * y - (harmonicProb x y * x + (1 - harmonicProb x y) * y) + (1 : ℝ) / 2) -
      2 * (harmonicProb x y - (1 : ℝ) / 2) ^ 2 =
      (1 : ℝ) / 2 * harmonicProb x y * (1 - harmonicProb x y) * (x + y - 2) ^ 2 +
      (harmonicProb x y * x + harmonicProb x y * y - y) *
        (harmonicProb x y * x + harmonicProb x y * y - 4 * harmonicProb x y - x + 2) / 2 := by ring
  rw [hzero] at hid
  have hsq : 0 ≤ (1 : ℝ) / 2 * harmonicProb x y * (1 - harmonicProb x y) * (x + y - 2) ^ 2 := by
    positivity
  linarith

theorem harmonic_nonedge_kernel_nonneg {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    0 ≤ (2500 : ℝ) / 2 * (harmonicVertexSurplus x₁ y₁ + harmonicVertexSurplus x₂ y₂) +
        (2063 : ℝ) / 2 *
          ((1 - harmonicProb x₁ y₁) * harmonicProb x₂ y₂ +
           harmonicProb x₁ y₁ * (1 - harmonicProb x₂ y₂) - (1 : ℝ) / 2) := by
  have hv₁ := harmonicVertexSurplus_ge_two_mul_dev_sq hx₁ hy₁
  have hv₂ := harmonicVertexSurplus_ge_two_mul_dev_sq hx₂ hy₂
  let d₁ := harmonicProb x₁ y₁ - (1 : ℝ) / 2
  let d₂ := harmonicProb x₂ y₂ - (1 : ℝ) / 2
  have hrew :
      (1 - harmonicProb x₁ y₁) * harmonicProb x₂ y₂ +
        harmonicProb x₁ y₁ * (1 - harmonicProb x₂ y₂) - (1 : ℝ) / 2 = -2 * d₁ * d₂ := by
    dsimp [d₁, d₂]; ring
  rw [hrew]
  have hquad : 0 ≤ (2937 : ℝ) / 2 * (d₁ ^ 2 + d₂ ^ 2) + (2063 : ℝ) / 2 * (d₁ - d₂) ^ 2 := by
    positivity
  have hcomb :
      (2937 : ℝ) / 2 * (d₁ ^ 2 + d₂ ^ 2) + (2063 : ℝ) / 2 * (d₁ - d₂) ^ 2 =
      (2500 : ℝ) / 2 * (2 * d₁ ^ 2 + 2 * d₂ ^ 2) + (2063 : ℝ) / 2 * (-2 * d₁ * d₂) := by ring
  linarith

private theorem q00_nonneg {X1 Y2 dx dy : ℝ} (hX1 : 0 ≤ X1) (hY2 : 0 ≤ Y2)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) :
    0 ≤ ((((((1251 : ℝ) / 250) * (X1 ^ 2)) + (((1251 : ℝ) / 250) * (Y2 ^ 2)) + ((-(16 : ℝ)) * X1 * (Y2 ^ 2)) + ((-(16 : ℝ)) * Y2 * (X1 ^ 2))) + (((-(8 : ℝ)) * dx * (Y2 ^ 2)) + ((-(8 : ℝ)) * dy * (X1 ^ 2)) + ((2 : ℝ) * dx * (Y2 ^ 3)) + ((2 : ℝ) * dy * (X1 ^ 3))) + (((2 : ℝ) * (X1 ^ 2) * (dy ^ 2)) + ((2 : ℝ) * (Y2 ^ 2) * (dx ^ 2)) + ((4 : ℝ) * X1 * (Y2 ^ 3)) + ((4 : ℝ) * Y2 * (X1 ^ 3))) + (((8 : ℝ) * (X1 ^ 2) * (Y2 ^ 2)) + (((751 : ℝ) / 125) * X1 * Y2) + (((1251 : ℝ) / 250) * X1 * dx) + (((1251 : ℝ) / 250) * X1 * dy))) + (((((1251 : ℝ) / 250) * Y2 * dx) + (((1251 : ℝ) / 250) * Y2 * dy) + (((1251 : ℝ) / 250) * dx * dy) + ((-(16 : ℝ)) * X1 * Y2 * dx)) + (((-(16 : ℝ)) * X1 * Y2 * dy) + ((-(8 : ℝ)) * X1 * dx * dy) + ((-(8 : ℝ)) * Y2 * dx * dy) + ((2 : ℝ) * X1 * Y2 * (dx ^ 2))) + (((2 : ℝ) * X1 * Y2 * (dy ^ 2)) + ((2 : ℝ) * X1 * dx * (dy ^ 2)) + ((2 : ℝ) * Y2 * dy * (dx ^ 2)) + ((2 : ℝ) * dx * dy * (X1 ^ 2))) + (((2 : ℝ) * dx * dy * (Y2 ^ 2)) + ((6 : ℝ) * X1 * dy * (Y2 ^ 2)) + ((6 : ℝ) * Y2 * dx * (X1 ^ 2)) + ((8 : ℝ) * X1 * dx * (Y2 ^ 2)))) + (((8 : ℝ) * Y2 * dy * (X1 ^ 2)) + ((8 : ℝ) * X1 * Y2 * dx * dy))) := by
  have hid : ((((((1251 : ℝ) / 250) * (X1 ^ 2)) + (((1251 : ℝ) / 250) * (Y2 ^ 2)) + ((-(16 : ℝ)) * X1 * (Y2 ^ 2)) + ((-(16 : ℝ)) * Y2 * (X1 ^ 2))) + (((-(8 : ℝ)) * dx * (Y2 ^ 2)) + ((-(8 : ℝ)) * dy * (X1 ^ 2)) + ((2 : ℝ) * dx * (Y2 ^ 3)) + ((2 : ℝ) * dy * (X1 ^ 3))) + (((2 : ℝ) * (X1 ^ 2) * (dy ^ 2)) + ((2 : ℝ) * (Y2 ^ 2) * (dx ^ 2)) + ((4 : ℝ) * X1 * (Y2 ^ 3)) + ((4 : ℝ) * Y2 * (X1 ^ 3))) + (((8 : ℝ) * (X1 ^ 2) * (Y2 ^ 2)) + (((751 : ℝ) / 125) * X1 * Y2) + (((1251 : ℝ) / 250) * X1 * dx) + (((1251 : ℝ) / 250) * X1 * dy))) + (((((1251 : ℝ) / 250) * Y2 * dx) + (((1251 : ℝ) / 250) * Y2 * dy) + (((1251 : ℝ) / 250) * dx * dy) + ((-(16 : ℝ)) * X1 * Y2 * dx)) + (((-(16 : ℝ)) * X1 * Y2 * dy) + ((-(8 : ℝ)) * X1 * dx * dy) + ((-(8 : ℝ)) * Y2 * dx * dy) + ((2 : ℝ) * X1 * Y2 * (dx ^ 2))) + (((2 : ℝ) * X1 * Y2 * (dy ^ 2)) + ((2 : ℝ) * X1 * dx * (dy ^ 2)) + ((2 : ℝ) * Y2 * dy * (dx ^ 2)) + ((2 : ℝ) * dx * dy * (X1 ^ 2))) + (((2 : ℝ) * dx * dy * (Y2 ^ 2)) + ((6 : ℝ) * X1 * dy * (Y2 ^ 2)) + ((6 : ℝ) * Y2 * dx * (X1 ^ 2)) + ((8 : ℝ) * X1 * dx * (Y2 ^ 2)))) + (((8 : ℝ) * Y2 * dy * (X1 ^ 2)) + ((8 : ℝ) * X1 * Y2 * dx * dy))) = ((((((((-((18981 : ℝ) / 10000)) * X1) + (((19193 : ℝ) / 10000) * Y2) + ((-((411 : ℝ) / 2500)) * X1 * dy) + ((-((113 : ℝ) / 10000)) * X1 * Y2)) + (((1307 : ℝ) / 10000) * Y2 * dx)) ^ 2) + (((((-((11671 : ℝ) / 10000)) * X1) + ((-((2821 : ℝ) / 2500)) * Y2) + (((147 : ℝ) / 125) * X1 * dy) + (((12947 : ℝ) / 10000) * Y2 * dx)) + (((22513 : ℝ) / 10000) * X1 * Y2)) ^ 2) + (((((-((2149 : ℝ) / 10000)) * Y2) + ((-((1953 : ℝ) / 10000)) * X1) + ((-((6911 : ℝ) / 10000)) * X1 * dy) + ((-((1279 : ℝ) / 2500)) * Y2 * dx)) + (((4463 : ℝ) / 10000) * X1 * Y2)) ^ 2) + (((((-((149 : ℝ) / 10000)) * X1) + ((-((7 : ℝ) / 5000)) * Y2) + ((-((193 : ℝ) / 2000)) * Y2 * dx) + (((11 : ℝ) / 2000) * X1 * Y2)) + (((199 : ℝ) / 2500) * X1 * dy)) ^ 2)) + (((((((21 : ℝ) / 10000) * X1) + (((21 : ℝ) / 10000) * Y2) + ((-((1 : ℝ) / 10000)) * Y2 * dx) + (((1 : ℝ) / 5000) * X1 * dy)) + (((21 : ℝ) / 10000) * X1 * Y2)) ^ 2) + (X1 * Y2 * ((((-((16247 : ℝ) / 5000)) + (((1069 : ℝ) / 1250) * dy) + (((3279 : ℝ) / 10000) * dx) + (((8413 : ℝ) / 5000) * Y2)) + (((15881 : ℝ) / 10000) * X1)) ^ 2)) + (X1 * Y2 * ((((-((441 : ℝ) / 10000)) + ((-((2751 : ℝ) / 10000)) * dx) + ((-((279 : ℝ) / 1000)) * dy) + (((121 : ℝ) / 2000) * Y2)) + (((263 : ℝ) / 5000) * X1)) ^ 2)) + (X1 * Y2 * ((((-((299 : ℝ) / 2500)) + ((-((10721 : ℝ) / 10000)) * Y2) + ((-((1223 : ℝ) / 1250)) * dy) + (((1007 : ℝ) / 1000) * dx)) + (((1513 : ℝ) / 1250) * X1)) ^ 2))) + ((X1 * Y2 * (((((3 : ℝ) / 1000) + ((-((649 : ℝ) / 5000)) * dx) + ((-((243 : ℝ) / 2000)) * Y2) + (((239 : ℝ) / 2000) * dy)) + (((973 : ℝ) / 10000) * X1)) ^ 2)) + (X1 * Y2 * (((((11 : ℝ) / 10000) + (((1 : ℝ) / 1000) * X1) + (((1 : ℝ) / 1000) * Y2) + (((1 : ℝ) / 5000) * dy)) + (((1 : ℝ) / 10000) * dx)) ^ 2)) + (X1 * dx * (((-((4319 : ℝ) / 2000)) + (((1593 : ℝ) / 1250) * dy) + (((5169 : ℝ) / 5000) * Y2)) ^ 2)) + (X1 * dx * (((-((587 : ℝ) / 5000)) + ((-((3479 : ℝ) / 10000)) * dy) + (((919 : ℝ) / 5000) * Y2)) ^ 2))) + ((X1 * dx * ((((73 : ℝ) / 10000) + (((11 : ℝ) / 1000) * Y2) + (((17 : ℝ) / 5000) * dy)) ^ 2)) + (X1 * dy * (((-((4473 : ℝ) / 2000)) + (((1717 : ℝ) / 1250) * X1) + (((2257 : ℝ) / 2500) * Y2)) ^ 2)) + (X1 * dy * (((-((23 : ℝ) / 5000)) + ((-((324 : ℝ) / 625)) * Y2) + (((833 : ℝ) / 2500) * X1)) ^ 2)) + (X1 * dy * ((((1 : ℝ) / 500) + (((7 : ℝ) / 5000) * Y2) + (((23 : ℝ) / 10000) * X1)) ^ 2)))) + (((Y2 * dx * (((-((22351 : ℝ) / 10000)) + (((12783 : ℝ) / 10000) * Y2) + (((13271 : ℝ) / 10000) * X1)) ^ 2)) + (Y2 * dx * ((((1 : ℝ) / 400) + (((3 : ℝ) / 1250) * Y2) + (((9 : ℝ) / 5000) * X1)) ^ 2)) + (Y2 * dx * ((((733 : ℝ) / 10000) + ((-((5887 : ℝ) / 10000)) * Y2) + (((863 : ℝ) / 1250) * X1)) ^ 2)) + (Y2 * dy * ((((1 : ℝ) / 10000) + (((1 : ℝ) / 10000) * X1)) ^ 2))) + ((Y2 * dy * (((-((2019 : ℝ) / 1000)) + (((1377 : ℝ) / 2000) * dx) + (((2271 : ℝ) / 2500) * X1)) ^ 2)) + (Y2 * dy * (((-((847 : ℝ) / 10000)) + ((-((4101 : ℝ) / 10000)) * dx) + (((1227 : ℝ) / 10000) * X1)) ^ 2)) + (dx * dy * (((-((4463 : ℝ) / 2000)) + (((7079 : ℝ) / 10000) * X1) + (((13711 : ℝ) / 10000) * Y2)) ^ 2)) + (dx * dy * (((-((111 : ℝ) / 5000)) + ((-((1193 : ℝ) / 10000)) * Y2) + (((161 : ℝ) / 1000) * X1)) ^ 2))) + (dx * dy * ((((123 : ℝ) / 10000) + (((69 : ℝ) / 5000) * Y2) + (((119 : ℝ) / 10000) * X1)) ^ 2)))) + ((((((72547 : ℝ) / 100000000) * (X1 ^ 2)) + (((81257 : ℝ) / 100000000) * (Y2 ^ 2)) + (((2169 : ℝ) / 5000000) * X1 * (Y2 ^ 2)) + (((3541 : ℝ) / 6250000) * dx * (Y2 ^ 2))) + ((((16067 : ℝ) / 12500000) * X1 * Y2) + (((26027 : ℝ) / 50000000) * dy * (X1 ^ 2)) + (((31759 : ℝ) / 50000000) * Y2 * (X1 ^ 3)) + (((44627 : ℝ) / 50000000) * Y2 * (X1 ^ 2))) + ((((58977 : ℝ) / 20000000) * Y2 * dx) + (((64513 : ℝ) / 100000000) * (X1 ^ 2) * (Y2 ^ 2)) + (((103533 : ℝ) / 100000000) * X1 * (Y2 ^ 3)) + (((178113 : ℝ) / 5000000) * (Y2 ^ 2) * (dx ^ 2))) + ((((204259 : ℝ) / 100000000) * X1 * dy) + (((219551 : ℝ) / 100000000) * dy * (X1 ^ 3)) + (((968783 : ℝ) / 50000000) * dx * (Y2 ^ 3)) + (((1188181 : ℝ) / 50000000) * dx * dy))) + (((((3267237 : ℝ) / 10000000) * X1 * dx) + (((9204649 : ℝ) / 10000000) * Y2 * dy) + (((10604123 : ℝ) / 100000000) * (X1 ^ 2) * (dy ^ 2)) + (((29193 : ℝ) / 50000000) * Y2 * dy * (X1 ^ 2))) + ((((37613 : ℝ) / 6250000) * X1 * dx * (Y2 ^ 2)) + (((152507 : ℝ) / 50000000) * X1 * Y2 * dx) + (((160221 : ℝ) / 50000000) * X1 * dy * (Y2 ^ 2)) + (((450961 : ℝ) / 50000000) * X1 * Y2 * dy)) + ((((735763 : ℝ) / 1250000) * X1 * dx * dy) + (((5283093 : ℝ) / 50000000) * dx * dy * (Y2 ^ 2)) + (((10303437 : ℝ) / 12500000) * Y2 * dx * dy) + (((21924511 : ℝ) / 100000000) * X1 * Y2 * (dy ^ 2))) + ((((25485867 : ℝ) / 100000000) * X1 * dx * (dy ^ 2)) + (((33712801 : ℝ) / 100000000) * Y2 * dx * (X1 ^ 2)) + (((67889287 : ℝ) / 50000000) * Y2 * dy * (dx ^ 2)) + (((73640749 : ℝ) / 50000000) * dx * dy * (X1 ^ 2)))) + ((((78590453 : ℝ) / 100000000) * X1 * Y2 * (dx ^ 2)) + (((81903 : ℝ) / 2500000) * X1 * Y2 * dx * dy))) := by ring
  rw [hid]
  positivity

private theorem q10_nonneg {X1 Y1 dx dy : ℝ} (hX1 : 0 ≤ X1) (hY1 : 0 ≤ Y1)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) :
    0 ≤ ((((((1251 : ℝ) / 250) * (X1 ^ 2)) + (((1251 : ℝ) / 250) * (Y1 ^ 2)) + ((-(16 : ℝ)) * X1 * (Y1 ^ 2)) + ((-(16 : ℝ)) * Y1 * (X1 ^ 2))) + (((-(8 : ℝ)) * dx * (Y1 ^ 2)) + ((-(4 : ℝ)) * dy * (X1 ^ 2)) + ((2 : ℝ) * dx * (Y1 ^ 3)) + ((2 : ℝ) * dy * (X1 ^ 3))) + (((2 : ℝ) * (X1 ^ 2) * (dy ^ 2)) + ((2 : ℝ) * (Y1 ^ 2) * (dx ^ 2)) + ((4 : ℝ) * X1 * (Y1 ^ 3)) + ((4 : ℝ) * X1 * (dy ^ 2))) + (((4 : ℝ) * Y1 * (X1 ^ 3)) + ((8 : ℝ) * (X1 ^ 2) * (Y1 ^ 2)) + (((251 : ℝ) / 250) * X1 * dy) + (((751 : ℝ) / 125) * X1 * Y1))) + (((((1251 : ℝ) / 250) * X1 * dx) + (((1251 : ℝ) / 250) * Y1 * dx) + (((1251 : ℝ) / 250) * Y1 * dy) + ((-(16 : ℝ)) * X1 * Y1 * dx)) + (((-(12 : ℝ)) * X1 * Y1 * dy) + ((-(8 : ℝ)) * Y1 * dx * dy) + ((-(4 : ℝ)) * X1 * dx * dy) + ((2 : ℝ) * X1 * Y1 * (dx ^ 2))) + (((2 : ℝ) * X1 * Y1 * (dy ^ 2)) + ((2 : ℝ) * X1 * dx * (dy ^ 2)) + ((2 : ℝ) * X1 * dy * (dx ^ 2)) + ((2 : ℝ) * Y1 * dx * (dy ^ 2))) + (((2 : ℝ) * Y1 * dy * (dx ^ 2)) + ((4 : ℝ) * dx * dy * (X1 ^ 2)) + ((4 : ℝ) * dx * dy * (Y1 ^ 2)) + ((6 : ℝ) * X1 * dy * (Y1 ^ 2)))) + (((6 : ℝ) * Y1 * dx * (X1 ^ 2)) + ((8 : ℝ) * X1 * dx * (Y1 ^ 2)) + ((8 : ℝ) * Y1 * dy * (X1 ^ 2)) + ((8 : ℝ) * X1 * Y1 * dx * dy))) := by
  have hid : ((((((1251 : ℝ) / 250) * (X1 ^ 2)) + (((1251 : ℝ) / 250) * (Y1 ^ 2)) + ((-(16 : ℝ)) * X1 * (Y1 ^ 2)) + ((-(16 : ℝ)) * Y1 * (X1 ^ 2))) + (((-(8 : ℝ)) * dx * (Y1 ^ 2)) + ((-(4 : ℝ)) * dy * (X1 ^ 2)) + ((2 : ℝ) * dx * (Y1 ^ 3)) + ((2 : ℝ) * dy * (X1 ^ 3))) + (((2 : ℝ) * (X1 ^ 2) * (dy ^ 2)) + ((2 : ℝ) * (Y1 ^ 2) * (dx ^ 2)) + ((4 : ℝ) * X1 * (Y1 ^ 3)) + ((4 : ℝ) * X1 * (dy ^ 2))) + (((4 : ℝ) * Y1 * (X1 ^ 3)) + ((8 : ℝ) * (X1 ^ 2) * (Y1 ^ 2)) + (((251 : ℝ) / 250) * X1 * dy) + (((751 : ℝ) / 125) * X1 * Y1))) + (((((1251 : ℝ) / 250) * X1 * dx) + (((1251 : ℝ) / 250) * Y1 * dx) + (((1251 : ℝ) / 250) * Y1 * dy) + ((-(16 : ℝ)) * X1 * Y1 * dx)) + (((-(12 : ℝ)) * X1 * Y1 * dy) + ((-(8 : ℝ)) * Y1 * dx * dy) + ((-(4 : ℝ)) * X1 * dx * dy) + ((2 : ℝ) * X1 * Y1 * (dx ^ 2))) + (((2 : ℝ) * X1 * Y1 * (dy ^ 2)) + ((2 : ℝ) * X1 * dx * (dy ^ 2)) + ((2 : ℝ) * X1 * dy * (dx ^ 2)) + ((2 : ℝ) * Y1 * dx * (dy ^ 2))) + (((2 : ℝ) * Y1 * dy * (dx ^ 2)) + ((4 : ℝ) * dx * dy * (X1 ^ 2)) + ((4 : ℝ) * dx * dy * (Y1 ^ 2)) + ((6 : ℝ) * X1 * dy * (Y1 ^ 2)))) + (((6 : ℝ) * Y1 * dx * (X1 ^ 2)) + ((8 : ℝ) * X1 * dx * (Y1 ^ 2)) + ((8 : ℝ) * Y1 * dy * (X1 ^ 2)) + ((8 : ℝ) * X1 * Y1 * dx * dy))) = (((((((-((9 : ℝ) / 5000)) * X1) + ((-((9 : ℝ) / 5000)) * Y1) + ((-((9 : ℝ) / 5000)) * X1 * Y1)) ^ 2) + (((((-((9083 : ℝ) / 5000)) * X1) + (((4723 : ℝ) / 2500) * Y1) + ((-((313 : ℝ) / 2500)) * X1 * Y1) + ((-((7 : ℝ) / 5000)) * X1 * dy)) + (((869 : ℝ) / 5000) * Y1 * dx)) ^ 2) + (((((-((5977 : ℝ) / 5000)) * Y1) + ((-((812 : ℝ) / 625)) * X1) + (((1554 : ℝ) / 625) * X1 * Y1) + (((4027 : ℝ) / 5000) * X1 * dy)) + (((6061 : ℝ) / 5000) * Y1 * dx)) ^ 2) + (((((-((31 : ℝ) / 2500)) * X1) + (((1 : ℝ) / 500) * Y1) + ((-((697 : ℝ) / 5000)) * Y1 * dx) + (((2 : ℝ) / 125) * X1 * Y1)) + (((179 : ℝ) / 1250) * X1 * dy)) ^ 2)) + (((((((61 : ℝ) / 500) * X1) + (((353 : ℝ) / 5000) * Y1) + ((-((128 : ℝ) / 625)) * X1 * Y1) + (((909 : ℝ) / 2500) * Y1 * dx)) + (((967 : ℝ) / 2500) * X1 * dy)) ^ 2) + (X1 * Y1 * ((((1 : ℝ) / 1250) + (((1 : ℝ) / 1250) * X1) + (((1 : ℝ) / 1250) * Y1)) ^ 2)) + (X1 * Y1 * ((((-((7793 : ℝ) / 2500)) + (((538 : ℝ) / 625) * dy) + (((1459 : ℝ) / 1000) * Y1) + (((4019 : ℝ) / 5000) * dx)) + (((8273 : ℝ) / 5000) * X1)) ^ 2)) + (X1 * Y1 * ((((-((281 : ℝ) / 5000)) + ((-((377 : ℝ) / 1250)) * dy) + ((-((33 : ℝ) / 2500)) * X1) + (((141 : ℝ) / 5000) * dx)) + (((143 : ℝ) / 2500) * Y1)) ^ 2))) + ((X1 * Y1 * ((((-((111 : ℝ) / 5000)) + ((-((107 : ℝ) / 5000)) * dy) + ((-((89 : ℝ) / 625)) * dx) + ((-((23 : ℝ) / 500)) * Y1)) + (((99 : ℝ) / 1250) * X1)) ^ 2)) + (X1 * Y1 * (((((831 : ℝ) / 5000) + ((-((1707 : ℝ) / 1250)) * Y1) + ((-((239 : ℝ) / 1000)) * dy) + (((2801 : ℝ) / 2500) * X1)) + (((5367 : ℝ) / 5000) * dx)) ^ 2)) + (X1 * dx * (((-((9391 : ℝ) / 5000)) + (((1921 : ℝ) / 2500) * dy) + (((5321 : ℝ) / 5000) * Y1)) ^ 2)) + (X1 * dx * (((-((267 : ℝ) / 5000)) + ((-((1009 : ℝ) / 5000)) * dy) + (((129 : ℝ) / 2500) * Y1)) ^ 2))) + ((X1 * dx * ((((19 : ℝ) / 1250) + (((1 : ℝ) / 40) * Y1) + (((3 : ℝ) / 1250) * dy)) ^ 2)) + (X1 * dy * (((-((2287 : ℝ) / 2500)) + (((533 : ℝ) / 625) * dx) + (((2417 : ℝ) / 5000) * Y1) + (((3117 : ℝ) / 2500) * X1)) ^ 2)) + (X1 * dy * (((-((267 : ℝ) / 5000)) + ((-((419 : ℝ) / 1250)) * dx) + (((111 : ℝ) / 1250) * Y1) + (((389 : ℝ) / 2500) * X1)) ^ 2)) + (X1 * dy * (((-((61 : ℝ) / 500)) + ((-((423 : ℝ) / 1000)) * X1) + (((87 : ℝ) / 2500) * dx) + (((3997 : ℝ) / 5000) * Y1)) ^ 2)))) + (((X1 * dy * ((((3 : ℝ) / 1000) + (((1 : ℝ) / 2500) * dx) + (((3 : ℝ) / 2500) * Y1) + (((7 : ℝ) / 5000) * X1)) ^ 2)) + (Y1 * dx * (((-((5591 : ℝ) / 2500)) + (((1467 : ℝ) / 2500) * dy) + (((4041 : ℝ) / 5000) * X1) + (((6527 : ℝ) / 5000) * Y1)) ^ 2)) + (Y1 * dx * (((-((193 : ℝ) / 5000)) + ((-((2007 : ℝ) / 5000)) * dy) + ((-((427 : ℝ) / 5000)) * Y1) + (((807 : ℝ) / 2500) * X1)) ^ 2)) + (Y1 * dx * ((((51 : ℝ) / 5000) + (((11 : ℝ) / 1250) * X1) + (((13 : ℝ) / 1250) * Y1) + (((19 : ℝ) / 5000) * dy)) ^ 2))) + ((Y1 * dx * ((((53 : ℝ) / 2500) + ((-((2339 : ℝ) / 5000)) * dy) + ((-((276 : ℝ) / 625)) * X1) + (((13 : ℝ) / 25) * Y1)) ^ 2)) + (Y1 * dy * (((-((2767 : ℝ) / 1250)) + (((4147 : ℝ) / 5000) * X1) + (((6111 : ℝ) / 5000) * dx)) ^ 2)) + (Y1 * dy * ((((1 : ℝ) / 250) + (((7 : ℝ) / 1250) * dx) + (((11 : ℝ) / 5000) * X1)) ^ 2)) + (Y1 * dy * ((((53 : ℝ) / 1000) + ((-((101 : ℝ) / 500)) * dx) + (((549 : ℝ) / 1250) * X1)) ^ 2))) + ((dx * dy * ((((-((3943 : ℝ) / 5000)) * Y1) + (((1441 : ℝ) / 5000) * X1)) ^ 2)) + (dx * dy * ((((-((237 : ℝ) / 5000)) * Y1) + ((-((13 : ℝ) / 100)) * X1)) ^ 2))))) + ((((((2507 : ℝ) / 2500000) * (X1 ^ 2)) + (((4753 : ℝ) / 5000000) * (Y1 ^ 2)) + ((4 : ℝ) * X1 * (dy ^ 2)) + (((749 : ℝ) / 1250000) * dx * (Y1 ^ 2))) + ((((1179 : ℝ) / 2500000) * Y1 * dx) + (((1603 : ℝ) / 5000000) * X1 * Y1) + (((3233 : ℝ) / 5000000) * (X1 ^ 2) * (Y1 ^ 2)) + (((8609 : ℝ) / 12500000) * X1 * (Y1 ^ 2))) + ((((9569 : ℝ) / 50000) * dy * (X1 ^ 2)) + (((13879 : ℝ) / 25000000) * Y1 * (X1 ^ 3)) + (((14943 : ℝ) / 12500000) * Y1 * (X1 ^ 2)) + (((26679 : ℝ) / 25000000) * X1 * (Y1 ^ 3))) + ((((226619 : ℝ) / 12500000) * dx * (Y1 ^ 3)) + (((373491 : ℝ) / 2500000) * X1 * dy) + (((1743637 : ℝ) / 5000000) * (Y1 ^ 2) * (dx ^ 2)) + (((2528751 : ℝ) / 25000000) * Y1 * dy))) + (((((2953021 : ℝ) / 2500000) * (X1 ^ 2) * (dy ^ 2)) + (((3029343 : ℝ) / 12500000) * dy * (X1 ^ 3)) + (((18416027 : ℝ) / 12500000) * X1 * dx) + (((63 : ℝ) / 62500) * X1 * Y1 * dx)) + ((((561 : ℝ) / 500000) * X1 * Y1 * dy) + (((14281 : ℝ) / 312500) * Y1 * dx * dy) + (((36129 : ℝ) / 200000) * X1 * Y1 * (dx ^ 2)) + (((88687 : ℝ) / 12500000) * X1 * dx * (Y1 ^ 2))) + ((((140397 : ℝ) / 25000000) * Y1 * dx * (X1 ^ 2)) + (((2326959 : ℝ) / 5000000) * Y1 * dy * (dx ^ 2)) + (((2457931 : ℝ) / 6250000) * Y1 * dy * (X1 ^ 2)) + (((3533937 : ℝ) / 1562500) * dx * dy * (Y1 ^ 2))) + ((((3622381 : ℝ) / 3125000) * X1 * dy * (dx ^ 2)) + (((4972061 : ℝ) / 12500000) * X1 * dx * dy) + (((9536263 : ℝ) / 5000000) * dx * dy * (X1 ^ 2)) + (((13881023 : ℝ) / 12500000) * X1 * Y1 * (dy ^ 2)))) + ((((24842003 : ℝ) / 12500000) * X1 * dy * (Y1 ^ 2)) + (((31892313 : ℝ) / 25000000) * Y1 * dx * (dy ^ 2)) + (((34220811 : ℝ) / 25000000) * X1 * dx * (dy ^ 2)) + (((12619 : ℝ) / 12500000) * X1 * Y1 * dx * dy))) := by ring
  rw [hid]
  positivity

private theorem q11_nonneg {X2 Y1 dx dy : ℝ} (hX2 : 0 ≤ X2) (hY1 : 0 ≤ Y1)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) :
    0 ≤ ((((((1251 : ℝ) / 250) * (X2 ^ 2)) + (((1251 : ℝ) / 250) * (Y1 ^ 2)) + ((-(16 : ℝ)) * X2 * (Y1 ^ 2)) + ((-(16 : ℝ)) * Y1 * (X2 ^ 2))) + (((-(4 : ℝ)) * dx * (Y1 ^ 2)) + ((-(4 : ℝ)) * dy * (X2 ^ 2)) + ((2 : ℝ) * dx * (Y1 ^ 3)) + ((2 : ℝ) * dy * (X2 ^ 3))) + (((2 : ℝ) * (X2 ^ 2) * (dy ^ 2)) + ((2 : ℝ) * (Y1 ^ 2) * (dx ^ 2)) + ((4 : ℝ) * X2 * (Y1 ^ 3)) + ((4 : ℝ) * X2 * (dy ^ 2))) + (((4 : ℝ) * Y1 * (X2 ^ 3)) + ((4 : ℝ) * Y1 * (dx ^ 2)) + ((4 : ℝ) * dx * (dy ^ 2)) + ((4 : ℝ) * dy * (dx ^ 2)))) + ((((8 : ℝ) * (X2 ^ 2) * (Y1 ^ 2)) + (((251 : ℝ) / 250) * X2 * dy) + (((251 : ℝ) / 250) * Y1 * dx) + (((251 : ℝ) / 250) * dx * dy)) + ((((751 : ℝ) / 125) * X2 * Y1) + (((1251 : ℝ) / 250) * X2 * dx) + (((1251 : ℝ) / 250) * Y1 * dy) + ((-(12 : ℝ)) * X2 * Y1 * dx)) + (((-(12 : ℝ)) * X2 * Y1 * dy) + ((2 : ℝ) * X2 * Y1 * (dx ^ 2)) + ((2 : ℝ) * X2 * Y1 * (dy ^ 2)) + ((2 : ℝ) * X2 * dx * (dy ^ 2))) + (((2 : ℝ) * Y1 * dy * (dx ^ 2)) + ((2 : ℝ) * dx * dy * (X2 ^ 2)) + ((2 : ℝ) * dx * dy * (Y1 ^ 2)) + ((6 : ℝ) * X2 * dy * (Y1 ^ 2)))) + (((6 : ℝ) * Y1 * dx * (X2 ^ 2)) + ((8 : ℝ) * X2 * dx * (Y1 ^ 2)) + ((8 : ℝ) * Y1 * dy * (X2 ^ 2)) + ((8 : ℝ) * X2 * Y1 * dx * dy))) := by
  have hid : ((((((1251 : ℝ) / 250) * (X2 ^ 2)) + (((1251 : ℝ) / 250) * (Y1 ^ 2)) + ((-(16 : ℝ)) * X2 * (Y1 ^ 2)) + ((-(16 : ℝ)) * Y1 * (X2 ^ 2))) + (((-(4 : ℝ)) * dx * (Y1 ^ 2)) + ((-(4 : ℝ)) * dy * (X2 ^ 2)) + ((2 : ℝ) * dx * (Y1 ^ 3)) + ((2 : ℝ) * dy * (X2 ^ 3))) + (((2 : ℝ) * (X2 ^ 2) * (dy ^ 2)) + ((2 : ℝ) * (Y1 ^ 2) * (dx ^ 2)) + ((4 : ℝ) * X2 * (Y1 ^ 3)) + ((4 : ℝ) * X2 * (dy ^ 2))) + (((4 : ℝ) * Y1 * (X2 ^ 3)) + ((4 : ℝ) * Y1 * (dx ^ 2)) + ((4 : ℝ) * dx * (dy ^ 2)) + ((4 : ℝ) * dy * (dx ^ 2)))) + ((((8 : ℝ) * (X2 ^ 2) * (Y1 ^ 2)) + (((251 : ℝ) / 250) * X2 * dy) + (((251 : ℝ) / 250) * Y1 * dx) + (((251 : ℝ) / 250) * dx * dy)) + ((((751 : ℝ) / 125) * X2 * Y1) + (((1251 : ℝ) / 250) * X2 * dx) + (((1251 : ℝ) / 250) * Y1 * dy) + ((-(12 : ℝ)) * X2 * Y1 * dx)) + (((-(12 : ℝ)) * X2 * Y1 * dy) + ((2 : ℝ) * X2 * Y1 * (dx ^ 2)) + ((2 : ℝ) * X2 * Y1 * (dy ^ 2)) + ((2 : ℝ) * X2 * dx * (dy ^ 2))) + (((2 : ℝ) * Y1 * dy * (dx ^ 2)) + ((2 : ℝ) * dx * dy * (X2 ^ 2)) + ((2 : ℝ) * dx * dy * (Y1 ^ 2)) + ((6 : ℝ) * X2 * dy * (Y1 ^ 2)))) + (((6 : ℝ) * Y1 * dx * (X2 ^ 2)) + ((8 : ℝ) * X2 * dx * (Y1 ^ 2)) + ((8 : ℝ) * Y1 * dy * (X2 ^ 2)) + ((8 : ℝ) * X2 * Y1 * dx * dy))) = ((((((((-((9473 : ℝ) / 5000)) * X2) + (((9823 : ℝ) / 5000) * Y1) + ((-((69 : ℝ) / 1250)) * X2 * Y1) + ((-((23 : ℝ) / 625)) * Y1 * dx)) + (((16 : ℝ) / 625) * X2 * dy)) ^ 2) + (((((-((2951 : ℝ) / 2500)) * X2) + ((-((1327 : ℝ) / 1250)) * Y1) + (((1417 : ℝ) / 625) * X2 * Y1) + (((1623 : ℝ) / 1250) * Y1 * dx)) + (((2153 : ℝ) / 2500) * X2 * dy)) ^ 2) + (((((-((709 : ℝ) / 5000)) * X2) + ((-((319 : ℝ) / 2500)) * Y1) + ((-((1069 : ℝ) / 2500)) * Y1 * dx) + ((-((591 : ℝ) / 1000)) * X2 * dy)) + (((1679 : ℝ) / 5000) * X2 * Y1)) ^ 2) + (((((-((71 : ℝ) / 5000)) * X2) + ((-((21 : ℝ) / 1250)) * Y1) + ((-((579 : ℝ) / 5000)) * Y1 * dx) + (((17 : ℝ) / 1250) * X2 * Y1)) + (((493 : ℝ) / 5000) * X2 * dy)) ^ 2)) + (((((((3 : ℝ) / 1000) * X2) + (((3 : ℝ) / 1000) * Y1) + ((-((1 : ℝ) / 5000)) * Y1 * dx) + (((1 : ℝ) / 2500) * X2 * dy)) + (((3 : ℝ) / 1000) * X2 * Y1)) ^ 2) + (X2 * Y1 * (((-((1 : ℝ) / 1000)) + ((-((1 : ℝ) / 1000)) * X2) + ((-((1 : ℝ) / 1000)) * Y1)) ^ 2)) + (X2 * Y1 * ((((-((8237 : ℝ) / 2500)) + (((2009 : ℝ) / 1250) * Y1) + (((4601 : ℝ) / 5000) * dx) + (((5967 : ℝ) / 5000) * dy)) + (((8299 : ℝ) / 5000) * X2)) ^ 2)) + (X2 * Y1 * ((((-((929 : ℝ) / 5000)) + ((-((2113 : ℝ) / 5000)) * dy) + ((-((271 : ℝ) / 500)) * dx) + ((-((37 : ℝ) / 625)) * Y1)) + (((293 : ℝ) / 1000) * X2)) ^ 2))) + ((X2 * Y1 * ((((-((119 : ℝ) / 5000)) + ((-((219 : ℝ) / 5000)) * X2) + ((-((111 : ℝ) / 500)) * dy) + (((19 : ℝ) / 250) * Y1)) + (((373 : ℝ) / 2500) * dx)) ^ 2)) + (X2 * Y1 * (((((657 : ℝ) / 5000) + ((-((5931 : ℝ) / 5000)) * Y1) + ((-((76 : ℝ) / 625)) * dy) + (((672 : ℝ) / 625) * X2)) + (((1901 : ℝ) / 2500) * dx)) ^ 2)) + (X2 * dx * (((-((4329 : ℝ) / 2500)) + (((117 : ℝ) / 625) * dy) + (((2103 : ℝ) / 2500) * Y1)) ^ 2)) + (X2 * dx * ((((171 : ℝ) / 5000) + ((-((92 : ℝ) / 625)) * dy) + (((129 : ℝ) / 1250) * Y1)) ^ 2))) + ((X2 * dx * ((((477 : ℝ) / 2500) + (((691 : ℝ) / 2500) * dy) + (((1657 : ℝ) / 5000) * Y1)) ^ 2)) + (X2 * dy * (((-((4761 : ℝ) / 5000)) + (((1587 : ℝ) / 5000) * Y1) + (((2749 : ℝ) / 2500) * X2)) ^ 2)) + (X2 * dy * ((((7 : ℝ) / 500) + (((19 : ℝ) / 2500) * Y1) + (((49 : ℝ) / 5000) * X2)) ^ 2)) + (X2 * dy * ((((109 : ℝ) / 1000) + ((-((1261 : ℝ) / 2500)) * Y1) + (((6 : ℝ) / 25) * X2)) ^ 2)))) + (((Y1 * dx * (((-((1409 : ℝ) / 5000)) + ((-((1649 : ℝ) / 2500)) * X2) + (((2919 : ℝ) / 5000) * Y1)) ^ 2)) + (Y1 * dx * (((-((693 : ℝ) / 1000)) + (((797 : ℝ) / 1250) * Y1) + (((4303 : ℝ) / 5000) * X2)) ^ 2)) + (Y1 * dx * ((((97 : ℝ) / 5000) + (((3 : ℝ) / 625) * X2) + (((73 : ℝ) / 5000) * Y1)) ^ 2)) + (Y1 * dy * (((-((701 : ℝ) / 500)) + ((-((369 : ℝ) / 5000)) * dx) + (((3623 : ℝ) / 5000) * X2)) ^ 2))) + ((Y1 * dy * (((-((111 : ℝ) / 1000)) + ((-((939 : ℝ) / 5000)) * X2) + (((263 : ℝ) / 1000) * dx)) ^ 2)) + (Y1 * dy * ((((19 : ℝ) / 5000) + (((37 : ℝ) / 5000) * dx) + (((41 : ℝ) / 5000) * X2)) ^ 2)) + (dx * dy * (((-((3519 : ℝ) / 5000)) + ((-((561 : ℝ) / 5000)) * X2) + (((711 : ℝ) / 5000) * Y1)) ^ 2)) + (dx * dy * ((((123 : ℝ) / 5000) + ((-((237 : ℝ) / 2500)) * X2) + (((59 : ℝ) / 1250) * Y1)) ^ 2))) + (dx * dy * ((((257 : ℝ) / 5000) + (((1091 : ℝ) / 2500) * Y1) + (((1153 : ℝ) / 5000) * X2)) ^ 2)))) + ((((((259 : ℝ) / 312500) * (X2 ^ 2)) + (((9741 : ℝ) / 12500000) * (Y1 ^ 2)) + ((4 : ℝ) * X2 * (dy ^ 2)) + ((4 : ℝ) * Y1 * (dx ^ 2))) + (((4 : ℝ) * dx * (dy ^ 2)) + ((4 : ℝ) * dy * (dx ^ 2)) + (((4039 : ℝ) / 3125000) * X2 * Y1) + (((4323 : ℝ) / 6250000) * (X2 ^ 2) * (Y1 ^ 2))) + ((((6131 : ℝ) / 12500000) * Y1 * (X2 ^ 2)) + (((6513 : ℝ) / 12500000) * dx * (Y1 ^ 2)) + (((6951 : ℝ) / 12500000) * X2 * (Y1 ^ 3)) + (((7753 : ℝ) / 6250000) * Y1 * (X2 ^ 3))) + ((((11267 : ℝ) / 12500000) * X2 * (Y1 ^ 2)) + (((42491 : ℝ) / 6250000) * dy * (X2 ^ 2)) + (((1065477 : ℝ) / 12500000) * X2 * dy) + (((1456897 : ℝ) / 12500000) * (Y1 ^ 2) * (dx ^ 2)))) + (((((2219817 : ℝ) / 5000000) * Y1 * dx) + (((3665919 : ℝ) / 5000000) * dy * (X2 ^ 3)) + (((11233451 : ℝ) / 12500000) * (X2 ^ 2) * (dy ^ 2)) + (((12635461 : ℝ) / 25000000) * dx * dy)) + ((((15655383 : ℝ) / 12500000) * dx * (Y1 ^ 3)) + (((37825757 : ℝ) / 12500000) * Y1 * dy) + (((49199679 : ℝ) / 25000000) * X2 * dx) + (((54639 : ℝ) / 12500000) * Y1 * dx * dy)) + ((((62709 : ℝ) / 25000000) * X2 * dx * (Y1 ^ 2)) + (((81293 : ℝ) / 6250000) * X2 * Y1 * dy) + (((91559 : ℝ) / 25000000) * Y1 * dy * (X2 ^ 2)) + (((893179 : ℝ) / 12500000) * X2 * Y1 * dx)) + ((((2349569 : ℝ) / 6250000) * X2 * dx * dy) + (((4164189 : ℝ) / 12500000) * X2 * Y1 * (dy ^ 2)) + (((6474979 : ℝ) / 25000000) * X2 * Y1 * (dx ^ 2)) + (((9626649 : ℝ) / 5000000) * Y1 * dy * (dx ^ 2)))) + (((((11627357 : ℝ) / 25000000) * Y1 * dx * (X2 ^ 2)) + (((11668071 : ℝ) / 6250000) * X2 * dx * (dy ^ 2)) + (((24065597 : ℝ) / 12500000) * dx * dy * (X2 ^ 2)) + (((37598487 : ℝ) / 25000000) * X2 * dy * (Y1 ^ 2))) + ((((44677659 : ℝ) / 25000000) * dx * dy * (Y1 ^ 2)) + (((1919623 : ℝ) / 781250) * X2 * Y1 * dx * dy)))) := by ring
  rw [hid]
  positivity

theorem harmonic_arc_kernel_nonneg {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    0 ≤ harmonicVertexSurplus x₁ y₁ + harmonicVertexSurplus x₂ y₂ + (251 : ℝ) / 1000 -
        (1 - harmonicProb x₁ y₁) * harmonicProb x₂ y₂ +
        (1 - harmonicProb x₁ y₁) * max 0 (y₂ - y₁) +
        harmonicProb x₂ y₂ * max 0 (x₁ - x₂) := by
  by_cases hs₁ : x₁ + y₁ = 0
  · have hx₁0 : x₁ = 0 := by linarith
    have hy₁0 : y₁ = 0 := by linarith
    have hp₁ : harmonicProb x₁ y₁ = (1 : ℝ) / 2 := by simp [harmonicProb, hs₁]
    have hv₁ : harmonicVertexSurplus x₁ y₁ = (1 : ℝ) / 2 := by
      simp [harmonicVertexSurplus, hx₁0, hy₁0]
    have hv₂ := harmonicVertexSurplus_nonneg hx₂ hy₂
    obtain ⟨hp₂0, hp₂1⟩ := harmonicProb_bounds hx₂ hy₂
    have hm₁ : 0 ≤ max 0 (y₂ - y₁) := le_max_left 0 _
    have hm₂ : 0 ≤ max 0 (x₁ - x₂) := le_max_left 0 _
    have hprod : harmonicProb x₂ y₂ * max 0 (x₁ - x₂) ≥ 0 := mul_nonneg hp₂0 hm₂
    rw [hp₁, hv₁]
    linarith
  · by_cases hs₂ : x₂ + y₂ = 0
    · have hx₂0 : x₂ = 0 := by linarith
      have hy₂0 : y₂ = 0 := by linarith
      have hp₂ : harmonicProb x₂ y₂ = (1 : ℝ) / 2 := by simp [harmonicProb, hs₂]
      have hv₂ : harmonicVertexSurplus x₂ y₂ = (1 : ℝ) / 2 := by
        simp [harmonicVertexSurplus, hx₂0, hy₂0]
      have hv₁ := harmonicVertexSurplus_nonneg hx₁ hy₁
      obtain ⟨hp₁0, hp₁1⟩ := harmonicProb_bounds hx₁ hy₁
      have hq₁0 : 0 ≤ 1 - harmonicProb x₁ y₁ := by linarith
      have hm₁ : 0 ≤ max 0 (y₂ - y₁) := le_max_left 0 _
      have hm₂ : 0 ≤ max 0 (x₁ - x₂) := le_max_left 0 _
      have hprod : (1 - harmonicProb x₁ y₁) * max 0 (y₂ - y₁) ≥ 0 := mul_nonneg hq₁0 hm₁
      rw [hp₂, hv₂]
      linarith
    · have hs₁_pos : 0 < x₁ + y₁ := lt_of_le_of_ne (add_nonneg hx₁ hy₁) (Ne.symm hs₁)
      have hs₂_pos : 0 < x₂ + y₂ := lt_of_le_of_ne (add_nonneg hx₂ hy₂) (Ne.symm hs₂)
      have hp₁_eq : harmonicProb x₁ y₁ = y₁ / (x₁ + y₁) := by simp [harmonicProb, hs₁]
      have hp₂_eq : harmonicProb x₂ y₂ = y₂ / (x₂ + y₂) := by simp [harmonicProb, hs₂]
      have hden_pos : 0 < 4 * (x₁ + y₁) * (x₂ + y₂) := by positivity
      suffices hmul : 0 ≤ 4 * (x₁ + y₁) * (x₂ + y₂) *
          (harmonicVertexSurplus x₁ y₁ + harmonicVertexSurplus x₂ y₂ + (251 : ℝ) / 1000 -
            (1 - harmonicProb x₁ y₁) * harmonicProb x₂ y₂ +
            (1 - harmonicProb x₁ y₁) * max 0 (y₂ - y₁) +
            harmonicProb x₂ y₂ * max 0 (x₁ - x₂)) from
        nonneg_of_mul_nonneg_right hmul hden_pos
      rw [harmonicVertexSurplus_eq_squares hx₁ hy₁, harmonicVertexSurplus_eq_squares hx₂ hy₂,
        hp₁_eq, hp₂_eq]
      rcases le_total y₂ y₁ with hy_le | hy_ge <;> rcases le_total x₁ x₂ with hx_le | hx_ge
      · have hmy : max 0 (y₂ - y₁) = 0 := max_eq_left (by linarith)
        have hmx : max 0 (x₁ - x₂) = 0 := max_eq_left (by linarith)
        rw [hmy, hmx]
        let dx := x₂ - x₁
        let dy := y₁ - y₂
        have hdx : 0 ≤ dx := by dsimp [dx]; linarith
        have hdy : 0 ≤ dy := by dsimp [dy]; linarith
        have hq := q00_nonneg hx₁ hy₂ hdx hdy
        have hrew_y : y₁ = y₂ + dy := by dsimp [dy]; ring
        have hrew_x : x₂ = x₁ + dx := by dsimp [dx]; ring
        have hs1' : x₁ + (y₂ + dy) ≠ 0 := by rw [← hrew_y]; exact hs₁
        have hs2' : x₁ + dx + y₂ ≠ 0 := by rw [← hrew_x]; exact hs₂
        rw [hrew_y, hrew_x]
        convert hq using 1
        field_simp
        ring
      · have hmy : max 0 (y₂ - y₁) = 0 := max_eq_left (by linarith)
        have hmx : max 0 (x₁ - x₂) = x₁ - x₂ := max_eq_right (by linarith)
        rw [hmy, hmx]
        let dx := x₁ - x₂
        let dy := y₁ - y₂
        have hdx : 0 ≤ dx := by dsimp [dx]; linarith
        have hdy : 0 ≤ dy := by dsimp [dy]; linarith
        have hq := q10_nonneg hy₂ hx₂ hdy hdx
        have hrew_y : y₁ = y₂ + dy := by dsimp [dy]; ring
        have hrew_x : x₁ = x₂ + dx := by dsimp [dx]; ring
        have hs1' : x₂ + dx + (y₂ + dy) ≠ 0 := by rw [← hrew_x, ← hrew_y]; exact hs₁
        have hs2' : x₂ + y₂ ≠ 0 := hs₂
        rw [hrew_y, hrew_x]
        convert hq using 1
        field_simp
        ring
      · have hmy : max 0 (y₂ - y₁) = y₂ - y₁ := max_eq_right (by linarith)
        have hmx : max 0 (x₁ - x₂) = 0 := max_eq_left (by linarith)
        rw [hmy, hmx]
        let dx := x₂ - x₁
        let dy := y₂ - y₁
        have hdx : 0 ≤ dx := by dsimp [dx]; linarith
        have hdy : 0 ≤ dy := by dsimp [dy]; linarith
        have hq := q10_nonneg hx₁ hy₁ hdx hdy
        have hrew_y : y₂ = y₁ + dy := by dsimp [dy]; ring
        have hrew_x : x₂ = x₁ + dx := by dsimp [dx]; ring
        have hs1' : x₁ + y₁ ≠ 0 := hs₁
        have hs2' : x₁ + dx + (y₁ + dy) ≠ 0 := by rw [← hrew_x, ← hrew_y]; exact hs₂
        rw [hrew_y, hrew_x]
        convert hq using 1
        field_simp
        ring
      · have hmy : max 0 (y₂ - y₁) = y₂ - y₁ := max_eq_right (by linarith)
        have hmx : max 0 (x₁ - x₂) = x₁ - x₂ := max_eq_right (by linarith)
        rw [hmy, hmx]
        let dx := x₁ - x₂
        let dy := y₂ - y₁
        have hdx : 0 ≤ dx := by dsimp [dx]; linarith
        have hdy : 0 ≤ dy := by dsimp [dy]; linarith
        have hq := q11_nonneg hx₂ hy₁ hdx hdy
        have hrew_y : y₂ = y₁ + dy := by dsimp [dy]; ring
        have hrew_x : x₁ = x₂ + dx := by dsimp [dx]; ring
        have hs1' : x₂ + dx + y₁ ≠ 0 := by rw [← hrew_x]; exact hs₁
        have hs2' : x₂ + (y₁ + dy) ≠ 0 := by rw [← hrew_y]; exact hs₂
        rw [hrew_y, hrew_x]
        convert hq using 1
        field_simp
        ring

theorem harmonic_c_one_strict {g H : ℝ} (hg : (2063 : ℝ) / 437 ≤ g)
    (hH_sq : H ^ 2 ≤ g) :
    2500 * H < 2063 * (1 + g) := by
  have hrhs_pos : 0 < 2063 * (1 + g) := by linarith
  by_cases hH_neg : H ≤ 0
  · linarith
  · have hH_pos : 0 < H := lt_of_not_ge hH_neg
    have hdg : 0 ≤ g - (2063 : ℝ) / 437 := by linarith
    have hsq_lt : (2500 * H) ^ 2 < (2063 * (1 + g)) ^ 2 := by
      have h1 : (2500 * H) ^ 2 ≤ 6250000 * g := by nlinarith
      have hid : (2063 * (1 + g)) ^ 2 - 6250000 * g =
          4255969 * (g - (2063 : ℝ) / 437) ^ 2 +
          (18548595000 : ℝ) / 437 * (g - (2063 : ℝ) / 437) +
          (20965237500000 : ℝ) / 190969 := by ring
      have hgap : 0 < (2063 * (1 + g)) ^ 2 - 6250000 * g := by
        rw [hid]; positivity
      linarith
    nlinarith

end HarmonicArcKernel

end Digraph

end TruthMines.Results.CaccettaHaggkvistGirth
