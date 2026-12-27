module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.RealDensity
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.SieveWeight
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.Torsor

/-!
# Cusp Truncation, Unified Two-Chamber Reduction, and 2D Congruence Lattice Bounds

For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`), this module
unifies Chamber 1 (`ch = false`, `height2 z ≤ height2 z'`) and Chamber 2 (`ch = true`,
`height2 z' < height2 z`) into a single outer-to-inner torsor framework parameterized by `ch : Bool`
and establishes:

1. **`4`-to-`1` canonical sign reduction and exact divisibility (`card_primChamber_eq`)**:
   Dropping `IsCanon2` to `IsPrim2` multiplies each chamber count by `4`, and exact divisibility of
   `max (|det2 z z'| · height2 z) |rawX2 c z z'|` by `w1Nat c z z'` equates `(pairHeight c z z' : ℝ) ≤ B`
   with `chamberDenom ch c z_out z_in ≤ w1Nat c z_out z_in · B` with zero floor remainder.
2. **Symmetric archimedean slice and homogeneous `chamberDenom` bounds**:
   Both chambers satisfy `(det2 z_out η)² ≤ 2 · chamberDenom ch c z_out η`,
   `‖η‖_∞² · |f_c(z_out)| ≤ coeffBoundLb c · ‖z_out‖_∞ · chamberDenom ch c z_out η`, and
   `chamberKernelSlice ch c u ≤ C_slice · |f_c(u, 1)|^{-2/3} · (max |u| 1)^{1/3}`.
3. **Logarithmic and linear `nuCubic` summatory bounds (`sum_nuCubic_le`,
   `sum_nuCubic_div_interval_le`)** derived directly from the shifted-contour Perron theorems for
   `sieveWeight` via squarefree convolution dominance.
4. **1D `OrdConnected`-complement slice counting and Lagrange-Gauss 2D congruence lattice reduction**,
   bounding all small-height, cubic-cusp, and shaved `w₁`-boundary strips within
   `O_c(B (log B) log log B)`.
-/

open Finset Filter MeasureTheory Set
open scoped Classical Topology ENNReal ArithmeticFunction.Moebius

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Unified Two-Chamber Kernel, Homogeneous Inequalities, and `4`-to-`1` Reduction -/

/-- Unified bidegree-`(2, 2)` chamber height denominator on `ℝ² × ℝ²`, with `z` always denoting the
outer smaller vector and `η` the inner larger vector:
- `ch = false` (Chamber 1): `pairDenom c z η`
- `ch = true` (Chamber 2): `pairDenom c η z`. -/
def chamberDenom (ch : Bool) (c : CubicCoeffs) (z η : ℝ × ℝ) : ℝ :=
  match ch with
  | false => pairDenom c z η
  | true => pairDenom c η z

/-- Unified 2D fiber star body `{η ∈ ℝ² | chamberDenom ch c (u, 1) η ≤ R}`. -/
def chamberStar (ch : Bool) (c : CubicCoeffs) (u R : ℝ) : Set (ℝ × ℝ) :=
  {η : ℝ × ℝ | chamberDenom ch c (u, 1) η ≤ R}

/-- Unified 1D affine slice integral of `pairKernel`:
- `ch = false`: `∫ u', pairKernel c u u'`
- `ch = true`: `∫ u', pairKernel c u' u`. -/
def chamberKernelSlice (ch : Bool) (c : CubicCoeffs) (u : ℝ) : ℝ :=
  match ch with
  | false => ∫ u' : ℝ, pairKernel c u u'
  | true => ∫ u' : ℝ, pairKernel c u' u

lemma chamberDenom_nonneg (ch : Bool) (c : CubicCoeffs) (z η : ℝ × ℝ) :
    0 ≤ chamberDenom ch c z η := by
  cases ch <;> exact pairDenom_nonneg c _ _

lemma chamberKernelSlice_nonneg (ch : Bool) (c : CubicCoeffs) (u : ℝ) :
    0 ≤ chamberKernelSlice ch c u := by
  cases ch <;> exact integral_nonneg fun _ => pairKernel_nonneg c _ _

lemma chamberDenom_smul (ch : Bool) (c : CubicCoeffs) (r s : ℝ) (z η : ℝ × ℝ) :
    chamberDenom ch c (r * z.1, r * z.2) (s * η.1, s * η.2) =
      r ^ 2 * s ^ 2 * chamberDenom ch c z η := by
  cases ch
  · exact pairDenom_smul c r s z η
  · dsimp [chamberDenom]
    rw [pairDenom_smul c s r η z]
    ring

theorem volume_chamberStar (ch : Bool) (c : CubicCoeffs) {u R : ℝ}
    (hf : realCubic c u 1 ≠ 0) (hR : 0 ≤ R) :
    volume (chamberStar ch c u R) =
      ENNReal.ofReal (R * chamberKernelSlice ch c u) := by
  cases ch
  · exact volume_fiberStarOne c hf hR
  · exact volume_fiberStarTwo c hf hR

/-- Scaled 2D star-body volume for any outer vector `z = (z₀, z₁) ∈ ℝ²` with `z₁ ≠ 0`:
`volume {η : chamberDenom ch c z η ≤ R} = ENNReal.ofReal ((R / z₁²) * chamberKernelSlice ch c (z₀ / z₁))`. -/
theorem volume_chamberStar_vec (ch : Bool) (c : CubicCoeffs) {z : ℝ × ℝ} {R : ℝ}
    (hz2 : z.2 ≠ 0) (hf : realCubic c (z.1 / z.2) 1 ≠ 0) (hR : 0 ≤ R) :
    volume {η : ℝ × ℝ | chamberDenom ch c z η ≤ R} =
      ENNReal.ofReal ((R / z.2 ^ 2) * chamberKernelSlice ch c (z.1 / z.2)) := by
  have hz_eq : z = (z.2 * (z.1 / z.2), z.2 * 1) := by
    ext
    · dsimp; exact (mul_div_cancel₀ z.1 hz2).symm
    · dsimp; exact (mul_one z.2).symm
  have hz2_sq_pos : 0 < z.2 ^ 2 := sq_pos_of_ne_zero hz2
  have hset : {η : ℝ × ℝ | chamberDenom ch c z η ≤ R} =
      chamberStar ch c (z.1 / z.2) (R / z.2 ^ 2) := by
    ext η
    change chamberDenom ch c z η ≤ R ↔
      chamberDenom ch c (z.1 / z.2, 1) η ≤ R / z.2 ^ 2
    conv_lhs => rw [hz_eq, show η = (1 * η.1, 1 * η.2) by ext <;> simp]
    rw [chamberDenom_smul ch c z.2 1 (z.1 / z.2, 1) η, one_pow, mul_one,
      le_div_iff₀ hz2_sq_pos, mul_comm]
  rw [hset, volume_chamberStar ch c hf (div_nonneg hR hz2_sq_pos.le)]

theorem integral_chamberKernelSlice_eq_tauInfty (ch : Bool) {c : CubicCoeffs} (hc : NoRatRoot c) :
    (∫ u : ℝ, chamberKernelSlice ch c u) = tauInfty c := by
  cases ch
  · exact (integral_pairKernel_eq_tauInfty hc).2.1
  · exact (integral_pairKernel_eq_tauInfty hc).2.2

/-- Positive coefficient magnitude scale `1 + |a₁| + |a₂| + |a₃| ≥ 1` of `f_c`. -/
def coeffSum (c : CubicCoeffs) : ℝ :=
  1 + |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|

lemma one_le_coeffSum (c : CubicCoeffs) : 1 ≤ coeffSum c := by
  unfold coeffSum
  linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]

lemma coeffSum_pos (c : CubicCoeffs) : 0 < coeffSum c :=
  lt_of_lt_of_le zero_lt_one (one_le_coeffSum c)

lemma abs_realCubic_le (c : CubicCoeffs) (z : ℝ × ℝ) :
    |realCubic c z.1 z.2| ≤ coeffSum c * (max |z.1| |z.2|) ^ 3 := by
  set Z : ℝ := max |z.1| |z.2|
  have hZ0 : 0 ≤ Z := le_max_of_le_left (abs_nonneg _)
  have hz1 : |z.1| ≤ Z := le_max_left _ _
  have hz2 : |z.2| ≤ Z := le_max_right _ _
  have h1 : |z.1 ^ 3| ≤ Z ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 3
  have h2 : |(c.a1 : ℝ) * z.1 ^ 2 * z.2| ≤ |(c.a1 : ℝ)| * Z ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |z.1| ^ 2 * |z.2| ≤ Z ^ 2 * Z :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz1 2) hz2 (abs_nonneg _) (sq_nonneg Z)
      _ = Z ^ 3 := by ring
  have h3 : |(c.a2 : ℝ) * z.1 * z.2 ^ 2| ≤ |(c.a2 : ℝ)| * Z ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |z.1| * |z.2| ^ 2 ≤ Z * Z ^ 2 :=
          mul_le_mul hz1 (pow_le_pow_left₀ (abs_nonneg _) hz2 2) (by positivity) hZ0
      _ = Z ^ 3 := by ring
  have h4 : |(c.a3 : ℝ) * z.2 ^ 3| ≤ |(c.a3 : ℝ)| * Z ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz2 3) (abs_nonneg _)
  unfold realCubic coeffSum
  have htri1 := abs_add_le
    (z.1 ^ 3 + (c.a1 : ℝ) * z.1 ^ 2 * z.2 + (c.a2 : ℝ) * z.1 * z.2 ^ 2)
    ((c.a3 : ℝ) * z.2 ^ 3)
  have htri2 := abs_add_le
    (z.1 ^ 3 + (c.a1 : ℝ) * z.1 ^ 2 * z.2)
    ((c.a2 : ℝ) * z.1 * z.2 ^ 2)
  have htri3 := abs_add_le (z.1 ^ 3) ((c.a1 : ℝ) * z.1 ^ 2 * z.2)
  linarith

/-- Universal determinant-squared bound `(det2 z η)² ≤ 2 · chamberDenom ch c z η` valid in both
chambers without any height comparison between `z` and `η`. -/
theorem det_sq_le_two_chamberDenom (ch : Bool) (c : CubicCoeffs) (z η : ℝ × ℝ) :
    (η.1 * z.2 - η.2 * z.1) ^ 2 ≤ 2 * chamberDenom ch c z η := by
  have hcore : ∀ u v : ℝ × ℝ, (v.1 * u.2 - v.2 * u.1) ^ 2 ≤ 2 * pairDenom c u v := by
    intro u v
    set U : ℝ := max |u.1| |u.2|
    set V : ℝ := max |v.1| |v.2|
    have hdet_le : |v.1 * u.2 - v.2 * u.1| ≤ 2 * U * V := by
      have h1 : |v.1| * |u.2| ≤ V * U :=
        mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
          (le_max_of_le_left (abs_nonneg _))
      have h2 : |v.2| * |u.1| ≤ V * U :=
        mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _)
          (le_max_of_le_left (abs_nonneg _))
      have hsub := abs_sub (v.1 * u.2) (v.2 * u.1)
      rw [abs_mul, abs_mul] at hsub
      linarith
    have hpd_ge : |v.1 * u.2 - v.2 * u.1| * U * V ≤ pairDenom c u v := by
      unfold pairDenom
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (abs_nonneg _))
    calc (v.1 * u.2 - v.2 * u.1) ^ 2
        = |v.1 * u.2 - v.2 * u.1| * |v.1 * u.2 - v.2 * u.1| := by
          rw [← sq, sq_abs]
      _ ≤ |v.1 * u.2 - v.2 * u.1| * (2 * U * V) :=
          mul_le_mul_of_nonneg_left hdet_le (abs_nonneg _)
      _ = 2 * (|v.1 * u.2 - v.2 * u.1| * U * V) := by ring
      _ ≤ 2 * pairDenom c u v := mul_le_mul_of_nonneg_left hpd_ge zero_le_two
  cases ch
  · exact hcore z η
  · dsimp [chamberDenom]
    have hneg : (η.1 * z.2 - η.2 * z.1) ^ 2 = (z.1 * η.2 - z.2 * η.1) ^ 2 := by ring
    rw [hneg]
    exact hcore η z

/-- Coefficient constant `4 * (1 + 2 * coeffSum c)` for the homogeneous cubic lower bound on
`chamberDenom`. -/
def coeffBoundLb (c : CubicCoeffs) : ℝ :=
  4 * (1 + 2 * coeffSum c)

lemma coeffBoundLb_pos (c : CubicCoeffs) : 0 < coeffBoundLb c := by
  unfold coeffBoundLb
  linarith [coeffSum_pos c]

/-- **Universal Homogeneous Cubic Lower Bound**:
In both Chamber 1 and Chamber 2,
`(max |η.1| |η.2|)² · |f_c(z.1, z.2)| ≤ coeffBoundLb c · max |z.1| |z.2| · chamberDenom ch c z η`
for all `z, η ∈ ℝ²`. -/
theorem norm_sq_mul_cubic_le_chamberDenom (ch : Bool) (c : CubicCoeffs) (z η : ℝ × ℝ) :
    (max |η.1| |η.2|) ^ 2 * |realCubic c z.1 z.2| ≤
      coeffBoundLb c * max |z.1| |z.2| * chamberDenom ch c z η := by
  set Z : ℝ := max |z.1| |z.2|
  set H : ℝ := max |η.1| |η.2|
  have hZ0 : 0 ≤ Z := le_max_of_le_left (abs_nonneg _)
  have hH0 : 0 ≤ H := le_max_of_le_left (abs_nonneg _)
  have hz1 : |z.1| ≤ Z := le_max_left _ _
  have hz2 : |z.2| ≤ Z := le_max_right _ _
  have hη1 : |η.1| ≤ H := le_max_left _ _
  have hη2 : |η.2| ≤ H := le_max_right _ _
  have hcs1 : 1 ≤ coeffSum c := one_le_coeffSum c
  cases ch
  · -- Chamber 1: chamberDenom false c z η = pairDenom c z η
    dsimp [chamberDenom]
    set D : ℝ := η.1 * z.2 - η.2 * z.1
    set Q : ℝ := η.1 * z.1 ^ 2 +
      η.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2)
    set M : ℝ := max (|D| * Z) |Q|
    have hM_D : |D| * Z ≤ M := le_max_left _ _
    have hM_Q : |Q| ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM_Q
    have hpd_eq : pairDenom c z η = M * H := rfl
    have hid1 : η.2 * realCubic c z.1 z.2 = z.2 * Q - D * z.1 ^ 2 := by
      dsimp [D, Q]; unfold realCubic; ring
    have hid0 : η.1 * realCubic c z.1 z.2 =
        z.1 * Q + D * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2) := by
      dsimp [D, Q]; unfold realCubic; ring
    have hA_le : |(c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2| ≤
        coeffSum c * Z ^ 2 := by
      have t1 : |(c.a1 : ℝ) * z.1 ^ 2| ≤ |(c.a1 : ℝ)| * Z ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz1 2) (abs_nonneg _)
      have t2 : |(c.a2 : ℝ) * z.1 * z.2| ≤ |(c.a2 : ℝ)| * Z ^ 2 := by
        rw [abs_mul, abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |z.1| * |z.2| ≤ Z * Z := mul_le_mul hz1 hz2 (abs_nonneg _) hZ0
          _ = Z ^ 2 := (sq Z).symm
      have t3 : |(c.a3 : ℝ) * z.2 ^ 2| ≤ |(c.a3 : ℝ)| * Z ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz2 2) (abs_nonneg _)
      unfold coeffSum
      have s1 := abs_add_le ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2) ((c.a3 : ℝ) * z.2 ^ 2)
      have s2 := abs_add_le ((c.a1 : ℝ) * z.1 ^ 2) ((c.a2 : ℝ) * z.1 * z.2)
      nlinarith [sq_nonneg Z]
    have hH_fc : H * |realCubic c z.1 z.2| ≤ (1 + coeffSum c) * Z * M := by
      rcases max_choice |η.1| |η.2| with hmax | hmax
      · have hH_eq : H = |η.1| := hmax
        rw [hH_eq, ← abs_mul, hid0]
        calc |z.1 * Q + D * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2)|
            ≤ |z.1 * Q| + |D * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2)| :=
              abs_add_le _ _
          _ = |z.1| * |Q| + |D| * |(c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2| := by
              rw [abs_mul, abs_mul]
          _ ≤ Z * M + |D| * (coeffSum c * Z ^ 2) := by
              have p1 : |z.1| * |Q| ≤ Z * M := mul_le_mul hz1 hM_Q (abs_nonneg _) hZ0
              have p2 : |D| * |(c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2| ≤
                  |D| * (coeffSum c * Z ^ 2) := mul_le_mul_of_nonneg_left hA_le (abs_nonneg _)
              linarith
          _ = Z * M + coeffSum c * Z * (|D| * Z) := by ring
          _ ≤ Z * M + coeffSum c * Z * M := by
              have : coeffSum c * Z * (|D| * Z) ≤ coeffSum c * Z * M :=
                mul_le_mul_of_nonneg_left hM_D (by positivity)
              linarith
          _ = (1 + coeffSum c) * Z * M := by ring
      · have hH_eq : H = |η.2| := hmax
        rw [hH_eq, ← abs_mul, hid1]
        calc |z.2 * Q - D * z.1 ^ 2|
            ≤ |z.2 * Q| + |D * z.1 ^ 2| := abs_sub _ _
          _ = |z.2| * |Q| + |D| * |z.1| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
          _ ≤ Z * M + |D| * Z ^ 2 := by
              have p1 : |z.2| * |Q| ≤ Z * M := mul_le_mul hz2 hM_Q (abs_nonneg _) hZ0
              have p2 : |D| * |z.1| ^ 2 ≤ |D| * Z ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz1 2) (abs_nonneg _)
              linarith
          _ = Z * M + 1 * Z * (|D| * Z) := by ring
          _ ≤ Z * M + coeffSum c * Z * M := by
              have : 1 * Z * (|D| * Z) ≤ coeffSum c * Z * M := by
                calc 1 * Z * (|D| * Z) ≤ coeffSum c * Z * (|D| * Z) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcs1 hZ0) (by positivity)
                  _ ≤ coeffSum c * Z * M := mul_le_mul_of_nonneg_left hM_D (by positivity)
              linarith
          _ = (1 + coeffSum c) * Z * M := by ring
    rw [hpd_eq]
    unfold coeffBoundLb
    calc H ^ 2 * |realCubic c z.1 z.2|
        = H * (H * |realCubic c z.1 z.2|) := by ring
      _ ≤ H * ((1 + coeffSum c) * Z * M) := mul_le_mul_of_nonneg_left hH_fc hH0
      _ = (1 + coeffSum c) * Z * (M * H) := by ring
      _ ≤ 4 * (1 + 2 * coeffSum c) * Z * (M * H) := by
          have : 1 + coeffSum c ≤ 4 * (1 + 2 * coeffSum c) := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hZ0)
            (mul_nonneg hM0 hH0)
  · -- Chamber 2: chamberDenom true c z η = pairDenom c η z
    dsimp [chamberDenom]
    by_cases hZ_zero : Z = 0
    · have hz10 : z.1 = 0 := abs_eq_zero.mp (le_antisymm (hZ_zero ▸ hz1) (abs_nonneg _))
      have hz20 : z.2 = 0 := abs_eq_zero.mp (le_antisymm (hZ_zero ▸ hz2) (abs_nonneg _))
      have hfc0 : realCubic c z.1 z.2 = 0 := by unfold realCubic; simp [hz10, hz20]
      rw [hfc0, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (coeffBoundLb_pos c).le hZ0) (pairDenom_nonneg c η z)
    have hZ_pos : 0 < Z := lt_of_le_of_ne hZ0 (Ne.symm hZ_zero)
    set D : ℝ := z.1 * η.2 - z.2 * η.1
    set Q : ℝ := z.1 * η.1 ^ 2 +
      z.2 * ((c.a1 : ℝ) * η.1 ^ 2 + (c.a2 : ℝ) * η.1 * η.2 + (c.a3 : ℝ) * η.2 ^ 2)
    have hpd_D : |D| * H * Z ≤ pairDenom c η z := by
      unfold pairDenom
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hZ0
    have hpd_Q : |Q| * Z ≤ pairDenom c η z := by
      unfold pairDenom
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hZ0
    by_cases hD_big : Z * H / 2 ≤ |D|
    · have hfc_ub : |realCubic c z.1 z.2| ≤ coeffSum c * Z ^ 3 := abs_realCubic_le c z
      have hpd_lb : Z ^ 2 * H ^ 2 / 2 ≤ pairDenom c η z := by
        calc Z ^ 2 * H ^ 2 / 2 = (Z * H / 2) * H * Z := by ring
          _ ≤ |D| * H * Z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_big hH0) hZ0
          _ ≤ pairDenom c η z := hpd_D
      unfold coeffBoundLb
      calc H ^ 2 * |realCubic c z.1 z.2|
          ≤ H ^ 2 * (coeffSum c * Z ^ 3) := mul_le_mul_of_nonneg_left hfc_ub (sq_nonneg H)
        _ = 2 * coeffSum c * Z * (Z ^ 2 * H ^ 2 / 2) := by ring
        _ ≤ 2 * coeffSum c * Z * pairDenom c η z :=
            mul_le_mul_of_nonneg_left hpd_lb (by positivity)
        _ ≤ 4 * (1 + 2 * coeffSum c) * Z * pairDenom c η z := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hZ0)
              (pairDenom_nonneg c η z)
    · push Not at hD_big
      have hid1 : z.2 ^ 2 * Q - η.2 ^ 2 * realCubic c z.1 z.2 =
          D * (-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 - (c.a1 : ℝ) * z.1 * z.2 * η.2 -
            (c.a1 : ℝ) * z.2 ^ 2 * η.1 - (c.a2 : ℝ) * z.2 ^ 2 * η.2) := by
        dsimp [D, Q]; unfold realCubic; ring
      have hid0 : z.1 ^ 2 * Q - η.1 ^ 2 * realCubic c z.1 z.2 =
          D * ((c.a2 : ℝ) * z.1 * z.2 * η.1 + (c.a3 : ℝ) * z.2 ^ 2 * η.1 +
            (c.a3 : ℝ) * z.1 * z.2 * η.2) := by
        dsimp [D, Q]; unfold realCubic; ring
      have hmon_le : ∀ (u₁ u₂ v₁ : ℝ), |u₁| ≤ Z → |u₂| ≤ Z → |v₁| ≤ H →
          |u₁ * u₂ * v₁| ≤ Z ^ 2 * H := by
        intro u₁ u₂ v₁ hu1 hu2 hv1
        rw [abs_mul, abs_mul]
        calc |u₁| * |u₂| * |v₁| ≤ (Z * Z) * H :=
              mul_le_mul (mul_le_mul hu1 hu2 (abs_nonneg _) hZ0) hv1 (abs_nonneg _)
                (mul_nonneg hZ0 hZ0)
          _ = Z ^ 2 * H := by ring
      rcases max_choice |z.1| |z.2| with hZ_c | hZ_c
      · -- |z.1| = Z
        have hz1_eq : |z.1| = Z := hZ_c.symm
        have hη1_half : H / 2 ≤ |η.1| := by
          have htri : |z.1 * η.2| ≤ |z.2 * η.1| + |D| := by
            have : z.1 * η.2 = z.2 * η.1 + D := by dsimp [D]; ring
            rw [this]; exact abs_add_le _ _
          rw [abs_mul, abs_mul, hz1_eq] at htri
          have h2 : |z.2| * |η.1| ≤ Z * |η.1| := mul_le_mul_of_nonneg_right hz2 (abs_nonneg _)
          have hη2_le : Z * |η.2| < Z * |η.1| + Z * H / 2 := by linarith
          have hη2_lt : |η.2| ≤ |η.1| + H / 2 := by
            have : Z * (|η.2| - |η.1| - H / 2) < 0 := by linarith
            nlinarith
          rcases max_choice |η.1| |η.2| with hHc | hHc
          · have : H = |η.1| := hHc; linarith
          · have : H = |η.2| := hHc; linarith
        have hη1_sq : H ^ 2 / 4 ≤ η.1 ^ 2 := by
          rw [← sq_abs η.1]; nlinarith
        have hP0_le : |(c.a2 : ℝ) * z.1 * z.2 * η.1 + (c.a3 : ℝ) * z.2 ^ 2 * η.1 +
            (c.a3 : ℝ) * z.1 * z.2 * η.2| ≤ 2 * coeffSum c * Z ^ 2 * H := by
          have b1 : |(c.a2 : ℝ) * z.1 * z.2 * η.1| ≤ |(c.a2 : ℝ)| * (Z ^ 2 * H) := by
            rw [show (c.a2 : ℝ) * z.1 * z.2 * η.1 = (c.a2 : ℝ) * (z.1 * z.2 * η.1) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmon_le z.1 z.2 η.1 hz1 hz2 hη1) (abs_nonneg _)
          have b2 : |(c.a3 : ℝ) * z.2 ^ 2 * η.1| ≤ |(c.a3 : ℝ)| * (Z ^ 2 * H) := by
            rw [show (c.a3 : ℝ) * z.2 ^ 2 * η.1 = (c.a3 : ℝ) * (z.2 * z.2 * η.1) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmon_le z.2 z.2 η.1 hz2 hz2 hη1) (abs_nonneg _)
          have b3 : |(c.a3 : ℝ) * z.1 * z.2 * η.2| ≤ |(c.a3 : ℝ)| * (Z ^ 2 * H) := by
            rw [show (c.a3 : ℝ) * z.1 * z.2 * η.2 = (c.a3 : ℝ) * (z.1 * z.2 * η.2) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmon_le z.1 z.2 η.2 hz1 hz2 hη2) (abs_nonneg _)
          have s1 := abs_add_le ((c.a2 : ℝ) * z.1 * z.2 * η.1 + (c.a3 : ℝ) * z.2 ^ 2 * η.1)
            ((c.a3 : ℝ) * z.1 * z.2 * η.2)
          have s2 := abs_add_le ((c.a2 : ℝ) * z.1 * z.2 * η.1) ((c.a3 : ℝ) * z.2 ^ 2 * η.1)
          have hcoeff : |(c.a2 : ℝ)| + 2 * |(c.a3 : ℝ)| ≤ 2 * coeffSum c := by
            unfold coeffSum; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ)]
          have hmulW := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg Z) hH0)
          linarith
        have hstep : η.1 ^ 2 * |realCubic c z.1 z.2| ≤
            (1 + 2 * coeffSum c) * Z * pairDenom c η z := by
          have heq : η.1 ^ 2 * realCubic c z.1 z.2 =
              z.1 ^ 2 * Q - D * ((c.a2 : ℝ) * z.1 * z.2 * η.1 + (c.a3 : ℝ) * z.2 ^ 2 * η.1 +
                (c.a3 : ℝ) * z.1 * z.2 * η.2) := by linarith [hid0]
          calc η.1 ^ 2 * |realCubic c z.1 z.2|
              = |η.1 ^ 2 * realCubic c z.1 z.2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg η.1)]
            _ ≤ |z.1 ^ 2 * Q| + |D * ((c.a2 : ℝ) * z.1 * z.2 * η.1 + (c.a3 : ℝ) * z.2 ^ 2 * η.1 +
                  (c.a3 : ℝ) * z.1 * z.2 * η.2)| := by rw [heq]; exact abs_sub _ _
            _ = z.1 ^ 2 * |Q| + |D| * |(c.a2 : ℝ) * z.1 * z.2 * η.1 + (c.a3 : ℝ) * z.2 ^ 2 * η.1 +
                  (c.a3 : ℝ) * z.1 * z.2 * η.2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg z.1), abs_mul]
            _ ≤ Z ^ 2 * |Q| + |D| * (2 * coeffSum c * Z ^ 2 * H) := by
                have hz1_sq : z.1 ^ 2 = Z ^ 2 := by rw [← sq_abs z.1, hz1_eq]
                rw [hz1_sq]
                linarith [mul_le_mul_of_nonneg_left hP0_le (abs_nonneg D)]
            _ = Z * (|Q| * Z) + 2 * coeffSum c * Z * (|D| * H * Z) := by ring
            _ ≤ Z * pairDenom c η z + 2 * coeffSum c * Z * pairDenom c η z := by
                linarith [mul_le_mul_of_nonneg_left hpd_Q hZ0,
                  mul_le_mul_of_nonneg_left hpd_D (by positivity : 0 ≤ 2 * coeffSum c * Z)]
            _ = (1 + 2 * coeffSum c) * Z * pairDenom c η z := by ring
        unfold coeffBoundLb
        have hmul4 := mul_le_mul_of_nonneg_right hη1_sq (abs_nonneg (realCubic c z.1 z.2))
        linarith
      · -- |z.2| = Z
        have hz2_eq : |z.2| = Z := hZ_c.symm
        have hη2_half : H / 2 ≤ |η.2| := by
          have htri : |z.2 * η.1| ≤ |z.1 * η.2| + |D| := by
            have : z.2 * η.1 = z.1 * η.2 - D := by dsimp [D]; ring
            rw [this]; exact abs_sub _ _
          rw [abs_mul, abs_mul, hz2_eq] at htri
          have h2 : |z.1| * |η.2| ≤ Z * |η.2| := mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
          have hη1_lt : |η.1| ≤ |η.2| + H / 2 := by
            have : Z * (|η.1| - |η.2| - H / 2) < 0 := by linarith
            nlinarith
          rcases max_choice |η.1| |η.2| with hHc | hHc
          · have : H = |η.1| := hHc; linarith
          · have : H = |η.2| := hHc; linarith
        have hη2_sq : H ^ 2 / 4 ≤ η.2 ^ 2 := by
          rw [← sq_abs η.2]; nlinarith
        have hP1_le : |-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 - (c.a1 : ℝ) * z.1 * z.2 * η.2 -
            (c.a1 : ℝ) * z.2 ^ 2 * η.1 - (c.a2 : ℝ) * z.2 ^ 2 * η.2| ≤
            2 * coeffSum c * Z ^ 2 * H := by
          have b1 : |-z.1 ^ 2 * η.2| ≤ Z ^ 2 * H := by
            rw [show -z.1 ^ 2 * η.2 = -(z.1 * z.1 * η.2) by ring, abs_neg]
            exact hmon_le z.1 z.1 η.2 hz1 hz1 hη2
          have b2 : |z.1 * z.2 * η.1| ≤ Z ^ 2 * H := hmon_le z.1 z.2 η.1 hz1 hz2 hη1
          have b3 : |(c.a1 : ℝ) * z.1 * z.2 * η.2| ≤ |(c.a1 : ℝ)| * (Z ^ 2 * H) := by
            rw [show (c.a1 : ℝ) * z.1 * z.2 * η.2 = (c.a1 : ℝ) * (z.1 * z.2 * η.2) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmon_le z.1 z.2 η.2 hz1 hz2 hη2) (abs_nonneg _)
          have b4 : |(c.a1 : ℝ) * z.2 ^ 2 * η.1| ≤ |(c.a1 : ℝ)| * (Z ^ 2 * H) := by
            rw [show (c.a1 : ℝ) * z.2 ^ 2 * η.1 = (c.a1 : ℝ) * (z.2 * z.2 * η.1) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmon_le z.2 z.2 η.1 hz2 hz2 hη1) (abs_nonneg _)
          have b5 : |(c.a2 : ℝ) * z.2 ^ 2 * η.2| ≤ |(c.a2 : ℝ)| * (Z ^ 2 * H) := by
            rw [show (c.a2 : ℝ) * z.2 ^ 2 * η.2 = (c.a2 : ℝ) * (z.2 * z.2 * η.2) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (hmon_le z.2 z.2 η.2 hz2 hz2 hη2) (abs_nonneg _)
          have s1 := abs_sub (-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 - (c.a1 : ℝ) * z.1 * z.2 * η.2 -
            (c.a1 : ℝ) * z.2 ^ 2 * η.1) ((c.a2 : ℝ) * z.2 ^ 2 * η.2)
          have s2 := abs_sub (-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 - (c.a1 : ℝ) * z.1 * z.2 * η.2)
            ((c.a1 : ℝ) * z.2 ^ 2 * η.1)
          have s3 := abs_sub (-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1) ((c.a1 : ℝ) * z.1 * z.2 * η.2)
          have s4 := abs_sub (-z.1 ^ 2 * η.2) (z.1 * z.2 * η.1)
          have hcoeff : 2 + 2 * |(c.a1 : ℝ)| + |(c.a2 : ℝ)| ≤ 2 * coeffSum c := by
            unfold coeffSum; linarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
          have hmulW := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg Z) hH0)
          linarith
        have hstep : η.2 ^ 2 * |realCubic c z.1 z.2| ≤
            (1 + 2 * coeffSum c) * Z * pairDenom c η z := by
          have heq : η.2 ^ 2 * realCubic c z.1 z.2 =
              z.2 ^ 2 * Q - D * (-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 -
                (c.a1 : ℝ) * z.1 * z.2 * η.2 - (c.a1 : ℝ) * z.2 ^ 2 * η.1 -
                (c.a2 : ℝ) * z.2 ^ 2 * η.2) := by linarith [hid1]
          calc η.2 ^ 2 * |realCubic c z.1 z.2|
              = |η.2 ^ 2 * realCubic c z.1 z.2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg η.2)]
            _ ≤ |z.2 ^ 2 * Q| + |D * (-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 -
                  (c.a1 : ℝ) * z.1 * z.2 * η.2 - (c.a1 : ℝ) * z.2 ^ 2 * η.1 -
                  (c.a2 : ℝ) * z.2 ^ 2 * η.2)| := by rw [heq]; exact abs_sub _ _
            _ = z.2 ^ 2 * |Q| + |D| * |-z.1 ^ 2 * η.2 - z.1 * z.2 * η.1 -
                  (c.a1 : ℝ) * z.1 * z.2 * η.2 - (c.a1 : ℝ) * z.2 ^ 2 * η.1 -
                  (c.a2 : ℝ) * z.2 ^ 2 * η.2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg z.2), abs_mul]
            _ ≤ Z ^ 2 * |Q| + |D| * (2 * coeffSum c * Z ^ 2 * H) := by
                have hz2_sq : z.2 ^ 2 = Z ^ 2 := by rw [← sq_abs z.2, hz2_eq]
                have hq1 : z.2 ^ 2 * |Q| = Z ^ 2 * |Q| := by rw [hz2_sq]
                linarith [hq1, mul_le_mul_of_nonneg_left hP1_le (abs_nonneg D)]
            _ = Z * (|Q| * Z) + 2 * coeffSum c * Z * (|D| * H * Z) := by ring
            _ ≤ Z * pairDenom c η z + 2 * coeffSum c * Z * pairDenom c η z := by
                linarith [mul_le_mul_of_nonneg_left hpd_Q hZ0,
                  mul_le_mul_of_nonneg_left hpd_D (by positivity : 0 ≤ 2 * coeffSum c * Z)]
            _ = (1 + 2 * coeffSum c) * Z * pairDenom c η z := by ring
        unfold coeffBoundLb
        have hmul4 := mul_le_mul_of_nonneg_right hη2_sq (abs_nonneg (realCubic c z.1 z.2))
        linarith

private lemma chamberDenom_affine_lower_bound (ch : Bool) (c : CubicCoeffs) (u u' : ℝ) :
    let U := max |u| 1
    let U' := max |u'| 1
    (|realCubic c u 1| / (coeffBoundLb c * U) + |u' - u| * U) * U' ≤
      2 * chamberDenom ch c (u, 1) (u', 1) := by
  intro U U'
  have hU1 : 1 ≤ U := le_max_right _ _
  have hU'1 : 1 ≤ U' := le_max_right _ _
  have hU_eq : max |u| |(1 : ℝ)| = U := by simp [U]
  have hU'_eq : max |u'| |(1 : ℝ)| = U' := by simp [U']
  have h1 : (|realCubic c u 1| / (coeffBoundLb c * U)) * U' ≤
      chamberDenom ch c (u, 1) (u', 1) := by
    have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (u, 1) (u', 1)
    rw [hU_eq, hU'_eq] at hcub
    have hclb : 0 < coeffBoundLb c := coeffBoundLb_pos c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc |realCubic c u 1| * U'
        ≤ |realCubic c u 1| * U' ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          nlinarith
      _ = U' ^ 2 * |realCubic c u 1| := mul_comm _ _
      _ ≤ coeffBoundLb c * U * chamberDenom ch c (u, 1) (u', 1) := hcub
      _ = chamberDenom ch c (u, 1) (u', 1) * (coeffBoundLb c * U) := by ring
  have h2 : (|u' - u| * U) * U' ≤ chamberDenom ch c (u, 1) (u', 1) := by
    cases ch
    · dsimp [chamberDenom]
      unfold pairDenom
      rw [hU_eq, hU'_eq, show u' * 1 - 1 * u = u' - u by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · dsimp [chamberDenom]
      unfold pairDenom
      rw [hU_eq, hU'_eq, show u * 1 - 1 * u' = -(u' - u) by ring, abs_neg]
      calc (|u' - u| * U) * U' = (|u' - u| * U') * U := by ring
        _ ≤ max (|u' - u| * U')
              |u * u' ^ 2 + 1 * ((c.a1 : ℝ) * u' ^ 2 + (c.a2 : ℝ) * u' * 1 + (c.a3 : ℝ) * 1 ^ 2)| * U :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  linarith

private lemma integrable_max_abs_one_rpow_neg_ct {p : ℝ} (hp : p < -1) :
    Integrable (fun t : ℝ => (max |t| 1) ^ p) := by
  have hcont : Continuous (fun t : ℝ => (max |t| 1) ^ p) := by
    refine Continuous.rpow_const (continuous_abs.max continuous_const) (fun t => Or.inl ?_)
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hIcc : IntegrableOn (fun t : ℝ => (max |t| 1) ^ p) (Icc (-1) 1) :=
    hcont.integrableOn_Icc
  have hIoi : IntegrableOn (fun t : ℝ => (max |t| 1) ^ p) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := ht
    rw [abs_of_pos (by linarith), max_eq_left ht1.le]
  have hIio : IntegrableOn (fun t : ℝ => (max |t| 1) ^ p) (Iio (-1)) := by
    have hneg : IntegrableOn (fun t : ℝ => ((-t) ^ p)) (Iio (-1)) := by
      have himg : (- ·) '' (Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← himg]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
        (fun t : ℝ => (-t) ^ p)).mpr ?_
      simpa using integrableOn_Ioi_rpow_of_lt hp zero_lt_one
    refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iio
    have ht1 : t < -1 := ht
    rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
  have huniv : (Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 : Set ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

/-- Unified upper bound on `chamberKernelSlice ch c u` in both chambers (`ch = false` and `ch = true`):
`chamberKernelSlice ch c u ≤ C_slice * |realCubic c u 1| ^ (-2 / 3) * (max |u| 1) ^ (1 / 3)`
whenever `f_c(u, 1) ≠ 0`, and `chamberKernelSlice ch c u ≤ C_slice * |u| ^ (-5 / 3)` for
`|u| > 2 * coeffSum c`. -/
theorem exists_chamberKernelSlice_le (c : CubicCoeffs) :
    ∃ C_slice : ℝ, 0 < C_slice ∧
      (∀ (ch : Bool) {u : ℝ}, realCubic c u 1 ≠ 0 →
        chamberKernelSlice ch c u ≤
          C_slice * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ)) ∧
      (∀ (ch : Bool) {u : ℝ}, 2 * coeffSum c < |u| →
        chamberKernelSlice ch c u ≤ C_slice * |u| ^ (-5 / 3 : ℝ)) := by
  let C₀ : ℝ := 80 * (coeffBoundLb c) ^ (2 / 3 : ℝ)
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (coeffBoundLb_pos c) _)
  let C_slice : ℝ := 2 * C₀
  have hCs_pos : 0 < C_slice := by dsimp [C_slice]; linarith
  have hmain : ∀ (ch : Bool) {u : ℝ}, realCubic c u 1 ≠ 0 →
      chamberKernelSlice ch c u ≤
        C₀ * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ) := by
    intro ch u hf
    set U : ℝ := max |u| 1
    have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hU1 : 1 ≤ U := le_max_right _ _
    set α : ℝ := |realCubic c u 1| / (coeffBoundLb c * U)
    have hα_pos : 0 < α := div_pos (abs_pos.mpr hf) (mul_pos (coeffBoundLb_pos c) hU_pos)
    set β : ℝ := α / U
    have hβ_pos : 0 < β := div_pos hα_pos hU_pos
    let k_ch (u' : ℝ) : ℝ := (chamberDenom ch c (u, 1) (u', 1))⁻¹
    have hk_eq : chamberKernelSlice ch c u = ∫ u' : ℝ, k_ch u' := by
      cases ch <;> rfl
    set Φ : ℝ → ℝ := fun u' =>
      2 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) *
        (max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ) +
          (max |u'| 1) ^ (-4 / 3 : ℝ) +
          (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u')
    have hpt : ∀ u' : ℝ, k_ch u' ≤ Φ u' := by
      intro u'
      set U' : ℝ := max |u'| 1
      have hU'1 : 1 ≤ U' := le_max_right _ _
      have hlb := chamberDenom_affine_lower_bound ch c u u'
      change (α + |u' - u| * U) * U' ≤ 2 * chamberDenom ch c (u, 1) (u', 1) at hlb
      have hS_pos : 0 < (α + |u' - u| * U) * U' := by positivity
      have hD_pos : 0 < chamberDenom ch c (u, 1) (u', 1) := by linarith
      have hk1 : k_ch u' ≤ 2 * ((α + |u' - u| * U) * U')⁻¹ := by
        dsimp [k_ch]
        rw [← div_eq_mul_inv, le_div_iff₀ hS_pos]
        calc (chamberDenom ch c (u, 1) (u', 1))⁻¹ * ((α + |u' - u| * U) * U')
            ≤ (chamberDenom ch c (u, 1) (u', 1))⁻¹ * (2 * chamberDenom ch c (u, 1) (u', 1)) :=
              mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hD_pos.le)
          _ = 2 := by field_simp [hD_pos.ne']
      have hsplit : α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) * (β + |u' - u|) ^ (1 / 3 : ℝ) ≤
          α + |u' - u| * U := by
        have heq1 : α + |u' - u| * U =
            (α + |u' - u| * U) ^ (2 / 3 : ℝ) * (α + |u' - u| * U) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hge1 : α ^ (2 / 3 : ℝ) ≤ (α + |u' - u| * U) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hα_pos.le
            (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hU_pos.le)) (by norm_num)
        have heq2 : (α + |u' - u| * U) ^ (1 / 3 : ℝ) =
            U ^ (1 / 3 : ℝ) * (β + |u' - u|) ^ (1 / 3 : ℝ) := by
          rw [← Real.mul_rpow hU_pos.le (by positivity)]
          congr 1; dsimp [β]; field_simp [hU_pos.ne']
        rw [heq1, heq2]
        calc α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) * (β + |u' - u|) ^ (1 / 3 : ℝ)
            = α ^ (2 / 3 : ℝ) * (U ^ (1 / 3 : ℝ) * (β + |u' - u|) ^ (1 / 3 : ℝ)) := by ring
          _ ≤ (α + |u' - u| * U) ^ (2 / 3 : ℝ) * (U ^ (1 / 3 : ℝ) * (β + |u' - u|) ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hge1 (by positivity)
      have hk2 : k_ch u' ≤
          2 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) *
            ((β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹) := by
        have hnn_div : 0 ≤ β + |u' - u| := by positivity
        have hprod_pos : 0 < α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) *
            (β + |u' - u|) ^ (1 / 3 : ℝ) * U' := by positivity
        have hinv_le := inv_anti₀ hprod_pos (mul_le_mul_of_nonneg_right hsplit (by positivity))
        refine hk1.trans ((mul_le_mul_of_nonneg_left hinv_le zero_le_two).trans ?_)
        rw [mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hα_pos.le, ← Real.rpow_neg hU_pos.le,
          ← Real.rpow_neg hnn_div]
        norm_num; ring_nf; exact le_rfl
      refine hk2.trans ?_
      dsimp only [Φ]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hα_pos.le _))
          (Real.rpow_nonneg hU_pos.le _))
      by_cases hmem : u' ∈ Icc (u - 1) (u + 1)
      · rw [indicator_of_mem hmem]
        have hU'inv : U'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU'1
        have h1 : (β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹ ≤ (β + |u' - u|) ^ (-1 / 3 : ℝ) := by
          calc (β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹
              ≤ (β + |u' - u|) ^ (-1 / 3 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hU'inv
                  (Real.rpow_nonneg (add_nonneg hβ_pos.le (abs_nonneg _)) _)
            _ = (β + |u' - u|) ^ (-1 / 3 : ℝ) := mul_one _
        have hnn1 : 0 ≤ max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ) :=
          Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
        have hnn2 : 0 ≤ U' ^ (-4 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
        dsimp only [U'] at hnn2; linarith
      · rw [indicator_of_notMem hmem, add_zero]
        have hgt1 : 1 < |u' - u| := by
          rw [Set.mem_Icc, not_and_or] at hmem
          rcases hmem with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hge1 : 1 ≤ β + |u' - u| := by linarith
        rw [max_eq_left hge1]
        have hx_pos : 0 < β + |u' - u| := by positivity
        have hy_pos : 0 < U' := by positivity
        rcases le_total (β + |u' - u|) U' with hxy | hyx
        · have hinv : U'⁻¹ ≤ (β + |u' - u|)⁻¹ := inv_anti₀ hx_pos hxy
          have hle : (β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹ ≤ (β + |u' - u|) ^ (-4 / 3 : ℝ) := by
            calc (β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹
                ≤ (β + |u' - u|) ^ (-1 / 3 : ℝ) * (β + |u' - u|)⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hx_pos.le _)
              _ = (β + |u' - u|) ^ (-1 / 3 : ℝ) * (β + |u' - u|) ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one]
              _ = (β + |u' - u|) ^ (-4 / 3 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
          linarith [Real.rpow_nonneg hy_pos.le (-4 / 3 : ℝ)]
        · have hrp : (β + |u' - u|) ^ (-1 / 3 : ℝ) ≤ U' ^ (-1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hy_pos hyx (by norm_num)
          have hle : (β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹ ≤ U' ^ (-4 / 3 : ℝ) := by
            calc (β + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹
                ≤ U' ^ (-1 / 3 : ℝ) * U'⁻¹ := mul_le_mul_of_nonneg_right hrp (by positivity)
              _ = U' ^ (-1 / 3 : ℝ) * U' ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
              _ = U' ^ (-4 / 3 : ℝ) := by rw [← Real.rpow_add hy_pos]; norm_num
          linarith [Real.rpow_nonneg hx_pos.le (-4 / 3 : ℝ)]
    have hint_max0 := integrable_max_abs_one_rpow_neg_ct (by norm_num : (-4 / 3 : ℝ) < -1)
    have hint_t1 : Integrable (fun u' : ℝ => max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ)) := by
      have hsh : Integrable (fun u' : ℝ => (max |u' - u| 1) ^ (-4 / 3 : ℝ)) :=
        hint_max0.comp_sub_right u
      refine hsh.mono'
        ((Continuous.rpow_const
          ((continuous_const.add (continuous_id.sub continuous_const).abs).max continuous_const)
          (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u' => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)]
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (max_le_max (by linarith) le_rfl) (by norm_num)
    have hint_t3 : Integrable
        ((Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (Continuous.rpow_const (continuous_const.add (continuous_id.sub continuous_const).abs)
          (fun _ => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hβ_pos (abs_nonneg _))))).integrableOn_Icc
    have hint_Φ : Integrable Φ := by
      have hΦ_eq : Φ = fun u' => (2 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) *
          ((max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ) + (max |u'| 1) ^ (-4 / 3 : ℝ)) +
            (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u') := rfl
      rw [hΦ_eq]
      exact ((hint_t1.add hint_max0).add hint_t3).const_mul _
    have hint_k : Integrable k_ch := by
      have hmeas : AEStronglyMeasurable k_ch volume := by
        dsimp [k_ch]; cases ch <;>
          exact (show Continuous _ by unfold chamberDenom pairDenom; fun_prop).measurable.inv.aestronglyMeasurable
      exact hint_Φ.mono' hmeas (Filter.Eventually.of_forall fun u' => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (chamberDenom_nonneg ch c _ _))]; exact hpt u')
    have hI0 : (∫ t : ℝ, (max |t| 1) ^ (-4 / 3 : ℝ)) ≤ 8 := by
      have huniv : (Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 : Set ℝ) = Set.univ := by
        ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
        rcases lt_or_ge t (-1) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt t 1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      have hd1 : Disjoint (Iio (-1 : ℝ)) (Icc (-1) 1) :=
        disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iio.mp h1, (Set.mem_Icc.mp h2).1]
      have hd2 : Disjoint (Iio (-1 : ℝ) ∪ Icc (-1) 1) (Ioi 1) :=
        disjoint_left.mpr fun t h1 h2 => by
          rcases h1 with h | h
          · linarith [Set.mem_Iio.mp h, Set.mem_Ioi.mp h2]
          · linarith [(Set.mem_Icc.mp h).2, Set.mem_Ioi.mp h2]
      rw [← setIntegral_univ, ← huniv,
        setIntegral_union hd2 measurableSet_Ioi hint_max0.integrableOn hint_max0.integrableOn,
        setIntegral_union hd1 measurableSet_Icc hint_max0.integrableOn hint_max0.integrableOn]
      have hmid : (∫ t in Icc (-1 : ℝ) 1, (max |t| 1) ^ (-4 / 3 : ℝ)) ≤ 2 := by
        have hfin : volume (Icc (-1 : ℝ) 1) ≠ ⊤ := by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        calc (∫ t in Icc (-1 : ℝ) 1, (max |t| 1) ^ (-4 / 3 : ℝ))
            ≤ ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) :=
              setIntegral_mono_on hint_max0.integrableOn (integrableOn_const hfin)
                measurableSet_Icc fun _ _ =>
                Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)
          _ = 2 := by simp; norm_num
      have hright : (∫ t in Ioi (1 : ℝ), (max |t| 1) ^ (-4 / 3 : ℝ)) = 3 := by
        have heq_r : EqOn (fun t : ℝ => (max |t| 1) ^ (-4 / 3 : ℝ))
            (fun t : ℝ => t ^ (-4 / 3 : ℝ)) (Ioi 1) := fun t ht => by
          have ht1 : 1 < t := Set.mem_Ioi.mp ht
          dsimp only
          rw [abs_of_pos (by linarith), max_eq_left ht1.le]
        rw [setIntegral_congr_fun measurableSet_Ioi heq_r,
          integral_Ioi_rpow_of_lt (by norm_num : (-4 / 3 : ℝ) < -1) zero_lt_one]
        norm_num
      have hleft : (∫ t in Iio (-1 : ℝ), (max |t| 1) ^ (-4 / 3 : ℝ)) = 3 := by
        have himg : (- ·) '' (Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
          ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
          exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
        simpa using hright
      linarith
    have hI1 : (∫ u' : ℝ, max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ)) ≤ 8 := by
      calc (∫ u' : ℝ, max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ))
          ≤ ∫ u' : ℝ, (max |u' - u| 1) ^ (-4 / 3 : ℝ) :=
            integral_mono hint_t1 (hint_max0.comp_sub_right u) fun u' =>
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
                (max_le_max (by linarith) le_rfl) (by norm_num)
        _ = ∫ t : ℝ, (max |t| 1) ^ (-4 / 3 : ℝ) :=
            integral_sub_right_eq_self (fun t : ℝ => (max |t| 1) ^ (-4 / 3 : ℝ)) u
        _ ≤ 8 := hI0
    have hI3 : (∫ u' : ℝ, (Icc (u - 1) (u + 1)).indicator
        (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u') ≤ 3 := by
      rw [integral_indicator measurableSet_Icc]
      have hsh : (∫ u' in Icc (u - 1) (u + 1), (β + |u' - u|) ^ (-1 / 3 : ℝ)) =
          ∫ s in Icc (-1 : ℝ) 1, (β + |s|) ^ (-1 / 3 : ℝ) := by
        have himg : (fun x : ℝ => x + u) '' Icc (-1 : ℝ) 1 = Icc (u - 1) (u + 1) := by
          ext x; simp only [Set.mem_image, Set.mem_Icc]
          exact ⟨fun ⟨y, ⟨h1, h2⟩, hyx⟩ => ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ => ⟨x - u, ⟨by linarith, by linarith⟩, sub_add_cancel x u⟩⟩
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
          (fun x _ => ((hasDerivAt_id' x).add_const u).hasDerivWithinAt)
          (add_left_injective u).injOn]
        simp
      rw [hsh, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hci : Continuous (fun s : ℝ => (β + |s|) ^ (-1 / 3 : ℝ)) :=
        Continuous.rpow_const (continuous_const.add continuous_abs)
          (fun _ => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hβ_pos (abs_nonneg _))))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hci.intervalIntegrable (-1) 0) (hci.intervalIntegrable 0 1)]
      have hsym : (∫ s in (-1 : ℝ)..0, (β + |s|) ^ (-1 / 3 : ℝ)) =
          ∫ s in (0 : ℝ)..1, (β + |s|) ^ (-1 / 3 : ℝ) := by
        simpa [abs_neg] using
          (intervalIntegral.integral_comp_neg (fun s : ℝ => (β + |s|) ^ (-1 / 3 : ℝ))
            (a := -1) (b := 0))
      rw [hsym]
      have hcg : EqOn (fun s : ℝ => (β + |s|) ^ (-1 / 3 : ℝ))
          (fun s : ℝ => (β + s) ^ (-1 / 3 : ℝ)) (Set.uIcc 0 1) := by
        intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
        dsimp only; rw [abs_of_nonneg hs.1]
      rw [intervalIntegral.integral_congr hcg]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * (β + s) ^ (2 / 3 : ℝ))
            ((β + x) ^ (-1 / 3 : ℝ)) x := by
        intro x hx
        rw [Set.uIcc_of_le zero_le_one] at hx
        have hpos : 0 < β + x := by linarith [hx.1]
        have h1 := ((hasDerivAt_id' x).const_add β).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hpos.ne')
        have hexp : (2 / 3 : ℝ) - 1 = -1 / 3 := by norm_num
        rw [hexp] at h1
        convert h1.const_mul (3 / 2 : ℝ) using 1
        ring
      have hci2 : ContinuousOn (fun s : ℝ => (β + s) ^ (-1 / 3 : ℝ)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun x hx => Or.inl (ne_of_gt (by linarith [hx.1]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hci2.intervalIntegrable)]
      have hsub_le : (β + 1) ^ (2 / 3 : ℝ) - β ^ (2 / 3 : ℝ) ≤ 1 := by
        have h13 : (β + 1) ^ (2 / 3 : ℝ) ≤ (β ^ (2 / 3 : ℝ) + 1) := by
          set x : ℝ := β ^ (1 / 3 : ℝ)
          have hx_pos : 0 < x := Real.rpow_pos_of_pos hβ_pos _
          have hx3 : x ^ 3 = β := by
            dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; norm_num
          have hx2 : x ^ 2 = β ^ (2 / 3 : ℝ) := by
            dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; norm_num
          have hlhs3 : ((β + 1) ^ (2 / 3 : ℝ)) ^ 3 = (β + 1) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          have hdiff3 : (x ^ 2 + 1) ^ 3 - (x ^ 3 + 1) ^ 2 =
              x ^ 2 * (3 + 3 * x ^ 2 - 2 * x) := by ring
          have hquad_pos : 0 ≤ 3 + 3 * x ^ 2 - 2 * x := by
            nlinarith [sq_nonneg (x - 1 / 3)]
          have h3_le : ((β + 1) ^ (2 / 3 : ℝ)) ^ 3 ≤ (β ^ (2 / 3 : ℝ) + 1) ^ 3 := by
            rw [hlhs3, ← hx2, ← hx3]; nlinarith [sq_nonneg x]
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
          linarith
        linarith
      simp only [add_zero]; linarith
    rw [hk_eq]
    have hint_le : (∫ u' : ℝ, k_ch u') ≤ ∫ u' : ℝ, Φ u' := integral_mono hint_k hint_Φ hpt
    have hΦ_int : (∫ u' : ℝ, Φ u') ≤ 2 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) * 19 := by
      have h12 := integral_add (hint_t1.add hint_max0) hint_t3
      have h11 := integral_add hint_t1 hint_max0
      dsimp only [Pi.add_apply] at h12 h11
      have hsum19 : (∫ a : ℝ, max (β + |a - u|) 1 ^ (-4 / 3 : ℝ) + (max |a| 1) ^ (-4 / 3 : ℝ) +
          (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) a) ≤ 19 := by
        rw [h12, h11]; linarith
      dsimp only [Φ]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left hsum19 ?_
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hα_pos.le _))
        (Real.rpow_nonneg hU_pos.le _)
    have hα_eval : 2 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) * 19 ≤
        C₀ * |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) := by
      have hden_pos : 0 < coeffBoundLb c * U := mul_pos (coeffBoundLb_pos c) hU_pos
      have hα_rw : α ^ (-2 / 3 : ℝ) =
          |realCubic c u 1| ^ (-2 / 3 : ℝ) * (coeffBoundLb c) ^ (2 / 3 : ℝ) *
            U ^ (2 / 3 : ℝ) := by
        dsimp [α]
        rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hden_pos.le),
          Real.inv_rpow hden_pos.le, ← Real.rpow_neg hden_pos.le]
        norm_num
        rw [Real.mul_rpow (coeffBoundLb_pos c).le hU_pos.le]; ring
      rw [hα_rw]
      have hU_comb : U ^ (2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) = U ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hU_pos]; norm_num
      dsimp [C₀]
      calc 2 * (|realCubic c u 1| ^ (-2 / 3 : ℝ) * (coeffBoundLb c) ^ (2 / 3 : ℝ) *
              U ^ (2 / 3 : ℝ)) * U ^ (-1 / 3 : ℝ) * 19
          = 38 * (coeffBoundLb c) ^ (2 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) *
              (U ^ (2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) := by ring
        _ = 38 * (coeffBoundLb c) ^ (2 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) *
              U ^ (1 / 3 : ℝ) := by rw [hU_comb]
        _ ≤ 80 * (coeffBoundLb c) ^ (2 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) *
              U ^ (1 / 3 : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num)
                  (Real.rpow_nonneg (coeffBoundLb_pos c).le _))
                (Real.rpow_nonneg (abs_nonneg _) _))
              (Real.rpow_nonneg hU_pos.le _)
    exact hint_le.trans (hΦ_int.trans hα_eval)
  refine ⟨C_slice, hCs_pos, fun ch {u} hf => ?_, fun ch {u} hu => ?_⟩
  · refine (hmain ch hf).trans ?_
    dsimp [C_slice]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
  · have hu1 : 1 ≤ |u| := by linarith [one_le_coeffSum c]
    have hU : max |u| 1 = |u| := max_eq_left hu1
    have hf_ge : |u| ^ 3 / 2 ≤ |realCubic c u 1| := by
      have hrem : |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3| ≤
          (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 := by
        have s1 := abs_add_le ((c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2)
          ((c.a3 : ℝ) * 1 ^ 3)
        have s2 := abs_add_le ((c.a1 : ℝ) * u ^ 2 * 1) ((c.a2 : ℝ) * u * 1 ^ 2)
        simp only [mul_one, one_pow, abs_mul, abs_pow] at s1 s2 ⊢
        have hu_sq : |u| ≤ |u| ^ 2 := by nlinarith
        have h1_sq : 1 ≤ |u| ^ 2 := by nlinarith
        nlinarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have hhalf : (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 ≤ |u| ^ 3 / 2 := by
        have hc_le : |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)| ≤ |u| / 2 := by
          unfold coeffSum at hu; linarith
        calc (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2
            ≤ (|u| / 2) * |u| ^ 2 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
          _ = |u| ^ 3 / 2 := by ring
      have htri : |u ^ 3| -
          |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3| ≤
          |realCubic c u 1| := by
        unfold realCubic
        set rem : ℝ := (c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3
        have heq_r : u ^ 3 + (c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3 =
            u ^ 3 - (-rem) := by dsimp [rem]; ring
        rw [heq_r]
        have hs := abs_sub_abs_le_abs_sub (u ^ 3) (-rem)
        rwa [abs_neg] at hs
      rw [abs_pow] at htri; linarith
    have hf_ne : realCubic c u 1 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hf_ge
      have : 0 < |u| ^ 3 / 2 := by positivity
      linarith
    have hbd := hmain ch hf_ne
    rw [hU] at hbd
    have hrpow : |realCubic c u 1| ^ (-2 / 3 : ℝ) ≤ 2 * |u| ^ (-2 : ℝ) := by
      have h1 : |realCubic c u 1| ^ (-2 / 3 : ℝ) ≤ (|u| ^ 3 / 2) ^ (-2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hf_ge (by norm_num)
      have h2 : (|u| ^ 3 / 2) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * |u| ^ (-2 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast |u| 3, ← Real.rpow_mul (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        norm_num; ring
      have h3 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _))
    have hcomb : |u| ^ (-2 : ℝ) * |u| ^ (1 / 3 : ℝ) = |u| ^ (-5 / 3 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    refine hbd.trans ?_
    dsimp [C_slice]
    calc C₀ * |realCubic c u 1| ^ (-2 / 3 : ℝ) * |u| ^ (1 / 3 : ℝ)
        ≤ C₀ * (2 * |u| ^ (-2 : ℝ)) * |u| ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC₀_pos.le)
            (Real.rpow_nonneg (by positivity) _)
      _ = 2 * C₀ * (|u| ^ (-2 : ℝ) * |u| ^ (1 / 3 : ℝ)) := by ring
      _ = 2 * C₀ * |u| ^ (-5 / 3 : ℝ) := by rw [hcomb]

/-- Exact integer divisibility: for primitive pairs `z, z'` with `det2 z z' ≠ 0`, `w1Nat c z z'`
divides `max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z'` without
remainder, so `(pairHeight c z z' : ℝ) ≤ B ↔ pairDenom c (z.1, z.2) (z'.1, z'.2) ≤ w1Nat c z z' · B`. -/
theorem pairHeight_le_iff_pairDenom_le (c : CubicCoeffs) {z z' : ℤ × ℤ} {B : ℝ}
    (hz : IsPrim2 z) (hz' : IsPrim2 z') (hd : det2 z z' ≠ 0) :
    (pairHeight c z z' : ℝ) ≤ B ↔
      pairDenom c (z.1, z.2) (z'.1, z'.2) ≤ (w1Nat c z z' : ℝ) * B := by
  set w : ℕ := w1Nat c z z'
  have hw_pos : 0 < w := w1Nat_pos_of_det_ne_zero c hd
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
  have hw_det : w ∣ (det2 z z').natAbs * height2 z :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hw_X2 : w ∣ (rawX2 c z z').natAbs := by
    have hgcd := gcd_rawX_eq_w1 c hz hz'
    change Nat.gcd (det2 z z' * z.1).natAbs
      (Nat.gcd (det2 z z' * z.2).natAbs (rawX2 c z z').natAbs) = w at hgcd
    rw [← hgcd]
    exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hw_max : w ∣ max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs := by
    rcases max_choice ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs with h | h <;>
      rw [h] <;> [exact hw_det; exact hw_X2]
  have hw_num : w ∣ max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z' :=
    dvd_mul_of_dvd_left hw_max _
  have hnum_eq : w * pairHeight c z z' =
      max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z' :=
    Nat.mul_div_cancel' hw_num
  rw [pairDenom_intCast, ← hnum_eq, Nat.cast_mul, mul_le_mul_iff_right₀ hw_pos_r]

/-- Height comparison predicate `heightCmp ch Z_out Z_in` (`Z_out ≤ Z_in` in Chamber 1,
`Z_out < Z_in` in Chamber 2). -/
def heightCmp (ch : Bool) (a b : ℕ) : Prop :=
  match ch with
  | false => a ≤ b
  | true => a < b

instance (ch : Bool) (a b : ℕ) : Decidable (heightCmp ch a b) := by
  cases ch <;> dsimp [heightCmp] <;> infer_instance

/-- Unnormalized primitive chamber `primChamber ch c B`, indexed uniformly as `(z_out, z_in)` with
the smaller outer vector `z_out` always in the first coordinate and the larger inner vector `z_in`
in the second coordinate. -/
def primChamber (ch : Bool) (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (pairSearchBox B).filter fun p =>
    IsPrim2 p.1 ∧ IsPrim2 p.2 ∧ det2 p.1 p.2 ≠ 0 ∧
      heightCmp ch (height2 p.1) (height2 p.2) ∧
      chamberDenom ch c (p.1.1, p.1.2) (p.2.1, p.2.2) ≤ (w1Nat c p.1 p.2 : ℝ) * B

private def signPair2 (ε : Bool) (z : ℤ × ℤ) : ℤ × ℤ :=
  if ε then (-z.1, -z.2) else z

private def signOfPrim2 (z : ℤ × ℤ) : Bool :=
  !decide (0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2))

private lemma isPrim2_signPair2 (ε : Bool) (z : ℤ × ℤ) :
    IsPrim2 (signPair2 ε z) ↔ IsPrim2 z := by
  cases ε <;> simp [signPair2, IsPrim2]

private lemma height2_signPair2 (ε : Bool) (z : ℤ × ℤ) :
    height2 (signPair2 ε z) = height2 z := by
  cases ε <;> simp [signPair2, height2]

private lemma signPair2_normalize2 (z : ℤ × ℤ) :
    signPair2 (signOfPrim2 z) (normalize2 z) = z := by
  unfold signPair2 signOfPrim2 normalize2
  by_cases h : 0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2)
  · simp [h]
  · simp [h]

private lemma normalize2_signPair2_of_isCanon2 (ε : Bool) {z : ℤ × ℤ} (hz : IsCanon2 z) :
    normalize2 (signPair2 ε z) = z := by
  cases ε
  · simpa [signPair2] using normalize2_eq_self_of_isCanon2 hz
  · dsimp [signPair2]
    unfold normalize2
    have hnot : ¬ (0 < -z.1 ∨ (-z.1 = 0 ∧ 0 < -z.2)) := by
      rcases hz.2 with h1 | ⟨h10, h2⟩ <;> omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    cases z; simp

private lemma signOfPrim2_signPair2_of_isCanon2 (ε : Bool) {z : ℤ × ℤ} (hz : IsCanon2 z) :
    signOfPrim2 (signPair2 ε z) = ε := by
  cases ε
  · unfold signOfPrim2 signPair2
    simp [hz.2]
  · unfold signOfPrim2 signPair2
    have hnot : ¬ (0 < -z.1 ∨ (-z.1 = 0 ∧ 0 < -z.2)) := by
      rcases hz.2 with h1 | ⟨h10, h2⟩ <;> omega
    change (!decide (0 < -z.1 ∨ (-z.1 = 0 ∧ 0 < -z.2))) = true
    rw [decide_eq_false hnot]; rfl

private lemma det2_natAbs_signPair2 (ε₁ ε₂ : Bool) (z z' : ℤ × ℤ) :
    (det2 (signPair2 ε₁ z) (signPair2 ε₂ z')).natAbs = (det2 z z').natAbs := by
  cases ε₁ <;> cases ε₂
  · dsimp [signPair2, det2]
  · dsimp [signPair2, det2]
    rw [show (-z'.1) * z.2 - (-z'.2) * z.1 = -(z'.1 * z.2 - z'.2 * z.1) by ring, Int.natAbs_neg]
  · dsimp [signPair2, det2]
    rw [show z'.1 * (-z.2) - z'.2 * (-z.1) = -(z'.1 * z.2 - z'.2 * z.1) by ring, Int.natAbs_neg]
  · dsimp [signPair2, det2]
    congr 1; ring

private lemma det2_signPair2_ne_zero (ε₁ ε₂ : Bool) {z z' : ℤ × ℤ} :
    det2 (signPair2 ε₁ z) (signPair2 ε₂ z') ≠ 0 ↔ det2 z z' ≠ 0 := by
  rw [← Int.natAbs_ne_zero, det2_natAbs_signPair2, Int.natAbs_ne_zero]

private lemma w1Nat_signPair2 (c : CubicCoeffs) (ε₁ ε₂ : Bool) (z z' : ℤ × ℤ) :
    w1Nat c (signPair2 ε₁ z) (signPair2 ε₂ z') = w1Nat c z z' := by
  unfold w1Nat
  rw [det2_natAbs_signPair2]
  congr 1
  cases ε₁
  · rfl
  · dsimp [signPair2]
    rw [show evalCubic c (-z.1) (-z.2) = -evalCubic c z.1 z.2 by unfold evalCubic; ring,
      Int.natAbs_neg]

private lemma pairDenom_signPair2 (c : CubicCoeffs) (ε₁ ε₂ : Bool) (z z' : ℤ × ℤ) :
    pairDenom c ((signPair2 ε₁ z).1, (signPair2 ε₁ z).2)
        ((signPair2 ε₂ z').1, (signPair2 ε₂ z').2) =
      pairDenom c (z.1, z.2) (z'.1, z'.2) := by
  let r : ℝ := if ε₁ then -1 else 1
  let s : ℝ := if ε₂ then -1 else 1
  have hr : (((signPair2 ε₁ z).1 : ℝ), ((signPair2 ε₁ z).2 : ℝ)) =
      (r * (z.1 : ℝ), r * (z.2 : ℝ)) := by
    cases ε₁ <;> dsimp [signPair2, r] <;> ext <;> push_cast <;> ring
  have hs : (((signPair2 ε₂ z').1 : ℝ), ((signPair2 ε₂ z').2 : ℝ)) =
      (s * (z'.1 : ℝ), s * (z'.2 : ℝ)) := by
    cases ε₂ <;> dsimp [signPair2, s] <;> ext <;> push_cast <;> ring
  have hr2 : r ^ 2 = 1 := by cases ε₁ <;> norm_num [r]
  have hs2 : s ^ 2 = 1 := by cases ε₂ <;> norm_num [s]
  rw [hr, hs, pairDenom_smul c r s ((z.1 : ℝ), (z.2 : ℝ)) ((z'.1 : ℝ), (z'.2 : ℝ)),
    hr2, hs2, one_mul, one_mul]

lemma height2_pos_of_isPrim2 {z : ℤ × ℤ} (hz : IsPrim2 z) : 0 < height2 z := by
  have hpos := height2_pos_of_isCanon2 (isCanon2_normalize2 hz)
  have heq : height2 (normalize2 z) = height2 z := by
    unfold normalize2 height2; split_ifs <;> simp
  rwa [heq] at hpos

theorem mem_primChamber {ch : Bool} {c : CubicCoeffs} {B : ℝ} {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ primChamber ch c B ↔
      IsPrim2 p.1 ∧ IsPrim2 p.2 ∧ det2 p.1 p.2 ≠ 0 ∧
        heightCmp ch (height2 p.1) (height2 p.2) ∧
        chamberDenom ch c (p.1.1, p.1.2) (p.2.1, p.2.2) ≤ (w1Nat c p.1 p.2 : ℝ) * B := by
  unfold primChamber
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨h1, h2, hd, hcmp, hden⟩
  have hB_iff : (pairHeight c (if ch then p.2 else p.1) (if ch then p.1 else p.2) : ℝ) ≤ B := by
    cases ch
    · exact (pairHeight_le_iff_pairDenom_le c h1 h2 hd).mpr hden
    · have hd' : det2 p.2 p.1 ≠ 0 := by
        rw [show det2 p.2 p.1 = -det2 p.1 p.2 by unfold det2; ring]; exact neg_ne_zero.mpr hd
      dsimp [chamberDenom] at hden
      simpa [pairHeight_le_iff_pairDenom_le c h2 h1 hd', w1Nat_comm c h2 h1] using hden
  have hB_nn : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB_iff
  have hN_B : max 0 B = B := max_eq_right hB_nn
  have hprod_le : height2 p.1 * height2 p.2 ≤ Nat.floor (max 0 B) := by
    rw [hN_B]
    cases ch
    · exact le_trans (pairHeight_ge_mul_heights c hd) (Nat.le_floor (by simpa using hB_iff))
    · have hd' : det2 p.2 p.1 ≠ 0 := by
        rw [show det2 p.2 p.1 = -det2 p.1 p.2 by unfold det2; ring]; exact neg_ne_zero.mpr hd
      rw [mul_comm]
      exact le_trans (pairHeight_ge_mul_heights c hd') (Nat.le_floor (by simpa using hB_iff))
  have hz1_pos : 1 ≤ height2 p.1 := height2_pos_of_isPrim2 h1
  have hz2_pos : 1 ≤ height2 p.2 := height2_pos_of_isPrim2 h2
  have hz1_le : height2 p.1 ≤ Nat.floor (max 0 B) :=
    le_trans (Nat.le_mul_of_pos_right _ hz2_pos) hprod_le
  have hz2_le : height2 p.2 ≤ Nat.floor (max 0 B) :=
    le_trans (Nat.le_mul_of_pos_left _ hz1_pos) hprod_le
  unfold pairSearchBox height2 at *
  simp only [Finset.mem_product, Finset.mem_Icc]
  have c1 : |p.1.1| ≤ (Nat.floor (max 0 B) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (le_max_left _ _) hz1_le
  have c2 : |p.1.2| ≤ (Nat.floor (max 0 B) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (le_max_right _ _) hz1_le
  have c3 : |p.2.1| ≤ (Nat.floor (max 0 B) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (le_max_left _ _) hz2_le
  have c4 : |p.2.2| ≤ (Nat.floor (max 0 B) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (le_max_right _ _) hz2_le
  exact ⟨⟨abs_le.mp c1, abs_le.mp c2⟩, ⟨abs_le.mp c3, abs_le.mp c4⟩⟩

/-- **`4`-to-`1` Canonical Sign Reduction Theorem**:
- `#(primChamber false c B) = 4 * #(chamberOne c B)`
- `#(primChamber true c B) = 4 * #(chamberTwo c B)`. -/
theorem card_primChamber_eq (c : CubicCoeffs) (B : ℝ) :
    #(primChamber false c B) = 4 * #(chamberOne c B) ∧
      #(primChamber true c B) = 4 * #(chamberTwo c B) := by
  have hcard_bool2 : #(Finset.univ : Finset (Bool × Bool)) = 4 := by decide
  constructor
  · -- Chamber 1
    have hbij : #(primChamber false c B) =
        #((chamberOne c B) ×ˢ (Finset.univ : Finset (Bool × Bool))) := by
      symm
      refine Finset.card_bij
        (fun x _ => (signPair2 x.2.1 x.1.1, signPair2 x.2.2 x.1.2))
        (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        (fun q hq => ?_)
      · rcases mem_product.mp hx with ⟨hp, _⟩
        unfold chamberOne at hp
        rcases mem_filter.mp hp with ⟨hp_mem, hle⟩
        rcases mem_primPairPoints.mp hp_mem with ⟨hc1, hc2, hd, hB⟩
        rw [mem_primChamber]
        refine ⟨(isPrim2_signPair2 _ _).mpr hc1.1, (isPrim2_signPair2 _ _).mpr hc2.1,
          (det2_signPair2_ne_zero _ _).mpr hd, ?_, ?_⟩
        · dsimp [heightCmp]; rwa [height2_signPair2, height2_signPair2]
        · dsimp [chamberDenom]
          rw [pairDenom_signPair2, w1Nat_signPair2]
          exact (pairHeight_le_iff_pairDenom_le c hc1.1 hc2.1 hd).mp hB
      · rcases mem_product.mp hx₁ with ⟨hp₁, _⟩
        rcases mem_product.mp hx₂ with ⟨hp₂, _⟩
        unfold chamberOne at hp₁ hp₂
        rcases mem_primPairPoints.mp (mem_filter.mp hp₁).1 with ⟨hc11, hc12, _, _⟩
        rcases mem_primPairPoints.mp (mem_filter.mp hp₂).1 with ⟨hc21, hc22, _, _⟩
        have h1 := Prod.mk.inj heq
        have hp1_eq : x₁.1.1 = x₂.1.1 := by
          rw [← normalize2_signPair2_of_isCanon2 x₁.2.1 hc11, h1.1,
            normalize2_signPair2_of_isCanon2 x₂.2.1 hc21]
        have hp2_eq : x₁.1.2 = x₂.1.2 := by
          rw [← normalize2_signPair2_of_isCanon2 x₁.2.2 hc12, h1.2,
            normalize2_signPair2_of_isCanon2 x₂.2.2 hc22]
        have hε1_eq : x₁.2.1 = x₂.2.1 := by
          rw [← signOfPrim2_signPair2_of_isCanon2 x₁.2.1 hc11, h1.1,
            signOfPrim2_signPair2_of_isCanon2 x₂.2.1 hc21]
        have hε2_eq : x₁.2.2 = x₂.2.2 := by
          rw [← signOfPrim2_signPair2_of_isCanon2 x₁.2.2 hc12, h1.2,
            signOfPrim2_signPair2_of_isCanon2 x₂.2.2 hc22]
        exact Prod.ext (Prod.ext hp1_eq hp2_eq) (Prod.ext hε1_eq hε2_eq)
      · rcases mem_primChamber.mp hq with ⟨h1, h2, hd, hle, hden⟩
        let p : (ℤ × ℤ) × (ℤ × ℤ) := (normalize2 q.1, normalize2 q.2)
        let ε : Bool × Bool := (signOfPrim2 q.1, signOfPrim2 q.2)
        have hq1 : signPair2 ε.1 p.1 = q.1 := signPair2_normalize2 q.1
        have hq2 : signPair2 ε.2 p.2 = q.2 := signPair2_normalize2 q.2
        have hc1 : IsCanon2 p.1 := isCanon2_normalize2 h1
        have hc2 : IsCanon2 p.2 := isCanon2_normalize2 h2
        have hd_p : det2 p.1 p.2 ≠ 0 := by
          rw [← det2_signPair2_ne_zero ε.1 ε.2, hq1, hq2]; exact hd
        have hle_p : height2 p.1 ≤ height2 p.2 := by
          have : height2 (signPair2 ε.1 p.1) ≤ height2 (signPair2 ε.2 p.2) := by
            rw [hq1, hq2]; exact hle
          rwa [height2_signPair2, height2_signPair2] at this
        have hB_p : (pairHeight c p.1 p.2 : ℝ) ≤ B := by
          rw [pairHeight_le_iff_pairDenom_le c hc1.1 hc2.1 hd_p,
            ← pairDenom_signPair2 c ε.1 ε.2, ← w1Nat_signPair2 c ε.1 ε.2, hq1, hq2]
          exact hden
        refine ⟨(p, ε), mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_primPairPoints.mpr ⟨hc1, hc2, hd_p, hB_p⟩, hle_p⟩, mem_univ _⟩,
          Prod.ext hq1 hq2⟩
    rw [hbij, card_product, hcard_bool2, mul_comm]
  · -- Chamber 2 (note swap: q = (z_out, z_in) = (signPair2 ε₁ p.2, signPair2 ε₂ p.1))
    have hbij : #(primChamber true c B) =
        #((chamberTwo c B) ×ˢ (Finset.univ : Finset (Bool × Bool))) := by
      symm
      refine Finset.card_bij
        (fun x _ => (signPair2 x.2.1 x.1.2, signPair2 x.2.2 x.1.1))
        (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        (fun q hq => ?_)
      · rcases mem_product.mp hx with ⟨hp, _⟩
        unfold chamberTwo at hp
        rcases mem_filter.mp hp with ⟨hp_mem, hlt⟩
        rcases mem_primPairPoints.mp hp_mem with ⟨hc1, hc2, hd, hB⟩
        have hd_sw : det2 x.1.2 x.1.1 ≠ 0 := by
          rw [show det2 x.1.2 x.1.1 = -det2 x.1.1 x.1.2 by unfold det2; ring]
          exact neg_ne_zero.mpr hd
        rw [mem_primChamber]
        refine ⟨(isPrim2_signPair2 _ _).mpr hc2.1, (isPrim2_signPair2 _ _).mpr hc1.1,
          (det2_signPair2_ne_zero _ _).mpr hd_sw, ?_, ?_⟩
        · dsimp [heightCmp]; rwa [height2_signPair2, height2_signPair2]
        · dsimp [chamberDenom]
          rw [pairDenom_signPair2, w1Nat_signPair2, w1Nat_comm c hc2.1 hc1.1]
          exact (pairHeight_le_iff_pairDenom_le c hc1.1 hc2.1 hd).mp hB
      · rcases mem_product.mp hx₁ with ⟨hp₁, _⟩
        rcases mem_product.mp hx₂ with ⟨hp₂, _⟩
        unfold chamberTwo at hp₁ hp₂
        rcases mem_primPairPoints.mp (mem_filter.mp hp₁).1 with ⟨hc11, hc12, _, _⟩
        rcases mem_primPairPoints.mp (mem_filter.mp hp₂).1 with ⟨hc21, hc22, _, _⟩
        have h1 := Prod.mk.inj heq
        have hp2_eq : x₁.1.2 = x₂.1.2 := by
          rw [← normalize2_signPair2_of_isCanon2 x₁.2.1 hc12, h1.1,
            normalize2_signPair2_of_isCanon2 x₂.2.1 hc22]
        have hp1_eq : x₁.1.1 = x₂.1.1 := by
          rw [← normalize2_signPair2_of_isCanon2 x₁.2.2 hc11, h1.2,
            normalize2_signPair2_of_isCanon2 x₂.2.2 hc21]
        have hε1_eq : x₁.2.1 = x₂.2.1 := by
          rw [← signOfPrim2_signPair2_of_isCanon2 x₁.2.1 hc12, h1.1,
            signOfPrim2_signPair2_of_isCanon2 x₂.2.1 hc22]
        have hε2_eq : x₁.2.2 = x₂.2.2 := by
          rw [← signOfPrim2_signPair2_of_isCanon2 x₁.2.2 hc11, h1.2,
            signOfPrim2_signPair2_of_isCanon2 x₂.2.2 hc21]
        exact Prod.ext (Prod.ext hp1_eq hp2_eq) (Prod.ext hε1_eq hε2_eq)
      · rcases mem_primChamber.mp hq with ⟨h1, h2, hd, hlt, hden⟩
        let p : (ℤ × ℤ) × (ℤ × ℤ) := (normalize2 q.2, normalize2 q.1)
        let ε : Bool × Bool := (signOfPrim2 q.1, signOfPrim2 q.2)
        have hq1 : signPair2 ε.1 p.2 = q.1 := signPair2_normalize2 q.1
        have hq2 : signPair2 ε.2 p.1 = q.2 := signPair2_normalize2 q.2
        have hc1 : IsCanon2 p.1 := isCanon2_normalize2 h2
        have hc2 : IsCanon2 p.2 := isCanon2_normalize2 h1
        have hd_p : det2 p.1 p.2 ≠ 0 := by
          have hd_sw : det2 q.2 q.1 ≠ 0 := by
            rw [show det2 q.2 q.1 = -det2 q.1 q.2 by unfold det2; ring]
            exact neg_ne_zero.mpr hd
          rw [← det2_signPair2_ne_zero ε.2 ε.1, hq2, hq1]; exact hd_sw
        have hlt_p : height2 p.2 < height2 p.1 := by
          have : height2 (signPair2 ε.1 p.2) < height2 (signPair2 ε.2 p.1) := by
            rw [hq1, hq2]; exact hlt
          rwa [height2_signPair2, height2_signPair2] at this
        have hB_p : (pairHeight c p.1 p.2 : ℝ) ≤ B := by
          rw [pairHeight_le_iff_pairDenom_le c hc1.1 hc2.1 hd_p,
            ← pairDenom_signPair2 c ε.2 ε.1, w1Nat_comm c hc1.1 hc2.1,
            ← w1Nat_signPair2 c ε.1 ε.2, hq1, hq2]
          exact hden
        refine ⟨(p, ε), mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_primPairPoints.mpr ⟨hc1, hc2, hd_p, hB_p⟩, hlt_p⟩, mem_univ _⟩,
          Prod.ext hq1 hq2⟩
    rw [hbij, card_product, hcard_bool2, mul_comm]

/-! ### Section 2: Linear and Logarithmic `nuCubic` Summatory Bounds via `sieveWeight` -/

private lemma nuCubic_prod_primeFactors_ct (c : CubicCoeffs) {m : ℕ} (hm : m ≠ 0) :
    nuCubic c m = ∏ p ∈ m.primeFactors, nuCubic c (p ^ (m.factorization p)) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hm rfl).elim
  | one => simp
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := zero_lt_one.trans ha
    have hb_pos : 0 < b := zero_lt_one.trans hb
    have ha0 : a ≠ 0 := ha_pos.ne'
    have hb0 : b ≠ 0 := hb_pos.ne'
    rw [nuCubic_mul_of_coprime c ha_pos hb_pos hcop, iha ha0, ihb hb0,
      Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
      Nat.factorization_mul ha0 hb0]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnb : p ∉ b.primeFactors :=
        Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors hcop) hp
      have hfb0 : b.factorization p = 0 := by
        by_contra hne
        exact hnb (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfb0]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hna : p ∉ a.primeFactors :=
        Finset.disjoint_right.mp (Nat.Coprime.disjoint_primeFactors hcop) hp
      have hfa0 : a.factorization p = 0 := by
        by_contra hne
        exact hna (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfa0]

private lemma sum_divisors_squarefree_prod_ct {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (if d ≠ 0 ∧ Squarefree d then ∏ p ∈ d.primeFactors, f p else 0) =
      ∏ p ∈ n.primeFactors, (1 + f p) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one => simp [Squarefree]
  | prime_pow p k hp hk =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Nat.primeFactors_prime_pow hk.ne' hp,
      Finset.prod_singleton]
    have hmap_simp :
        (∑ j ∈ Finset.range (k + 1),
          if ({ toFun := fun x => p ^ x, inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) j ≠ 0 ∧
              Squarefree (({ toFun := fun x => p ^ x, inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) j) then
            ∏ q ∈ (({ toFun := fun x => p ^ x, inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) j).primeFactors, f q
          else 0) =
        ∑ j ∈ Finset.range (k + 1),
          (if p ^ j ≠ 0 ∧ Squarefree (p ^ j) then ∏ q ∈ (p ^ j).primeFactors, f q else 0) :=
      Finset.sum_congr rfl fun j _ => rfl
    rw [hmap_simp]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [Finset.sum_range_succ' _ (m + 1)]
    have h0_term : (if p ^ 0 ≠ 0 ∧ Squarefree (p ^ 0) then
        ∏ q ∈ (p ^ 0).primeFactors, f q else 0) = 1 := by simp
    rw [h0_term, Finset.sum_range_succ' _ m]
    have h1_term : (if p ^ 1 ≠ 0 ∧ Squarefree (p ^ 1) then
        ∏ q ∈ (p ^ 1).primeFactors, f q else 0) = f p := by
      rw [pow_one, ite_eq_left ⟨hp.ne_zero, hp.squarefree⟩, hp.primeFactors, Finset.prod_singleton]
    rw [h1_term]
    have hrest : ∑ j ∈ Finset.range m,
        (if p ^ (j + 2) ≠ 0 ∧ Squarefree (p ^ (j + 2)) then
          ∏ q ∈ (p ^ (j + 2)).primeFactors, f q else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun ⟨_, hsq⟩ => ?_
      have hdvd : p * p ∣ p ^ (j + 2) := by
        rw [show j + 2 = 2 + j by omega, pow_add, sq]; exact Nat.dvd_mul_right _ _
      exact hp.not_isUnit (hsq p hdvd)
    rw [hrest]; ring
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
    have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
    rw [Nat.primeFactors_mul ha0 hb0,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
      ← iha ha0, ← ihb hb0, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2)
      (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun d hd => ?_)
      (fun x hx => ?_)
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hx1)
        (Nat.dvd_of_mem_divisors hx2), mul_ne_zero ha0 hb0⟩
    · obtain ⟨hx11, hx12⟩ := Finset.mem_product.mp hx₁
      obtain ⟨hx21, hx22⟩ := Finset.mem_product.mp hx₂
      have hd11 : x₁.1 ∣ a := Nat.dvd_of_mem_divisors hx11
      have hd12 : x₁.2 ∣ b := Nat.dvd_of_mem_divisors hx12
      have hd21 : x₂.1 ∣ a := Nat.dvd_of_mem_divisors hx21
      have hd22 : x₂.2 ∣ b := Nat.dvd_of_mem_divisors hx22
      have hgcd_cop : ∀ {u v M : ℕ}, Nat.Coprime u v → Nat.gcd (u * v) M = Nat.gcd u M * Nat.gcd v M := by
        intro u v M hc
        apply Nat.dvd_antisymm
        · have h1 : Nat.gcd (u * v) M ∣ u * Nat.gcd v M := by
            have d1 : Nat.gcd (u * v) M ∣ v * u := mul_comm u v ▸ Nat.gcd_dvd_left _ _
            have d2 : Nat.gcd (u * v) M ∣ M * u := (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right M u)
            have d3 := Nat.dvd_gcd d1 d2
            rw [Nat.gcd_mul_right] at d3; exact mul_comm (Nat.gcd v M) u ▸ d3
          have h2 : Nat.gcd (u * v) M ∣ M * Nat.gcd v M :=
            (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right M _)
          have h3 := Nat.dvd_gcd h1 h2; rwa [Nat.gcd_mul_right] at h3
        · refine Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left u M) (Nat.gcd_dvd_left v M)) ?_
          exact ((hc.coprime_dvd_left (Nat.gcd_dvd_left u M)).coprime_dvd_right
            (Nat.gcd_dvd_left v M)).mul_dvd_of_dvd_of_dvd
            (Nat.gcd_dvd_right u M) (Nat.gcd_dvd_right v M)
      have h1_eq : x₁.1 = x₂.1 := by
        have hg1 : Nat.gcd (x₁.1 * x₁.2) a = x₁.1 := by
          rw [hgcd_cop ((hcop.coprime_dvd_left hd11).coprime_dvd_right hd12),
            Nat.gcd_eq_left hd11, (hcop.symm.coprime_dvd_left hd12).gcd_eq_one, mul_one]
        have hg2 : Nat.gcd (x₂.1 * x₂.2) a = x₂.1 := by
          rw [hgcd_cop ((hcop.coprime_dvd_left hd21).coprime_dvd_right hd22),
            Nat.gcd_eq_left hd21, (hcop.symm.coprime_dvd_left hd22).gcd_eq_one, mul_one]
        rw [← hg1, ← hg2, heq]
      have hx11_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors hx11
      rw [h1_eq] at heq hx11_pos
      exact Prod.ext h1_eq (Nat.eq_of_mul_eq_mul_left hx11_pos heq)
    · have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      let d₁ : ℕ := Nat.gcd d a
      let d₂ : ℕ := Nat.gcd d b
      have hmul_d : d₁ * d₂ = d := by
        dsimp [d₁, d₂]
        have hc_ab : Nat.gcd (a * b) d = Nat.gcd a d * Nat.gcd b d := by
          apply Nat.dvd_antisymm
          · have h1 : Nat.gcd (a * b) d ∣ a * Nat.gcd b d := by
              have k1 : Nat.gcd (a * b) d ∣ b * a := mul_comm a b ▸ Nat.gcd_dvd_left _ _
              have k2 : Nat.gcd (a * b) d ∣ d * a := (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right d a)
              have k3 := Nat.dvd_gcd k1 k2; rw [Nat.gcd_mul_right] at k3; exact mul_comm (Nat.gcd b d) a ▸ k3
            have h2 : Nat.gcd (a * b) d ∣ d * Nat.gcd b d :=
              (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right d _)
            have h3 := Nat.dvd_gcd h1 h2; rwa [Nat.gcd_mul_right] at h3
          · refine Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left a d) (Nat.gcd_dvd_left b d)) ?_
            exact ((hcop.coprime_dvd_left (Nat.gcd_dvd_left a d)).coprime_dvd_right
              (Nat.gcd_dvd_left b d)).mul_dvd_of_dvd_of_dvd
              (Nat.gcd_dvd_right a d) (Nat.gcd_dvd_right b d)
        rw [Nat.gcd_comm d a, Nat.gcd_comm d b, ← hc_ab, Nat.gcd_eq_right hd_dvd]
      exact ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, hmul_d⟩
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      have hx10 : x.1 ≠ 0 := (Nat.pos_of_mem_divisors hx1).ne'
      have hx20 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors hx2).ne'
      have hc12 : Nat.Coprime x.1 x.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hx2)
      by_cases hsq1 : Squarefree x.1
      · by_cases hsq2 : Squarefree x.2
        · have hsq_m : Squarefree (x.1 * x.2) := (Nat.squarefree_mul hc12).mpr ⟨hsq1, hsq2⟩
          rw [ite_eq_left ⟨hx10, hsq1⟩, ite_eq_left ⟨hx20, hsq2⟩,
            ite_eq_left ⟨mul_ne_zero hx10 hx20, hsq_m⟩,
            Nat.primeFactors_mul hx10 hx20,
            Finset.prod_union (Nat.Coprime.disjoint_primeFactors hc12)]
        · have hnsq : ¬ Squarefree (x.1 * x.2) := fun h => hsq2 ((Nat.squarefree_mul hc12).mp h).2
          rw [ite_eq_right (fun h : x.2 ≠ 0 ∧ Squarefree x.2 => hsq2 h.2), mul_zero,
            ite_eq_right (fun h : x.1 * x.2 ≠ 0 ∧ Squarefree (x.1 * x.2) => hnsq h.2)]
      · have hnsq : ¬ Squarefree (x.1 * x.2) := fun h => hsq1 ((Nat.squarefree_mul hc12).mp h).1
        rw [ite_eq_right (fun h : x.1 ≠ 0 ∧ Squarefree x.1 => hsq1 h.2), zero_mul,
          ite_eq_right (fun h : x.1 * x.2 ≠ 0 ∧ Squarefree (x.1 * x.2) => hnsq h.2)]

private lemma normSievePrimePow_ge_one_sub_inv_cubed (c : CubicCoeffs) {p a : ℕ}
    (hp : p.Prime) (ha : a ≠ 0) :
    (1 - (p : ℝ)⁻¹) ^ 3 * (nuCubic c (p ^ a) : ℝ) ≤ normSievePrimePow c p a := by
  unfold normSievePrimePow
  rw [ite_eq_right ha]
  obtain ⟨hlo, hhi, _⟩ := localSieveBase_bounds c hp
  have hbase_pos : 0 < localSieveBase c p := lt_of_lt_of_le (by norm_num) hlo
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsucc_le : (nuCubic c (p ^ (a + 1)) : ℝ) ≤ (p : ℝ) * (nuCubic c (p ^ a) : ℝ) := by
    exact_mod_cast nuCubic_prime_pow_succ_le c hp a
  have hdiff_ge : (1 - (p : ℝ)⁻¹) * (nuCubic c (p ^ a) : ℝ) ≤
      (nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ) := by
    have h1 : ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ) ≤
        ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) * (nuCubic c (p ^ a) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsucc_le (sq_nonneg _)
    have h2 : ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) * (nuCubic c (p ^ a) : ℝ)) =
        (p : ℝ)⁻¹ * (nuCubic c (p ^ a) : ℝ) := by
      field_simp [hp_pos.ne']
    linarith
  have hnum_nn : 0 ≤ (1 - (p : ℝ)⁻¹) ^ 3 * (nuCubic c (p ^ a) : ℝ) := by
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h1p : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
    positivity
  calc (1 - (p : ℝ)⁻¹) ^ 3 * (nuCubic c (p ^ a) : ℝ)
      = ((1 - (p : ℝ)⁻¹) ^ 2 * ((1 - (p : ℝ)⁻¹) * (nuCubic c (p ^ a) : ℝ))) / 1 := by ring
    _ ≤ ((1 - (p : ℝ)⁻¹) ^ 2 * ((1 - (p : ℝ)⁻¹) * (nuCubic c (p ^ a) : ℝ))) /
          localSieveBase c p := by
        rw [div_one, le_div_iff₀ hbase_pos]
        calc (1 - (p : ℝ)⁻¹) ^ 2 * ((1 - (p : ℝ)⁻¹) * (nuCubic c (p ^ a) : ℝ)) *
                localSieveBase c p
            ≤ (1 - (p : ℝ)⁻¹) ^ 2 * ((1 - (p : ℝ)⁻¹) * (nuCubic c (p ^ a) : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hhi (by rw [show (1 - (p : ℝ)⁻¹) ^ 2 *
                ((1 - (p : ℝ)⁻¹) * (nuCubic c (p ^ a) : ℝ)) =
                (1 - (p : ℝ)⁻¹) ^ 3 * (nuCubic c (p ^ a) : ℝ) by ring]; exact hnum_nn)
          _ = _ := mul_one _
    _ ≤ (1 - (p : ℝ)⁻¹) ^ 2 *
          ((nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ)) /
          localSieveBase c p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg _)) hbase_pos.le

private lemma one_le_one_sub_inv_cubed_mul_fourteen {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ 3 * (1 + 14 / (p : ℝ)) := by
  by_cases hp2 : p = 2
  · subst hp2; norm_num
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    set x : ℝ := (p : ℝ)⁻¹
    have hx_pos : 0 < x := inv_pos.mpr (by linarith)
    have hx_le : x ≤ 1 / 3 := by
      dsimp [x]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp3_r
    have hrw : 14 / (p : ℝ) = 14 * x := by dsimp [x]; ring
    rw [hrw]
    have hid : (1 - x) ^ 3 * (1 + 14 * x) - 1 =
        x * ((1 - 3 * x) * (11 - 6 * x) + x ^ 2 * (23 - 14 * x)) := by ring
    have hnn : 0 ≤ x * ((1 - 3 * x) * (11 - 6 * x) + x ^ 2 * (23 - 14 * x)) :=
      mul_nonneg hx_pos.le (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (sq_nonneg x) (by linarith)))
    linarith

private lemma prod_le_prod_real_ct {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact mul_le_mul (hfg b (Finset.mem_insert_self b t))
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
          (fun a ha => hfg a (Finset.mem_insert_of_mem ha)))
      (Finset.prod_nonneg fun a ha => hf a (Finset.mem_insert_of_mem ha))
      ((hf b (Finset.mem_insert_self b t)).trans (hfg b (Finset.mem_insert_self b t)))

private lemma nuCubic_le_mul_sieveWeight_prod (c : CubicCoeffs) {m : ℕ} (hm : m ≠ 0) :
    (nuCubic c m : ℝ) ≤
      (sieveBaseConst c)⁻¹ * sieveWeight c m * ∏ p ∈ m.primeFactors, (1 + 14 / (p : ℝ)) := by
  have hbase_pos := sieveBaseConst_pos c
  have hsw_eq : (sieveBaseConst c)⁻¹ * sieveWeight c m =
      ∏ p ∈ m.primeFactors, normSievePrimePow c p (m.factorization p) := by
    unfold sieveWeight normSieveMult
    rw [ite_eq_right hm, inv_mul_cancel_left₀ hbase_pos.ne']
  rw [hsw_eq, ← Finset.prod_mul_distrib, nuCubic_prod_primeFactors_ct c hm, Nat.cast_prod]
  refine prod_le_prod_real_ct m.primeFactors _ _ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have ha : m.factorization p ≠ 0 :=
    (hp_pr.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hge := normSievePrimePow_ge_one_sub_inv_cubed c hp_pr ha
  have h14 := one_le_one_sub_inv_cubed_mul_fourteen hp_pr
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
  calc (nuCubic c (p ^ m.factorization p) : ℝ)
      = 1 * (nuCubic c (p ^ m.factorization p) : ℝ) := (one_mul _).symm
    _ ≤ ((1 - (p : ℝ)⁻¹) ^ 3 * (1 + 14 / (p : ℝ))) *
          (nuCubic c (p ^ m.factorization p) : ℝ) :=
        mul_le_mul_of_nonneg_right h14 (Nat.cast_nonneg _)
    _ = ((1 - (p : ℝ)⁻¹) ^ 3 * (nuCubic c (p ^ m.factorization p) : ℝ)) *
          (1 + 14 / (p : ℝ)) := by ring
    _ ≤ normSievePrimePow c p (m.factorization p) * (1 + 14 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hge (by positivity)

private lemma sieveWeight_mul_squarefree_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ {d q : ℕ}, d ≠ 0 → Squarefree d → q ≠ 0 →
      sieveWeight c (d * q) ≤
        C_bad * (12 : ℝ) ^ d.primeFactors.card * sieveWeight c q := by
  have hdisc_pos : 0 < (discCubic c).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc))
  set D_abs : ℕ := (discCubic c).natAbs
  let C_bad : ℝ := ((3 * D_abs + 1 : ℕ) : ℝ) ^ D_abs.primeFactors.card
  have hCbad_pos : 0 < C_bad := by dsimp [C_bad]; positivity
  refine ⟨C_bad, hCbad_pos, fun {d q} hd0 hsq hq0 => ?_⟩
  have hbase_pos := sieveBaseConst_pos c
  unfold sieveWeight normSieveMult
  rw [ite_eq_right (mul_ne_zero hd0 hq0), ite_eq_right hq0]
  have hrew : C_bad * (12 : ℝ) ^ d.primeFactors.card *
      (sieveBaseConst c * ∏ p ∈ q.primeFactors, normSievePrimePow c p (q.factorization p)) =
      sieveBaseConst c * (C_bad * ((12 : ℝ) ^ d.primeFactors.card *
        ∏ p ∈ q.primeFactors, normSievePrimePow c p (q.factorization p))) := by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ hbase_pos.le
  have hfac_d : ∀ p ∈ d.primeFactors, d.factorization p = 1 := fun p hp => by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ d.factorization p :=
      hp_pr.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hdvd : p * p ∣ d :=
      ((sq p).symm ▸ pow_dvd_pow p (by omega : 2 ≤ d.factorization p)).trans (Nat.ordProj_dvd d p)
    exact hp_pr.not_isUnit (hsq p hdvd)
  have hpart : (d * q).primeFactors = (q.primeFactors \ d.primeFactors) ∪ d.primeFactors := by
    rw [Nat.primeFactors_mul hd0 hq0]
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hpart_q : q.primeFactors = (q.primeFactors \ d.primeFactors) ∪
      (d.primeFactors.filter (· ∈ q.primeFactors)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hdisj1 : Disjoint (q.primeFactors \ d.primeFactors) d.primeFactors := Finset.sdiff_disjoint
  have hdisj2 : Disjoint (q.primeFactors \ d.primeFactors)
      (d.primeFactors.filter (· ∈ q.primeFactors)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mp hp2).1
  rw [hpart, Finset.prod_union hdisj1, Nat.factorization_mul hd0 hq0]
  have hleft_eq :
      (∏ p ∈ q.primeFactors \ d.primeFactors,
        normSievePrimePow c p ((d.factorization + q.factorization) p)) =
      ∏ p ∈ q.primeFactors \ d.primeFactors, normSievePrimePow c p (q.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnd : p ∉ d.primeFactors := (Finset.mem_sdiff.mp hp).2
    have hfd0 : d.factorization p = 0 := by
      by_contra hne; exact hnd (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)
    simp [hfd0]
  rw [hleft_eq]
  conv_rhs => rw [hpart_q, Finset.prod_union hdisj2]
  set P_unch : ℝ := ∏ p ∈ q.primeFactors \ d.primeFactors, normSievePrimePow c p (q.factorization p)
  have hPunch_nn : 0 ≤ P_unch := Finset.prod_nonneg fun p hp =>
    normSievePrimePow_nonneg c (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) _
  -- Rewrite the RHS factor on d.primeFactors uniformly by extending normSievePrimePow at q.factorization p (which is 1 when p ∉ q.primeFactors!)
  have hq_ext :
      (∏ p ∈ d.primeFactors.filter (· ∈ q.primeFactors),
        normSievePrimePow c p (q.factorization p)) =
      ∏ p ∈ d.primeFactors, normSievePrimePow c p (q.factorization p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (· ∈ q.primeFactors)
      (fun p => normSievePrimePow c p (q.factorization p))]
    have h1 : ∏ x ∈ d.primeFactors.filter (fun p => p ∉ q.primeFactors),
        normSievePrimePow c x (q.factorization x) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hnq : p ∉ q.primeFactors := (Finset.mem_filter.mp hp).2
      have hfq0 : q.factorization p = 0 := by
        by_contra hne; exact hnq (Nat.support_factorization q ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfq0, normSievePrimePow_zero]
    rw [h1, mul_one]
  rw [hq_ext]
  have hrhs_ord :
      C_bad * ((12 : ℝ) ^ d.primeFactors.card *
        (P_unch * ∏ p ∈ d.primeFactors, normSievePrimePow c p (q.factorization p))) =
      P_unch * (C_bad * ((12 : ℝ) ^ d.primeFactors.card *
        ∏ p ∈ d.primeFactors, normSievePrimePow c p (q.factorization p))) := by ring
  rw [hrhs_ord]
  refine mul_le_mul_of_nonneg_left ?_ hPunch_nn
  have h12_prod : (12 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (12 : ℝ) := by simp
  have hbad_ge :
      (∏ p ∈ d.primeFactors, (if p ∣ D_abs then ((3 * D_abs + 1 : ℕ) : ℝ) else 1)) ≤ C_bad := by
    rw [← Finset.prod_filter]
    have hsub : d.primeFactors.filter (· ∣ D_abs) ⊆ D_abs.primeFactors := fun p hp => by
      obtain ⟨hpd, hdvd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpd, hdvd, hdisc_pos.ne'⟩
    calc (∏ p ∈ d.primeFactors.filter (· ∣ D_abs), ((3 * D_abs + 1 : ℕ) : ℝ))
        = (((3 * D_abs + 1 : ℕ) : ℝ)) ^ (d.primeFactors.filter (· ∣ D_abs)).card := by simp
      _ ≤ (((3 * D_abs + 1 : ℕ) : ℝ)) ^ D_abs.primeFactors.card :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 3 * D_abs + 1))
            (Finset.card_le_card hsub)
  calc (∏ p ∈ d.primeFactors, normSievePrimePow c p ((d.factorization + q.factorization) p))
      ≤ ∏ p ∈ d.primeFactors,
          ((if p ∣ D_abs then ((3 * D_abs + 1 : ℕ) : ℝ) else 1) *
            (12 : ℝ) * normSievePrimePow c p (q.factorization p)) := by
        refine prod_le_prod_real_ct d.primeFactors _ _
          (fun p hp => normSievePrimePow_nonneg c (Nat.prime_of_mem_primeFactors hp) _)
          fun p hp => ?_
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hfp : (d.factorization + q.factorization) p = q.factorization p + 1 := by
          simp [hfac_d p hp, add_comm]
        rw [hfp]
        set a : ℕ := q.factorization p
        obtain ⟨hlo_b, _, _⟩ := localSieveBase_bounds c hp_pr
        have hbase_p_pos : 0 < localSieveBase c p := lt_of_lt_of_le (by norm_num) hlo_b
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have h1mp_le1 : (1 - (p : ℝ)⁻¹) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
          have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          nlinarith
        have hterm_ub : ∀ k : ℕ, k ≠ 0 →
            normSievePrimePow c p k ≤ 4 * (nuCubic c (p ^ k) : ℝ) := by
          intro k hk
          unfold normSievePrimePow
          rw [ite_eq_right hk]
          have hsub_le : (nuCubic c (p ^ k) : ℝ) -
              ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (k + 1)) : ℝ) ≤ (nuCubic c (p ^ k) : ℝ) := by
            have : 0 ≤ ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (k + 1)) : ℝ) := by positivity
            linarith
          have hdiff_nn : 0 ≤ (nuCubic c (p ^ k) : ℝ) -
              ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (k + 1)) : ℝ) := by
            have hs : (nuCubic c (p ^ (k + 1)) : ℝ) ≤ (p : ℝ) * (nuCubic c (p ^ k) : ℝ) := by
              exact_mod_cast nuCubic_prime_pow_succ_le c hp_pr k
            have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg ((p : ℝ)⁻¹))
            have h2 : ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) * (nuCubic c (p ^ k) : ℝ)) =
                (p : ℝ)⁻¹ * (nuCubic c (p ^ k) : ℝ) := by field_simp [hp_pos.ne']
            have h3 : (p : ℝ)⁻¹ * (nuCubic c (p ^ k) : ℝ) ≤ 1 * (nuCubic c (p ^ k) : ℝ) :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (Nat.cast_nonneg _)
            linarith
          calc (1 - (p : ℝ)⁻¹) ^ 2 *
                ((nuCubic c (p ^ k) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (k + 1)) : ℝ)) /
                localSieveBase c p
              ≤ (1 * (nuCubic c (p ^ k) : ℝ)) / (1 / 4 : ℝ) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul h1mp_le1 hsub_le hdiff_nn zero_le_one) (by norm_num) hlo_b
            _ = 4 * (nuCubic c (p ^ k) : ℝ) := by ring
        by_cases ha0 : a = 0
        · rw [ha0, zero_add, normSievePrimePow_zero, mul_one]
          have h12 : normSievePrimePow c p 1 ≤ 12 := by
            calc normSievePrimePow c p 1 ≤ 4 * (nuCubic c (p ^ 1) : ℝ) := hterm_ub 1 one_ne_zero
              _ = 4 * (nuCubic c p : ℝ) := by rw [pow_one]
              _ ≤ 4 * 3 := by
                  have : (nuCubic c p : ℝ) ≤ 3 := by exact_mod_cast nuCubic_prime_le_three c hp_pr
                  linarith
              _ = 12 := by norm_num
          have hge1 : (1 : ℝ) ≤ if p ∣ D_abs then ((3 * D_abs + 1 : ℕ) : ℝ) else 1 := by
            split_ifs
            · exact_mod_cast (by omega : 1 ≤ 3 * D_abs + 1)
            · exact le_rfl
          calc normSievePrimePow c p 1 ≤ 1 * 12 := by linarith
            _ ≤ (if p ∣ D_abs then ((3 * D_abs + 1 : ℕ) : ℝ) else 1) * 12 :=
                mul_le_mul_of_nonneg_right hge1 (by norm_num)
        · by_cases hdvd_D : p ∣ D_abs
          · rw [ite_eq_left hdvd_D]
            have hlb_a := normSievePrimePow_ge_one_sub_inv_cubed c hp_pr ha0
            have h18 : (1 / 8 : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ 3 := by
              have hinv_half : (p : ℝ)⁻¹ ≤ 1 / 2 := by
                rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
              have hge_half : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
              calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
                _ ≤ (1 - (p : ℝ)⁻¹) ^ 3 := pow_le_pow_left₀ (by norm_num) hge_half 3
            have hnu_le_sw : (nuCubic c (p ^ a) : ℝ) ≤ 8 * normSievePrimePow c p a := by
              have := mul_le_mul_of_nonneg_right h18 (Nat.cast_nonneg (nuCubic c (p ^ a)))
              linarith
            have hub_a1 := hterm_ub (a + 1) (Nat.succ_ne_zero a)
            have hsucc : (nuCubic c (p ^ (a + 1)) : ℝ) ≤ (p : ℝ) * (nuCubic c (p ^ a) : ℝ) := by
              exact_mod_cast nuCubic_prime_pow_succ_le c hp_pr a
            have hp_le_D : (p : ℝ) ≤ (D_abs : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hdisc_pos hdvd_D
            calc normSievePrimePow c p (a + 1)
                ≤ 4 * (nuCubic c (p ^ (a + 1)) : ℝ) := hub_a1
              _ ≤ 4 * ((p : ℝ) * (nuCubic c (p ^ a) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsucc (by norm_num)
              _ ≤ 4 * ((D_abs : ℝ) * (8 * normSievePrimePow c p a)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hp_le_D hnu_le_sw (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                    (by norm_num)
              _ = 32 * (D_abs : ℝ) * normSievePrimePow c p a := by ring
              _ ≤ ((3 * D_abs + 1 : ℕ) : ℝ) * 12 * normSievePrimePow c p a := by
                  refine mul_le_mul_of_nonneg_right ?_ (normSievePrimePow_nonneg c hp_pr a)
                  push_cast; linarith
          · rw [ite_eq_right hdvd_D, one_mul]
            have hcop_D : Nat.Coprime p D_abs := hp_pr.coprime_iff_not_dvd.mpr hdvd_D
            have ha_ge1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
            have heq_same : normSievePrimePow c p (a + 1) = normSievePrimePow c p a := by
              unfold normSievePrimePow
              rw [ite_eq_right (Nat.succ_ne_zero a), ite_eq_right ha0,
                nuCubic_prime_pow_of_coprime_disc c hp_pr hcop_D (by omega : 1 ≤ a + 1),
                nuCubic_prime_pow_of_coprime_disc c hp_pr hcop_D (by omega : 1 ≤ a + 2),
                nuCubic_prime_pow_of_coprime_disc c hp_pr hcop_D ha_ge1]
            rw [heq_same]
            have hnn_a := normSievePrimePow_nonneg c hp_pr a
            linarith
    _ = (∏ p ∈ d.primeFactors, (if p ∣ D_abs then ((3 * D_abs + 1 : ℕ) : ℝ) else 1)) *
          ((12 : ℝ) ^ d.primeFactors.card *
            ∏ p ∈ d.primeFactors, normSievePrimePow c p (q.factorization p)) := by
        rw [h12_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    _ ≤ C_bad * ((12 : ℝ) ^ d.primeFactors.card *
          ∏ p ∈ d.primeFactors, normSievePrimePow c p (q.factorization p)) :=
        mul_le_mul_of_nonneg_right hbad_ge
          (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun p hp =>
              normSievePrimePow_nonneg c (Nat.prime_of_mem_primeFactors hp) _))

private lemma pow_168_card_primeFactors_le_rpow :
    ∃ C_168 : ℝ, 0 < C_168 ∧ ∀ {d : ℕ}, d ≠ 0 → Squarefree d →
      (168 : ℝ) ^ d.primeFactors.card ≤ C_168 * (d : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 168 * 168 ≤ N₀ := ⟨_, le_rfl⟩
  obtain ⟨C_168, hC_168⟩ : ∃ C_168 : ℝ, (168 : ℝ) ^ N₀ ≤ C_168 := ⟨_, le_rfl⟩
  have hC_pos : 0 < C_168 := lt_of_lt_of_le (by positivity) hC_168
  refine ⟨C_168, hC_pos, fun {d} hd0 hsq => ?_⟩
  have hd_prod : (d : ℝ) ^ (1 / 2 : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (1 / 2 : ℝ) := by
    have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    rw [hd_eq]
    induction d.primeFactors using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.prod_insert hq, Finset.prod_insert hq,
        Real.mul_rpow (Nat.cast_nonneg q) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
  have h168_prod : (168 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (168 : ℝ) := by simp
  rw [hd_prod, h168_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (· < N₀) (fun _ => (168 : ℝ)),
    ← Finset.prod_filter_mul_prod_filter_not d.primeFactors (· < N₀) (fun p => (p : ℝ) ^ (1 / 2 : ℝ))]
  have hsmall : (∏ _p ∈ d.primeFactors.filter (· < N₀), (168 : ℝ)) ≤
      C_168 * ∏ p ∈ d.primeFactors.filter (· < N₀), (p : ℝ) ^ (1 / 2 : ℝ) := by
    have hsub : d.primeFactors.filter (· < N₀) ⊆ Finset.range N₀ := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard_le : (d.primeFactors.filter (· < N₀)).card ≤ N₀ :=
      (Finset.card_le_card hsub).trans (by simp)
    have h1 : (∏ _p ∈ d.primeFactors.filter (· < N₀), (168 : ℝ)) ≤ C_168 := by
      calc (∏ _p ∈ d.primeFactors.filter (· < N₀), (168 : ℝ))
          = (168 : ℝ) ^ (d.primeFactors.filter (· < N₀)).card := by simp
        _ ≤ (168 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) hcard_le
        _ ≤ C_168 := hC_168
    have h2 : (1 : ℝ) ≤ ∏ p ∈ d.primeFactors.filter (· < N₀), (p : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) = ∏ _p ∈ d.primeFactors.filter (· < N₀), (1 : ℝ) := by simp
      rw [this]
      refine prod_le_prod_real_ct _ _ _ (fun _ _ => zero_le_one) fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      exact Real.one_le_rpow hp1 (by norm_num)
    calc (∏ _p ∈ d.primeFactors.filter (· < N₀), (168 : ℝ))
        ≤ C_168 * 1 := by linarith
      _ ≤ C_168 * ∏ p ∈ d.primeFactors.filter (· < N₀), (p : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left h2 hC_pos.le
  have hlarge : (∏ _p ∈ d.primeFactors.filter (fun p => ¬ p < N₀), (168 : ℝ)) ≤
      ∏ p ∈ d.primeFactors.filter (fun p => ¬ p < N₀), (p : ℝ) ^ (1 / 2 : ℝ) := by
    refine prod_le_prod_real_ct _ _ _ (fun _ _ => by norm_num) fun p hp => ?_
    have hp_ge : 168 * 168 ≤ p := hN₀.trans (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2)
    have hp_ge_r : (168 : ℝ) ^ 2 ≤ (p : ℝ) := by
      have : ((168 * 168 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      push_cast at this; linarith
    calc (168 : ℝ) = ((168 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (168 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hp_ge_r (by norm_num)
  calc (∏ _p ∈ d.primeFactors.filter (· < N₀), (168 : ℝ)) *
          (∏ _p ∈ d.primeFactors.filter (fun p => ¬ p < N₀), (168 : ℝ))
      ≤ (C_168 * ∏ p ∈ d.primeFactors.filter (· < N₀), (p : ℝ) ^ (1 / 2 : ℝ)) *
          (∏ p ∈ d.primeFactors.filter (fun p => ¬ p < N₀), (p : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ => by norm_num)
          (mul_nonneg hC_pos.le (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = C_168 * ((∏ p ∈ d.primeFactors.filter (· < N₀), (p : ℝ) ^ (1 / 2 : ℝ)) *
          (∏ p ∈ d.primeFactors.filter (fun p => ¬ p < N₀), (p : ℝ) ^ (1 / 2 : ℝ))) := by ring

private lemma nuCubic_le_sum_sqfree_sieveWeight {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_dom : ℝ, 0 < C_dom ∧ ∀ {m : ℕ}, m ≠ 0 →
      (nuCubic c m : ℝ) ≤
        C_dom * ∑ d ∈ m.divisors,
          (if d ≠ 0 ∧ Squarefree d then
            (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d)
          else 0) := by
  obtain ⟨C_bad, hCbad_pos, hsw_mul⟩ := sieveWeight_mul_squarefree_le hc
  obtain ⟨C_168, hC168_pos, h168⟩ := pow_168_card_primeFactors_le_rpow
  let C_dom : ℝ := (sieveBaseConst c)⁻¹ * C_bad * C_168
  have hCdom_pos : 0 < C_dom :=
    mul_pos (mul_pos (inv_pos.mpr (sieveBaseConst_pos c)) hCbad_pos) hC168_pos
  refine ⟨C_dom, hCdom_pos, fun {m} hm => ?_⟩
  have h1 := nuCubic_le_mul_sieveWeight_prod c hm
  rw [← sum_divisors_squarefree_prod_ct hm (fun p => 14 / (p : ℝ)), Finset.mul_sum] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  by_cases hdsq : d ≠ 0 ∧ Squarefree d
  · rw [ite_eq_left hdsq, ite_eq_left hdsq]
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    set q : ℕ := m / d
    have hdq : d * q = m := Nat.mul_div_cancel' hd_dvd
    have hq0 : q ≠ 0 := fun h0 => hm (by rw [← hdq, h0, mul_zero])
    have hprod14 : (∏ p ∈ d.primeFactors, (14 / (p : ℝ))) =
        (14 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq.2]
      rw [Finset.prod_div_distrib, hd_eq]; simp
    have hsw_le : sieveWeight c m ≤
        C_bad * (12 : ℝ) ^ d.primeFactors.card * sieveWeight c q := by
      rw [← hdq]; exact hsw_mul hdsq.1 hdsq.2 hq0
    have h168_d := h168 hdsq.1 hdsq.2
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdsq.1)
    have h168_pow : (12 : ℝ) ^ d.primeFactors.card * (14 : ℝ) ^ d.primeFactors.card =
        (168 : ℝ) ^ d.primeFactors.card := by
      rw [← mul_pow]; norm_num
    have hrpow_div : (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hd_pos]; norm_num
    rw [hprod14]
    calc (sieveBaseConst c)⁻¹ * sieveWeight c m * ((14 : ℝ) ^ d.primeFactors.card / (d : ℝ))
        ≤ (sieveBaseConst c)⁻¹ * (C_bad * (12 : ℝ) ^ d.primeFactors.card * sieveWeight c q) *
            ((14 : ℝ) ^ d.primeFactors.card / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsw_le (inv_nonneg.mpr (sieveBaseConst_pos c).le))
            (by positivity)
      _ = ((sieveBaseConst c)⁻¹ * C_bad) *
            (((12 : ℝ) ^ d.primeFactors.card * (14 : ℝ) ^ d.primeFactors.card) / (d : ℝ)) *
            sieveWeight c q := by ring
      _ = ((sieveBaseConst c)⁻¹ * C_bad) * ((168 : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
            sieveWeight c q := by rw [h168_pow]
      _ ≤ ((sieveBaseConst c)⁻¹ * C_bad) * ((C_168 * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ)) *
            sieveWeight c q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h168_d hd_pos.le)
              (mul_nonneg (inv_nonneg.mpr (sieveBaseConst_pos c).le) hCbad_pos.le))
            (sieveWeight_nonneg c q)
      _ = C_dom * (((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ)) * sieveWeight c q) := by
          dsimp [C_dom]; ring
      _ = C_dom * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c q) := by rw [hrpow_div]
  · rw [ite_eq_right hdsq, ite_eq_right hdsq, mul_zero, mul_zero]

/-- **Linear Summatory Bound on `nuCubic`**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), there exists `C_ν > 0` such that
`∑_{1 ≤ m ≤ M} nuCubic c m ≤ C_ν * M` for all `M ≥ 1`. -/
theorem sum_nuCubic_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ M : ℕ, 1 ≤ M →
      (∑ m ∈ Finset.Icc 1 M, (nuCubic c m : ℝ)) ≤ C_ν * (M : ℝ) := by
  obtain ⟨C_dom, hCdom_pos, hdom⟩ := nuCubic_le_sum_sqfree_sieveWeight hc
  obtain ⟨C_w, hCw_pos, hCw⟩ := abs_sum_sieveWeight_sub_le hc
  have hsw_ub : ∀ Q : ℕ, 1 ≤ Q →
      (∑ q ∈ Finset.Icc 1 Q, sieveWeight c q) ≤ (eulerProductAdic c + 2 * C_w) * (Q : ℝ) := by
    intro Q hQ
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hrp_le : (Q : ℝ) ^ (59 / 60 : ℝ) ≤ (Q : ℝ) := by
      calc (Q : ℝ) ^ (59 / 60 : ℝ) ≤ (Q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = (Q : ℝ) := Real.rpow_one _
    have habs := (abs_le.mp (hCw Q)).2
    have : C_w * ((Q : ℝ) ^ (59 / 60 : ℝ) + 1) ≤ 2 * C_w * (Q : ℝ) := by nlinarith
    linarith
  have hsum_32 : Summable (fun d : ℕ => (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let S_32 : ℝ := ∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ))
  have hS32_nn : 0 ≤ S_32 := tsum_nonneg fun d => by
    by_cases hd0 : d = 0
    · subst hd0; simp [Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
    · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  let C_ν : ℝ := C_dom * (eulerProductAdic c + 2 * C_w) * (S_32 + 1)
  have hCν_pos : 0 < C_ν := by
    dsimp [C_ν]
    have := eulerProductAdic_pos hc
    positivity
  refine ⟨C_ν, hCν_pos, fun M hM => ?_⟩
  have hstep1 :
      (∑ m ∈ Finset.Icc 1 M, (nuCubic c m : ℝ)) ≤
        C_dom * ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M,
          (if d ∣ m then (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    refine (hdom hm0).trans (mul_le_mul_of_nonneg_left ?_ hCdom_pos.le)
    have hsub_div : m.divisors ⊆ Finset.Icc 1 M := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hd)).trans hmM⟩
    calc (∑ d ∈ m.divisors,
            if d ≠ 0 ∧ Squarefree d then (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d) else 0)
        ≤ ∑ d ∈ m.divisors,
            (if d ∣ m then (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d) else 0) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [ite_eq_left (Nat.dvd_of_mem_divisors hd)]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (sieveWeight_nonneg c _)
      _ ≤ ∑ d ∈ Finset.Icc 1 M,
            (if d ∣ m then (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ => by
            split_ifs
            · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sieveWeight_nonneg c _)
            · exact le_rfl
  rw [Finset.sum_comm] at hstep1
  refine hstep1.trans ?_
  have hinner : ∀ d ∈ Finset.Icc 1 M,
      (∑ m ∈ Finset.Icc 1 M,
          if d ∣ m then (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d) else 0) ≤
        (eulerProductAdic c + 2 * C_w) * (M : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    set Q : ℕ := M / d
    have hQ1 : 1 ≤ Q := Nat.div_pos hdM hd1
    rw [← Finset.sum_filter]
    have hbij : (∑ m ∈ (Finset.Icc 1 M).filter (d ∣ ·),
        (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d)) =
        (d : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, sieveWeight c q := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d)
        (fun m hm => ?_)
        (fun m₁ hm₁ m₂ hm₂ heq => ?_)
        (fun q hq => ?_)
        (fun _ _ => rfl)
      · obtain ⟨hm_mem, hdm⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm_mem
        have hq_pos : 1 ≤ m / d := by
          have hm0 : m ≠ 0 := by omega
          exact Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← Nat.mul_div_cancel' hdm, h0, mul_zero])
        exact Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hmM⟩
      · obtain ⟨_, hd1'⟩ := Finset.mem_filter.mp hm₁
        obtain ⟨_, hd2'⟩ := Finset.mem_filter.mp hm₂
        rw [← Nat.mul_div_cancel' hd1', heq, Nat.mul_div_cancel' hd2']
      · obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
        refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hd1 hq1, (Nat.mul_le_mul_left d hqQ).trans (Nat.mul_div_le M d)⟩,
          Nat.dvd_mul_right d q⟩, Nat.mul_div_cancel_left q hd1⟩
    rw [hbij]
    have hQ_le : (Q : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have : Q * d ≤ M := mul_comm Q d ▸ Nat.mul_div_le M d
      exact_mod_cast this
    have hrp_comb : (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((d : ℝ))⁻¹ = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hd_pos]; norm_num
    have hκ_pos := eulerProductAdic_pos hc
    calc (d : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, sieveWeight c q
        ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((eulerProductAdic c + 2 * C_w) * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsw_ub Q hQ1) (Real.rpow_nonneg hd_pos.le _)
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((eulerProductAdic c + 2 * C_w) * ((M : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hQ_le (by positivity))
            (Real.rpow_nonneg hd_pos.le _)
      _ = (eulerProductAdic c + 2 * C_w) * (M : ℝ) * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = (eulerProductAdic c + 2 * C_w) * (M : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [hrp_comb]
  have hsum_d_le : (∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ (-(3 / 2 : ℝ))) ≤ S_32 := by
    refine hsum_32.sum_le_tsum (Finset.Icc 1 M) fun d _ => ?_
    by_cases hd0 : d = 0
    · subst hd0; simp [Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
    · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hκ_pos := eulerProductAdic_pos hc
  calc C_dom * ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
          (if d ∣ m then (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d) else 0)
      ≤ C_dom * ∑ d ∈ Finset.Icc 1 M,
          ((eulerProductAdic c + 2 * C_w) * (M : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hCdom_pos.le
    _ = C_dom * ((eulerProductAdic c + 2 * C_w) * (M : ℝ) *
          ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ C_dom * ((eulerProductAdic c + 2 * C_w) * (M : ℝ) * (S_32 + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hCdom_pos.le
    _ = C_ν * (M : ℝ) := by dsimp [C_ν]; ring

/-- **Logarithmic Interval Summatory Bound on `nuCubic c m / m`**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), there exists `C_ν_int > 0` such that for all
`1 ≤ R_lo ≤ R_hi`,
`∑_{⌈R_lo⌉₊ ≤ m ≤ ⌊R_hi⌋₊} nuCubic c m / m ≤ C_ν_int * (1 + log R_hi - log R_lo)`. -/
theorem sum_nuCubic_div_interval_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_ν_int : ℝ, 0 < C_ν_int ∧ ∀ {R_lo R_hi : ℝ}, 1 ≤ R_lo → R_lo ≤ R_hi →
      (∑ m ∈ Finset.Icc (Nat.ceil R_lo) (Nat.floor R_hi), (nuCubic c m : ℝ) / (m : ℝ)) ≤
        C_ν_int * (1 + Real.log R_hi - Real.log R_lo) := by
  obtain ⟨C_dom, hCdom_pos, hdom⟩ := nuCubic_le_sum_sqfree_sieveWeight hc
  obtain ⟨C_int, hCint_pos, hCint⟩ := abs_sum_sieveWeight_div_interval_approx hc
  have hsum_32 : Summable (fun d : ℕ => (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let S_32 : ℝ := ∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ))
  have hS32_nn : 0 ≤ S_32 := tsum_nonneg fun d => by
    by_cases hd0 : d = 0
    · subst hd0; simp [Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
    · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hκ_pos := eulerProductAdic_pos hc
  let C_ν_int : ℝ := C_dom * (eulerProductAdic c + C_int) * (S_32 + 1)
  have hCν_pos : 0 < C_ν_int := by dsimp [C_ν_int]; positivity
  refine ⟨C_ν_int, hCν_pos, fun {R_lo R_hi} hlo1 hle => ?_⟩
  set N₁ : ℕ := Nat.ceil R_lo
  set N₂ : ℕ := Nat.floor R_hi
  have hRlo_pos : 0 < R_lo := zero_lt_one.trans_le hlo1
  have hRhi_pos : 0 < R_hi := hRlo_pos.trans_le hle
  have hlog_nn : 0 ≤ Real.log R_hi - Real.log R_lo :=
    sub_nonneg.mpr (Real.log_le_log hRlo_pos hle)
  by_cases hN_emp : N₂ < N₁
  · rw [Finset.Icc_eq_empty (Nat.not_le.mpr hN_emp), Finset.sum_empty]
    exact mul_nonneg hCν_pos.le (by linarith)
  have hN_ord : N₁ ≤ N₂ := Nat.le_of_not_lt hN_emp
  have hN₁_ge1 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hRlo_pos).ne'
  have hN₂_ge1 : 1 ≤ N₂ := hN₁_ge1.trans hN_ord
  have hstep1 :
      (∑ m ∈ Finset.Icc N₁ N₂, (nuCubic c m : ℝ) / (m : ℝ)) ≤
        C_dom * ∑ m ∈ Finset.Icc N₁ N₂, ∑ d ∈ Finset.Icc 1 N₂,
          (if d ∣ m then
            (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := hN₁_ge1.trans (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ N₂ := (Finset.mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hd_step := div_le_div_of_nonneg_right (hdom hm0) hm_pos.le
    rw [mul_div_assoc, Finset.sum_div] at hd_step
    refine hd_step.trans (mul_le_mul_of_nonneg_left ?_ hCdom_pos.le)
    have hsub_div : m.divisors ⊆ Finset.Icc 1 N₂ := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hd)).trans hm2⟩
    calc (∑ d ∈ m.divisors,
            (if d ≠ 0 ∧ Squarefree d then
              (d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d)
            else 0) / (m : ℝ))
        ≤ ∑ d ∈ m.divisors,
            (if d ∣ m then
              (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))
            else 0) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
          rw [ite_eq_left hd_dvd]
          by_cases hdsq : d ≠ 0 ∧ Squarefree d
          · rw [ite_eq_left hdsq]
            have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
            have hq_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := by
              have : m / d ≠ 0 := fun h0 => hm0 (by rw [← Nat.mul_div_cancel' hd_dvd, h0, mul_zero])
              exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
            have hrp : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹ = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hd_pos]; norm_num
            rw [hm_eq]
            have halg : ((d : ℝ) ^ (-(1 / 2 : ℝ)) * sieveWeight c (m / d)) /
                ((d : ℝ) * ((m / d : ℕ) : ℝ)) =
                ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹) *
                  (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ)) := by
              field_simp [hd_pos.ne', hq_pos.ne']
            rw [halg, hrp]
          · rw [ite_eq_right hdsq, zero_div]
            exact mul_nonneg (Real.rpow_nonneg hd_pos.le _)
              (div_nonneg (sieveWeight_nonneg c _) (Nat.cast_nonneg _))
      _ ≤ ∑ d ∈ Finset.Icc 1 N₂,
            (if d ∣ m then
              (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))
            else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ => by
            split_ifs
            · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (div_nonneg (sieveWeight_nonneg c _) (Nat.cast_nonneg _))
            · exact le_rfl
  rw [Finset.sum_comm] at hstep1
  refine hstep1.trans ?_
  have hinner : ∀ d ∈ Finset.Icc 1 N₂,
      (∑ m ∈ Finset.Icc N₁ N₂,
          if d ∣ m then
            (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))
          else 0) ≤
        ((eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo)) *
          (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2 : d ≤ N₂ := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_le_Rhi : (d : ℝ) ≤ R_hi :=
      (by exact_mod_cast hd2 : (d : ℝ) ≤ (N₂ : ℝ)).trans (Nat.floor_le hRhi_pos.le)
    set Q_lo : ℝ := max 1 (R_lo / (d : ℝ))
    set Q_hi : ℝ := R_hi / (d : ℝ)
    have hQlo_1 : 1 ≤ Q_lo := le_max_left _ _
    have hQ_le : Q_lo ≤ Q_hi :=
      max_le ((one_le_div hd_pos).mpr hd_le_Rhi) (div_le_div_of_nonneg_right hle hd_pos.le)
    rw [← Finset.sum_filter]
    have hsub_q :
        (∑ m ∈ (Finset.Icc N₁ N₂).filter (d ∣ ·),
            (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))) ≤
          (d : ℝ) ^ (-(3 / 2 : ℝ)) *
            ∑ q ∈ Finset.Icc (Nat.ceil Q_lo) (Nat.floor Q_hi),
              sieveWeight c q / (q : ℝ) := by
      rw [Finset.mul_sum]
      have hinj : Set.InjOn (· / d) ((Finset.Icc N₁ N₂).filter (d ∣ ·)) := by
        intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        obtain ⟨_, hd1'⟩ := Finset.mem_filter.mp hm₁
        obtain ⟨_, hd2'⟩ := Finset.mem_filter.mp hm₂
        rw [← Nat.mul_div_cancel' hd1', heq, Nat.mul_div_cancel' hd2']
      have himg_eq :
          (∑ m ∈ (Finset.Icc N₁ N₂).filter (d ∣ ·),
              (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))) =
            ∑ q ∈ ((Finset.Icc N₁ N₂).filter (d ∣ ·)).image (· / d),
              (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c q / (q : ℝ)) :=
        (Finset.sum_image
          (f := fun q : ℕ => (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c q / (q : ℝ))) hinj).symm
      rw [himg_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
        fun _ _ _ => mul_nonneg (Real.rpow_nonneg hd_pos.le _)
          (div_nonneg (sieveWeight_nonneg c _) (Nat.cast_nonneg _))
      rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
      obtain ⟨hm_Icc, hdm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm_Icc
      have hmd_eq : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdm
      have hq_ge1 : 1 ≤ m / d := by
        have hm0 : m ≠ 0 := by omega
        exact Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← Nat.mul_div_cancel' hdm, h0, mul_zero])
      have hq_lo : Q_lo ≤ ((m / d : ℕ) : ℝ) := by
        refine max_le (by exact_mod_cast hq_ge1) ?_
        rw [div_le_iff₀ hd_pos, mul_comm, hmd_eq]
        exact (Nat.le_ceil R_lo).trans (by exact_mod_cast hm_lo)
      have hq_hi : ((m / d : ℕ) : ℝ) ≤ Q_hi := by
        rw [le_div_iff₀ hd_pos, mul_comm, hmd_eq]
        exact (by exact_mod_cast hm_hi : (m : ℝ) ≤ (N₂ : ℝ)).trans (Nat.floor_le hRhi_pos.le)
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hq_lo, Nat.le_floor hq_hi⟩
    have hlog_Q : Real.log Q_hi - Real.log Q_lo ≤ Real.log R_hi - Real.log R_lo := by
      have hge_rlo : R_lo / (d : ℝ) ≤ Q_lo := le_max_right _ _
      have hlog_ge : Real.log (R_lo / (d : ℝ)) ≤ Real.log Q_lo :=
        Real.log_le_log (div_pos hRlo_pos hd_pos) hge_rlo
      have hdiff_id : Real.log Q_hi - Real.log (R_lo / (d : ℝ)) =
          Real.log R_hi - Real.log R_lo := by
        dsimp [Q_hi]
        rw [Real.log_div hRhi_pos.ne' hd_pos.ne', Real.log_div hRlo_pos.ne' hd_pos.ne']
        ring
      linarith
    have hint_bd := (abs_le.mp (hCint hQlo_1 hQ_le)).2
    have hsum_q_le :
        (∑ q ∈ Finset.Icc (Nat.ceil Q_lo) (Nat.floor Q_hi), sieveWeight c q / (q : ℝ)) ≤
          (eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo) := by
      have h1 : eulerProductAdic c * (Real.log Q_hi - Real.log Q_lo) ≤
          eulerProductAdic c * (Real.log R_hi - Real.log R_lo) :=
        mul_le_mul_of_nonneg_left hlog_Q hκ_pos.le
      nlinarith
    calc (∑ m ∈ (Finset.Icc N₁ N₂).filter (d ∣ ·),
            (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ)))
        ≤ (d : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo)) :=
          hsub_q.trans (mul_le_mul_of_nonneg_left hsum_q_le (Real.rpow_nonneg hd_pos.le _))
      _ = ((eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo)) *
            (d : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  have hsum_d_le : (∑ d ∈ Finset.Icc 1 N₂, (d : ℝ) ^ (-(3 / 2 : ℝ))) ≤ S_32 := by
    refine hsum_32.sum_le_tsum (Finset.Icc 1 N₂) fun d _ => ?_
    by_cases hd0 : d = 0
    · subst hd0; simp [Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
    · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  calc C_dom * ∑ d ∈ Finset.Icc 1 N₂, ∑ m ∈ Finset.Icc N₁ N₂,
          (if d ∣ m then
            (d : ℝ) ^ (-(3 / 2 : ℝ)) * (sieveWeight c (m / d) / ((m / d : ℕ) : ℝ))
          else 0)
      ≤ C_dom * ∑ d ∈ Finset.Icc 1 N₂,
          (((eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo)) *
            (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hCdom_pos.le
    _ = C_dom * (((eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo)) *
          ∑ d ∈ Finset.Icc 1 N₂, (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ C_dom * (((eulerProductAdic c + C_int) * (1 + Real.log R_hi - Real.log R_lo)) *
          (S_32 + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (by positivity) (by linarith))) hCdom_pos.le
    _ = C_ν_int * (1 + Real.log R_hi - Real.log R_lo) := by dsimp [C_ν_int]; ring

/-! ### Section 3: Bézout Basis, 1D `OrdConnected`-Complement Slice Counting, and `q`-Riemann Sum -/

/-- For every primitive integer pair `z ∈ ℤ²`, there exists an integer Bézout partner `v ∈ ℤ²`
satisfying `det2 z v = 1` and `height2 v ≤ height2 z`. -/
lemma exists_bezout_partner {z : ℤ × ℤ} (hz : IsPrim2 z) :
    ∃ v : ℤ × ℤ, det2 z v = 1 ∧ height2 v ≤ height2 z := by
  have hgcd1 : (Int.gcd z.2 z.1 : ℤ) = 1 := by
    have : Int.gcd z.2 z.1 = Nat.gcd z.1.natAbs z.2.natAbs := by
      unfold Int.gcd; exact Nat.gcd_comm _ _
    rw [this, hz]; rfl
  have hab := Int.gcd_eq_gcd_ab z.2 z.1
  rw [hgcd1] at hab
  set a₀ : ℤ := Int.gcdA z.2 z.1
  set b₀ : ℤ := -Int.gcdB z.2 z.1
  have hdet0 : a₀ * z.2 - b₀ * z.1 = 1 := by
    dsimp [a₀, b₀]; linarith
  have hZ_pos : 1 ≤ height2 z := height2_pos_of_isPrim2 hz
  by_cases hcmp : z.1.natAbs ≤ z.2.natAbs
  · -- height2 z = z.2.natAbs ≥ 1
    have hZ_eq : height2 z = z.2.natAbs := max_eq_right hcmp
    have hz2_ne : z.2 ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    let k : ℤ := b₀ / z.2
    let v : ℤ × ℤ := (a₀ - k * z.1, b₀ - k * z.2)
    have hdet_v : det2 z v = 1 := by
      dsimp [v, det2]; linear_combination hdet0
    have hv2_mod : v.2 = b₀ % z.2 := by
      dsimp [v, k]; linarith [Int.mul_ediv_add_emod b₀ z.2]
    have hv2_lt : v.2.natAbs < z.2.natAbs := by
      rw [hv2_mod]
      have h0 : 0 ≤ b₀ % z.2 := Int.emod_nonneg b₀ hz2_ne
      have hlt : b₀ % z.2 < |z.2| := Int.emod_lt_abs b₀ hz2_ne
      have : ((b₀ % z.2).natAbs : ℤ) < (z.2.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonneg h0, Int.natCast_natAbs]
        exact hlt
      exact_mod_cast this
    have hv1_le : v.1.natAbs ≤ z.2.natAbs := by
      have hid : v.1 * z.2 = 1 + v.2 * z.1 := by
        dsimp [det2] at hdet_v; linarith
      have habs : (v.1 * z.2).natAbs = (1 + v.2 * z.1).natAbs := congrArg Int.natAbs hid
      rw [Int.natAbs_mul] at habs
      have htri : (1 + v.2 * z.1).natAbs ≤ 1 + v.2.natAbs * z.1.natAbs := by
        exact (Int.natAbs_add_le 1 (v.2 * z.1)).trans (by rw [Int.natAbs_mul]; rfl)
      have hprod_lt : v.1.natAbs * z.2.natAbs < (z.2.natAbs + 1) * z.2.natAbs := by
        have hstep : (v.2.natAbs + 1) * z.2.natAbs ≤ z.2.natAbs * z.2.natAbs :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul : v.2.natAbs * z.1.natAbs ≤ v.2.natAbs * z.2.natAbs :=
          Nat.mul_le_mul_left _ hcmp
        have hZ1 : 1 ≤ z.2.natAbs := by omega
        linarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hprod_lt)
    refine ⟨v, hdet_v, ?_⟩
    rw [hZ_eq]; exact max_le hv1_le hv2_lt.le
  · -- height2 z = z.1.natAbs > z.2.natAbs
    have hgt : z.2.natAbs < z.1.natAbs := Nat.lt_of_not_le hcmp
    have hZ_eq : height2 z = z.1.natAbs := max_eq_left hgt.le
    have hz1_ne : z.1 ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    let k : ℤ := a₀ / z.1
    let v : ℤ × ℤ := (a₀ - k * z.1, b₀ - k * z.2)
    have hdet_v : det2 z v = 1 := by
      dsimp [v, det2]; linear_combination hdet0
    have hv1_mod : v.1 = a₀ % z.1 := by
      dsimp [v, k]; linarith [Int.mul_ediv_add_emod a₀ z.1]
    have hv1_lt : v.1.natAbs < z.1.natAbs := by
      rw [hv1_mod]
      have h0 : 0 ≤ a₀ % z.1 := Int.emod_nonneg a₀ hz1_ne
      have hlt : a₀ % z.1 < |z.1| := Int.emod_lt_abs a₀ hz1_ne
      have : ((a₀ % z.1).natAbs : ℤ) < (z.1.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonneg h0, Int.natCast_natAbs]
        exact hlt
      exact_mod_cast this
    have hv2_le : v.2.natAbs ≤ z.1.natAbs := by
      have hid : v.2 * z.1 = v.1 * z.2 - 1 := by
        dsimp [det2] at hdet_v; linarith
      have habs : (v.2 * z.1).natAbs = (v.1 * z.2 - 1).natAbs := congrArg Int.natAbs hid
      rw [Int.natAbs_mul] at habs
      have htri : (v.1 * z.2 - 1).natAbs ≤ v.1.natAbs * z.2.natAbs + 1 := by
        rw [sub_eq_add_neg]
        exact (Int.natAbs_add_le (v.1 * z.2) (-1)).trans (by rw [Int.natAbs_mul]; simp)
      have hprod_lt : v.2.natAbs * z.1.natAbs < (z.1.natAbs + 1) * z.1.natAbs := by
        have hstep : (v.1.natAbs + 1) * z.1.natAbs ≤ z.1.natAbs * z.1.natAbs :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul : v.1.natAbs * z.2.natAbs ≤ v.1.natAbs * z.1.natAbs :=
          Nat.mul_le_mul_left _ hgt.le
        have hZ1 : 1 ≤ z.1.natAbs := by omega
        linarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hprod_lt)
    refine ⟨v, hdet_v, ?_⟩
    rw [hZ_eq]; exact max_le hv1_lt.le hv2_le

lemma bezout_coord_decomp {z v : ℤ × ℤ} (hd : det2 z v = 1) (η : ℤ × ℤ) :
    η = (det2 z η * v.1 + det2 η v * z.1, det2 z η * v.2 + det2 η v * z.2) := by
  unfold det2 at hd ⊢
  ext
  · dsimp; linear_combination -η.1 * hd
  · dsimp; linear_combination -η.2 * hd

lemma det2_bezout_coords {z v : ℤ × ℤ} (hd : det2 z v = 1) (p q : ℤ) :
    det2 z (q * v.1 + p * z.1, q * v.2 + p * z.2) = q ∧
      det2 (q * v.1 + p * z.1, q * v.2 + p * z.2) v = p := by
  unfold det2 at hd ⊢
  exact ⟨by linear_combination q * hd, by linear_combination p * hd⟩

/-- First `OrdConnected` piece of `{x : ℝ | 0 < a x² + b x + d}`. -/
private def quadPosPiece1 (a b d : ℝ) : Set ℝ :=
  if a ≤ 0 then {x : ℝ | 0 < a * x ^ 2 + b * x + d}
  else {x : ℝ | x ≤ -b / (2 * a) ∧ 0 < a * x ^ 2 + b * x + d}

/-- Second `OrdConnected` piece of `{x : ℝ | 0 < a x² + b x + d}`. -/
private def quadPosPiece2 (a b d : ℝ) : Set ℝ :=
  if a ≤ 0 then ∅
  else {x : ℝ | -b / (2 * a) ≤ x ∧ 0 < a * x ^ 2 + b * x + d}

private lemma quadPosPiece_union (a b d : ℝ) :
    quadPosPiece1 a b d ∪ quadPosPiece2 a b d = {x : ℝ | 0 < a * x ^ 2 + b * x + d} := by
  unfold quadPosPiece1 quadPosPiece2
  by_cases ha : a ≤ 0
  · simp [ha]
  · rw [ite_eq_right ha, ite_eq_right ha]
    ext x; simp only [Set.mem_union]; dsimp
    refine ⟨fun h => h.elim And.right And.right, fun h => ?_⟩
    rcases le_total x (-b / (2 * a)) with hle | hge
    · exact Or.inl ⟨hle, h⟩
    · exact Or.inr ⟨hge, h⟩

private lemma ordConnected_quadPosPiece1 (a b d : ℝ) :
    Set.OrdConnected (quadPosPiece1 a b d) := by
  unfold quadPosPiece1
  by_cases ha : a ≤ 0
  · rw [ite_eq_left ha]
    refine ⟨fun x hx z hz y hy => ?_⟩
    rw [Set.mem_Icc] at hy
    change 0 < a * x ^ 2 + b * x + d at hx
    change 0 < a * z ^ 2 + b * z + d at hz
    change 0 < a * y ^ 2 + b * y + d
    by_cases hxz : x = z
    · have : y = x := by linarith
      subst this; exact hx
    · have hlt : x < z := lt_of_le_of_ne (hy.1.trans hy.2) hxz
      have hlen : 0 < z - x := sub_pos.mpr hlt
      have hid : (z - x) * (a * y ^ 2 + b * y + d) =
          (z - y) * (a * x ^ 2 + b * x + d) + (y - x) * (a * z ^ 2 + b * z + d) +
            (-a) * (z - x) * (y - x) * (z - y) := by ring
      have h1 : 0 ≤ (z - y) * (a * x ^ 2 + b * x + d) :=
        mul_nonneg (by linarith) hx.le
      have h2 : 0 ≤ (y - x) * (a * z ^ 2 + b * z + d) :=
        mul_nonneg (by linarith) hz.le
      have hpos_sum : 0 < (z - y) * (a * x ^ 2 + b * x + d) +
          (y - x) * (a * z ^ 2 + b * z + d) := by
        by_cases hyx : y = x
        · subst hyx; simp [sub_self]; exact mul_pos hlen hx
        · have : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne hy.1 (Ne.symm hyx))
          linarith [mul_pos this hz]
      have h3 : 0 ≤ (-a) * (z - x) * (y - x) * (z - y) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hlen.le) (by linarith)) (by linarith)
      have hprod_pos : 0 < (z - x) * (a * y ^ 2 + b * y + d) := by linarith
      exact pos_of_mul_pos_right hprod_pos hlen.le
  · rw [ite_eq_right ha]
    have ha_pos : 0 < a := lt_of_not_ge ha
    refine ⟨fun x hx z hz y hy => ?_⟩
    rw [Set.mem_Icc] at hy
    obtain ⟨_, hfx⟩ := hx
    obtain ⟨hz_le, hfz⟩ := hz
    refine ⟨hy.2.trans hz_le, ?_⟩
    have hdiff : (a * y ^ 2 + b * y + d) - (a * z ^ 2 + b * z + d) =
        (z - y) * (-a * (y + z) - b) := by ring
    have hslope : 0 ≤ -a * (y + z) - b := by
      have h2a : y + z ≤ 2 * (-b / (2 * a)) := by linarith
      have hsimp : 2 * (-b / (2 * a)) = -b / a := by field_simp [ha_pos.ne']
      rw [hsimp, le_div_iff₀ ha_pos] at h2a
      linarith
    have : 0 ≤ (z - y) * (-a * (y + z) - b) := mul_nonneg (by linarith) hslope
    linarith

private lemma ordConnected_quadPosPiece2 (a b d : ℝ) :
    Set.OrdConnected (quadPosPiece2 a b d) := by
  unfold quadPosPiece2
  by_cases ha : a ≤ 0
  · rw [ite_eq_left ha]; exact Set.ordConnected_empty
  · rw [ite_eq_right ha]
    have ha_pos : 0 < a := lt_of_not_ge ha
    refine ⟨fun x hx z _ y hy => ?_⟩
    rw [Set.mem_Icc] at hy
    obtain ⟨hx_ge, hfx⟩ := hx
    refine ⟨hx_ge.trans hy.1, ?_⟩
    have hdiff : (a * y ^ 2 + b * y + d) - (a * x ^ 2 + b * x + d) =
        (y - x) * (a * (x + y) + b) := by ring
    have hslope : 0 ≤ a * (x + y) + b := by
      have h2a : 2 * (-b / (2 * a)) ≤ x + y := by linarith
      have hsimp : 2 * (-b / (2 * a)) = -b / a := by field_simp [ha_pos.ne']
      rw [hsimp, div_le_iff₀ ha_pos] at h2a
      linarith
    have : 0 ≤ (y - x) * (a * (x + y) + b) := mul_nonneg (by linarith) hslope
    linarith

/-- **Universal 1D `OrdConnected`-Complement Step-Interval Discrepancy Theorem**:
If `S ⊆ [-P, P]` (`P ≥ 0`) is measurable and `ℝ \ S = ⋃_{i : Fin M} C i` where each `C i` is
`OrdConnected`, then for every integer step `k ≥ 1`, the number of integers `n` with `k n ∈ S`
differs from `(volume S).toReal / k` by at most `2 M + 1`. -/
theorem abs_card_ap_sub_volume_of_ordConnected_compl {S : Set ℝ} {P : ℝ} {M : ℕ}
    {C : Fin M → Set ℝ} (hmeas : MeasurableSet S) (hP : 0 ≤ P)
    (hbdd : S ⊆ Set.Icc (-P) P) (hcompl : Sᶜ = ⋃ i : Fin M, C i)
    (hord : ∀ i : Fin M, Set.OrdConnected (C i)) {k : ℕ} (hk : 1 ≤ k) :
    let N : ℤ := (Nat.ceil P : ℤ) + 1
    |(((Finset.Icc (-N) N).filter (fun n : ℤ => ((k : ℝ) * (n : ℝ)) ∈ S)).card : ℝ) -
      (volume S).toReal / (k : ℝ)| ≤ (2 * M + 1 : ℝ) := by
  intro N
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hP_lt_N : P < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil P]
  have hN_pos : (0 : ℝ) < (N : ℝ) := hP.trans_lt hP_lt_N
  let I_step (n : ℤ) : Set ℝ := Set.Ico ((k : ℝ) * (n : ℝ)) ((k : ℝ) * ((n : ℝ) + 1))
  have hS_sub_big : S ⊆ Set.Ico ((k : ℝ) * ((-N : ℤ) : ℝ)) ((k : ℝ) * (((N + 1 : ℤ)) : ℝ)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp (hbdd hx)
    rw [Set.mem_Ico]
    push_cast
    constructor
    · have : (k : ℝ) * -(N : ℝ) ≤ 1 * -(N : ℝ) := by nlinarith
      linarith
    · have : 1 * ((N : ℝ) + 1) ≤ (k : ℝ) * ((N : ℝ) + 1) := by nlinarith
      linarith
  have hbig_eq : Set.Ico ((k : ℝ) * ((-N : ℤ) : ℝ)) ((k : ℝ) * (((N + 1 : ℤ)) : ℝ)) =
      ⋃ n ∈ Finset.Icc (-N) N, I_step n := by
    ext x
    simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_Icc, I_step]
    constructor
    · intro ⟨hlo, hhi⟩
      set n : ℤ := Int.floor (x / (k : ℝ))
      have hn_le : (n : ℝ) ≤ x / (k : ℝ) := Int.floor_le _
      have hlt_n1 : x / (k : ℝ) < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hx_ge : (k : ℝ) * (n : ℝ) ≤ x := by
        rwa [le_div_iff₀ hk_pos, mul_comm] at hn_le
      have hx_lt : x < (k : ℝ) * ((n : ℝ) + 1) := by
        rwa [div_lt_iff₀ hk_pos, mul_comm] at hlt_n1
      have hn_ge : -N ≤ n := by
        have : (k : ℝ) * ((-N : ℤ) : ℝ) < (k : ℝ) * ((n : ℝ) + 1) := hlo.trans_lt hx_lt
        have hlt_r : ((-N : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by
          push_cast at this ⊢; nlinarith
        have hlt_z : -N < n + 1 := by exact_mod_cast hlt_r
        omega
      have hn_le_N : n ≤ N := by
        have : (k : ℝ) * (n : ℝ) < (k : ℝ) * (((N + 1 : ℤ)) : ℝ) := hx_ge.trans_lt hhi
        have hlt_r : (n : ℝ) < (((N + 1 : ℤ)) : ℝ) := by nlinarith
        have hlt_z : n < N + 1 := by exact_mod_cast hlt_r
        omega
      exact ⟨n, ⟨hn_ge, hn_le_N⟩, hx_ge, hx_lt⟩
    · rintro ⟨n, ⟨hn1, hn2⟩, hx1, hx2⟩
      have h1 : ((-N : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2 : (n : ℝ) + 1 ≤ (((N + 1 : ℤ)) : ℝ) := by
        have : n + 1 ≤ N + 1 := by omega
        exact_mod_cast this
      exact ⟨(mul_le_mul_of_nonneg_left h1 hk_pos.le).trans hx1,
        hx2.trans_le (mul_le_mul_of_nonneg_left h2 hk_pos.le)⟩
  have hS_decomp : S = ⋃ n ∈ Finset.Icc (-N) N, (S ∩ I_step n) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      have hmem := hS_sub_big hx
      rw [hbig_eq, Set.mem_iUnion] at hmem
      rcases hmem with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨hn_mem, hxn⟩
      exact ⟨n, hn_mem, hx, hxn⟩
    · rintro ⟨n, _, hx, _⟩; exact hx
  have hdisj_step : Pairwise fun m n : ℤ => Disjoint (S ∩ I_step m) (S ∩ I_step n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun x ⟨_, hxm⟩ ⟨_, hxn⟩ => ?_
    rw [Set.mem_Ico] at hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by
        have : m + 1 ≤ n := by omega
        exact_mod_cast this
      have : (k : ℝ) * ((m : ℝ) + 1) ≤ (k : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left this hk_pos.le
      linarith
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by
        have : n + 1 ≤ m := by omega
        exact_mod_cast this
      have : (k : ℝ) * ((n : ℝ) + 1) ≤ (k : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left this hk_pos.le
      linarith
  have hvol_step : ∀ n : ℤ, volume (I_step n) = ENNReal.ofReal (k : ℝ) := fun n => by
    dsimp [I_step]
    rw [Real.volume_Ico]
    congr 1; ring
  have hvol_fin : ∀ n : ℤ, volume (S ∩ I_step n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (by rw [hvol_step n]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hvol_sum : (volume S).toReal / (k : ℝ) =
      ∑ n ∈ Finset.Icc (-N) N, (volume (S ∩ I_step n)).toReal / (k : ℝ) := by
    conv_lhs => rw [hS_decomp]
    rw [measure_biUnion_finset (fun m _ n _ hmn => hdisj_step hmn)
      (fun n _ => hmeas.inter measurableSet_Ico),
      ENNReal.toReal_sum (fun n _ => hvol_fin n), Finset.sum_div]
  have hcard_sum :
      (((Finset.Icc (-N) N).filter (fun n : ℤ => ((k : ℝ) * (n : ℝ)) ∈ S)).card : ℝ) =
        ∑ n ∈ Finset.Icc (-N) N, if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : ((k : ℝ) * (n : ℝ)) ∈ S <;> simp [h]
  rw [hcard_sum, hvol_sum, ← Finset.sum_sub_distrib]
  let isBdry (n : ℤ) : Prop := (∃ x ∈ I_step n, x ∈ S) ∧ (∃ y ∈ I_step n, y ∉ S)
  let B_set : Finset ℤ := (Finset.Icc (-N) N).filter isBdry
  have hzero_off_bdry : ∀ n ∈ Finset.Icc (-N) N, n ∉ B_set →
      (if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0) -
        (volume (S ∩ I_step n)).toReal / (k : ℝ) = 0 := by
    intro n hn hnb
    have hnot : ¬ isBdry n := fun hb => hnb (Finset.mem_filter.mpr ⟨hn, hb⟩)
    dsimp [isBdry] at hnot
    have hleft_in : (k : ℝ) * (n : ℝ) ∈ I_step n := by
      dsimp [I_step]; rw [Set.mem_Ico]; exact ⟨le_rfl, by linarith⟩
    by_cases hexS : ∃ x ∈ I_step n, x ∈ S
    · have hallS : ∀ y ∈ I_step n, y ∈ S := by
        intro y hy
        by_contra hny
        exact hnot ⟨hexS, ⟨y, hy, hny⟩⟩
      have hsubI : I_step n ⊆ S := hallS
      rw [ite_eq_left (hallS _ hleft_in), Set.inter_eq_right.mpr hsubI,
        hvol_step n, ENNReal.toReal_ofReal hk_pos.le, div_self hk_pos.ne', sub_self]
    · push Not at hexS
      have hemp : S ∩ I_step n = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxI⟩ => hexS x hxI hxS
      rw [ite_eq_right (hexS _ hleft_in), hemp, measure_empty, ENNReal.toReal_zero,
        zero_div, sub_self]
  have hterm_le1 : ∀ n : ℤ,
      |(if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0) -
        (volume (S ∩ I_step n)).toReal / (k : ℝ)| ≤ 1 := by
    intro n
    have hv_nn : 0 ≤ (volume (S ∩ I_step n)).toReal / (k : ℝ) := by positivity
    have hv_le1 : (volume (S ∩ I_step n)).toReal / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      have hle_m := ENNReal.toReal_mono (by rw [hvol_step n]; exact ENNReal.ofReal_ne_top)
        (measure_mono (Set.inter_subset_right : S ∩ I_step n ⊆ I_step n))
      rwa [hvol_step n, ENNReal.toReal_ofReal hk_pos.le] at hle_m
    split_ifs <;> [rw [abs_of_nonneg (by linarith)]; rw [zero_sub, abs_neg, abs_of_nonneg hv_nn]] <;>
      linarith
  have hsum_le_bdry :
      |∑ n ∈ Finset.Icc (-N) N,
          ((if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0) -
            (volume (S ∩ I_step n)).toReal / (k : ℝ))| ≤ (B_set.card : ℝ) := by
    have heq_b :
        (∑ n ∈ Finset.Icc (-N) N,
            ((if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0) -
              (volume (S ∩ I_step n)).toReal / (k : ℝ))) =
          ∑ n ∈ B_set,
            ((if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0) -
              (volume (S ∩ I_step n)).toReal / (k : ℝ)) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnb => hzero_off_bdry n hn hnb
    rw [heq_b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ B_set,
            |(if ((k : ℝ) * (n : ℝ)) ∈ S then (1 : ℝ) else 0) -
              (volume (S ∩ I_step n)).toReal / (k : ℝ)|
        ≤ ∑ _n ∈ B_set, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm_le1 n
      _ = (B_set.card : ℝ) := by simp
  -- Pigeonhole on even/odd boundary intervals via Fin (B_set.card / 2) → Fin M
  have hcard_bdry : B_set.card ≤ 2 * M + 1 := by
    let e : Fin B_set.card ↪o ℤ := B_set.orderEmbOfFin rfl
    set m : ℕ := B_set.card / 2
    have hm_idx : ∀ j : Fin m, 2 * j.val < B_set.card ∧ 2 * j.val + 1 < B_set.card := by
      intro j; have := j.isLt; dsimp [m] at this; omega
    have hy_ex : ∀ j : Fin m, ∃ y ∈ I_step (e ⟨2 * j.val, (hm_idx j).1⟩), y ∉ S := fun j =>
      (Finset.mem_filter.mp (B_set.orderEmbOfFin_mem rfl ⟨2 * j.val, (hm_idx j).1⟩)).2.2
    have hx_ex : ∀ j : Fin m, ∃ x ∈ I_step (e ⟨2 * j.val + 1, (hm_idx j).2⟩), x ∈ S := fun j =>
      (Finset.mem_filter.mp (B_set.orderEmbOfFin_mem rfl ⟨2 * j.val + 1, (hm_idx j).2⟩)).2.1
    choose y hy_in hy_notS using hy_ex
    choose x hx_in hx_S using hx_ex
    have hf_ex : ∀ j : Fin m, ∃ i : Fin M, y j ∈ C i := by
      intro j
      have hmem : y j ∈ Sᶜ := hy_notS j
      rw [hcompl, Set.mem_iUnion] at hmem
      exact hmem
    choose f hf_mem using hf_ex
    have hf_lt_ne : ∀ j₁ j₂ : Fin m, j₁ < j₂ → f j₁ ≠ f j₂ := by
      intro j₁ j₂ hlt_j hfj
      have hj_val : j₁.val < j₂.val := hlt_j
      have hord1 : e ⟨2 * j₁.val, (hm_idx j₁).1⟩ < e ⟨2 * j₁.val + 1, (hm_idx j₁).2⟩ :=
        e.strictMono (by show 2 * j₁.val < 2 * j₁.val + 1; omega)
      have hord2 : e ⟨2 * j₁.val + 1, (hm_idx j₁).2⟩ < e ⟨2 * j₂.val, (hm_idx j₂).1⟩ :=
        e.strictMono (by show 2 * j₁.val + 1 < 2 * j₂.val; omega)
      have hz1 : ((e ⟨2 * j₁.val, (hm_idx j₁).1⟩ : ℤ) : ℝ) + 1 ≤
          ((e ⟨2 * j₁.val + 1, (hm_idx j₁).2⟩ : ℤ) : ℝ) := by
        have : e ⟨2 * j₁.val, (hm_idx j₁).1⟩ + 1 ≤ e ⟨2 * j₁.val + 1, (hm_idx j₁).2⟩ := by omega
        exact_mod_cast this
      have hz2 : ((e ⟨2 * j₁.val + 1, (hm_idx j₁).2⟩ : ℤ) : ℝ) + 1 ≤
          ((e ⟨2 * j₂.val, (hm_idx j₂).1⟩ : ℤ) : ℝ) := by
        have : e ⟨2 * j₁.val + 1, (hm_idx j₁).2⟩ + 1 ≤ e ⟨2 * j₂.val, (hm_idx j₂).1⟩ := by omega
        exact_mod_cast this
      have hyx : y j₁ ≤ x j₁ := by
        have h1 := (Set.mem_Ico.mp (hy_in j₁)).2.le
        have h2 := (Set.mem_Ico.mp (hx_in j₁)).1
        have h3 := mul_le_mul_of_nonneg_left hz1 hk_pos.le
        linarith
      have hxy : x j₁ ≤ y j₂ := by
        have h1 := (Set.mem_Ico.mp (hx_in j₁)).2.le
        have h2 := (Set.mem_Ico.mp (hy_in j₂)).1
        have h3 := mul_le_mul_of_nonneg_left hz2 hk_pos.le
        linarith
      have hx_in_C : x j₁ ∈ C (f j₁) :=
        (hord (f j₁)).out (hf_mem j₁) (hfj ▸ hf_mem j₂) (Set.mem_Icc.mpr ⟨hyx, hxy⟩)
      have hx_in_compl : x j₁ ∈ Sᶜ := by
        rw [hcompl]; exact Set.mem_iUnion.mpr ⟨f j₁, hx_in_C⟩
      exact hx_in_compl (hx_S j₁)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hfj
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact False.elim (hf_lt_ne j₁ j₂ hlt hfj)
      · rfl
      · exact False.elim (hf_lt_ne j₂ j₁ hgt hfj.symm)
    have hm_le : m ≤ M := by
      simpa using Fintype.card_le_of_injective f hf_inj
    dsimp [m] at hm_le; omega
  exact hsum_le_bdry.trans (by exact_mod_cast hcard_bdry)

/-! ### Section 3B: `SL₂(ℤ)` Shear Volume, 1D Quadratic-Complement Slice Count, and `q`-Riemann Sum -/

private lemma lintegral_indicator_mul_left_ct {a : ℝ} (ha : a ≠ 0) {T : Set ℝ}
    (hT : MeasurableSet T) :
    (∫⁻ x : ℝ, T.indicator 1 (a * x)) = ENNReal.ofReal |a⁻¹| * ∫⁻ y : ℝ, T.indicator 1 y := by
  have hind : (fun x : ℝ => T.indicator (1 : ℝ → ENNReal) (a * x)) =
      ((a * ·) ⁻¹' T).indicator 1 := by
    ext x; by_cases h : a * x ∈ T <;> simp [h]
  rw [hind, lintegral_indicator_one (hT.preimage (by fun_prop)),
    Real.volume_preimage_mul_left ha, lintegral_indicator_one hT]

/-- Measure preservation of 2D Lebesgue measure under any `SL₂(ℝ)` shear
`(s, u) ↦ (s * v₁ + u * z₁, s * v₂ + u * z₂)` with `v₁ * z₂ - v₂ * z₁ = 1`. -/
lemma volume_sl2_shear_eq {v1 v2 z1 z2 : ℝ} (hd : v1 * z2 - v2 * z1 = 1)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume {p : ℝ × ℝ | (p.1 * v1 + p.2 * z1, p.1 * v2 + p.2 * z2) ∈ S} = volume S := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * v1 + p.2 * z1, p.1 * v2 + p.2 * z2)
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  have hpre_meas : MeasurableSet (g ⁻¹' S) := hg_meas hS
  change volume (g ⁻¹' S) = volume S
  rw [← lintegral_indicator_one hpre_meas, ← lintegral_indicator_one hS,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod _ (measurable_one.indicator hpre_meas).aemeasurable]
  have hind : ∀ s u : ℝ, (g ⁻¹' S).indicator (1 : ℝ × ℝ → ENNReal) (s, u) =
      S.indicator (1 : ℝ × ℝ → ENNReal) (s * v1 + u * z1, s * v2 + u * z2) := by
    intro s u; by_cases h : (s * v1 + u * z1, s * v2 + u * z2) ∈ S <;> simp [g, h]
  simp_rw [hind]
  by_cases hz2 : z2 ≠ 0
  · have hstep1 : ∀ s : ℝ,
        (∫⁻ u : ℝ, S.indicator 1 (s * v1 + u * z1, s * v2 + u * z2)) =
          ENNReal.ofReal |z2⁻¹| *
            ∫⁻ y : ℝ, S.indicator 1 (z2⁻¹ * s + (z1 / z2) * y, y) := by
      intro s
      let T : Set ℝ := {y : ℝ | (z2⁻¹ * s + (z1 / z2) * y, y) ∈ S}
      have hT : MeasurableSet T := hS.preimage (by fun_prop)
      have heq_u : ∀ u : ℝ, S.indicator (1 : ℝ × ℝ → ENNReal) (s * v1 + u * z1, s * v2 + u * z2) =
          ((fun w => w + s * v2) ⁻¹' T).indicator 1 (z2 * u) := by
        intro u
        have harg : s * v1 + u * z1 = z2⁻¹ * s + (z1 / z2) * (z2 * u + s * v2) := by
          field_simp [hz2]; linear_combination s * hd
        have hy : s * v2 + u * z2 = z2 * u + s * v2 := by ring
        by_cases h : (z2 * u + s * v2) ∈ T
        · have h' : (s * v1 + u * z1, s * v2 + u * z2) ∈ S := by
            rw [harg, hy]; exact h
          have hm : z2 * u ∈ (fun w => w + s * v2) ⁻¹' T := h
          rw [Set.indicator_of_mem h', Set.indicator_of_mem hm]; rfl
        · have h' : (s * v1 + u * z1, s * v2 + u * z2) ∉ S := by
            rw [harg, hy]; exact h
          have hm : z2 * u ∉ (fun w => w + s * v2) ⁻¹' T := h
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem hm]
      simp_rw [heq_u]
      rw [lintegral_indicator_mul_left_ct hz2 (hT.preimage (by fun_prop))]
      congr 1
      have hsh : (fun w : ℝ => ((fun w => w + s * v2) ⁻¹' T).indicator (1 : ℝ → ENNReal) w) =
          fun w : ℝ => T.indicator 1 (w + s * v2) := by
        ext w; by_cases h : w + s * v2 ∈ T
        · have hm : w ∈ (fun w => w + s * v2) ⁻¹' T := h
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]; rfl
        · have hm : w ∉ (fun w => w + s * v2) ⁻¹' T := h
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
      rw [hsh, lintegral_add_right_eq_self (fun y : ℝ => T.indicator (1 : ℝ → ENNReal) y) (s * v2)]
      refine lintegral_congr fun y => ?_
      by_cases h : y ∈ T
      · have h' : (z2⁻¹ * s + (z1 / z2) * y, y) ∈ S := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
      · have h' : (z2⁻¹ * s + (z1 / z2) * y, y) ∉ S := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hstep1]
    rw [lintegral_const_mul _ (by
      have hm : Measurable (fun p : ℝ × ℝ => S.indicator (1 : ℝ × ℝ → ENNReal)
          (z2⁻¹ * p.1 + (z1 / z2) * p.2, p.2)) :=
        (measurable_one.indicator hS).comp (by fun_prop)
      exact hm.lintegral_prod_right')]
    have hm2 : AEMeasurable (fun p : ℝ × ℝ => S.indicator (1 : ℝ × ℝ → ENNReal)
        (z2⁻¹ * p.1 + (z1 / z2) * p.2, p.2)) (volume.prod volume) :=
      ((measurable_one.indicator hS).comp (by fun_prop)).aemeasurable
    rw [lintegral_lintegral_swap hm2]
    have hstep2 : ∀ y : ℝ,
        (∫⁻ s : ℝ, S.indicator 1 (z2⁻¹ * s + (z1 / z2) * y, y)) =
          ENNReal.ofReal |z2| * ∫⁻ x : ℝ, S.indicator 1 (x, y) := by
      intro y
      let T : Set ℝ := {x : ℝ | (x, y) ∈ S}
      have hT : MeasurableSet T := hS.preimage (by fun_prop)
      have heq_s : ∀ s : ℝ, S.indicator (1 : ℝ × ℝ → ENNReal) (z2⁻¹ * s + (z1 / z2) * y, y) =
          ((fun w => w + (z1 / z2) * y) ⁻¹' T).indicator 1 (z2⁻¹ * s) := by
        intro s
        by_cases h : z2⁻¹ * s + (z1 / z2) * y ∈ T
        · have h' : (z2⁻¹ * s + (z1 / z2) * y, y) ∈ S := h
          have hm : z2⁻¹ * s ∈ (fun w => w + (z1 / z2) * y) ⁻¹' T := h
          rw [Set.indicator_of_mem h', Set.indicator_of_mem hm]; rfl
        · have h' : (z2⁻¹ * s + (z1 / z2) * y, y) ∉ S := h
          have hm : z2⁻¹ * s ∉ (fun w => w + (z1 / z2) * y) ⁻¹' T := h
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem hm]
      simp_rw [heq_s]
      rw [lintegral_indicator_mul_left_ct (inv_ne_zero hz2) (hT.preimage (by fun_prop)), inv_inv]
      congr 1
      have hsh : (fun w : ℝ => ((fun w => w + (z1 / z2) * y) ⁻¹' T).indicator (1 : ℝ → ENNReal) w) =
          fun w : ℝ => T.indicator 1 (w + (z1 / z2) * y) := by
        ext w; by_cases h : w + (z1 / z2) * y ∈ T
        · have hm : w ∈ (fun w => w + (z1 / z2) * y) ⁻¹' T := h
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]; rfl
        · have hm : w ∉ (fun w => w + (z1 / z2) * y) ⁻¹' T := h
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
      rw [hsh, lintegral_add_right_eq_self
        (fun x : ℝ => T.indicator (1 : ℝ → ENNReal) x) ((z1 / z2) * y)]
      refine lintegral_congr fun x => ?_
      by_cases h : x ∈ T
      · have h' : (x, y) ∈ S := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
      · have h' : (x, y) ∉ S := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hstep2, lintegral_const_mul _ ((measurable_one.indicator hS).lintegral_prod_left')]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ hz2,
      abs_one, ENNReal.ofReal_one, one_mul,
      lintegral_prod_symm _ (measurable_one.indicator hS).aemeasurable]
  · push Not at hz2
    have hv2z1 : v2 * z1 = -1 := by rw [hz2] at hd; linarith
    have hz1 : z1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv2z1; norm_num at hv2z1
    have hv2 : v2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv2z1; norm_num at hv2z1
    have hv2_eq : v2 = -z1⁻¹ := by field_simp [hz1]; linarith
    simp only [hz2, mul_zero, add_zero]
    have hstep1 : ∀ s : ℝ,
        (∫⁻ u : ℝ, S.indicator 1 (s * v1 + u * z1, s * v2)) =
          ENNReal.ofReal |z1⁻¹| * ∫⁻ x : ℝ, S.indicator 1 (x, s * v2) := by
      intro s
      let T : Set ℝ := {x : ℝ | (x, s * v2) ∈ S}
      have hT : MeasurableSet T := hS.preimage (by fun_prop)
      have heq_u : ∀ u : ℝ, S.indicator (1 : ℝ × ℝ → ENNReal) (s * v1 + u * z1, s * v2) =
          ((fun w => w + s * v1) ⁻¹' T).indicator 1 (z1 * u) := by
        intro u; rw [mul_comm u z1, add_comm (s * v1)]
        by_cases h : z1 * u + s * v1 ∈ T
        · have h' : (z1 * u + s * v1, s * v2) ∈ S := h
          have hm : z1 * u ∈ (fun w => w + s * v1) ⁻¹' T := h
          rw [Set.indicator_of_mem h', Set.indicator_of_mem hm]; rfl
        · have h' : (z1 * u + s * v1, s * v2) ∉ S := h
          have hm : z1 * u ∉ (fun w => w + s * v1) ⁻¹' T := h
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem hm]
      simp_rw [heq_u]
      rw [lintegral_indicator_mul_left_ct hz1 (hT.preimage (by fun_prop))]
      congr 1
      have hsh : (fun w : ℝ => ((fun w => w + s * v1) ⁻¹' T).indicator (1 : ℝ → ENNReal) w) =
          fun w : ℝ => T.indicator 1 (w + s * v1) := by
        ext w; by_cases h : w + s * v1 ∈ T
        · have hm : w ∈ (fun w => w + s * v1) ⁻¹' T := h
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]; rfl
        · have hm : w ∉ (fun w => w + s * v1) ⁻¹' T := h
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
      rw [hsh, lintegral_add_right_eq_self (fun x : ℝ => T.indicator (1 : ℝ → ENNReal) x) (s * v1)]
      refine lintegral_congr fun x => ?_
      by_cases h : x ∈ T
      · have h' : (x, s * v2) ∈ S := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
      · have h' : (x, s * v2) ∉ S := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hstep1]
    rw [lintegral_const_mul _ (by
      have hm : Measurable (fun p : ℝ × ℝ => S.indicator (1 : ℝ × ℝ → ENNReal)
          (p.2, p.1 * v2)) := (measurable_one.indicator hS).comp (by fun_prop)
      exact hm.lintegral_prod_right')]
    have hm2 : AEMeasurable (fun p : ℝ × ℝ => S.indicator (1 : ℝ × ℝ → ENNReal)
        (p.2, p.1 * v2)) (volume.prod volume) :=
      ((measurable_one.indicator hS).comp (by fun_prop)).aemeasurable
    rw [lintegral_lintegral_swap hm2]
    have hstep2 : ∀ x : ℝ,
        (∫⁻ s : ℝ, S.indicator 1 (x, s * v2)) =
          ENNReal.ofReal |z1| * ∫⁻ y : ℝ, S.indicator 1 (x, y) := by
      intro x
      let T : Set ℝ := {y : ℝ | (x, y) ∈ S}
      have hT : MeasurableSet T := hS.preimage (by fun_prop)
      have heq_s : ∀ s : ℝ, S.indicator (1 : ℝ × ℝ → ENNReal) (x, s * v2) =
          T.indicator 1 (v2 * s) := by
        intro s; rw [mul_comm s v2]
        by_cases h : v2 * s ∈ T
        · have h' : (x, v2 * s) ∈ S := h
          rw [Set.indicator_of_mem h', Set.indicator_of_mem h]; rfl
        · have h' : (x, v2 * s) ∉ S := h
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
      simp_rw [heq_s]
      rw [lintegral_indicator_mul_left_ct hv2 hT, hv2_eq, inv_neg, inv_inv, abs_neg]
      congr 1
    simp_rw [hstep2, lintegral_const_mul _ ((measurable_one.indicator hS).lintegral_prod_right')]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ hz1,
      abs_one, ENNReal.ofReal_one, one_mul,
      lintegral_prod _ (measurable_one.indicator hS).aemeasurable]

/-- 1D Bézout slice `{u : ℝ | chamberDenom ch c z (s • v + u • z) ≤ R}`. -/
def chamberSliceSet (ch : Bool) (c : CubicCoeffs) (z v : ℤ × ℤ) (s R : ℝ) : Set ℝ :=
  {u : ℝ | chamberDenom ch c (z.1, z.2)
    (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) ≤ R}

/-- 1D affine ray denominator `t ↦ chamberDenom ch c z (v + t • z)`. -/
def rayDenom (ch : Bool) (c : CubicCoeffs) (z v : ℤ × ℤ) (t : ℝ) : ℝ :=
  chamberDenom ch c (z.1, z.2)
    ((v.1 : ℝ) + t * (z.1 : ℝ), (v.2 : ℝ) + t * (z.2 : ℝ))

lemma measurableSet_chamberSliceSet (ch : Bool) (c : CubicCoeffs) (z v : ℤ × ℤ) (s R : ℝ) :
    MeasurableSet (chamberSliceSet ch c z v s R) := by
  unfold chamberSliceSet
  have hc : Continuous (fun u : ℝ => chamberDenom ch c (z.1, z.2)
      (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ))) := by
    cases ch <;> (dsimp [chamberDenom]; unfold pairDenom; fun_prop)
  exact (isClosed_le hc continuous_const).measurableSet

lemma continuous_rayDenom (ch : Bool) (c : CubicCoeffs) (z v : ℤ × ℤ) :
    Continuous (rayDenom ch c z v) := by
  unfold rayDenom
  cases ch <;> (dsimp [chamberDenom]; unfold pairDenom; fun_prop)

lemma evalCubic_ne_zero_of_noRatRoot {c : CubicCoeffs} (hc : NoRatRoot c)
    {z : ℤ × ℤ} (hz : z ≠ (0, 0)) : evalCubic c z.1 z.2 ≠ 0 := by
  refine hc z.1 z.2 ?_
  by_contra h
  push Not at h
  exact hz (Prod.ext h.1 h.2)

lemma one_le_abs_realCubic_of_noRatRoot {c : CubicCoeffs} (hc : NoRatRoot c)
    {z : ℤ × ℤ} (hz : IsPrim2 z) :
    1 ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by
  have hne : z ≠ (0, 0) := by
    intro h0; have := height2_pos_of_isPrim2 hz; simp [h0, height2] at this
  have hev_ne := evalCubic_ne_zero_of_noRatRoot hc hne
  have h1 : (1 : ℤ) ≤ |evalCubic c z.1 z.2| := Int.one_le_abs hev_ne
  have heq : realCubic c (z.1 : ℝ) (z.2 : ℝ) = (evalCubic c z.1 z.2 : ℝ) := by
    unfold realCubic evalCubic; push_cast; ring
  rw [heq, ← Int.cast_abs]
  exact_mod_cast h1

lemma max_abs_intCast_eq_height2 (z : ℤ × ℤ) :
    max |(z.1 : ℝ)| |(z.2 : ℝ)| = (height2 z : ℝ) := by
  unfold height2
  have h1 : ((z.1.natAbs : ℕ) : ℝ) = |(z.1 : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h2 : ((z.2.natAbs : ℕ) : ℝ) = |(z.2 : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [Nat.cast_max, h1, h2]

lemma abs_det_mul_norms_le_chamberDenom (ch : Bool) (c : CubicCoeffs) (z η : ℝ × ℝ) :
    |η.1 * z.2 - η.2 * z.1| * max |z.1| |z.2| * max |η.1| |η.2| ≤
      chamberDenom ch c z η := by
  cases ch
  · dsimp [chamberDenom]; unfold pairDenom
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (abs_nonneg _))
  · dsimp [chamberDenom]; unfold pairDenom
    have hneg : |z.1 * η.2 - z.2 * η.1| = |η.1 * z.2 - η.2 * z.1| := by
      rw [show z.1 * η.2 - z.2 * η.1 = -(η.1 * z.2 - η.2 * z.1) by ring, abs_neg]
    calc |η.1 * z.2 - η.2 * z.1| * max |z.1| |z.2| * max |η.1| |η.2|
        = (|z.1 * η.2 - z.2 * η.1| * max |η.1| |η.2|) * max |z.1| |z.2| := by
          rw [hneg]; ring
      _ ≤ max (|z.1 * η.2 - z.2 * η.1| * max |η.1| |η.2|)
            |z.1 * η.1 ^ 2 + z.2 * ((c.a1 : ℝ) * η.1 ^ 2 + (c.a2 : ℝ) * η.1 * η.2 +
              (c.a3 : ℝ) * η.2 ^ 2)| * max |z.1| |z.2| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (abs_nonneg _))

lemma half_le_rayDenom (ch : Bool) (c : CubicCoeffs) {z v : ℤ × ℤ} (hd : det2 z v = 1) (t : ℝ) :
    1 / 2 ≤ rayDenom ch c z v t := by
  have hdet_r : ((v.1 : ℝ) + t * (z.1 : ℝ)) * (z.2 : ℝ) -
      ((v.2 : ℝ) + t * (z.2 : ℝ)) * (z.1 : ℝ) = 1 := by
    have hdr : (v.1 : ℝ) * (z.2 : ℝ) - (v.2 : ℝ) * (z.1 : ℝ) = 1 := by
      unfold det2 at hd; exact_mod_cast hd
    linear_combination hdr
  have h2 := det_sq_le_two_chamberDenom ch c (z.1, z.2)
    ((v.1 : ℝ) + t * (z.1 : ℝ), (v.2 : ℝ) + t * (z.2 : ℝ))
  rw [hdet_r] at h2
  unfold rayDenom; linarith

lemma exists_quadratic_le_rayDenom (ch : Bool) (c : CubicCoeffs) {z : ℤ × ℤ}
    (hz : IsPrim2 z) (v : ℤ × ℤ) :
    ∃ t₀ : ℝ, |t₀| ≤ (height2 v : ℝ) / (height2 z : ℝ) ∧
      ∀ t : ℝ, ((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| / coeffBoundLb c) *
          (t - t₀) ^ 2 ≤ rayDenom ch c z v t := by
  have hZ_pos : (0 : ℝ) < (height2 z : ℝ) := Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz)
  have hclb_pos : 0 < coeffBoundLb c := coeffBoundLb_pos c
  have hZ_eq := max_abs_intCast_eq_height2 z
  have hV_eq := max_abs_intCast_eq_height2 v
  rcases max_choice |(z.1 : ℝ)| |(z.2 : ℝ)| with hc1 | hc2
  · have hz1_abs : |(z.1 : ℝ)| = (height2 z : ℝ) := hc1.symm.trans hZ_eq
    have hz1_ne : (z.1 : ℝ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hz1_abs; linarith
    refine ⟨-(v.1 : ℝ) / (z.1 : ℝ), ?_, fun t => ?_⟩
    · rw [abs_div, abs_neg, hz1_abs]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      rw [← hV_eq]; exact le_max_left _ _
    · have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (z.1, z.2)
        ((v.1 : ℝ) + t * (z.1 : ℝ), (v.2 : ℝ) + t * (z.2 : ℝ))
      rw [hZ_eq] at hcub
      have hcoord : (height2 z : ℝ) * |t - (-(v.1 : ℝ) / (z.1 : ℝ))| ≤
          max |(v.1 : ℝ) + t * (z.1 : ℝ)| |(v.2 : ℝ) + t * (z.2 : ℝ)| := by
        refine le_trans ?_ (le_max_left _ _)
        rw [← hz1_abs, ← abs_mul]
        have : (z.1 : ℝ) * (t - -(v.1 : ℝ) / (z.1 : ℝ)) = (v.1 : ℝ) + t * (z.1 : ℝ) := by
          field_simp [hz1_ne]; ring
        rw [this]
      have hsq : (height2 z : ℝ) ^ 2 * (t - (-(v.1 : ℝ) / (z.1 : ℝ))) ^ 2 ≤
          (max |(v.1 : ℝ) + t * (z.1 : ℝ)| |(v.2 : ℝ) + t * (z.2 : ℝ)|) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hcoord 2
        rwa [mul_pow, sq_abs] at this
      have hmul := (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans hcub
      rw [div_mul_eq_mul_div, div_le_iff₀ hclb_pos]
      unfold rayDenom
      have hpos_cancel : (height2 z : ℝ) *
          (((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| *
            (t - -(v.1 : ℝ) / (z.1 : ℝ)) ^ 2) -
            rayDenom ch c z v t * coeffBoundLb c) ≤ 0 := by
        unfold rayDenom; linarith
      nlinarith
  · have hz2_abs : |(z.2 : ℝ)| = (height2 z : ℝ) := hc2.symm.trans hZ_eq
    have hz2_ne : (z.2 : ℝ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hz2_abs; linarith
    refine ⟨-(v.2 : ℝ) / (z.2 : ℝ), ?_, fun t => ?_⟩
    · rw [abs_div, abs_neg, hz2_abs]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      rw [← hV_eq]; exact le_max_right _ _
    · have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (z.1, z.2)
        ((v.1 : ℝ) + t * (z.1 : ℝ), (v.2 : ℝ) + t * (z.2 : ℝ))
      rw [hZ_eq] at hcub
      have hcoord : (height2 z : ℝ) * |t - (-(v.2 : ℝ) / (z.2 : ℝ))| ≤
          max |(v.1 : ℝ) + t * (z.1 : ℝ)| |(v.2 : ℝ) + t * (z.2 : ℝ)| := by
        refine le_trans ?_ (le_max_right _ _)
        rw [← hz2_abs, ← abs_mul]
        have : (z.2 : ℝ) * (t - -(v.2 : ℝ) / (z.2 : ℝ)) = (v.2 : ℝ) + t * (z.2 : ℝ) := by
          field_simp [hz2_ne]; ring
        rw [this]
      have hsq : (height2 z : ℝ) ^ 2 * (t - (-(v.2 : ℝ) / (z.2 : ℝ))) ^ 2 ≤
          (max |(v.1 : ℝ) + t * (z.1 : ℝ)| |(v.2 : ℝ) + t * (z.2 : ℝ)|) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hcoord 2
        rwa [mul_pow, sq_abs] at this
      have hmul := (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans hcub
      rw [div_mul_eq_mul_div, div_le_iff₀ hclb_pos]
      unfold rayDenom
      have hpos_cancel : (height2 z : ℝ) *
          (((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| *
            (t - -(v.2 : ℝ) / (z.2 : ℝ)) ^ 2) -
            rayDenom ch c z v t * coeffBoundLb c) ≤ 0 := by
        unfold rayDenom; linarith
      nlinarith

/-- Explicit coordinate bound `P` ensuring `chamberSliceSet ch c z v s R ⊆ [-P, P]`. -/
lemma chamberSliceSet_subset_Icc (ch : Bool) {c : CubicCoeffs} (hc : NoRatRoot c)
    {z v : ℤ × ℤ} (hz : IsPrim2 z) (s : ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    let P : ℝ := |s| * (height2 v : ℝ) + Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
    0 ≤ P ∧ chamberSliceSet ch c z v s R ⊆ Set.Icc (-P) P := by
  intro P
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨hP_nn, fun u hu => ?_⟩
  change chamberDenom ch c (z.1, z.2)
    (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) ≤ R at hu
  have hZ1 : (1 : ℝ) ≤ (height2 z : ℝ) := by exact_mod_cast height2_pos_of_isPrim2 hz
  have hfc1 : 1 ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := one_le_abs_realCubic_of_noRatRoot hc hz
  have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (z.1, z.2)
    (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ))
  rw [max_abs_intCast_eq_height2 z] at hcub
  set H : ℝ := max |s * (v.1 : ℝ) + u * (z.1 : ℝ)| |s * (v.2 : ℝ) + u * (z.2 : ℝ)|
  have hH_sq : H ^ 2 ≤ coeffBoundLb c * (height2 z : ℝ) * R := by
    calc H ^ 2 = H ^ 2 * 1 := (mul_one _).symm
      _ ≤ H ^ 2 * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| :=
          mul_le_mul_of_nonneg_left hfc1 (sq_nonneg H)
      _ ≤ coeffBoundLb c * (height2 z : ℝ) *
            chamberDenom ch c (z.1, z.2)
              (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) := hcub
      _ ≤ coeffBoundLb c * (height2 z : ℝ) * R :=
          mul_le_mul_of_nonneg_left hu (mul_nonneg (coeffBoundLb_pos c).le (by positivity))
  have hH_le : H ≤ Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R) :=
    Real.le_sqrt_of_sq_le hH_sq
  have huZ_le : |u| * (height2 z : ℝ) ≤ P := by
    have hZ_eq := max_abs_intCast_eq_height2 z
    have hV_eq := max_abs_intCast_eq_height2 v
    rcases max_choice |(z.1 : ℝ)| |(z.2 : ℝ)| with hc1 | hc2
    · have hz1 : |(z.1 : ℝ)| = (height2 z : ℝ) := hc1.symm.trans hZ_eq
      have hv1 : |(v.1 : ℝ)| ≤ (height2 v : ℝ) := hV_eq ▸ le_max_left _ _
      have h1 : |s * (v.1 : ℝ) + u * (z.1 : ℝ)| ≤ H := le_max_left _ _
      have htri : |u * (z.1 : ℝ)| ≤ |s * (v.1 : ℝ) + u * (z.1 : ℝ)| + |s * (v.1 : ℝ)| := by
        have heq_sub : u * (z.1 : ℝ) = (s * (v.1 : ℝ) + u * (z.1 : ℝ)) - s * (v.1 : ℝ) := by ring
        have hs := abs_sub (s * (v.1 : ℝ) + u * (z.1 : ℝ)) (s * (v.1 : ℝ))
        rwa [← heq_sub] at hs
      rw [abs_mul, hz1, abs_mul] at htri
      have hsv : |s| * |(v.1 : ℝ)| ≤ |s| * (height2 v : ℝ) :=
        mul_le_mul_of_nonneg_left hv1 (abs_nonneg s)
      dsimp [P]; linarith
    · have hz2 : |(z.2 : ℝ)| = (height2 z : ℝ) := hc2.symm.trans hZ_eq
      have hv2 : |(v.2 : ℝ)| ≤ (height2 v : ℝ) := hV_eq ▸ le_max_right _ _
      have h2 : |s * (v.2 : ℝ) + u * (z.2 : ℝ)| ≤ H := le_max_right _ _
      have htri : |u * (z.2 : ℝ)| ≤ |s * (v.2 : ℝ) + u * (z.2 : ℝ)| + |s * (v.2 : ℝ)| := by
        have heq_sub : u * (z.2 : ℝ) = (s * (v.2 : ℝ) + u * (z.2 : ℝ)) - s * (v.2 : ℝ) := by ring
        have hs := abs_sub (s * (v.2 : ℝ) + u * (z.2 : ℝ)) (s * (v.2 : ℝ))
        rwa [← heq_sub] at hs
      rw [abs_mul, hz2, abs_mul] at htri
      have hsv : |s| * |(v.2 : ℝ)| ≤ |s| * (height2 v : ℝ) :=
        mul_le_mul_of_nonneg_left hv2 (abs_nonneg s)
      dsimp [P]; linarith
  have hu_le : |u| ≤ P := by
    have : |u| * 1 ≤ |u| * (height2 z : ℝ) := mul_le_mul_of_nonneg_left hZ1 (abs_nonneg u)
    linarith
  exact Set.mem_Icc.mpr (abs_le.mp hu_le)

/-- Every 1D slice `chamberSliceSet ch c z v s R` is cut out by `8` quadratic inequalities in `u`,
so its complement in `ℝ` is a union of `16` `OrdConnected` pieces. -/
private lemma exists_ordConnected_compl_chamberSliceSet (ch : Bool) (c : CubicCoeffs)
    (z v : ℤ × ℤ) (s R : ℝ) :
    ∃ C : Fin 16 → Set ℝ,
      (chamberSliceSet ch c z v s R)ᶜ = ⋃ i : Fin 16, C i ∧
        ∀ i : Fin 16, Set.OrdConnected (C i) := by
  suffices hquad : ∃ (A B D : Fin 8 → ℝ),
      ∀ u : ℝ, u ∈ chamberSliceSet ch c z v s R ↔
        ∀ j : Fin 8, A j * u ^ 2 + B j * u + D j ≤ 0 by
    rcases hquad with ⟨A, B, D, hiff⟩
    let idx8 (i : Fin 16) : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩
    let C : Fin 16 → Set ℝ := fun i =>
      if i.val < 8 then quadPosPiece1 (A (idx8 i)) (B (idx8 i)) (D (idx8 i))
      else quadPosPiece2 (A (idx8 i)) (B (idx8 i)) (D (idx8 i))
    refine ⟨C, ?_, fun i => ?_⟩
    · ext u
      simp only [Set.mem_compl_iff, hiff, not_forall, not_le, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        have hmem : u ∈ quadPosPiece1 (A j) (B j) (D j) ∪ quadPosPiece2 (A j) (B j) (D j) := by
          rw [quadPosPiece_union]; exact hj
        rcases hmem with h1 | h2
        · refine ⟨⟨j.val, by omega⟩, ?_⟩
          have hlt : (⟨j.val, by omega⟩ : Fin 16).val < 8 := j.isLt
          have hid : idx8 ⟨j.val, by omega⟩ = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
          dsimp [C]; rw [ite_eq_left hlt, hid]; exact h1
        · refine ⟨⟨j.val + 8, by omega⟩, ?_⟩
          have hid : idx8 ⟨j.val + 8, by omega⟩ = j := Fin.ext (by
            change (j.val + 8) % 8 = j.val
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
          dsimp [C]
          rw [hid]; exact h2
      · rintro ⟨i, hi⟩
        refine ⟨idx8 i, ?_⟩
        dsimp [C] at hi
        by_cases hlt : i.val < 8
        · rw [ite_eq_left hlt] at hi
          have : u ∈ quadPosPiece1 (A (idx8 i)) (B (idx8 i)) (D (idx8 i)) ∪
              quadPosPiece2 (A (idx8 i)) (B (idx8 i)) (D (idx8 i)) := Or.inl hi
          rwa [quadPosPiece_union] at this
        · rw [ite_eq_right hlt] at hi
          have : u ∈ quadPosPiece1 (A (idx8 i)) (B (idx8 i)) (D (idx8 i)) ∪
              quadPosPiece2 (A (idx8 i)) (B (idx8 i)) (D (idx8 i)) := Or.inr hi
          rwa [quadPosPiece_union] at this
    · dsimp [C]
      split_ifs
      · exact ordConnected_quadPosPiece1 _ _ _
      · exact ordConnected_quadPosPiece2 _ _ _
  set z1 : ℝ := (z.1 : ℝ)
  set z2 : ℝ := (z.2 : ℝ)
  set v1 : ℝ := (v.1 : ℝ)
  set v2 : ℝ := (v.2 : ℝ)
  set Z : ℝ := max |z1| |z2|
  have habs_mul_le : ∀ (X Y : ℝ), |X| * |Y| ≤ R ↔
      (X * Y - R ≤ 0 ∧ -(X * Y) - R ≤ 0) := fun X Y => by
    rw [← abs_mul, abs_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  cases ch
  · set D0 : ℝ := |s * (v1 * z2 - v2 * z1)| * Z
    set Az : ℝ := (c.a1 : ℝ) * z1 ^ 2 + (c.a2 : ℝ) * z1 * z2 + (c.a3 : ℝ) * z2 ^ 2
    set q0 : ℝ := s * (v1 * z1 ^ 2 + v2 * Az)
    set q1 : ℝ := z1 * z1 ^ 2 + z2 * Az
    let A : Fin 8 → ℝ := ![
      0, 0, 0, 0,
      q1 * z1, -(q1 * z1), q1 * z2, -(q1 * z2)]
    let B : Fin 8 → ℝ := ![
      D0 * z1, -(D0 * z1), D0 * z2, -(D0 * z2),
      q0 * z1 + q1 * (s * v1), -(q0 * z1 + q1 * (s * v1)),
      q0 * z2 + q1 * (s * v2), -(q0 * z2 + q1 * (s * v2))]
    let D : Fin 8 → ℝ := ![
      D0 * (s * v1) - R, -(D0 * (s * v1)) - R,
      D0 * (s * v2) - R, -(D0 * (s * v2)) - R,
      q0 * (s * v1) - R, -(q0 * (s * v1)) - R,
      q0 * (s * v2) - R, -(q0 * (s * v2)) - R]
    refine ⟨A, B, D, fun u => ?_⟩
    change pairDenom c (z1, z2) (s * v1 + u * z1, s * v2 + u * z2) ≤ R ↔ _
    unfold pairDenom
    have hD_eq : |(s * v1 + u * z1) * z2 - (s * v2 + u * z2) * z1| * max |z1| |z2| = |D0| := by
      have : (s * v1 + u * z1) * z2 - (s * v2 + u * z2) * z1 = s * (v1 * z2 - v2 * z1) := by ring
      rw [this]
      have hD0_nn : 0 ≤ D0 := by dsimp [D0, Z]; positivity
      rw [abs_of_nonneg hD0_nn]
    have hQ_eq : (s * v1 + u * z1) * z1 ^ 2 + (s * v2 + u * z2) * Az = q0 + q1 * u := by
      dsimp [q0, q1]; ring
    change max (|(s * v1 + u * z1) * z2 - (s * v2 + u * z2) * z1| * max |z1| |z2|)
        |(s * v1 + u * z1) * z1 ^ 2 + (s * v2 + u * z2) * Az| *
        max |s * v1 + u * z1| |s * v2 + u * z2| ≤ R ↔ _
    rw [hD_eq, hQ_eq]
    have hmax4 : max |D0| |q0 + q1 * u| * max |s * v1 + u * z1| |s * v2 + u * z2| ≤ R ↔
        (|D0| * |s * v1 + u * z1| ≤ R ∧ |D0| * |s * v2 + u * z2| ≤ R ∧
          |q0 + q1 * u| * |s * v1 + u * z1| ≤ R ∧ |q0 + q1 * u| * |s * v2 + u * z2| ≤ R) := by
      rw [max_mul_of_nonneg _ _ (le_max_of_le_left (abs_nonneg _)), max_le_iff,
        mul_max_of_nonneg _ _ (abs_nonneg _), max_le_iff,
        mul_max_of_nonneg _ _ (abs_nonneg _), max_le_iff, and_assoc]
    rw [hmax4, habs_mul_le, habs_mul_le, habs_mul_le, habs_mul_le]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩⟩ j
      fin_cases j <;> dsimp [A, B, D] <;> linarith
    · intro hj
      have h0 := hj 0; have h1 := hj 1; have h2 := hj 2; have h3 := hj 3
      have h4 := hj 4; have h5 := hj 5; have h6 := hj 6; have h7 := hj 7
      dsimp [A, B, D] at h0 h1 h2 h3 h4 h5 h6 h7
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · set D0 : ℝ := |s * (v1 * z2 - v2 * z1)| * Z
    have hD0_nn : 0 ≤ D0 := by dsimp [D0, Z]; positivity
    set c11 : ℝ := z1 + z2 * (c.a1 : ℝ)
    set c12 : ℝ := z2 * (c.a2 : ℝ)
    set c22 : ℝ := z2 * (c.a3 : ℝ)
    set q2_2 : ℝ := (c11 * z1 ^ 2 + c12 * z1 * z2 + c22 * z2 ^ 2) * Z
    set q2_1 : ℝ := (2 * c11 * (s * v1) * z1 + c12 * ((s * v1) * z2 + (s * v2) * z1) +
      2 * c22 * (s * v2) * z2) * Z
    set q2_0 : ℝ := (c11 * (s * v1) ^ 2 + c12 * (s * v1) * (s * v2) + c22 * (s * v2) ^ 2) * Z
    let A : Fin 8 → ℝ := ![0, 0, 0, 0, q2_2, -q2_2, 0, 0]
    let B : Fin 8 → ℝ := ![
      D0 * z1, -(D0 * z1), D0 * z2, -(D0 * z2),
      q2_1, -q2_1, D0 * z1, D0 * z1]
    let D : Fin 8 → ℝ := ![
      D0 * (s * v1) - R, -(D0 * (s * v1)) - R,
      D0 * (s * v2) - R, -(D0 * (s * v2)) - R,
      q2_0 - R, -q2_0 - R,
      D0 * (s * v1) - R, D0 * (s * v1) - R]
    refine ⟨A, B, D, fun u => ?_⟩
    change pairDenom c (s * v1 + u * z1, s * v2 + u * z2) (z1, z2) ≤ R ↔ _
    unfold pairDenom
    have hD_eq : |z1 * (s * v2 + u * z2) - z2 * (s * v1 + u * z1)| =
        |s * (v1 * z2 - v2 * z1)| := by
      have : z1 * (s * v2 + u * z2) - z2 * (s * v1 + u * z1) = -(s * (v1 * z2 - v2 * z1)) := by
        ring
      rw [this, abs_neg]
    have hQ2_eq :
        |(s * v1 + u * z1) ^ 2 * z1 +
            ((c.a1 : ℝ) * (s * v1 + u * z1) ^ 2 +
              (c.a2 : ℝ) * (s * v1 + u * z1) * (s * v2 + u * z2) +
              (c.a3 : ℝ) * (s * v2 + u * z2) ^ 2) * z2| * Z =
          |q2_2 * u ^ 2 + q2_1 * u + q2_0| := by
      have hZ0 : 0 ≤ Z := le_max_of_le_left (abs_nonneg _)
      rw [← abs_of_nonneg hZ0, ← abs_mul]
      congr 1; dsimp [q2_2, q2_1, q2_0, c11, c12, c22]; ring
    change max (|z1 * (s * v2 + u * z2) - z2 * (s * v1 + u * z1)| *
          max |s * v1 + u * z1| |s * v2 + u * z2|)
        |z1 * (s * v1 + u * z1) ^ 2 +
          z2 * ((c.a1 : ℝ) * (s * v1 + u * z1) ^ 2 +
            (c.a2 : ℝ) * (s * v1 + u * z1) * (s * v2 + u * z2) +
            (c.a3 : ℝ) * (s * v2 + u * z2) ^ 2)| * Z ≤ R ↔ _
    rw [hD_eq, max_mul_of_nonneg _ _ (le_max_of_le_left (abs_nonneg _)), max_le_iff]
    have hQ2_comm :
        |z1 * (s * v1 + u * z1) ^ 2 +
            z2 * ((c.a1 : ℝ) * (s * v1 + u * z1) ^ 2 +
              (c.a2 : ℝ) * (s * v1 + u * z1) * (s * v2 + u * z2) +
              (c.a3 : ℝ) * (s * v2 + u * z2) ^ 2)| * Z =
          |q2_2 * u ^ 2 + q2_1 * u + q2_0| := by
      rw [← hQ2_eq]; congr 2; ring
    rw [hQ2_comm]
    have hD_term : |s * (v1 * z2 - v2 * z1)| * max |s * v1 + u * z1| |s * v2 + u * z2| * Z =
        |D0| * max |s * v1 + u * z1| |s * v2 + u * z2| := by
      rw [abs_of_nonneg hD0_nn]; dsimp [D0]; ring
    rw [hD_term, mul_max_of_nonneg _ _ (abs_nonneg _), max_le_iff,
      habs_mul_le, habs_mul_le, abs_le]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨h5, h4⟩⟩ j
      fin_cases j <;> dsimp [A, B, D] <;> linarith
    · intro hj
      have h0 := hj 0; have h1 := hj 1; have h2 := hj 2; have h3 := hj 3
      have h4 := hj 4; have h5 := hj 5
      dsimp [A, B, D] at h0 h1 h2 h3 h4 h5
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩

/-- **1D Bézout Slice Discrepancy Bound (`≤ 33`)**:
For every primitive outer vector `z` (`NoRatRoot c`) and every `s ∈ ℝ`, `R ≥ 0`, the integer count
on `chamberSliceSet ch c z v s R` differs from its 1D Lebesgue measure by at most `33`. -/
theorem abs_card_int_chamberSliceSet_sub_volume_le (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z : ℤ × ℤ} (hz : IsPrim2 z) (v : ℤ × ℤ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    let P : ℝ := |s| * (height2 v : ℝ) + Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
    let N : ℤ := (Nat.ceil P : ℤ) + 1
    |(((Finset.Icc (-N) N).filter
        (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v s R)).card : ℝ) -
      (volume (chamberSliceSet ch c z v s R)).toReal| ≤ 33 := by
  intro P N
  obtain ⟨hP_nn, hbdd⟩ := chamberSliceSet_subset_Icc ch hc hz s hR
  obtain ⟨C, hcompl, hord⟩ := exists_ordConnected_compl_chamberSliceSet ch c z v s R
  have h1 := abs_card_ap_sub_volume_of_ordConnected_compl
    (measurableSet_chamberSliceSet ch c z v s R) hP_nn hbdd hcompl hord (k := 1) le_rfl
  dsimp only at h1
  have h2 : |(((Finset.Icc (-N) N).filter
        (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v s R)).card : ℝ) -
      (volume (chamberSliceSet ch c z v s R)).toReal| ≤ (2 * (16 : ℕ) + 1 : ℝ) := by
    simpa only [Nat.cast_one, one_mul, div_one] using h1
  exact h2.trans (by norm_num)

lemma volume_chamberSliceSet_neg (ch : Bool) (c : CubicCoeffs) (z v : ℤ × ℤ) (s R : ℝ) :
    volume (chamberSliceSet ch c z v (-s) R) = volume (chamberSliceSet ch c z v s R) := by
  have hpre : chamberSliceSet ch c z v (-s) R = (- ·) ⁻¹' chamberSliceSet ch c z v s R := by
    ext u
    change chamberDenom ch c (z.1, z.2)
        ((-s) * (v.1 : ℝ) + u * (z.1 : ℝ), (-s) * (v.2 : ℝ) + u * (z.2 : ℝ)) ≤ R ↔
      chamberDenom ch c (z.1, z.2)
        (s * (v.1 : ℝ) + (-u) * (z.1 : ℝ), s * (v.2 : ℝ) + (-u) * (z.2 : ℝ)) ≤ R
    have hsm := chamberDenom_smul ch c 1 (-1) ((z.1 : ℝ), (z.2 : ℝ))
      (s * (v.1 : ℝ) + (-u) * (z.1 : ℝ), s * (v.2 : ℝ) + (-u) * (z.2 : ℝ))
    dsimp at hsm
    have harg1 : (1 * (z.1 : ℝ), 1 * (z.2 : ℝ)) = ((z.1 : ℝ), (z.2 : ℝ)) := by ext <;> simp
    have harg2 : ((-1 : ℝ) * (s * (v.1 : ℝ) + (-u) * (z.1 : ℝ)),
        (-1 : ℝ) * (s * (v.2 : ℝ) + (-u) * (z.2 : ℝ))) =
      ((-s) * (v.1 : ℝ) + u * (z.1 : ℝ), (-s) * (v.2 : ℝ) + u * (z.2 : ℝ)) := by
      ext <;> dsimp <;> ring
    rw [harg1, harg2] at hsm
    rw [hsm]; norm_num
  rw [hpre, Measure.measure_preimage_neg]

lemma volume_chamberSliceSet_of_pos (ch : Bool) (c : CubicCoeffs) {z v : ℤ × ℤ}
    (hd : det2 z v = 1) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    volume (chamberSliceSet ch c z v s R) =
      ENNReal.ofReal s *
        volume {t : ℝ | s ≤ Real.sqrt (R / rayDenom ch c z v t)} := by
  have hpre : chamberSliceSet ch c z v s R =
      (fun u => s⁻¹ * u) ⁻¹' {t : ℝ | s ≤ Real.sqrt (R / rayDenom ch c z v t)} := by
    ext u
    change chamberDenom ch c (z.1, z.2)
        (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) ≤ R ↔
      s ≤ Real.sqrt (R / rayDenom ch c z v (s⁻¹ * u))
    have hsm := chamberDenom_smul ch c 1 s ((z.1 : ℝ), (z.2 : ℝ))
      ((v.1 : ℝ) + (s⁻¹ * u) * (z.1 : ℝ), (v.2 : ℝ) + (s⁻¹ * u) * (z.2 : ℝ))
    dsimp at hsm
    have harg1 : (1 * (z.1 : ℝ), 1 * (z.2 : ℝ)) = ((z.1 : ℝ), (z.2 : ℝ)) := by ext <;> simp
    have harg2 : (s * ((v.1 : ℝ) + (s⁻¹ * u) * (z.1 : ℝ)),
        s * ((v.2 : ℝ) + (s⁻¹ * u) * (z.2 : ℝ))) =
      (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) := by
      ext <;> dsimp <;> field_simp [hs.ne']
    rw [harg1, harg2, one_pow, one_mul] at hsm
    rw [hsm]
    change s ^ 2 * rayDenom ch c z v (s⁻¹ * u) ≤ R ↔ _
    have hray_pos : 0 < rayDenom ch c z v (s⁻¹ * u) :=
      lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd (s⁻¹ * u))
    rw [← le_div_iff₀ hray_pos, Real.le_sqrt hs.le (div_nonneg hR hray_pos.le)]
  rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero hs.ne'), inv_inv, abs_of_pos hs]

/-- **2D Star-Volume to 1D Ray Integral Identity**:
When `det2 z v = 1`, `volume {η : chamberDenom ch c z η ≤ R}` equals
`∫⁻ t : ℝ, ENNReal.ofReal (R / rayDenom ch c z v t)`. -/
theorem volume_chamberStar_eq_lintegral_ray (ch : Bool) (c : CubicCoeffs)
    {z v : ℤ × ℤ} (hd : det2 z v = 1) {R : ℝ} (hR : 0 ≤ R) :
    volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R} =
      ∫⁻ t : ℝ, ENNReal.ofReal (R / rayDenom ch c z v t) := by
  set S : Set (ℝ × ℝ) := {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}
  have hS_meas : MeasurableSet S := by
    have hc : Continuous (fun η : ℝ × ℝ => chamberDenom ch c (z.1, z.2) η) := by
      cases ch <;> (dsimp [chamberDenom]; unfold pairDenom; fun_prop)
    exact (isClosed_le hc continuous_const).measurableSet
  have hdr : (v.1 : ℝ) * (z.2 : ℝ) - (v.2 : ℝ) * (z.1 : ℝ) = 1 := by
    unfold det2 at hd; exact_mod_cast hd
  rw [← volume_sl2_shear_eq hdr hS_meas]
  let Pre : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (p.1 * (v.1 : ℝ) + p.2 * (z.1 : ℝ), p.1 * (v.2 : ℝ) + p.2 * (z.2 : ℝ)) ∈ S}
  have hPre_meas : MeasurableSet Pre := hS_meas.preimage (by fun_prop)
  change volume Pre = _
  rw [← lintegral_indicator_one hPre_meas,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod _ (measurable_one.indicator hPre_meas).aemeasurable]
  have hae_s : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hslice_s : ∀ᵐ s : ℝ ∂volume,
      (∫⁻ u : ℝ, Pre.indicator 1 (s, u)) =
        ∫⁻ t : ℝ, ENNReal.ofReal |s| *
          {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v t}.indicator (fun _ => (1 : ENNReal)) s := by
    filter_upwards [hae_s] with s hs
    have hind_u : (fun u : ℝ => Pre.indicator (1 : ℝ × ℝ → ENNReal) (s, u)) =
        (chamberSliceSet ch c z v s R).indicator 1 := by
      ext u
      by_cases h : u ∈ chamberSliceSet ch c z v s R
      · have h' : (s, u) ∈ Pre := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h]; rfl
      · have h' : (s, u) ∉ Pre := h
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
    rw [hind_u, lintegral_indicator_one (measurableSet_chamberSliceSet ch c z v s R)]
    let T_s : Set ℝ := {t : ℝ | s ^ 2 ≤ R / rayDenom ch c z v t}
    have hTs_meas : MeasurableSet T_s :=
      (isClosed_le continuous_const
        (continuous_const.div (continuous_rayDenom ch c z v) fun t =>
          (lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)).ne')).measurableSet
    have hpre_eq : chamberSliceSet ch c z v s R = (fun u => s⁻¹ * u) ⁻¹' T_s := by
      ext u
      change chamberDenom ch c (z.1, z.2)
          (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) ≤ R ↔
        s ^ 2 ≤ R / rayDenom ch c z v (s⁻¹ * u)
      have hsm := chamberDenom_smul ch c 1 s ((z.1 : ℝ), (z.2 : ℝ))
        ((v.1 : ℝ) + (s⁻¹ * u) * (z.1 : ℝ), (v.2 : ℝ) + (s⁻¹ * u) * (z.2 : ℝ))
      dsimp at hsm
      have harg1 : (1 * (z.1 : ℝ), 1 * (z.2 : ℝ)) = ((z.1 : ℝ), (z.2 : ℝ)) := by ext <;> simp
      have harg2 : (s * ((v.1 : ℝ) + (s⁻¹ * u) * (z.1 : ℝ)),
          s * ((v.2 : ℝ) + (s⁻¹ * u) * (z.2 : ℝ))) =
        (s * (v.1 : ℝ) + u * (z.1 : ℝ), s * (v.2 : ℝ) + u * (z.2 : ℝ)) := by
        ext <;> dsimp <;> field_simp [hs]
      rw [harg1, harg2, one_pow, one_mul] at hsm
      rw [hsm]
      have hray_pos : 0 < rayDenom ch c z v (s⁻¹ * u) :=
        lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd (s⁻¹ * u))
      exact (le_div_iff₀ hray_pos).symm
    rw [hpre_eq, Real.volume_preimage_mul_left (inv_ne_zero hs), inv_inv,
      ← lintegral_indicator_one hTs_meas,
      ← lintegral_const_mul _ (measurable_one.indicator hTs_meas)]
    refine lintegral_congr fun t => ?_
    by_cases ht : s ^ 2 ≤ R / rayDenom ch c z v t
    · have h1 : t ∈ T_s := ht
      have h2 : s ∈ {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v t} := ht
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp
    · have h1 : t ∉ T_s := ht
      have h2 : s ∉ {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v t} := ht
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  rw [lintegral_congr_ae hslice_s]
  have hm_prod : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |p.1| *
        {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v p.2}.indicator
          (fun _ => (1 : ENNReal)) p.1) (volume.prod volume) := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 * rayDenom ch c z v p.2 ≤ R}
    have hE : MeasurableSet E :=
      (isClosed_le ((continuous_fst.pow 2).mul ((continuous_rayDenom ch c z v).comp continuous_snd))
        continuous_const).measurableSet
    have hfn : (fun p : ℝ × ℝ =>
        ENNReal.ofReal |p.1| *
          {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v p.2}.indicator
            (fun _ => (1 : ENNReal)) p.1) =
        E.indicator (fun p => ENNReal.ofReal |p.1|) := by
      ext p
      have hray_pos : 0 < rayDenom ch c z v p.2 :=
        lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd p.2)
      have hiff : p.1 ^ 2 ≤ R / rayDenom ch c z v p.2 ↔ p ∈ E := le_div_iff₀ hray_pos
      by_cases h : p.1 ^ 2 ≤ R / rayDenom ch c z v p.2
      · have hm : p.1 ∈ {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v p.2} := h
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp h), mul_one]
      · have hm : p.1 ∉ {s' : ℝ | s' ^ 2 ≤ R / rayDenom ch c z v p.2} := h
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun hp => h (hiff.mpr hp)), mul_zero]
    rw [hfn]
    exact (ENNReal.measurable_ofReal.comp continuous_fst.abs.measurable |>.indicator hE).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  refine lintegral_congr fun t => ?_
  set a : ℝ := R / rayDenom ch c z v t
  have ha_nn : 0 ≤ a := div_nonneg hR (lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)).le
  have hset_a : {s' : ℝ | s' ^ 2 ≤ a} = Set.Icc (-Real.sqrt a) (Real.sqrt a) := by
    ext s'; simp only [Set.mem_Icc]
    change s' ^ 2 ≤ a ↔ -Real.sqrt a ≤ s' ∧ s' ≤ Real.sqrt a
    rw [← abs_le]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h
    · have h1 := pow_le_pow_left₀ (abs_nonneg s') h 2
      rwa [sq_abs, Real.sq_sqrt ha_nn] at h1
  rw [hset_a]
  have heq_ind : (fun s : ℝ => ENNReal.ofReal |s| *
      (Set.Icc (-Real.sqrt a) (Real.sqrt a)).indicator (fun _ => (1 : ENNReal)) s) =
      (Set.Icc (-Real.sqrt a) (Real.sqrt a)).indicator (fun s => ENNReal.ofReal |s|) := by
    ext s; by_cases hs : s ∈ Set.Icc (-Real.sqrt a) (Real.sqrt a) <;> simp [hs]
  rw [heq_ind, lintegral_indicator measurableSet_Icc]
  have hcont_abs : Continuous (fun s : ℝ => |s|) := continuous_abs
  rw [← ofReal_integral_eq_lintegral_ofReal hcont_abs.integrableOn_Icc
    (Filter.Eventually.of_forall fun s => abs_nonneg s),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg a] : -Real.sqrt a ≤ Real.sqrt a),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (-Real.sqrt a) 0)
      (hcont_abs.intervalIntegrable 0 (Real.sqrt a))]
  have hsym : (∫ s in (-Real.sqrt a)..0, |s|) = ∫ s in (0 : ℝ)..Real.sqrt a, |s| := by
    simpa [abs_neg] using (intervalIntegral.integral_comp_neg (fun s : ℝ => |s|)
      (a := -Real.sqrt a) (b := 0))
  rw [hsym]
  have hpos_int : (∫ s in (0 : ℝ)..Real.sqrt a, |s|) = a / 2 := by
    have hcg : Set.EqOn (fun s : ℝ => |s|) (fun s : ℝ => s) (Set.uIcc 0 (Real.sqrt a)) := by
      intro s hs; rw [Set.uIcc_of_le (Real.sqrt_nonneg a)] at hs
      exact abs_of_nonneg hs.1
    rw [intervalIntegral.integral_congr hcg, integral_id]
    simp [Real.sq_sqrt ha_nn]
  rw [hpos_int, add_halves]

/-- Elementary triangular-floor bounds for `X ≥ 0`:
1. `(⌊X⌋₊ * (⌊X⌋₊ + 1)) / 2 ≤ X²`, and
2. `|(⌊X⌋₊ * (⌊X⌋₊ + 1)) / 2 - X² / 2| ≤ min X (X² / 2)`. -/
lemma tri_floor_bounds {X : ℝ} (hX : 0 ≤ X) :
    ((Nat.floor X : ℝ) * ((Nat.floor X : ℝ) + 1)) / 2 ≤ X ^ 2 ∧
      |((Nat.floor X : ℝ) * ((Nat.floor X : ℝ) + 1)) / 2 - X ^ 2 / 2| ≤
        min X (X ^ 2 / 2) := by
  by_cases hlt1 : X < 1
  · have hf0 : Nat.floor X = 0 := Nat.floor_eq_zero.mpr hlt1
    rw [hf0]; push_cast
    have hsq_le : X ^ 2 / 2 ≤ X := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    rw [zero_mul, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity),
      min_eq_right hsq_le]
  · push Not at hlt1
    set k : ℝ := (Nat.floor X : ℝ)
    have hk_le : k ≤ X := Nat.floor_le hX
    have hX_lt : X < k + 1 := Nat.lt_floor_add_one X
    have hk1 : 1 ≤ k := by
      dsimp [k]; exact_mod_cast Nat.floor_pos.mpr hlt1
    refine ⟨by nlinarith, le_min ?_ ?_⟩
    · rw [abs_le]
      constructor <;> nlinarith
    · rw [abs_le]
      constructor <;> nlinarith

/-- Finite box containing all `η ∈ ℤ × ℤ` with `chamberDenom ch c z η ≤ R` (when `NoRatRoot c` and
`IsPrim2 z`). -/
def innerSearchBox (c : CubicCoeffs) (z : ℤ × ℤ) (R : ℝ) : Finset (ℤ × ℤ) :=
  let H : ℤ := (Nat.ceil (Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * max 0 R)) : ℤ) + 1
  Finset.Icc (-H) H ×ˢ Finset.Icc (-H) H

/-- Finite set of inner integer pairs `η ∈ ℤ²` with `det2 z η ≠ 0`, `(L : ℤ) ∣ det2 z η`, and
`chamberDenom ch c z η ≤ R`. -/
def innerSublatticeFinset (ch : Bool) (c : CubicCoeffs) (z : ℤ × ℤ) (L : ℕ) (R : ℝ) :
    Finset (ℤ × ℤ) :=
  (innerSearchBox c z R).filter fun η =>
    det2 z η ≠ 0 ∧ (L : ℤ) ∣ det2 z η ∧ chamberDenom ch c (z.1, z.2) (η.1, η.2) ≤ R

theorem mem_innerSublatticeFinset {ch : Bool} {c : CubicCoeffs} (hc : NoRatRoot c)
    {z : ℤ × ℤ} (hz : IsPrim2 z) {L : ℕ} {R : ℝ} {η : ℤ × ℤ} :
    η ∈ innerSublatticeFinset ch c z L R ↔
      det2 z η ≠ 0 ∧ (L : ℤ) ∣ det2 z η ∧ chamberDenom ch c (z.1, z.2) (η.1, η.2) ≤ R := by
  unfold innerSublatticeFinset
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨hd, hdv, hden⟩ => ⟨?_, hd, hdv, hden⟩⟩
  have hR0 : 0 ≤ R := (chamberDenom_nonneg ch c _ _).trans hden
  have hmaxR : max 0 R = R := max_eq_right hR0
  have hfc1 : 1 ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := one_le_abs_realCubic_of_noRatRoot hc hz
  have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (z.1, z.2) (η.1, η.2)
  rw [max_abs_intCast_eq_height2 z] at hcub
  set Hη : ℝ := max |(η.1 : ℝ)| |(η.2 : ℝ)|
  have hsq : Hη ^ 2 ≤ coeffBoundLb c * (height2 z : ℝ) * R := by
    calc Hη ^ 2 = Hη ^ 2 * 1 := (mul_one _).symm
      _ ≤ Hη ^ 2 * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| :=
          mul_le_mul_of_nonneg_left hfc1 (sq_nonneg _)
      _ ≤ coeffBoundLb c * (height2 z : ℝ) * chamberDenom ch c (z.1, z.2) (η.1, η.2) := hcub
      _ ≤ coeffBoundLb c * (height2 z : ℝ) * R :=
          mul_le_mul_of_nonneg_left hden (mul_nonneg (coeffBoundLb_pos c).le (by positivity))
  have hle_sqrt : Hη ≤ Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * max 0 R) := by
    rw [hmaxR]; exact Real.le_sqrt_of_sq_le hsq
  set H_int : ℤ :=
    (Nat.ceil (Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * max 0 R)) : ℤ) + 1
  have hlt_Hint : Hη < (H_int : ℝ) := by
    dsimp [H_int]; push_cast
    linarith [Nat.le_ceil (Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * max 0 R))]
  have hc1 : |(η.1 : ℝ)| ≤ (H_int : ℝ) := (le_max_left _ _).trans hlt_Hint.le
  have hc2 : |(η.2 : ℝ)| ≤ (H_int : ℝ) := (le_max_right _ _).trans hlt_Hint.le
  have hz1 : |η.1| ≤ H_int := by exact_mod_cast hc1
  have hz2 : |η.2| ≤ H_int := by exact_mod_cast hc2
  unfold innerSearchBox
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hz1),
    Finset.mem_Icc.mpr (abs_le.mp hz2)⟩

/-- Whenever `(L : ℝ) ^ 2 > 2 * R`, `innerSublatticeFinset ch c z L R` is empty. -/
theorem card_innerSublatticeFinset_eq_zero_of_gt (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z : ℤ × ℤ} (hz : IsPrim2 z) {L : ℕ}
    {R : ℝ} (hgt : 2 * R < (L : ℝ) ^ 2) :
    #(innerSublatticeFinset ch c z L R) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro η hη
  obtain ⟨hd, hdv, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hη
  have hdet_ge : (L : ℝ) ≤ |(det2 z η : ℝ)| := by
    have h1 : L ∣ (det2 z η).natAbs := Int.natAbs_dvd_natAbs.mpr hdv
    have hpos : 0 < (det2 z η).natAbs := Int.natAbs_pos.mpr hd
    have hle : L ≤ (det2 z η).natAbs := Nat.le_of_dvd hpos h1
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hle
  have hdet_r : (det2 z η : ℝ) = (η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ) := by
    unfold det2; push_cast; ring
  have hsq : (L : ℝ) ^ 2 ≤ 2 * R := by
    calc (L : ℝ) ^ 2 ≤ |(det2 z η : ℝ)| ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg L) hdet_ge 2
      _ = ((η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ)) ^ 2 := by rw [sq_abs, hdet_r]
      _ ≤ 2 * chamberDenom ch c (z.1, z.2) (η.1, η.2) :=
          det_sq_le_two_chamberDenom ch c (z.1, z.2) (η.1, η.2)
      _ ≤ 2 * R := mul_le_mul_of_nonneg_left hden zero_le_two
  linarith

private lemma integrable_inv_rayDenom (ch : Bool) {c : CubicCoeffs} (hc : NoRatRoot c)
    {z v : ℤ × ℤ} (hz : IsPrim2 z) (hd : det2 z v = 1) :
    Integrable (fun t : ℝ => (rayDenom ch c z v t)⁻¹) := by
  obtain ⟨t₀, _, hquad⟩ := exists_quadratic_le_rayDenom ch c hz v
  set κ : ℝ := (height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| / coeffBoundLb c
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz))
      (lt_of_lt_of_le zero_lt_one (one_le_abs_realCubic_of_noRatRoot hc hz)))
      (coeffBoundLb_pos c)
  let dom : ℝ → ℝ := fun t => (2 + κ⁻¹) * (max |t - t₀| 1) ^ (-2 : ℝ)
  have hint_dom : Integrable dom := by
    have h0 := integrable_max_abs_one_rpow_neg_ct (by norm_num : (-2 : ℝ) < -1)
    exact (h0.comp_sub_right t₀).const_mul (2 + κ⁻¹)
  refine hint_dom.mono'
    (continuous_rayDenom ch c z v).measurable.inv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hr_pos : 0 < rayDenom ch c z v t :=
    lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  dsimp [dom]
  by_cases h1 : |t - t₀| ≤ 1
  · rw [max_eq_right h1, Real.one_rpow, mul_one]
    have hinv2 : (rayDenom ch c z v t)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (half_le_rayDenom ch c hd t)
      norm_num at this; exact this
    have : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ_pos.le
    linarith
  · push Not at h1
    rw [max_eq_left h1.le]
    have htsq_pos : 0 < (t - t₀) ^ 2 := by
      rw [← sq_abs]; exact sq_pos_of_pos (lt_trans zero_lt_one h1)
    have hinv_q : (rayDenom ch c z v t)⁻¹ ≤ κ⁻¹ * ((t - t₀) ^ 2)⁻¹ := by
      have := inv_anti₀ (mul_pos hκ_pos htsq_pos) (hquad t)
      rwa [mul_inv] at this
    have hrp_eq : |t - t₀| ^ (-2 : ℝ) = ((t - t₀) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (abs_nonneg _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrp_eq]
    have : 0 ≤ 2 * ((t - t₀) ^ 2)⁻¹ := by positivity
    linarith

theorem volume_chamberStar_vec_toReal_eq_integral_ray (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z v : ℤ × ℤ} (hz : IsPrim2 z) (hd : det2 z v = 1) {R : ℝ} (hR : 0 ≤ R) :
    (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal =
      ∫ t : ℝ, R / rayDenom ch c z v t := by
  rw [volume_chamberStar_eq_lintegral_ray ch c hd hR]
  have hint : Integrable (fun t : ℝ => R / rayDenom ch c z v t) := by
    simpa only [div_eq_mul_inv] using (integrable_inv_rayDenom ch hc hz hd).const_mul R
  have hnn : ∀ t : ℝ, 0 ≤ R / rayDenom ch c z v t := fun t =>
    div_nonneg hR (lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma sum_Icc_one_cast_real (k : ℕ) :
    (∑ m ∈ Finset.Icc 1 k, (m : ℝ)) = ((k : ℝ) * ((k : ℝ) + 1)) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast; ring

private lemma sum_slice_volumes_eq_integral_tri_floor (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z v : ℤ × ℤ} (hz : IsPrim2 z) (hd : det2 z v = 1)
    {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) :
    let M_max : ℕ := Nat.floor (Real.sqrt (2 * R) / (L : ℝ))
    let A : ℝ → ℝ := fun t => Real.sqrt (R / rayDenom ch c z v t)
    2 * (∑ m ∈ Finset.Icc 1 M_max,
        (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) =
      2 * (L : ℝ) * ∫ t : ℝ,
        ((Nat.floor (A t / (L : ℝ)) : ℝ) * ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 := by
  intro M_max A
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  obtain ⟨t₀, _, hquad⟩ := exists_quadratic_le_rayDenom ch c hz v
  set κ : ℝ := (height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| / coeffBoundLb c
  have hκ_pos : 0 < κ :=
    div_pos (mul_pos (Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz))
      (lt_of_lt_of_le zero_lt_one (one_le_abs_realCubic_of_noRatRoot hc hz)))
      (coeffBoundLb_pos c)
  let E (m : ℕ) : Set ℝ := {t : ℝ | (m : ℝ) * (L : ℝ) ≤ A t}
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m => by
    dsimp [E, A]
    have hc_A : Continuous (fun t : ℝ => Real.sqrt (R / rayDenom ch c z v t)) :=
      Real.continuous_sqrt.comp (continuous_const.div (continuous_rayDenom ch c z v) fun t =>
        (lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)).ne')
    exact (isClosed_le continuous_const hc_A).measurableSet
  have hE_bdd : ∀ {m : ℕ}, 1 ≤ m →
      E m ⊆ Set.Icc (t₀ - Real.sqrt (R / κ)) (t₀ + Real.sqrt (R / κ)) := by
    intro m hm t ht
    dsimp [E, A] at ht
    have hmL_pos : (0 : ℝ) < (m : ℝ) * (L : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hm) hL_pos
    have hray_pos : 0 < rayDenom ch c z v t :=
      lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
    have hsq_le : ((m : ℝ) * (L : ℝ)) ^ 2 ≤ R / rayDenom ch c z v t := by
      have h1 := pow_le_pow_left₀ hmL_pos.le ht 2
      rwa [Real.sq_sqrt (div_nonneg hR hray_pos.le)] at h1
    have h1_le : (1 : ℝ) ≤ ((m : ℝ) * (L : ℝ)) ^ 2 := by
      have hml : 1 ≤ m * L := Nat.mul_le_mul hm hL
      have hml_r : (1 : ℝ) ≤ (m : ℝ) * (L : ℝ) := by exact_mod_cast hml
      exact one_le_pow₀ hml_r
    have hray_le_R : rayDenom ch c z v t ≤ R := by
      have hmul1 := (le_div_iff₀ hray_pos).mp (h1_le.trans hsq_le)
      rwa [one_mul] at hmul1
    have htsq : |t - t₀| ^ 2 ≤ R / κ := by
      rw [sq_abs, le_div_iff₀ hκ_pos]
      linarith [hquad t]
    have habs : |t - t₀| ≤ Real.sqrt (R / κ) := Real.le_sqrt_of_sq_le htsq
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hE_fin : ∀ {m : ℕ}, 1 ≤ m → volume (E m) ≠ ⊤ := fun {m} hm =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hE_bdd hm))
  have hE_int : ∀ m ∈ Finset.Icc 1 M_max,
      Integrable (fun t : ℝ => (m : ℝ) * (E m).indicator (fun _ => (1 : ℝ)) t) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    refine ((integrable_indicator_iff (hE_meas m)).mpr ?_).const_mul (m : ℝ)
    exact integrableOn_const (hE_fin hm1)
  have hterm : ∀ m ∈ Finset.Icc 1 M_max,
      (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal =
        (L : ℝ) * ∫ t : ℝ, (m : ℝ) * (E m).indicator (fun _ => (1 : ℝ)) t := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hs_pos : 0 < (m : ℝ) * (L : ℝ) := mul_pos (Nat.cast_pos.mpr hm1) hL_pos
    rw [volume_chamberSliceSet_of_pos ch c hd hs_pos hR]
    change (ENNReal.ofReal ((m : ℝ) * (L : ℝ)) * volume (E m)).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs_pos.le,
      ← Measure.real_def, ← integral_indicator_one (hE_meas m), integral_const_mul]
    have hind_one : (E m).indicator (1 : ℝ → ℝ) = (E m).indicator (fun _ => (1 : ℝ)) := rfl
    rw [hind_one]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
    ← integral_finsetSum (Finset.Icc 1 M_max) hE_int]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hA_le : A t / (L : ℝ) ≤ Real.sqrt (2 * R) / (L : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hL_pos.le
    dsimp [A]
    refine Real.sqrt_le_sqrt ?_
    have hhalf := half_le_rayDenom ch c hd t
    have hray_pos : 0 < rayDenom ch c z v t := lt_of_lt_of_le (by norm_num) hhalf
    rw [div_le_iff₀ hray_pos]
    nlinarith
  have hfl_le : Nat.floor (A t / (L : ℝ)) ≤ M_max := Nat.floor_mono hA_le
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 M_max, (m : ℝ) * (E m).indicator (fun _ => (1 : ℝ)) t) =
        ∑ m ∈ Finset.Icc 1 (Nat.floor (A t / (L : ℝ))), (m : ℝ) := by
    have hA_nn : 0 ≤ A t / (L : ℝ) := by dsimp [A]; positivity
    have hsub : Finset.Icc 1 (Nat.floor (A t / (L : ℝ))) ⊆ Finset.Icc 1 M_max :=
      Finset.Icc_subset_Icc_right hfl_le
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ Nat.floor (A t / (L : ℝ)) := (Finset.mem_Icc.mp hm).2
      have hm_A : (m : ℝ) * (L : ℝ) ≤ A t := by
        rw [← le_div_iff₀ hL_pos]
        exact (Nat.cast_le.mpr hm_le).trans (Nat.floor_le hA_nn)
      have htE : t ∈ E m := hm_A
      rw [Set.indicator_of_mem htE, mul_one]
    · intro m hm hnot
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hgt : Nat.floor (A t / (L : ℝ)) < m := by
        rw [Finset.mem_Icc, not_and] at hnot
        exact Nat.lt_of_not_le (hnot hm1)
      have hnotE : t ∉ E m := by
        dsimp [E]
        rw [← le_div_iff₀ hL_pos]
        exact not_le_of_gt ((Nat.lt_floor_add_one (A t / (L : ℝ))).trans_le
          (by exact_mod_cast hgt))
      rw [Set.indicator_of_notMem hnotE, mul_zero]
  dsimp only
  rw [hsum_eq, sum_Icc_one_cast_real]

/-- **Sharp Sublattice Upper Bound on `{height2 z ≤ height2 η}`**:
For every primitive outer vector `z` (`NoRatRoot c`), every `L ≥ 1`, and `R ≥ 0`,
`#((innerSublatticeFinset ch c z L R).filter (fun η => height2 z ≤ height2 η))`
`≤ 2 * (volume {η : chamberDenom ch c z η ≤ R}).toReal / L + 66 * min (R / (L * (height2 z)²)) (√(2 R) / L)`. -/
theorem card_innerSublatticeFinset_filter_ge_le (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z : ℤ × ℤ} (hz : IsPrim2 z) {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) :
    ((#( (innerSublatticeFinset ch c z L R).filter
        (fun η => height2 z ≤ height2 η) ) : ℕ) : ℝ) ≤
      2 * (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ) +
        66 * min (R / ((L : ℝ) * (height2 z : ℝ) ^ 2)) (Real.sqrt (2 * R) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hZ_pos : (0 : ℝ) < (height2 z : ℝ) := Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz)
  obtain ⟨v, hd, _⟩ := exists_bezout_partner hz
  set M_max : ℕ := Nat.floor (Real.sqrt (2 * R) / (L : ℝ))
  set M_z : ℕ := Nat.floor (R / ((L : ℝ) * (height2 z : ℝ) ^ 2))
  set M : ℕ := min M_max M_z
  set P_max : ℝ := ((M_max : ℝ) * (L : ℝ)) * (height2 v : ℝ) +
    Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
  set N_p : ℤ := (Nat.ceil P_max : ℤ) + 1
  let sOf (ε : Bool) (m : ℕ) : ℝ := (if ε then (-1 : ℝ) else 1) * (m : ℝ) * (L : ℝ)
  let qOf (ε : Bool) (m : ℕ) : ℤ := (if ε then (-1 : ℤ) else 1) * (m : ℤ) * (L : ℤ)
  let sliceFin (ε : Bool) (m : ℕ) : Finset ℤ :=
    (Finset.Icc (-N_p) N_p).filter (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)
  let idxSet : Finset ((Bool × ℕ) × ℤ) :=
    (({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M).biUnion fun bm =>
      (sliceFin bm.1 bm.2).map
        ⟨fun p => (bm, p), fun _ _ h => (Prod.mk.inj h).2⟩
  -- Every η in the filtered sublattice maps injectively into idxSet
  have hcard_le :
      #((innerSublatticeFinset ch c z L R).filter (fun η => height2 z ≤ height2 η)) ≤
        #idxSet := by
    let toIdx (η : ℤ × ℤ) : (Bool × ℕ) × ℤ :=
      let q : ℤ := det2 z η
      let p : ℤ := det2 η v
      ((decide (q < 0), q.natAbs / L), p)
    refine Finset.card_le_card_of_injOn toIdx (fun η hη => ?_) (fun η₁ hη₁ η₂ hη₂ heq => ?_)
    · obtain ⟨hsub, hge⟩ := Finset.mem_filter.mp hη
      obtain ⟨hd_ne, hdv, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hsub
      set q : ℤ := det2 z η
      set p : ℤ := det2 η v
      set ε : Bool := decide (q < 0)
      set m : ℕ := q.natAbs / L
      have hL_dvd_abs : L ∣ q.natAbs := Int.natAbs_dvd_natAbs.mpr hdv
      have hq_abs_eq : m * L = q.natAbs := Nat.div_mul_cancel hL_dvd_abs
      have hm_pos : 1 ≤ m := by
        have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hd_ne
        by_contra hm0
        have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm_zero, zero_mul] at hq_abs_eq; omega
      have hq_eq : qOf ε m = q := by
        dsimp [qOf, ε]
        by_cases hneg : q < 0
        · rw [decide_eq_true hneg, ite_eq_left rfl]
          have h1 : ((q.natAbs : ℕ) : ℤ) = -q := by
            rw [Int.natCast_natAbs, abs_of_neg hneg]
          linarith [show (m : ℤ) * (L : ℤ) = (q.natAbs : ℤ) by exact_mod_cast hq_abs_eq]
        · rw [decide_eq_false hneg, ite_eq_right Bool.false_ne_true]
          have h1 : ((q.natAbs : ℕ) : ℤ) = q := by
            rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
          linarith [show (m : ℤ) * (L : ℤ) = (q.natAbs : ℤ) by exact_mod_cast hq_abs_eq]
      have hdet_r : (q : ℝ) = (η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ) := by
        dsimp [q]; unfold det2; push_cast; ring
      have hq_abs_r : |(q : ℝ)| = (m : ℝ) * (L : ℝ) := by
        have : |(q : ℝ)| = ((q.natAbs : ℕ) : ℝ) := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [this, ← hq_abs_eq, Nat.cast_mul]
      have hm_le_max : m ≤ M_max := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hL_pos, ← hq_abs_r]
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs, hdet_r]
        exact (det_sq_le_two_chamberDenom ch c (z.1, z.2) (η.1, η.2)).trans
          (mul_le_mul_of_nonneg_left hden zero_le_two)
      have hm_le_z : m ≤ M_z := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (mul_pos hL_pos (sq_pos_of_pos hZ_pos))]
        have hsharp := abs_det_mul_norms_le_chamberDenom ch c (z.1, z.2) (η.1, η.2)
        rw [← hdet_r, hq_abs_r, max_abs_intCast_eq_height2 z, max_abs_intCast_eq_height2 η] at hsharp
        have hge_r : (height2 z : ℝ) ≤ (height2 η : ℝ) := by exact_mod_cast hge
        calc (m : ℝ) * ((L : ℝ) * (height2 z : ℝ) ^ 2)
            = ((m : ℝ) * (L : ℝ) * (height2 z : ℝ)) * (height2 z : ℝ) := by ring
          _ ≤ ((m : ℝ) * (L : ℝ) * (height2 z : ℝ)) * (height2 η : ℝ) :=
              mul_le_mul_of_nonneg_left hge_r (by positivity)
          _ ≤ chamberDenom ch c (z.1, z.2) (η.1, η.2) := hsharp
          _ ≤ R := hden
      have hm_M : m ≤ M := le_min hm_le_max hm_le_z
      have hη_decomp := bezout_coord_decomp hd η
      change η = (q * v.1 + p * z.1, q * v.2 + p * z.2) at hη_decomp
      have hp_slice : (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R := by
        change chamberDenom ch c (z.1, z.2)
          (sOf ε m * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
            sOf ε m * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) ≤ R
        have hs_eq_q : sOf ε m = (q : ℝ) := by
          rw [← hq_eq]; dsimp [sOf, qOf]; cases ε <;> push_cast <;> ring
        rw [hs_eq_q]
        have harg : ((q : ℝ) * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
            (q : ℝ) * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) = ((η.1 : ℝ), (η.2 : ℝ)) := by
          conv_rhs => rw [hη_decomp]
          ext <;> push_cast <;> rfl
        rw [harg]; exact hden
      obtain ⟨_, hbdd_s⟩ := chamberSliceSet_subset_Icc ch hc hz (sOf ε m) hR
      have hp_in_s := Set.mem_Icc.mp (hbdd_s hp_slice)
      have hs_abs_le : |sOf ε m| ≤ (M_max : ℝ) * (L : ℝ) := by
        have habs_s : |sOf ε m| = (m : ℝ) * (L : ℝ) := by
          dsimp [sOf]; cases ε <;>
            simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
        rw [habs_s]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_max) hL_pos.le
      have hPs_le : |sOf ε m| * (height2 v : ℝ) +
          Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R) ≤ P_max := by
        dsimp [P_max]
        linarith [mul_le_mul_of_nonneg_right hs_abs_le (Nat.cast_nonneg (height2 v))]
      have hp_abs_r : |(p : ℝ)| ≤ (N_p : ℝ) := by
        have h1 : |(p : ℝ)| ≤ P_max :=
          (abs_le.mpr ⟨by linarith [hp_in_s.1], by linarith [hp_in_s.2]⟩)
        dsimp [N_p]; push_cast
        linarith [Nat.le_ceil P_max]
      have hp_abs_z : |p| ≤ N_p := by exact_mod_cast hp_abs_r
      have hp_fin : p ∈ sliceFin ε m :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hp_abs_z), hp_slice⟩
      dsimp [idxSet, toIdx]
      refine Finset.mem_biUnion.mpr ⟨(ε, m), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hm_pos, hm_M⟩⟩
        cases ε <;> simp
      · exact Finset.mem_map.mpr ⟨p, hp_fin, rfl⟩
    · obtain ⟨hsub1, _⟩ := Finset.mem_filter.mp hη₁
      obtain ⟨hsub2, _⟩ := Finset.mem_filter.mp hη₂
      obtain ⟨hd1, hdv1, _⟩ := (mem_innerSublatticeFinset hc hz).mp hsub1
      obtain ⟨hd2, hdv2, _⟩ := (mem_innerSublatticeFinset hc hz).mp hsub2
      dsimp [toIdx] at heq
      have hbm := (Prod.mk.inj heq).1
      have hp_eq : det2 η₁ v = det2 η₂ v := (Prod.mk.inj heq).2
      have hε_eq : decide (det2 z η₁ < 0) = decide (det2 z η₂ < 0) := (Prod.mk.inj hbm).1
      have hm_eq : (det2 z η₁).natAbs / L = (det2 z η₂).natAbs / L := (Prod.mk.inj hbm).2
      have habs_eq : (det2 z η₁).natAbs = (det2 z η₂).natAbs := by
        have hd1' : L ∣ (det2 z η₁).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv1
        have hd2' : L ∣ (det2 z η₂).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv2
        rw [← Nat.div_mul_cancel hd1', ← Nat.div_mul_cancel hd2', hm_eq]
      have hq_eq : det2 z η₁ = det2 z η₂ := by
        by_cases hneg1 : det2 z η₁ < 0
        · have hneg2 : det2 z η₂ < 0 := by
            have : decide (det2 z η₂ < 0) = true := hε_eq ▸ decide_eq_true hneg1
            exact of_decide_eq_true this
          have h1 : ((det2 z η₁).natAbs : ℤ) = -det2 z η₁ := by
            rw [Int.natCast_natAbs, abs_of_neg hneg1]
          have h2 : ((det2 z η₂).natAbs : ℤ) = -det2 z η₂ := by
            rw [Int.natCast_natAbs, abs_of_neg hneg2]
          have hcast : ((det2 z η₁).natAbs : ℤ) = ((det2 z η₂).natAbs : ℤ) :=
            congrArg Nat.cast habs_eq
          linarith
        · have hneg2 : ¬ det2 z η₂ < 0 := by
            have : decide (det2 z η₂ < 0) = false := hε_eq ▸ decide_eq_false hneg1
            exact of_decide_eq_false this
          have h1 : ((det2 z η₁).natAbs : ℤ) = det2 z η₁ := by
            rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg1)]
          have h2 : ((det2 z η₂).natAbs : ℤ) = det2 z η₂ := by
            rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg2)]
          have hcast : ((det2 z η₁).natAbs : ℤ) = ((det2 z η₂).natAbs : ℤ) :=
            congrArg Nat.cast habs_eq
          linarith
      rw [bezout_coord_decomp hd η₁, bezout_coord_decomp hd η₂, hq_eq, hp_eq]
  -- Evaluate #idxSet and bound each slice by volume + 33
  have hdisj_idx : ∀ x ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M,
      ∀ y ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M, x ≠ y →
        Disjoint
          ((sliceFin x.1 x.2).map ⟨fun p => (x, p), fun _ _ h => (Prod.mk.inj h).2⟩)
          ((sliceFin y.1 y.2).map ⟨fun p => (y, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun a hax hay => ?_
    rcases Finset.mem_map.mp hax with ⟨px, _, rfl⟩
    rcases Finset.mem_map.mp hay with ⟨py, _, heq⟩
    exact hxy (Prod.mk.inj heq).1.symm
  have hcard_idx : (#idxSet : ℝ) =
      ∑ bm ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M,
        (#(sliceFin bm.1 bm.2) : ℝ) := by
    dsimp [idxSet]
    rw [Finset.card_biUnion hdisj_idx, Nat.cast_sum]
    refine Finset.sum_congr rfl fun bm _ => ?_
    rw [Finset.card_map]
  have hslice_ub : ∀ (ε : Bool) {m : ℕ}, m ∈ Finset.Icc 1 M →
      (#(sliceFin ε m) : ℝ) ≤
        (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal + 33 := by
    intro ε m hm
    have hm_le_M : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm_le_max : m ≤ M_max := hm_le_M.trans (min_le_left _ _)
    set P_s : ℝ := |sOf ε m| * (height2 v : ℝ) +
      Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
    set N_s : ℤ := (Nat.ceil P_s : ℤ) + 1
    have hPs_le : P_s ≤ P_max := by
      have habs_s : |sOf ε m| = (m : ℝ) * (L : ℝ) := by
        dsimp [sOf]; cases ε <;>
          simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
      dsimp [P_s, P_max]; rw [habs_s]
      have : (m : ℝ) * (L : ℝ) ≤ (M_max : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_max) hL_pos.le
      linarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (height2 v))]
    have hNs_le : N_s ≤ N_p := by
      dsimp [N_s, N_p]
      have : Nat.ceil P_s ≤ Nat.ceil P_max := Nat.ceil_mono hPs_le
      omega
    have hfin_eq : sliceFin ε m =
        (Finset.Icc (-N_s) N_s).filter
          (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R) := by
      ext p
      simp only [sliceFin, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨_, hp⟩ => ⟨?_, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, by omega⟩, hp⟩⟩
      obtain ⟨_, hbdd_s⟩ := chamberSliceSet_subset_Icc ch hc hz (sOf ε m) hR
      obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hbdd_s hp)
      have h1 : (-(N_s : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N_s : ℝ) := by
        dsimp [N_s]; push_cast
        exact ⟨by linarith [Nat.le_ceil P_s], by linarith [Nat.le_ceil P_s]⟩
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    rw [hfin_eq]
    have hdisc := abs_card_int_chamberSliceSet_sub_volume_le ch hc hz v (sOf ε m) hR
    dsimp only at hdisc
    have hvol_eq : volume (chamberSliceSet ch c z v (sOf ε m) R) =
        volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R) := by
      cases ε
      · dsimp [sOf]; rw [one_mul]
      · dsimp [sOf]
        rw [show (-1 : ℝ) * (m : ℝ) * (L : ℝ) = -((m : ℝ) * (L : ℝ)) by ring,
          volume_chamberSliceSet_neg]
    rw [hvol_eq] at hdisc
    have hup := (abs_le.mp hdisc).2
    have hcard_same :
        #((Finset.Icc (-N_s) N_s).filter
            (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)) =
          #((Finset.Icc (-((Nat.ceil (|sOf ε m| * (height2 v : ℝ) +
              Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)) : ℤ) + 1))
            ((Nat.ceil (|sOf ε m| * (height2 v : ℝ) +
              Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)) : ℤ) + 1)).filter
            (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)) := rfl
    rw [hcard_same]; linarith
  have hsum_idx_le : (#idxSet : ℝ) ≤
      2 * (∑ m ∈ Finset.Icc 1 M_max,
          (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) +
        66 * (M : ℝ) := by
    rw [hcard_idx, Finset.sum_product]
    have hbool_sum : ∀ f : Bool → ℝ, ∑ ε ∈ ({false, true} : Finset Bool), f ε = f false + f true := by
      intro f; simp
    rw [hbool_sum]
    have hfalse_le : (∑ m ∈ Finset.Icc 1 M, (#(sliceFin false m) : ℝ)) ≤
        (∑ m ∈ Finset.Icc 1 M,
          ((volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal + 33)) :=
      Finset.sum_le_sum fun m hm => hslice_ub false hm
    have htrue_le : (∑ m ∈ Finset.Icc 1 M, (#(sliceFin true m) : ℝ)) ≤
        (∑ m ∈ Finset.Icc 1 M,
          ((volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal + 33)) :=
      Finset.sum_le_sum fun m hm => hslice_ub true hm
    have hM_card : ∑ _m ∈ Finset.Icc 1 M, (33 : ℝ) = 33 * (M : ℝ) := by
      simp [Nat.card_Icc]; ring
    have hsub_vol :
        (∑ m ∈ Finset.Icc 1 M,
          (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) ≤
        (∑ m ∈ Finset.Icc 1 M_max,
          (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (min_le_left _ _))
        (fun _ _ _ => ENNReal.toReal_nonneg)
    rw [Finset.sum_add_distrib, hM_card] at hfalse_le htrue_le
    linarith
  have hvol_sum_le :
      2 * (∑ m ∈ Finset.Icc 1 M_max,
          (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) ≤
        2 * (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ) := by
    rw [sum_slice_volumes_eq_integral_tri_floor ch hc hz hd hL hR,
      volume_chamberStar_vec_toReal_eq_integral_ray ch hc hz hd hR]
    set A : ℝ → ℝ := fun t => Real.sqrt (R / rayDenom ch c z v t)
    have hint_ray : Integrable (fun t : ℝ => R / rayDenom ch c z v t) := by
      simpa only [div_eq_mul_inv] using (integrable_inv_rayDenom ch hc hz hd).const_mul R
    have hint_rhs : Integrable (fun t : ℝ => (A t / (L : ℝ)) ^ 2) := by
      have heq_fn : (fun t : ℝ => (A t / (L : ℝ)) ^ 2) =
          fun t : ℝ => ((L : ℝ) ^ 2)⁻¹ * (R / rayDenom ch c z v t) := by
        ext t; dsimp [A]
        have hr_pos : 0 < rayDenom ch c z v t :=
          lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
        rw [div_pow, Real.sq_sqrt (div_nonneg hR hr_pos.le)]; ring
      rw [heq_fn]; exact hint_ray.const_mul _
    have hint_lhs : Integrable (fun t : ℝ =>
        ((Nat.floor (A t / (L : ℝ)) : ℝ) * ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2) := by
      refine hint_rhs.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · have hmeasA : Measurable (fun t : ℝ => A t / (L : ℝ)) := by
          dsimp [A]
          exact (Real.continuous_sqrt.comp (continuous_const.div (continuous_rayDenom ch c z v)
            fun t => (lt_of_lt_of_le (by norm_num)
              (half_le_rayDenom ch c hd t)).ne')).measurable.div_const _
        have hfl_m : Measurable (fun t : ℝ => (Nat.floor (A t / (L : ℝ)) : ℝ)) :=
          (Monotone.measurable (fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h))).comp hmeasA
        exact (((hfl_m.mul (hfl_m.add measurable_const)).div_const 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact (tri_floor_bounds (by dsimp [A]; positivity)).1
    have hint_le :
        (∫ t : ℝ, ((Nat.floor (A t / (L : ℝ)) : ℝ) *
            ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2) ≤
          ∫ t : ℝ, (A t / (L : ℝ)) ^ 2 :=
      integral_mono hint_lhs hint_rhs fun t => (tri_floor_bounds (by dsimp [A]; positivity)).1
    have hrhs_eval : 2 * (L : ℝ) * (∫ t : ℝ, (A t / (L : ℝ)) ^ 2) =
        2 * (∫ t : ℝ, R / rayDenom ch c z v t) / (L : ℝ) := by
      have heq_fn : (fun t : ℝ => (A t / (L : ℝ)) ^ 2) =
          fun t : ℝ => ((L : ℝ) ^ 2)⁻¹ * (R / rayDenom ch c z v t) := by
        ext t; dsimp [A]
        have hr_pos : 0 < rayDenom ch c z v t :=
          lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
        rw [div_pow, Real.sq_sqrt (div_nonneg hR hr_pos.le)]; ring
      rw [heq_fn, integral_const_mul]
      field_simp [hL_pos.ne']
    calc 2 * (L : ℝ) * (∫ t : ℝ, ((Nat.floor (A t / (L : ℝ)) : ℝ) *
            ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2)
        ≤ 2 * (L : ℝ) * (∫ t : ℝ, (A t / (L : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * (∫ t : ℝ, R / rayDenom ch c z v t) / (L : ℝ) := hrhs_eval
  have hM_le_min : (M : ℝ) ≤
      min (R / ((L : ℝ) * (height2 z : ℝ) ^ 2)) (Real.sqrt (2 * R) / (L : ℝ)) := by
    dsimp [M, M_max, M_z]
    rw [Nat.cast_min, min_comm]
    exact min_le_min (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
  have hcard_r :
      ((#((innerSublatticeFinset ch c z L R).filter (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ) ≤
        (#idxSet : ℝ) := by exact_mod_cast hcard_le
  linarith [mul_le_mul_of_nonneg_left hM_le_min (by norm_num : (0 : ℝ) ≤ 66)]

/-- Unrestricted sublattice upper bound (without `height2 z ≤ height2 η`). -/
theorem card_innerSublatticeFinset_le (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z : ℤ × ℤ} (hz : IsPrim2 z) {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) :
    ((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) ≤
      2 * (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ) +
        66 * Real.sqrt (2 * R) / (L : ℝ) := by
  -- Identical to the asymptotic theorem or direct consequence once we prove the asymptotic below!
  by_cases hgt : 2 * R < (L : ℝ) ^ 2
  · rw [card_innerSublatticeFinset_eq_zero_of_gt ch hc hz hgt, Nat.cast_zero]
    positivity
  · push Not at hgt
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    obtain ⟨v, hd, _⟩ := exists_bezout_partner hz
    set M_max : ℕ := Nat.floor (Real.sqrt (2 * R) / (L : ℝ))
    set P_max : ℝ := ((M_max : ℝ) * (L : ℝ)) * (height2 v : ℝ) +
      Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
    set N_p : ℤ := (Nat.ceil P_max : ℤ) + 1
    let sOf (ε : Bool) (m : ℕ) : ℝ := (if ε then (-1 : ℝ) else 1) * (m : ℝ) * (L : ℝ)
    let qOf (ε : Bool) (m : ℕ) : ℤ := (if ε then (-1 : ℤ) else 1) * (m : ℤ) * (L : ℤ)
    let sliceFin (ε : Bool) (m : ℕ) : Finset ℤ :=
      (Finset.Icc (-N_p) N_p).filter (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)
    let idxSet : Finset ((Bool × ℕ) × ℤ) :=
      (({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max).biUnion fun bm =>
        (sliceFin bm.1 bm.2).map
          ⟨fun p => (bm, p), fun _ _ h => (Prod.mk.inj h).2⟩
    have hbij : #(innerSublatticeFinset ch c z L R) = #idxSet := by
      refine Finset.card_bij
        (fun η _ => ((decide (det2 z η < 0), (det2 z η).natAbs / L), det2 η v))
        (fun η hsub => ?_)
        (fun η₁ hsub1 η₂ hsub2 heq => ?_)
        (fun x hx => ?_)
      · obtain ⟨hd_ne, hdv, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hsub
        set q : ℤ := det2 z η
        set p : ℤ := det2 η v
        set ε : Bool := decide (q < 0)
        set m : ℕ := q.natAbs / L
        have hq_abs_eq : m * L = q.natAbs := Nat.div_mul_cancel (Int.natAbs_dvd_natAbs.mpr hdv)
        have hm_pos : 1 ≤ m := by
          have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hd_ne
          by_contra hm0
          have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm_zero, zero_mul] at hq_abs_eq; omega
        have hq_eq : qOf ε m = q := by
          dsimp [qOf, ε]
          by_cases hneg : q < 0
          · rw [decide_eq_true hneg, ite_eq_left rfl]
            have h1 : ((q.natAbs : ℕ) : ℤ) = -q := by rw [Int.natCast_natAbs, abs_of_neg hneg]
            linarith [show (m : ℤ) * (L : ℤ) = (q.natAbs : ℤ) by exact_mod_cast hq_abs_eq]
          · rw [decide_eq_false hneg, ite_eq_right Bool.false_ne_true]
            have h1 : ((q.natAbs : ℕ) : ℤ) = q := by
              rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
            linarith [show (m : ℤ) * (L : ℤ) = (q.natAbs : ℤ) by exact_mod_cast hq_abs_eq]
        have hdet_r : (q : ℝ) = (η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ) := by
          dsimp [q]; unfold det2; push_cast; ring
        have hq_abs_r : |(q : ℝ)| = (m : ℝ) * (L : ℝ) := by
          have : |(q : ℝ)| = ((q.natAbs : ℕ) : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [this, ← hq_abs_eq, Nat.cast_mul]
        have hm_le_max : m ≤ M_max := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ hL_pos, ← hq_abs_r]
          refine Real.le_sqrt_of_sq_le ?_
          rw [sq_abs, hdet_r]
          exact (det_sq_le_two_chamberDenom ch c (z.1, z.2) (η.1, η.2)).trans
            (mul_le_mul_of_nonneg_left hden zero_le_two)
        have hη_decomp := bezout_coord_decomp hd η
        change η = (q * v.1 + p * z.1, q * v.2 + p * z.2) at hη_decomp
        have hp_slice : (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R := by
          change chamberDenom ch c (z.1, z.2)
            (sOf ε m * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
              sOf ε m * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) ≤ R
          have hs_eq_q : sOf ε m = (q : ℝ) := by
            rw [← hq_eq]; dsimp [sOf, qOf]; cases ε <;> push_cast <;> ring
          rw [hs_eq_q]
          have harg : ((q : ℝ) * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
              (q : ℝ) * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) = ((η.1 : ℝ), (η.2 : ℝ)) := by
            conv_rhs => rw [hη_decomp]
            ext <;> push_cast <;> rfl
          rw [harg]; exact hden
        obtain ⟨_, hbdd_s⟩ := chamberSliceSet_subset_Icc ch hc hz (sOf ε m) hR
        obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hbdd_s hp_slice)
        have hs_abs_le : |sOf ε m| ≤ (M_max : ℝ) * (L : ℝ) := by
          have habs_s : |sOf ε m| = (m : ℝ) * (L : ℝ) := by
            dsimp [sOf]; cases ε <;>
              simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
          rw [habs_s]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_max) hL_pos.le
        have hPs_le : |sOf ε m| * (height2 v : ℝ) +
            Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R) ≤ P_max := by
          dsimp [P_max]
          linarith [mul_le_mul_of_nonneg_right hs_abs_le (Nat.cast_nonneg (height2 v))]
        have hp_abs_r : |(p : ℝ)| ≤ (N_p : ℝ) := by
          have : |(p : ℝ)| ≤ P_max := abs_le.mpr ⟨by linarith, by linarith⟩
          dsimp [N_p]; push_cast; linarith [Nat.le_ceil P_max]
        have hp_abs_z : |p| ≤ N_p := by exact_mod_cast hp_abs_r
        dsimp [idxSet]
        refine Finset.mem_biUnion.mpr ⟨(ε, m), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨by cases ε <;> simp, Finset.mem_Icc.mpr ⟨hm_pos, hm_le_max⟩⟩
        · exact Finset.mem_map.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hp_abs_z), hp_slice⟩, rfl⟩
      · obtain ⟨_, hdv1, _⟩ := (mem_innerSublatticeFinset hc hz).mp hsub1
        obtain ⟨_, hdv2, _⟩ := (mem_innerSublatticeFinset hc hz).mp hsub2
        have hbm := (Prod.mk.inj heq).1
        have hp_eq : det2 η₁ v = det2 η₂ v := (Prod.mk.inj heq).2
        have hε_eq : decide (det2 z η₁ < 0) = decide (det2 z η₂ < 0) := (Prod.mk.inj hbm).1
        have hm_eq : (det2 z η₁).natAbs / L = (det2 z η₂).natAbs / L := (Prod.mk.inj hbm).2
        have habs_eq : (det2 z η₁).natAbs = (det2 z η₂).natAbs := by
          have hd1' : L ∣ (det2 z η₁).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv1
          have hd2' : L ∣ (det2 z η₂).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv2
          rw [← Nat.div_mul_cancel hd1', ← Nat.div_mul_cancel hd2', hm_eq]
        have hq_eq : det2 z η₁ = det2 z η₂ := by
          by_cases hneg1 : det2 z η₁ < 0
          · have hneg2 : det2 z η₂ < 0 :=
              of_decide_eq_true (hε_eq ▸ decide_eq_true hneg1)
            have h1 : ((det2 z η₁).natAbs : ℤ) = -det2 z η₁ := by
              rw [Int.natCast_natAbs, abs_of_neg hneg1]
            have h2 : ((det2 z η₂).natAbs : ℤ) = -det2 z η₂ := by
              rw [Int.natCast_natAbs, abs_of_neg hneg2]
            linarith [congrArg (Nat.cast (R := ℤ)) habs_eq]
          · have hneg2 : ¬ det2 z η₂ < 0 :=
              of_decide_eq_false (hε_eq ▸ decide_eq_false hneg1)
            have h1 : ((det2 z η₁).natAbs : ℤ) = det2 z η₁ := by
              rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg1)]
            have h2 : ((det2 z η₂).natAbs : ℤ) = det2 z η₂ := by
              rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg2)]
            linarith [congrArg (Nat.cast (R := ℤ)) habs_eq]
        rw [bezout_coord_decomp hd η₁, bezout_coord_decomp hd η₂, hq_eq, hp_eq]
      · dsimp [idxSet] at hx
        rcases Finset.mem_biUnion.mp hx with ⟨⟨ε, m⟩, hbm, hmap⟩
        rcases Finset.mem_product.mp hbm with ⟨_, hm_mem⟩
        obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm_mem
        rcases Finset.mem_map.mp hmap with ⟨p, hp_mem, rfl⟩
        have hp_slice := (Finset.mem_filter.mp hp_mem).2
        let q : ℤ := qOf ε m
        let η : ℤ × ℤ := (q * v.1 + p * z.1, q * v.2 + p * z.2)
        obtain ⟨hq_det, hp_det⟩ := det2_bezout_coords hd p q
        have hq_ne : q ≠ 0 := by
          dsimp [q, qOf]
          cases ε <;> simp [show m ≠ 0 by omega, show L ≠ 0 by omega]
        have hq_dvd : (L : ℤ) ∣ q := by
          dsimp [q, qOf]; exact dvd_mul_left (L : ℤ) _
        have hden : chamberDenom ch c (z.1, z.2) (η.1, η.2) ≤ R := by
          change chamberDenom ch c (z.1, z.2)
            (sOf ε m * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
              sOf ε m * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) ≤ R at hp_slice
          have hs_eq : sOf ε m = (q : ℝ) := by dsimp [sOf, q, qOf]; cases ε <;> push_cast <;> ring
          rw [hs_eq] at hp_slice
          have harg : ((η.1 : ℝ), (η.2 : ℝ)) =
              ((q : ℝ) * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
                (q : ℝ) * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) := by
            dsimp [η]; ext <;> push_cast <;> rfl
          rw [harg]; exact hp_slice
        have hη_mem : η ∈ innerSublatticeFinset ch c z L R :=
          (mem_innerSublatticeFinset hc hz).mpr ⟨hq_det ▸ hq_ne, hq_det ▸ hq_dvd, hden⟩
        refine ⟨η, hη_mem, ?_⟩
        rw [hq_det, hp_det]
        have hε_back : decide (q < 0) = ε := by
          dsimp [q, qOf]
          have hm_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by dsimp at hm1; omega)
          have hL_z : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
          cases ε
          · simp; exact (mul_pos hm_z hL_z).le
          · simp; exact mul_pos hm_z hL_z
        have hm_back : q.natAbs / L = m := by
          have : q.natAbs = m * L := by
            dsimp [q, qOf]; cases ε <;> simp [Int.natAbs_mul]
          rw [this, Nat.mul_div_cancel _ hL]
        rw [hε_back, hm_back]; rfl
    rw [hbij]
    have hdisj_idx : ∀ x ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max,
        ∀ y ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max, x ≠ y →
          Disjoint
            ((sliceFin x.1 x.2).map ⟨fun p => (x, p), fun _ _ h => (Prod.mk.inj h).2⟩)
            ((sliceFin y.1 y.2).map ⟨fun p => (y, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro x _ y _ hxy
      refine Finset.disjoint_left.mpr fun a hax hay => ?_
      rcases Finset.mem_map.mp hax with ⟨px, _, rfl⟩
      rcases Finset.mem_map.mp hay with ⟨py, _, heq⟩
      exact hxy (Prod.mk.inj heq).1.symm
    have hcard_idx : (#idxSet : ℝ) =
        ∑ bm ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max,
          (#(sliceFin bm.1 bm.2) : ℝ) := by
      dsimp [idxSet]
      rw [Finset.card_biUnion hdisj_idx, Nat.cast_sum]
      refine Finset.sum_congr rfl fun bm _ => by rw [Finset.card_map]
    have hslice_ub : ∀ (ε : Bool) {m : ℕ}, m ∈ Finset.Icc 1 M_max →
        (#(sliceFin ε m) : ℝ) ≤
          (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal + 33 := by
      intro ε m hm
      have hm_le_max : m ≤ M_max := (Finset.mem_Icc.mp hm).2
      set P_s : ℝ := |sOf ε m| * (height2 v : ℝ) +
        Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
      set N_s : ℤ := (Nat.ceil P_s : ℤ) + 1
      have hPs_le : P_s ≤ P_max := by
        have habs_s : |sOf ε m| = (m : ℝ) * (L : ℝ) := by
          dsimp [sOf]; cases ε <;>
            simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
        dsimp [P_s, P_max]; rw [habs_s]
        have : (m : ℝ) * (L : ℝ) ≤ (M_max : ℝ) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_max) hL_pos.le
        linarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (height2 v))]
      have hNs_le : N_s ≤ N_p := by
        dsimp [N_s, N_p]; have := Nat.ceil_mono hPs_le; omega
      have hfin_eq : sliceFin ε m =
          (Finset.Icc (-N_s) N_s).filter
            (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R) := by
        ext p; simp only [sliceFin, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨_, hp⟩ => ⟨?_, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, by omega⟩, hp⟩⟩
        obtain ⟨_, hbdd_s⟩ := chamberSliceSet_subset_Icc ch hc hz (sOf ε m) hR
        obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hbdd_s hp)
        have h1 : (-(N_s : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N_s : ℝ) := by
          dsimp [N_s]; push_cast
          exact ⟨by linarith [Nat.le_ceil P_s], by linarith [Nat.le_ceil P_s]⟩
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      rw [hfin_eq]
      have hdisc := abs_card_int_chamberSliceSet_sub_volume_le ch hc hz v (sOf ε m) hR
      dsimp only at hdisc
      have hvol_eq : volume (chamberSliceSet ch c z v (sOf ε m) R) =
          volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R) := by
        cases ε
        · dsimp [sOf]; rw [one_mul]
        · dsimp [sOf]
          rw [show (-1 : ℝ) * (m : ℝ) * (L : ℝ) = -((m : ℝ) * (L : ℝ)) by ring,
            volume_chamberSliceSet_neg]
      rw [hvol_eq] at hdisc
      have hup := (abs_le.mp hdisc).2
      have hcard_same :
          #((Finset.Icc (-N_s) N_s).filter
              (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)) =
            #((Finset.Icc (-((Nat.ceil (|sOf ε m| * (height2 v : ℝ) +
                Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)) : ℤ) + 1))
              ((Nat.ceil (|sOf ε m| * (height2 v : ℝ) +
                Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)) : ℤ) + 1)).filter
              (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)) := rfl
      rw [hcard_same]; linarith
    rw [hcard_idx, Finset.sum_product]
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.sum_singleton]
    have hf_le := Finset.sum_le_sum fun m hm => hslice_ub false hm
    have ht_le := Finset.sum_le_sum fun m hm => hslice_ub true hm
    have hM_card : ∑ _m ∈ Finset.Icc 1 M_max, (33 : ℝ) = 33 * (M_max : ℝ) := by
      simp [Nat.card_Icc]; ring
    rw [Finset.sum_add_distrib, hM_card] at hf_le ht_le
    have hvol_sum_le :
        2 * (∑ m ∈ Finset.Icc 1 M_max,
            (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) ≤
          2 * (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ) := by
      rw [sum_slice_volumes_eq_integral_tri_floor ch hc hz hd hL hR,
        volume_chamberStar_vec_toReal_eq_integral_ray ch hc hz hd hR]
      set A : ℝ → ℝ := fun t => Real.sqrt (R / rayDenom ch c z v t)
      have hint_ray : Integrable (fun t : ℝ => R / rayDenom ch c z v t) := by
        simpa only [div_eq_mul_inv] using (integrable_inv_rayDenom ch hc hz hd).const_mul R
      have hint_rhs : Integrable (fun t : ℝ => (A t / (L : ℝ)) ^ 2) := by
        have heq_fn : (fun t : ℝ => (A t / (L : ℝ)) ^ 2) =
            fun t : ℝ => ((L : ℝ) ^ 2)⁻¹ * (R / rayDenom ch c z v t) := by
          ext t; dsimp [A]
          have hr_pos : 0 < rayDenom ch c z v t :=
            lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
          rw [div_pow, Real.sq_sqrt (div_nonneg hR hr_pos.le)]; ring
        rw [heq_fn]; exact hint_ray.const_mul _
      have hint_lhs : Integrable (fun t : ℝ =>
          ((Nat.floor (A t / (L : ℝ)) : ℝ) * ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2) := by
        refine hint_rhs.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
        · have hmeasA : Measurable (fun t : ℝ => A t / (L : ℝ)) := by
            dsimp [A]
            exact (Real.continuous_sqrt.comp (continuous_const.div (continuous_rayDenom ch c z v)
              fun t => (lt_of_lt_of_le (by norm_num)
                (half_le_rayDenom ch c hd t)).ne')).measurable.div_const _
          have hfl_m : Measurable (fun t : ℝ => (Nat.floor (A t / (L : ℝ)) : ℝ)) :=
            (Monotone.measurable (fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h))).comp hmeasA
          exact (((hfl_m.mul (hfl_m.add measurable_const)).div_const 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          exact (tri_floor_bounds (by dsimp [A]; positivity)).1
      have hint_le := integral_mono hint_lhs hint_rhs fun t =>
        (tri_floor_bounds (by dsimp [A]; positivity)).1
      have hrhs_eval : 2 * (L : ℝ) * (∫ t : ℝ, (A t / (L : ℝ)) ^ 2) =
          2 * (∫ t : ℝ, R / rayDenom ch c z v t) / (L : ℝ) := by
        have heq_fn : (fun t : ℝ => (A t / (L : ℝ)) ^ 2) =
            fun t : ℝ => ((L : ℝ) ^ 2)⁻¹ * (R / rayDenom ch c z v t) := by
          ext t; dsimp [A]
          have hr_pos : 0 < rayDenom ch c z v t :=
            lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
          rw [div_pow, Real.sq_sqrt (div_nonneg hR hr_pos.le)]; ring
        rw [heq_fn, integral_const_mul]; field_simp [hL_pos.ne']
      calc 2 * (L : ℝ) * (∫ t : ℝ, ((Nat.floor (A t / (L : ℝ)) : ℝ) *
              ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2)
          ≤ 2 * (L : ℝ) * (∫ t : ℝ, (A t / (L : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 2 * (∫ t : ℝ, R / rayDenom ch c z v t) / (L : ℝ) := hrhs_eval
    have hM_le : (M_max : ℝ) ≤ Real.sqrt (2 * R) / (L : ℝ) := Nat.floor_le (by positivity)
    have h66 : 66 * (M_max : ℝ) ≤ 66 * Real.sqrt (2 * R) / (L : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hM_le (by norm_num)
    linarith

/-- **Quantitative Inner Sublattice Asymptotic (`abs_card_innerSublatticeFinset_sub_volume_le`)**:
For every primitive outer vector `z` (`NoRatRoot c`), every `L ≥ 1`, and `R ≥ 0` satisfying
`(L : ℝ) ^ 2 ≤ 2 * R`,
`|#(innerSublatticeFinset ch c z L R) - (volume {η : chamberDenom ch c z η ≤ R}).toReal / L|`
`≤ 66 * √(2 R) / L + 6 * √(coeffBoundLb c * R / (height2 z * |f_c(z)|)) * (1 + log (2 + 2 R))`. -/
theorem abs_card_innerSublatticeFinset_sub_volume_le (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {z : ℤ × ℤ} (hz : IsPrim2 z) {L : ℕ} (hL : 1 ≤ L)
    {R : ℝ} (hR : 0 ≤ R) (hLR : (L : ℝ) ^ 2 ≤ 2 * R) :
    |((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) -
        (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ)| ≤
      66 * Real.sqrt (2 * R) / (L : ℝ) +
        6 * Real.sqrt (coeffBoundLb c * R /
          ((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)|)) *
          (1 + Real.log (2 + 2 * R)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h2R1 : (1 : ℝ) ≤ 2 * R := (by nlinarith : (1 : ℝ) ≤ (L : ℝ) ^ 2).trans hLR
  have hR_pos : 0 < R := by linarith
  obtain ⟨v, hd, _⟩ := exists_bezout_partner hz
  set M_max : ℕ := Nat.floor (Real.sqrt (2 * R) / (L : ℝ))
  -- Step 1: Slice bijection and 1D discrepancy ≤ 66 * M_max
  have hstep1 :
      |((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) -
          2 * (∑ m ∈ Finset.Icc 1 M_max,
            (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)| ≤
        66 * Real.sqrt (2 * R) / (L : ℝ) := by
    set P_max : ℝ := ((M_max : ℝ) * (L : ℝ)) * (height2 v : ℝ) +
      Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
    set N_p : ℤ := (Nat.ceil P_max : ℤ) + 1
    let sOf (ε : Bool) (m : ℕ) : ℝ := (if ε then (-1 : ℝ) else 1) * (m : ℝ) * (L : ℝ)
    let qOf (ε : Bool) (m : ℕ) : ℤ := (if ε then (-1 : ℤ) else 1) * (m : ℤ) * (L : ℤ)
    let sliceFin (ε : Bool) (m : ℕ) : Finset ℤ :=
      (Finset.Icc (-N_p) N_p).filter (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R)
    let idxSet : Finset ((Bool × ℕ) × ℤ) :=
      (({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max).biUnion fun bm =>
        (sliceFin bm.1 bm.2).map
          ⟨fun p => (bm, p), fun _ _ h => (Prod.mk.inj h).2⟩
    have hbij : #(innerSublatticeFinset ch c z L R) = #idxSet := by
      refine Finset.card_bij
        (fun η _ => ((decide (det2 z η < 0), (det2 z η).natAbs / L), det2 η v))
        (fun η hsub => ?_)
        (fun η₁ hsub1 η₂ hsub2 heq => ?_)
        (fun x hx => ?_)
      · obtain ⟨hd_ne, hdv, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hsub
        set q : ℤ := det2 z η
        set p : ℤ := det2 η v
        set ε : Bool := decide (q < 0)
        set m : ℕ := q.natAbs / L
        have hq_abs_eq : m * L = q.natAbs := Nat.div_mul_cancel (Int.natAbs_dvd_natAbs.mpr hdv)
        have hm_pos : 1 ≤ m := by
          have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hd_ne
          by_contra hm0
          have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm_zero, zero_mul] at hq_abs_eq; omega
        have hq_eq : qOf ε m = q := by
          dsimp [qOf, ε]
          by_cases hneg : q < 0
          · rw [decide_eq_true hneg, ite_eq_left rfl]
            have h1 : ((q.natAbs : ℕ) : ℤ) = -q := by rw [Int.natCast_natAbs, abs_of_neg hneg]
            linarith [show (m : ℤ) * (L : ℤ) = (q.natAbs : ℤ) by exact_mod_cast hq_abs_eq]
          · rw [decide_eq_false hneg, ite_eq_right Bool.false_ne_true]
            have h1 : ((q.natAbs : ℕ) : ℤ) = q := by
              rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
            linarith [show (m : ℤ) * (L : ℤ) = (q.natAbs : ℤ) by exact_mod_cast hq_abs_eq]
        have hdet_r : (q : ℝ) = (η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ) := by
          dsimp [q]; unfold det2; push_cast; ring
        have hq_abs_r : |(q : ℝ)| = (m : ℝ) * (L : ℝ) := by
          have : |(q : ℝ)| = ((q.natAbs : ℕ) : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [this, ← hq_abs_eq, Nat.cast_mul]
        have hm_le_max : m ≤ M_max := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ hL_pos, ← hq_abs_r]
          refine Real.le_sqrt_of_sq_le ?_
          rw [sq_abs, hdet_r]
          exact (det_sq_le_two_chamberDenom ch c (z.1, z.2) (η.1, η.2)).trans
            (mul_le_mul_of_nonneg_left hden zero_le_two)
        have hη_decomp := bezout_coord_decomp hd η
        change η = (q * v.1 + p * z.1, q * v.2 + p * z.2) at hη_decomp
        have hp_slice : (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R := by
          change chamberDenom ch c (z.1, z.2)
            (sOf ε m * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
              sOf ε m * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) ≤ R
          have hs_eq_q : sOf ε m = (q : ℝ) := by
            rw [← hq_eq]; dsimp [sOf, qOf]; cases ε <;> push_cast <;> ring
          rw [hs_eq_q]
          have harg : ((q : ℝ) * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
              (q : ℝ) * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) = ((η.1 : ℝ), (η.2 : ℝ)) := by
            conv_rhs => rw [hη_decomp]
            ext <;> push_cast <;> rfl
          rw [harg]; exact hden
        obtain ⟨_, hbdd_s⟩ := chamberSliceSet_subset_Icc ch hc hz (sOf ε m) hR
        obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hbdd_s hp_slice)
        have hs_abs_le : |sOf ε m| ≤ (M_max : ℝ) * (L : ℝ) := by
          have habs_s : |sOf ε m| = (m : ℝ) * (L : ℝ) := by
            dsimp [sOf]; cases ε <;>
              simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
          rw [habs_s]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_max) hL_pos.le
        have hPs_le : |sOf ε m| * (height2 v : ℝ) +
            Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R) ≤ P_max := by
          dsimp [P_max]
          linarith [mul_le_mul_of_nonneg_right hs_abs_le (Nat.cast_nonneg (height2 v))]
        have hp_abs_r : |(p : ℝ)| ≤ (N_p : ℝ) := by
          have : |(p : ℝ)| ≤ P_max := abs_le.mpr ⟨by linarith, by linarith⟩
          dsimp [N_p]; push_cast; linarith [Nat.le_ceil P_max]
        have hp_abs_z : |p| ≤ N_p := by exact_mod_cast hp_abs_r
        dsimp [idxSet]
        refine Finset.mem_biUnion.mpr ⟨(ε, m), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨by cases ε <;> simp, Finset.mem_Icc.mpr ⟨hm_pos, hm_le_max⟩⟩
        · exact Finset.mem_map.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hp_abs_z), hp_slice⟩, rfl⟩
      · obtain ⟨_, hdv1, _⟩ := (mem_innerSublatticeFinset hc hz).mp hsub1
        obtain ⟨_, hdv2, _⟩ := (mem_innerSublatticeFinset hc hz).mp hsub2
        have hbm := (Prod.mk.inj heq).1
        have hp_eq : det2 η₁ v = det2 η₂ v := (Prod.mk.inj heq).2
        have hε_eq : decide (det2 z η₁ < 0) = decide (det2 z η₂ < 0) := (Prod.mk.inj hbm).1
        have hm_eq : (det2 z η₁).natAbs / L = (det2 z η₂).natAbs / L := (Prod.mk.inj hbm).2
        have habs_eq : (det2 z η₁).natAbs = (det2 z η₂).natAbs := by
          have hd1' : L ∣ (det2 z η₁).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv1
          have hd2' : L ∣ (det2 z η₂).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdv2
          rw [← Nat.div_mul_cancel hd1', ← Nat.div_mul_cancel hd2', hm_eq]
        have hq_eq : det2 z η₁ = det2 z η₂ := by
          by_cases hneg1 : det2 z η₁ < 0
          · have hneg2 : det2 z η₂ < 0 :=
              of_decide_eq_true (hε_eq ▸ decide_eq_true hneg1)
            have h1 : ((det2 z η₁).natAbs : ℤ) = -det2 z η₁ := by
              rw [Int.natCast_natAbs, abs_of_neg hneg1]
            have h2 : ((det2 z η₂).natAbs : ℤ) = -det2 z η₂ := by
              rw [Int.natCast_natAbs, abs_of_neg hneg2]
            linarith [congrArg (Nat.cast (R := ℤ)) habs_eq]
          · have hneg2 : ¬ det2 z η₂ < 0 :=
              of_decide_eq_false (hε_eq ▸ decide_eq_false hneg1)
            have h1 : ((det2 z η₁).natAbs : ℤ) = det2 z η₁ := by
              rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg1)]
            have h2 : ((det2 z η₂).natAbs : ℤ) = det2 z η₂ := by
              rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg2)]
            linarith [congrArg (Nat.cast (R := ℤ)) habs_eq]
        rw [bezout_coord_decomp hd η₁, bezout_coord_decomp hd η₂, hq_eq, hp_eq]
      · dsimp [idxSet] at hx
        rcases Finset.mem_biUnion.mp hx with ⟨⟨ε, m⟩, hbm, hmap⟩
        rcases Finset.mem_product.mp hbm with ⟨_, hm_mem⟩
        obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm_mem
        rcases Finset.mem_map.mp hmap with ⟨p, hp_mem, rfl⟩
        have hp_slice := (Finset.mem_filter.mp hp_mem).2
        let q : ℤ := qOf ε m
        let η : ℤ × ℤ := (q * v.1 + p * z.1, q * v.2 + p * z.2)
        obtain ⟨hq_det, hp_det⟩ := det2_bezout_coords hd p q
        have hq_ne : q ≠ 0 := by
          dsimp [q, qOf]; cases ε <;> simp [show m ≠ 0 by dsimp at hm1; omega, show L ≠ 0 by omega]
        have hq_dvd : (L : ℤ) ∣ q := by dsimp [q, qOf]; exact dvd_mul_left (L : ℤ) _
        have hden : chamberDenom ch c (z.1, z.2) (η.1, η.2) ≤ R := by
          change chamberDenom ch c (z.1, z.2)
            (sOf ε m * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
              sOf ε m * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) ≤ R at hp_slice
          have hs_eq : sOf ε m = (q : ℝ) := by dsimp [sOf, q, qOf]; cases ε <;> push_cast <;> ring
          rw [hs_eq] at hp_slice
          have harg : ((η.1 : ℝ), (η.2 : ℝ)) =
              ((q : ℝ) * (v.1 : ℝ) + (p : ℝ) * (z.1 : ℝ),
                (q : ℝ) * (v.2 : ℝ) + (p : ℝ) * (z.2 : ℝ)) := by
            dsimp [η]; ext <;> push_cast <;> rfl
          rw [harg]; exact hp_slice
        have hη_mem : η ∈ innerSublatticeFinset ch c z L R :=
          (mem_innerSublatticeFinset hc hz).mpr ⟨hq_det ▸ hq_ne, hq_det ▸ hq_dvd, hden⟩
        refine ⟨η, hη_mem, ?_⟩
        rw [hq_det, hp_det]
        have hε_back : decide (q < 0) = ε := by
          dsimp [q, qOf]
          have hm_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by dsimp at hm1; omega)
          have hL_z : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
          cases ε
          · simp; exact (mul_pos hm_z hL_z).le
          · simp; exact mul_pos hm_z hL_z
        have hm_back : q.natAbs / L = m := by
          have : q.natAbs = m * L := by dsimp [q, qOf]; cases ε <;> simp [Int.natAbs_mul]
          rw [this, Nat.mul_div_cancel _ hL]
        rw [hε_back, hm_back]; rfl
    rw [hbij]
    have hdisj_idx : ∀ x ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max,
        ∀ y ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max, x ≠ y →
          Disjoint
            ((sliceFin x.1 x.2).map ⟨fun p => (x, p), fun _ _ h => (Prod.mk.inj h).2⟩)
            ((sliceFin y.1 y.2).map ⟨fun p => (y, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro x _ y _ hxy
      refine Finset.disjoint_left.mpr fun a hax hay => ?_
      rcases Finset.mem_map.mp hax with ⟨px, _, rfl⟩
      rcases Finset.mem_map.mp hay with ⟨py, _, heq⟩
      exact hxy (Prod.mk.inj heq).1.symm
    have hcard_idx : (#idxSet : ℝ) =
        ∑ bm ∈ ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 M_max,
          (#(sliceFin bm.1 bm.2) : ℝ) := by
      dsimp [idxSet]
      rw [Finset.card_biUnion hdisj_idx, Nat.cast_sum]
      refine Finset.sum_congr rfl fun bm _ => by rw [Finset.card_map]
    have hslice_diff : ∀ (ε : Bool) {m : ℕ}, m ∈ Finset.Icc 1 M_max →
        |(#(sliceFin ε m) : ℝ) -
          (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal| ≤ 33 := by
      intro ε m hm
      have hm_le_max : m ≤ M_max := (Finset.mem_Icc.mp hm).2
      set P_s : ℝ := |sOf ε m| * (height2 v : ℝ) +
        Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
      set N_s : ℤ := (Nat.ceil P_s : ℤ) + 1
      have hPs_le : P_s ≤ P_max := by
        have habs_s : |sOf ε m| = (m : ℝ) * (L : ℝ) := by
          dsimp [sOf]; cases ε <;>
            simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
        dsimp [P_s, P_max]; rw [habs_s]
        have : (m : ℝ) * (L : ℝ) ≤ (M_max : ℝ) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_max) hL_pos.le
        linarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (height2 v))]
      have hNs_le : N_s ≤ N_p := by
        dsimp [N_s, N_p]; have := Nat.ceil_mono hPs_le; omega
      have hfin_eq : sliceFin ε m =
          (Finset.Icc (-N_s) N_s).filter
            (fun p : ℤ => (p : ℝ) ∈ chamberSliceSet ch c z v (sOf ε m) R) := by
        ext p; simp only [sliceFin, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨_, hp⟩ => ⟨?_, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, by omega⟩, hp⟩⟩
        obtain ⟨_, hbdd_s⟩ := chamberSliceSet_subset_Icc ch hc hz (sOf ε m) hR
        obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hbdd_s hp)
        have h1 : (-(N_s : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N_s : ℝ) := by
          dsimp [N_s]; push_cast
          exact ⟨by linarith [Nat.le_ceil P_s], by linarith [Nat.le_ceil P_s]⟩
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      rw [hfin_eq]
      have hdisc := abs_card_int_chamberSliceSet_sub_volume_le ch hc hz v (sOf ε m) hR
      dsimp only at hdisc
      have hvol_eq : volume (chamberSliceSet ch c z v (sOf ε m) R) =
          volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R) := by
        cases ε
        · dsimp [sOf]; rw [one_mul]
        · dsimp [sOf]
          rw [show (-1 : ℝ) * (m : ℝ) * (L : ℝ) = -((m : ℝ) * (L : ℝ)) by ring,
            volume_chamberSliceSet_neg]
      rw [hvol_eq] at hdisc
      exact hdisc
    rw [hcard_idx, Finset.sum_product]
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.sum_singleton]
    have hsplit_2 :
        (∑ x ∈ Finset.Icc 1 M_max, (#(sliceFin false x) : ℝ) +
            ∑ x ∈ Finset.Icc 1 M_max, (#(sliceFin true x) : ℝ)) -
          2 * (∑ m ∈ Finset.Icc 1 M_max,
            (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) =
        (∑ m ∈ Finset.Icc 1 M_max,
            ((#(sliceFin false m) : ℝ) -
              (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)) +
          (∑ m ∈ Finset.Icc 1 M_max,
            ((#(sliceFin true m) : ℝ) -
              (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    rw [hsplit_2]
    have hM_le : (M_max : ℝ) ≤ Real.sqrt (2 * R) / (L : ℝ) := Nat.floor_le (by positivity)
    calc |(∑ m ∈ Finset.Icc 1 M_max,
              ((#(sliceFin false m) : ℝ) -
                (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)) +
            (∑ m ∈ Finset.Icc 1 M_max,
              ((#(sliceFin true m) : ℝ) -
                (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal))|
        ≤ |∑ m ∈ Finset.Icc 1 M_max,
              ((#(sliceFin false m) : ℝ) -
                (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)| +
            |∑ m ∈ Finset.Icc 1 M_max,
              ((#(sliceFin true m) : ℝ) -
                (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)| :=
          abs_add_le _ _
      _ ≤ (∑ m ∈ Finset.Icc 1 M_max, (33 : ℝ)) + (∑ m ∈ Finset.Icc 1 M_max, (33 : ℝ)) :=
          add_le_add
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => hslice_diff false hm))
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => hslice_diff true hm))
      _ = 66 * (M_max : ℝ) := by simp [Nat.card_Icc]; ring
      _ ≤ 66 * Real.sqrt (2 * R) / (L : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hM_le (by norm_num)
  -- Step 2: Riemann-sum error on the 1D ray integral
  have hstep2 :
      |2 * (∑ m ∈ Finset.Icc 1 M_max,
            (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) -
          (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ)| ≤
        6 * Real.sqrt (coeffBoundLb c * R /
          ((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)|)) *
          (1 + Real.log (2 + 2 * R)) := by
    rw [sum_slice_volumes_eq_integral_tri_floor ch hc hz hd hL hR,
      volume_chamberStar_vec_toReal_eq_integral_ray ch hc hz hd hR]
    set A : ℝ → ℝ := fun t => Real.sqrt (R / rayDenom ch c z v t)
    obtain ⟨t₀, _, hquad⟩ := exists_quadratic_le_rayDenom ch c hz v
    set κ : ℝ := (height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| / coeffBoundLb c
    have hκ_pos : 0 < κ :=
      div_pos (mul_pos (Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz))
        (lt_of_lt_of_le zero_lt_one (one_le_abs_realCubic_of_noRatRoot hc hz)))
        (coeffBoundLb_pos c)
    have hRK_eq : coeffBoundLb c * R /
        ((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)|) = R / κ := by
      dsimp [κ]; field_simp [(coeffBoundLb_pos c).ne']
    rw [hRK_eq]
    have hint_ray : Integrable (fun t : ℝ => R / rayDenom ch c z v t) := by
      simpa only [div_eq_mul_inv] using (integrable_inv_rayDenom ch hc hz hd).const_mul R
    have hint_half_sq : Integrable (fun t : ℝ => (A t / (L : ℝ)) ^ 2 / 2) := by
      have heq_fn : (fun t : ℝ => (A t / (L : ℝ)) ^ 2 / 2) =
          fun t : ℝ => (2 * (L : ℝ) ^ 2)⁻¹ * (R / rayDenom ch c z v t) := by
        ext t; dsimp [A]
        have hr_pos : 0 < rayDenom ch c z v t :=
          lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
        rw [div_pow, Real.sq_sqrt (div_nonneg hR hr_pos.le)]; ring
      rw [heq_fn]; exact hint_ray.const_mul _
    have hint_tri : Integrable (fun t : ℝ =>
        ((Nat.floor (A t / (L : ℝ)) : ℝ) * ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2) := by
      refine (hint_half_sq.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · have hmeasA : Measurable (fun t : ℝ => A t / (L : ℝ)) := by
          dsimp [A]
          exact (Real.continuous_sqrt.comp (continuous_const.div (continuous_rayDenom ch c z v)
            fun t => (lt_of_lt_of_le (by norm_num)
              (half_le_rayDenom ch c hd t)).ne')).measurable.div_const _
        have hfl_m : Measurable (fun t : ℝ => (Nat.floor (A t / (L : ℝ)) : ℝ)) :=
          (Monotone.measurable (fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h))).comp hmeasA
        exact (((hfl_m.mul (hfl_m.add measurable_const)).div_const 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ two_ne_zero]
        exact (tri_floor_bounds (by dsimp [A]; positivity)).1
    have hrhs_rw : (∫ t : ℝ, R / rayDenom ch c z v t) / (L : ℝ) =
        2 * (L : ℝ) * ∫ t : ℝ, (A t / (L : ℝ)) ^ 2 / 2 := by
      have heq_fn : (fun t : ℝ => (A t / (L : ℝ)) ^ 2 / 2) =
          fun t : ℝ => (2 * (L : ℝ) ^ 2)⁻¹ * (R / rayDenom ch c z v t) := by
        ext t; dsimp [A]
        have hr_pos : 0 < rayDenom ch c z v t :=
          lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
        rw [div_pow, Real.sq_sqrt (div_nonneg hR hr_pos.le)]; ring
      rw [heq_fn, integral_const_mul]; field_simp [hL_pos.ne']
    rw [hrhs_rw, ← mul_sub, ← integral_sub hint_tri hint_half_sq, abs_mul,
      abs_of_pos (mul_pos zero_lt_two hL_pos)]
    have hnorm_le :
        |∫ t : ℝ, (((Nat.floor (A t / (L : ℝ)) : ℝ) *
            ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2)| ≤
          ∫ t : ℝ, |((Nat.floor (A t / (L : ℝ)) : ℝ) *
            ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2| :=
      abs_integral_le_integral_abs
    -- Majorant Φ_err split at δ := 1 / √(2 κ) and ρ := √(2 R) / (L * √(2 κ))
    set δ : ℝ := 1 / Real.sqrt (2 * κ)
    set ρ : ℝ := Real.sqrt (2 * R) / ((L : ℝ) * Real.sqrt (2 * κ))
    have hsqrt2κ_pos : 0 < Real.sqrt (2 * κ) := Real.sqrt_pos.mpr (by positivity)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le_ρ : δ ≤ ρ := by
      dsimp [δ, ρ]
      have h1 : (1 : ℝ) ≤ Real.sqrt (2 * R) / (L : ℝ) := by
        rw [one_le_div hL_pos]
        exact Real.le_sqrt_of_sq_le hLR
      calc 1 / Real.sqrt (2 * κ) ≤ (Real.sqrt (2 * R) / (L : ℝ)) / Real.sqrt (2 * κ) :=
            div_le_div_of_nonneg_right h1 hsqrt2κ_pos.le
        _ = Real.sqrt (2 * R) / ((L : ℝ) * Real.sqrt (2 * κ)) := div_div _ _ _
    let Φ_sh : ℝ → ℝ := fun s =>
      if |s| ≤ δ then 2 * Real.sqrt (2 * R)
      else if |s| ≤ ρ then 2 * Real.sqrt (R / κ) / |s|
      else (R / (κ * (L : ℝ))) / s ^ 2
    have hpt_err : ∀ t : ℝ,
        2 * (L : ℝ) * |((Nat.floor (A t / (L : ℝ)) : ℝ) *
            ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2| ≤
          Φ_sh (t - t₀) := by
      intro t
      have htf := (tri_floor_bounds (div_nonneg (Real.sqrt_nonneg _) hL_pos.le : 0 ≤ A t / (L : ℝ))).2
      have h2L_min : 2 * (L : ℝ) * min (A t / (L : ℝ)) ((A t / (L : ℝ)) ^ 2 / 2) =
          min (2 * A t) (A t ^ 2 / (L : ℝ)) := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        congr 1 <;> field_simp [hL_pos.ne']
      have hle_min :
          2 * (L : ℝ) * |((Nat.floor (A t / (L : ℝ)) : ℝ) *
              ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2| ≤
            min (2 * A t) (A t ^ 2 / (L : ℝ)) :=
        (mul_le_mul_of_nonneg_left htf (by positivity)).trans_eq h2L_min
      refine hle_min.trans ?_
      have hr_pos : 0 < rayDenom ch c z v t :=
        lt_of_lt_of_le (by norm_num) (half_le_rayDenom ch c hd t)
      dsimp only [Φ_sh]
      split_ifs with h1 h2
      · refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        dsimp [A]
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ hr_pos]
        nlinarith [half_le_rayDenom ch c hd t]
      · push Not at h1
        have hs_pos : 0 < |t - t₀| := lt_trans hδ_pos h1
        have htsq_pos : 0 < (t - t₀) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hs_pos
        refine (min_le_left _ _).trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        dsimp [A]
        rw [← Real.sqrt_sq hs_pos.le, ← Real.sqrt_div (div_nonneg hR hκ_pos.le), sq_abs]
        refine Real.sqrt_le_sqrt ?_
        rw [div_div]
        exact div_le_div_of_nonneg_left hR (mul_pos hκ_pos htsq_pos) (hquad t)
      · push Not at h1 h2
        have hs_pos : 0 < |t - t₀| := lt_trans hδ_pos h1
        have hsq_pos : 0 < (t - t₀) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hs_pos
        refine (min_le_right _ _).trans ?_
        dsimp [A]
        rw [Real.sq_sqrt (div_nonneg hR hr_pos.le), div_div, div_div]
        refine div_le_div_of_nonneg_left hR (mul_pos (mul_pos hκ_pos hL_pos) hsq_pos) ?_
        have := mul_le_mul_of_nonneg_right (hquad t) hL_pos.le
        linarith
    -- Express Φ_sh via 3 disjoint indicator pieces on ℝ so integrability & evaluation are trivial
    have hΦ_eq : Φ_sh = fun s =>
        (Set.Icc (-δ) δ).indicator (fun _ => 2 * Real.sqrt (2 * R)) s +
        (Set.Ico (-ρ) (-δ) ∪ Set.Ioc δ ρ).indicator (fun s => 2 * Real.sqrt (R / κ) / |s|) s +
        (Set.Iio (-ρ) ∪ Set.Ioi ρ).indicator (fun s => (R / (κ * (L : ℝ))) / s ^ 2) s := by
      ext s
      dsimp only [Φ_sh]
      by_cases h1 : |s| ≤ δ
      · have hm1 : s ∈ Set.Icc (-δ) δ := Set.mem_Icc.mpr (abs_le.mp h1)
        have hm2 : s ∉ Set.Ico (-ρ) (-δ) ∪ Set.Ioc δ ρ := by
          simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_or, not_and]
          obtain ⟨a, b⟩ := abs_le.mp h1
          exact ⟨fun _ => by linarith, fun hgt => by linarith⟩
        have hm3 : s ∉ Set.Iio (-ρ) ∪ Set.Ioi ρ := by
          simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or]
          obtain ⟨a, b⟩ := abs_le.mp h1
          exact ⟨by linarith, by linarith⟩
        rw [ite_eq_left h1, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2,
          Set.indicator_of_notMem hm3, add_zero, add_zero]
      · rw [ite_eq_right h1]
        by_cases h2 : |s| ≤ ρ
        · have hm1 : s ∉ Set.Icc (-δ) δ := fun hm => h1 (abs_le.mpr (Set.mem_Icc.mp hm))
          have hm2 : s ∈ Set.Ico (-ρ) (-δ) ∪ Set.Ioc δ ρ := by
            obtain ⟨a, b⟩ := abs_le.mp h2
            rcases lt_or_ge s (-δ) with hlt | hge
            · exact Or.inl (Set.mem_Ico.mpr ⟨a, hlt⟩)
            · have hgt : δ < s := by
                by_contra hle; push Not at hle
                exact h1 (abs_le.mpr ⟨hge, hle⟩)
              exact Or.inr (Set.mem_Ioc.mpr ⟨hgt, b⟩)
          have hm3 : s ∉ Set.Iio (-ρ) ∪ Set.Ioi ρ := by
            simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or]
            obtain ⟨a, b⟩ := abs_le.mp h2
            exact ⟨by linarith, by linarith⟩
          rw [ite_eq_left h2, Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2,
            Set.indicator_of_notMem hm3, zero_add, add_zero]
        · have hm1 : s ∉ Set.Icc (-δ) δ := fun hm => h1 (abs_le.mpr (Set.mem_Icc.mp hm))
          have hm2 : s ∉ Set.Ico (-ρ) (-δ) ∪ Set.Ioc δ ρ := by
            intro hm
            rcases hm with h | h
            · obtain ⟨a, b⟩ := Set.mem_Ico.mp h
              exact h2 (abs_le.mpr ⟨a, by linarith⟩)
            · obtain ⟨a, b⟩ := Set.mem_Ioc.mp h
              exact h2 (abs_le.mpr ⟨by linarith, b⟩)
          have hm3 : s ∈ Set.Iio (-ρ) ∪ Set.Ioi ρ := by
            rcases lt_or_ge s (-ρ) with hlt | hge
            · exact Or.inl hlt
            · have hgt : ρ < s := by
                by_contra hle; push Not at hle
                exact h2 (abs_le.mpr ⟨hge, hle⟩)
              exact Or.inr hgt
          rw [ite_eq_right h2, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
            Set.indicator_of_mem hm3, zero_add, zero_add]
    -- Integrability & integral of each of the 3 pieces of Φ_sh
    let Φ1 : ℝ → ℝ := (Set.Icc (-δ) δ).indicator (fun _ => 2 * Real.sqrt (2 * R))
    let Φ2 : ℝ → ℝ := (Set.Ico (-ρ) (-δ) ∪ Set.Ioc δ ρ).indicator
      (fun s => 2 * Real.sqrt (R / κ) / |s|)
    let Φ3 : ℝ → ℝ := (Set.Iio (-ρ) ∪ Set.Ioi ρ).indicator
      (fun s => (R / (κ * (L : ℝ))) / s ^ 2)
    have hint1 : Integrable Φ1 :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    have hint2 : Integrable Φ2 := by
      refine (integrable_indicator_iff (measurableSet_Ico.union measurableSet_Ioc)).mpr ?_
      have hc_on : ContinuousOn (fun s : ℝ => 2 * Real.sqrt (R / κ) / |s|)
          (Set.Icc (-ρ) (-δ) ∪ Set.Icc δ ρ) := by
        refine ContinuousOn.div continuousOn_const continuous_abs.continuousOn fun s hs => ?_
        rcases hs with h | h
        · obtain ⟨_, b⟩ := Set.mem_Icc.mp h; exact abs_ne_zero.mpr (by linarith)
        · obtain ⟨a, _⟩ := Set.mem_Icc.mp h; exact abs_ne_zero.mpr (by linarith)
      exact (hc_on.integrableOn_compact (isCompact_Icc.union isCompact_Icc)).mono_set
        (Set.union_subset_union Set.Ico_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hint3 : Integrable Φ3 := by
      refine (integrable_indicator_iff (measurableSet_Iio.union measurableSet_Ioi)).mpr ?_
      have hpos_i : IntegrableOn (fun s : ℝ => (R / (κ * (L : ℝ))) / s ^ 2) (Set.Ioi ρ) := by
        have hrp : IntegrableOn (fun s : ℝ => (R / (κ * (L : ℝ))) * s ^ (-2 : ℝ)) (Set.Ioi ρ) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
            (lt_of_lt_of_le hδ_pos hδ_le_ρ)).const_mul (R / (κ * (L : ℝ)))
        refine hrp.congr_fun (fun s hs => ?_) measurableSet_Ioi
        have hs_pos : 0 < s := lt_trans (lt_of_lt_of_le hδ_pos hδ_le_ρ) hs
        dsimp only
        rw [div_eq_mul_inv, Real.rpow_neg hs_pos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hneg_i : IntegrableOn (fun s : ℝ => (R / (κ * (L : ℝ))) / s ^ 2) (Set.Iio (-ρ)) := by
        have himg : (- ·) '' Set.Ioi ρ = Set.Iio (-ρ) := by
          ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
          exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
        rw [← himg]
        refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
          (fun s : ℝ => (R / (κ * (L : ℝ))) / s ^ 2)).mpr ?_
        simpa using hpos_i
      exact hneg_i.union hpos_i
    have hint_Φ : Integrable Φ_sh := by
      rw [hΦ_eq]; exact (hint1.add hint2).add hint3
    -- Evaluate ∫ Φ1, ∫ Φ2, ∫ Φ3
    have hI1 : (∫ s : ℝ, Φ1 s) = 4 * Real.sqrt (R / κ) := by
      dsimp [Φ1]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      have h2δ : δ - -δ = 2 / Real.sqrt (2 * κ) := by dsimp [δ]; ring
      rw [h2δ, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
        Real.sqrt_div hR]
      field_simp [hsqrt2κ_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
        (Real.sqrt_pos.mpr hκ_pos).ne']
      ring
    have hI2 : (∫ s : ℝ, Φ2 s) = 4 * Real.sqrt (R / κ) * Real.log (ρ / δ) := by
      dsimp [Φ2]
      rw [integral_indicator (measurableSet_Ico.union measurableSet_Ioc)]
      have hdisj2 : Disjoint (Set.Ico (-ρ) (-δ)) (Set.Ioc δ ρ) :=
        Set.disjoint_left.mpr fun s h1 h2 => by
          linarith [(Set.mem_Ico.mp h1).2, (Set.mem_Ioc.mp h2).1]
      have hon := (integrable_indicator_iff (measurableSet_Ico.union measurableSet_Ioc)).mp hint2
      rw [setIntegral_union hdisj2 measurableSet_Ioc
        (hon.mono_set Set.subset_union_left) (hon.mono_set Set.subset_union_right)]
      have hsym2 : (∫ s in Set.Ico (-ρ) (-δ), 2 * Real.sqrt (R / κ) / |s|) =
          ∫ s in Set.Ioc δ ρ, 2 * Real.sqrt (R / κ) / |s| := by
        have himg : (- ·) '' Set.Ioc δ ρ = Set.Ico (-ρ) (-δ) := by
          ext x; simp only [Set.mem_image, Set.mem_Ioc, Set.mem_Ico]
          exact ⟨fun ⟨y, ⟨h1, h2⟩, hyx⟩ => ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ => ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
          (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
        simp
      rw [hsym2, ← intervalIntegral.integral_of_le hδ_le_ρ]
      have hcg2 : Set.EqOn (fun s : ℝ => 2 * Real.sqrt (R / κ) / |s|)
          (fun s : ℝ => (2 * Real.sqrt (R / κ)) * s⁻¹) (Set.uIcc δ ρ) := by
        intro s hs; rw [Set.uIcc_of_le hδ_le_ρ] at hs
        dsimp only; rw [abs_of_pos (lt_of_lt_of_le hδ_pos hs.1), div_eq_mul_inv]
      rw [intervalIntegral.integral_congr hcg2, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hδ_pos (lt_of_lt_of_le hδ_pos hδ_le_ρ)]
      ring
    have hI3 : (∫ s : ℝ, Φ3 s) = 2 * Real.sqrt (R / κ) := by
      dsimp [Φ3]
      rw [integral_indicator (measurableSet_Iio.union measurableSet_Ioi)]
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hδ_pos hδ_le_ρ
      have hdisj3 : Disjoint (Set.Iio (-ρ)) (Set.Ioi ρ) :=
        Set.disjoint_left.mpr fun s h1 h2 => by
          linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
      have hon := (integrable_indicator_iff (measurableSet_Iio.union measurableSet_Ioi)).mp hint3
      rw [setIntegral_union hdisj3 measurableSet_Ioi
        (hon.mono_set Set.subset_union_left) (hon.mono_set Set.subset_union_right)]
      have hsym3 : (∫ s in Set.Iio (-ρ), (R / (κ * (L : ℝ))) / s ^ 2) =
          ∫ s in Set.Ioi ρ, (R / (κ * (L : ℝ))) / s ^ 2 := by
        have himg : (- ·) '' Set.Ioi ρ = Set.Iio (-ρ) := by
          ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
          exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
        simp
      rw [hsym3]
      have hcg3 : Set.EqOn (fun s : ℝ => (R / (κ * (L : ℝ))) / s ^ 2)
          (fun s : ℝ => (R / (κ * (L : ℝ))) * s ^ (-2 : ℝ)) (Set.Ioi ρ) := by
        intro s hs; have hs_pos : 0 < s := lt_trans hρ_pos hs
        dsimp only
        rw [div_eq_mul_inv, Real.rpow_neg hs_pos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [setIntegral_congr_fun measurableSet_Ioi hcg3, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ_pos]
      have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      dsimp [ρ]
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, Real.sqrt_div hR]
      field_simp [hκ_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
        (Real.sqrt_pos.mpr hκ_pos).ne', (Real.sqrt_pos.mpr hR_pos).ne']
      rw [Real.sq_sqrt hR_pos.le, Real.sq_sqrt hκ_pos.le]
      ring
    have hΦ_int : (∫ s : ℝ, Φ_sh s) ≤
        6 * Real.sqrt (R / κ) * (1 + Real.log (2 + 2 * R)) := by
      have hsum_I : (∫ s : ℝ, Φ_sh s) =
          6 * Real.sqrt (R / κ) + 4 * Real.sqrt (R / κ) * Real.log (ρ / δ) := by
        have h12 := integral_add (hint1.add hint2) hint3
        have h11 := integral_add hint1 hint2
        dsimp only [Pi.add_apply] at h12 h11
        have hΦ_eq2 : (∫ s : ℝ, Φ_sh s) = ∫ s : ℝ, (Φ1 s + Φ2 s + Φ3 s) := by
          rw [hΦ_eq]
        rw [hΦ_eq2, h12, h11, hI1, hI2, hI3]
        ring
      rw [hsum_I]
      have hratio : ρ / δ = Real.sqrt (2 * R) / (L : ℝ) := by
        dsimp [ρ, δ]; field_simp [hL_pos.ne', hsqrt2κ_pos.ne']
      have hlog_le : Real.log (ρ / δ) ≤ Real.log (2 + 2 * R) := by
        rw [hratio]
        refine Real.log_le_log (div_pos (Real.sqrt_pos.mpr (by positivity)) hL_pos) ?_
        have h1 : Real.sqrt (2 * R) / (L : ℝ) ≤ Real.sqrt (2 * R) :=
          div_le_self (Real.sqrt_nonneg _) hL1
        have h2 : Real.sqrt (2 * R) ≤ 2 + 2 * R := by
          have : (Real.sqrt (2 * R) - 1) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * R), Real.sqrt_nonneg (2 * R)]
        exact h1.trans h2
      have hlog_nn : 0 ≤ Real.log (2 + 2 * R) :=
        Real.log_nonneg (by linarith)
      have hsq_nn : 0 ≤ Real.sqrt (R / κ) := Real.sqrt_nonneg _
      nlinarith
    calc 2 * (L : ℝ) *
            |∫ t : ℝ, (((Nat.floor (A t / (L : ℝ)) : ℝ) *
                ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2)|
        ≤ 2 * (L : ℝ) *
            (∫ t : ℝ, |((Nat.floor (A t / (L : ℝ)) : ℝ) *
                ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2|) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ∫ t : ℝ, 2 * (L : ℝ) * |((Nat.floor (A t / (L : ℝ)) : ℝ) *
              ((Nat.floor (A t / (L : ℝ)) : ℝ) + 1)) / 2 - (A t / (L : ℝ)) ^ 2 / 2| :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t : ℝ, Φ_sh (t - t₀) :=
          integral_mono (((hint_tri.sub hint_half_sq).abs).const_mul _)
            (hint_Φ.comp_sub_right t₀) hpt_err
      _ = ∫ s : ℝ, Φ_sh s := integral_sub_right_eq_self Φ_sh t₀
      _ ≤ 6 * Real.sqrt (R / κ) * (1 + Real.log (2 + 2 * R)) := hΦ_int
  calc |((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) -
          (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ)|
      ≤ |((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) -
            2 * (∑ m ∈ Finset.Icc 1 M_max,
              (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)| +
          |2 * (∑ m ∈ Finset.Icc 1 M_max,
              (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) -
            (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ)| := by
        have hid : ((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) -
            (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ) =
          (((#(innerSublatticeFinset ch c z L R) : ℕ) : ℝ) -
            2 * (∑ m ∈ Finset.Icc 1 M_max,
              (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal)) +
          (2 * (∑ m ∈ Finset.Icc 1 M_max,
              (volume (chamberSliceSet ch c z v ((m : ℝ) * (L : ℝ)) R)).toReal) -
            (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (L : ℝ)) := by
          ring
        rw [hid]; exact abs_add_le _ _
    _ ≤ 66 * Real.sqrt (2 * R) / (L : ℝ) +
          6 * Real.sqrt (coeffBoundLb c * R /
            ((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)|)) *
            (1 + Real.log (2 + 2 * R)) :=
        add_le_add hstep1 hstep2

end QuinticDelPezzoOneThreeManin
