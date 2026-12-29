module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.FreeMaxwellPlaquetteCovariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Momentum scaling on the spatial Brillouin zone

The rescaled square root of the lattice symbol approaches the Euclidean
length. On the whole zone the elementary sine bounds give a comparison
uniform in the lattice separation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped Real

/-- Three-dimensional momentum domain of the spatial Fourier transform. -/
def zone : Set (Fin 3 → ℝ) := Set.Icc (fun _ => -π) (fun _ => π)

/-- Euclidean length, keeping the coordinate-space measure used by the
Wilson Fourier kernel. -/
def radius (p : Fin 3 → ℝ) : ℝ := ‖WithLp.toLp 2 p‖

theorem radius_eq (p : Fin 3 → ℝ) : radius p = Real.sqrt (∑ i, (p i) ^ 2) := by
  simp [radius, EuclideanSpace.norm_eq, Real.norm_eq_abs]

theorem radius_nonneg (p : Fin 3 → ℝ) : 0 ≤ radius p := norm_nonneg _

theorem sq_radius (p : Fin 3 → ℝ) : radius p ^ 2 = ∑ i, (p i) ^ 2 := by
  rw [radius_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- The notation keeps the reciprocal scaling at zero total. All limits
and nontrivial lower bounds below only use positive separations. -/
def scalePoint (n : ℕ) (p : Fin 3 → ℝ) : Fin 3 → ℝ := (n : ℝ)⁻¹ • p

theorem scalePoint_apply (n : ℕ) (p : Fin 3 → ℝ) (i : Fin 3) :
    scalePoint n p i = p i / n := by
  simp [scalePoint, div_eq_inv_mul]

theorem tendsto_scalePoint (p : Fin 3 → ℝ) :
    Tendsto (fun n => scalePoint n p) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [scalePoint_apply, Pi.zero_apply]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem eventually_zone (p : Fin 3 → ℝ) : ∀ᶠ n : ℕ in atTop, scalePoint n p ∈ zone := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, scalePoint n p i ∈ Set.Icc (-π) π :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp (tendsto_scalePoint p) i).eventually
      (Icc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [h] with n hn
  exact ⟨fun i => (hn i).1, fun i => (hn i).2⟩

private theorem scaled_mode (x : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ 2 * spatialModeLambda (x / n) =
      x ^ 2 * Real.sinc (x / n / 2) ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, spatialModeLambda]
  rw [spatialModeLambda, Real.sinc_of_ne_zero
    (div_ne_zero (div_ne_zero hx (by positivity)) (by norm_num))]
  field_simp
  ring

theorem scaled_symbol (p : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (spatialSymbol (scalePoint n p)))
      atTop (𝓝 (radius p)) := by
  have h (i : Fin 3) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * spatialModeLambda (scalePoint n p i))
        atTop (𝓝 (p i ^ 2)) := by
    have hs := ((Real.continuous_sinc.tendsto _).comp
      ((tendsto_pi_nhds.mp (tendsto_scalePoint p) i).div_const 2)).pow 2
    have h1 : Tendsto (fun n => p i ^ 2 * Real.sinc (scalePoint n p i / 2) ^ 2)
        atTop (𝓝 (p i ^ 2)) := by
      simpa using hs.const_mul (p i ^ 2)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [scalePoint_apply, scaled_mode _ hn]
  have hv := (tendsto_finsetSum Finset.univ fun i _ => h i).sqrt
  rw [radius_eq]
  refine hv.congr fun n => ?_
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rfl

private theorem mode_bounds (x : ℝ) (hx : |x| ≤ π) :
    (2 / π * x) ^ 2 ≤ spatialModeLambda x ∧ spatialModeLambda x ≤ x ^ 2 := by
  have h1 := Real.mul_abs_le_abs_sin (x := x / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have h2 := Real.abs_sin_le_abs (x := x / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1 h2
  have hl := pow_le_pow_left₀ (by positivity) h1 2
  have hu := pow_le_pow_left₀ (by positivity) h2 2
  simp only [mul_pow, div_pow, sq_abs] at hl hu
  unfold spatialModeLambda
  rw [mul_pow, div_pow]
  constructor <;> linarith only [hl, hu]

theorem symbol_bounds (p : Fin 3 → ℝ) {n : ℕ} (hn : 0 < n) (hp : scalePoint n p ∈ zone) :
    2 / π * radius p ≤ (n : ℝ) * Real.sqrt (spatialSymbol (scalePoint n p)) ∧
    (n : ℝ) * Real.sqrt (spatialSymbol (scalePoint n p)) ≤ radius p := by
  have h (i : Fin 3) := mode_bounds (scalePoint n p i) (abs_le.mpr ⟨hp.1 i, hp.2 i⟩)
  have a : (2 / π * radius p) ^ 2 ≤
      ((n : ℝ) * Real.sqrt (spatialSymbol (scalePoint n p))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (spatialSymbol_nonneg _), sq_radius, spatialSymbol,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h i).1 (sq_nonneg (n : ℝ)))
    rw [scalePoint_apply]
    field_simp
  have c : ((n : ℝ) * Real.sqrt (spatialSymbol (scalePoint n p))) ^ 2 ≤ radius p ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (spatialSymbol_nonneg _), sq_radius, spatialSymbol, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (h i).2 (sq_nonneg (n : ℝ))).trans (le_of_eq ?_)
    rw [scalePoint_apply]
    field_simp
  exact ⟨le_of_sq_le_sq a (by positivity), le_of_sq_le_sq c (radius_nonneg p)⟩

theorem symbol_le (p : Fin 3 → ℝ) : spatialSymbol p ≤ 12 := by
  have h (i : Fin 3) : spatialModeLambda (p i) ≤ 4 := by
    unfold spatialModeLambda
    have h := Real.abs_sin_le_one (p i / 2)
    nlinarith only [sq_abs (Real.sin (p i / 2)), pow_le_pow_left₀ (abs_nonneg _) h 2]
  unfold spatialSymbol
  rw [Fin.sum_univ_three]
  linarith only [h 0, h 1, h 2]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
