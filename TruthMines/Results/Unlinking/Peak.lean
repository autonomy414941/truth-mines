module

public import TruthMines.Results.Unlinking.Forms
public import TruthMines.Results.Unlinking.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Maximizing directions and the associated quadratic gauge -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


structure Peak (f : V → ℝ) (d : ℕ) (v : V) : Prop where
  unit : ‖v‖ = 1
  nz : f v ≠ 0
  bound : ∀ x, |f x| ≤ |f v| * ‖x‖^d

variable {f : V → ℝ} {d : ℕ} {v : V}

theorem Form.zero (hf : Form f d) : f 0 = 0 := by
  simpa [zero_pow hf.pos.ne'] using hf.scale 0 0

theorem Form.peak (hf : Form f d) : ∃ v, Peak f d v := by
  obtain ⟨y, hy⟩ := hf.nz
  have hy0 : y ≠ 0 := fun h => hy (h ▸ hf.zero)
  have mem : ∀ {x : V}, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 :=
    fun {x} hx => by
      have h := (norm_pos_iff.mpr hx).ne'
      simp [norm_smul, h]
  obtain ⟨v, h, hh⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    ⟨_, mem hy0⟩ hf.cont.abs.continuousOn
  have bd (x : V) : |f x| ≤ |f v| * ‖x‖^d := by
    by_cases hx : x = 0
    · simp [hx, hf.zero, zero_pow hf.pos.ne']
    have hv : |f (‖x‖⁻¹ • x)| ≤ |f v| := hh (mem hx)
    rw [hf.scale, abs_mul, abs_pow, abs_inv, abs_norm, inv_pow, inv_mul_eq_div] at hv
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _)).mp hv
  refine ⟨v, ⟨by simpa [Metric.mem_sphere] using h, fun hz => ?_, bd⟩⟩
  have := bd y
  simp [hz, hy] at this

theorem Form.fourth (hf : Form f d) : Integrable (fun x => f x ^ 4) μ := by
  obtain ⟨v, hv⟩ := hf.peak
  have := (IsGaussian.memLp_id μ ((d * 4 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow
    (by have := hf.pos; omega)
  refine (this.const_mul (|f v|^4)).mono' (hf.cont.pow _).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, pow_mul, id_eq, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hv.bound x) _

/-- The nonnegative d-th root of the squared polynomial, normalized at v. -/
def gauge (d : ℕ) (a z : ℝ) := ((z / a)^2) ^ ((d : ℝ)⁻¹)

theorem gauge_nn (d : ℕ) (a z : ℝ) : 0 ≤ gauge d a z := by unfold gauge; positivity

theorem gauge_pow (hd : 0 < d) (a z : ℝ) :
    gauge d a z ^ d = (z / a)^2 :=
  Real.rpow_inv_natCast_pow (sq_nonneg _) hd.ne'

@[fun_prop] theorem continuous_gauge (d : ℕ) (a : ℝ) : Continuous (gauge d a) :=
  (Real.continuous_rpow_const (by positivity)).comp (by fun_prop : Continuous (fun z => (z / a)^2))

theorem Peak.gauge_le (hv : Peak f d v) (hd : 0 < d) (x : V) :
    gauge d (f v) (f x) ≤ ‖x‖^2 := by
  apply le_of_pow_le_pow_left₀ hd.ne' (sq_nonneg _)
  rw [gauge_pow hd, pow_right_comm, ← sq_abs (f x / f v), abs_div]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_iff₀ (abs_pos.mpr hv.nz), mul_comm]
  exact hv.bound x

theorem Form.gauge_scale (hf : Form f d) (a r : ℝ) (x : V) :
    gauge d a (f (r • x)) = r^2 * gauge d a (f x) := by
  unfold gauge
  rw [hf.scale, mul_div_assoc, mul_pow, pow_right_comm]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast
    (sq_nonneg r) hf.pos.ne']

end TruthMines.Results.Unlinking
