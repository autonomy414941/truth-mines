module

public import TruthMines.Results.Unlinking.Tilt
public import TruthMines.Results.Unlinking.Contact
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Lower bounds along a translated maximizing ray -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp Polynomial
namespace TruthMines.Results.Unlinking


variable {f g : V → ℝ} {d e : ℕ} {v : V}

/-- The tilted density stays bounded away from zero at each fixed offset. -/
theorem ray_weight (hf : Form f d) (hv : Peak f d v) (y : V) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℝ in atTop,
      b ≤ weight (R • v + y) * tilt d (f v) R (f (R • v + y)) := by
  obtain ⟨K, hK⟩ := hv.contact hf y
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ‖t • y + v‖^2 < 2 := by
    have hc : Continuous (fun t : ℝ => ‖t • y + v‖^2) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [hv.unit]))
  refine ⟨c^3 * Real.exp (-(K + 2)/2), mul_pos (pow_pos c_pos _) (Real.exp_pos _), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_inv_atTop_zero.eventually hK,
    tendsto_inv_atTop_zero.eventually hn] with R hr hk hn'
  let z := R⁻¹ • y + v
  have hx : R • v + y = R • z := by
    simp [z, smul_add, smul_smul, hr.ne', add_comm]
  have h1 : R^2 * (‖z‖^2 - gauge d (f v) (f z)) ≤ K := by
    refine (mul_le_mul_of_nonneg_left hk (sq_nonneg R)).trans_eq ?_
    field_simp
  have h2 : gauge d (f v) (f z) ≤ 2 := (hv.gauge_le hf.pos z).trans hn'.le
  unfold weight tilt
  rw [hx, mul_assoc, ← Real.exp_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    hf.gauge_scale]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg c_pos.le _)
  have he : R⁻¹^2 * (R^2 * gauge d (f v) (f z)) = gauge d (f v) (f z) := by field_simp
  linarith

theorem poly_growth (p : Polynomial ℝ) (hp : 0 < p.degree) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b ≤ |p.eval t / t| := by
  have hx : (X : Polynomial ℝ).degree ≤ p.degree := by
    rw [degree_X, ← Nat.cast_one, degree_eq_natDegree (p := p) (by rintro rfl; simp at hp)]
    exact_mod_cast (show 1 ≤ p.natDegree from natDegree_pos_iff_degree_pos.mpr hp)
  rcases hx.eq_or_lt with he | hl
  · have hh := (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq X he.symm).abs
    simp only [leadingCoeff_X, div_one, eval_X] at hh
    have hpos : 0 < |p.leadingCoeff| :=
      abs_pos.mpr (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp))
    exact ⟨_, half_pos hpos, (hh.eventually (lt_mem_nhds (half_lt_self hpos))).mono
      fun _ h => h.le⟩
  · have hh := p.abs_div_tendsto_atTop_atTop_of_degree_gt X hl X_ne_zero
    simp only [eval_X] at hh
    exact ⟨1, one_pos, hh.eventually (eventually_ge_atTop 1)⟩

theorem probe_large (hf : Form f d) (hg : Form g e) (hv : Peak f d v)
    (y : V) (t : ℝ) (h : g (t • v + y) ≠ g y) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ R in atTop, a ≤ probe d f g v R y := by
  obtain ⟨p, _, hp⟩ := hg.line v y
  have hd : 0 < p.degree := by
    by_contra! hle
    apply h
    rw [hp, show g y = p.eval 0 from by simpa using hp 0]
    rw [eq_C_of_degree_le_zero hle, eval_C, eval_C]
  obtain ⟨a, ha, ha'⟩ := ray_weight hf hv y
  obtain ⟨b, hb, hb'⟩ := poly_growth p hd
  refine ⟨a * b^4, by positivity, ?_⟩
  filter_upwards [ha', hb'] with R hra hrb
  have hh := mul_le_mul hra (pow_le_pow_left₀ hb.le hrb 4) (by positivity) (by linarith)
  rw [Even.pow_abs (by decide : Even 4), div_pow, ← hp] at hh
  unfold probe
  simpa only [mul_assoc, mul_div_assoc] using hh

end TruthMines.Results.Unlinking
