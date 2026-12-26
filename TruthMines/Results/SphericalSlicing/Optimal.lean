module

public import TruthMines.Results.SphericalSlicing.CapAverage
public import TruthMines.Results.SphericalSlicing.ChordExample
public import TruthMines.Results.SphericalSlicing.SliceExample

/-!
# Sharpness of the inverse exponent in every dimension

The examples are probability mixtures of normalized Gaussian layers
placed to either side of the equator. The signed difference cancels
high orders in the offsets. A clipped height detects a gap of order ε,
but the expected circle transport cost is at most a constant times εⁿ.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open TruthMines.PhaseOverlap.Frame Filter Topology

namespace Sharp

def upperRate (n : ℕ) := capCost n * angleCost n * (160*π)

lemma upperRate_nonneg (n : ℕ) : 0 ≤ upperRate n := by
  have := angleCost_nonneg n
  have := capCost_pos n
  unfold upperRate
  positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

local notation "S" => sphere (0 : E) 1

theorem sharp_examples {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n)
    (a : S) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    let μ := mix a ε (order n) 0 true
    let ν := mix a ε (order n) 0 false
    lowerRate n (order n) * ε ≤ chord μ ν ∧ sliced μ ν ≤ upperRate n * ε^n := by
  intro μ ν
  refine ⟨chord_example hd a he he' (by unfold order; omega), ?_⟩
  have hi : Integrable (fun p : E × E => cap n ε ‖away p a‖) (law E) :=
    cap_integrable (by unfold away lift raw; fun_prop) _ _
  have h : sliced μ ν ≤ ∫ p : E × E, capCost n * cap n ε ‖away p a‖ * ((160*π)*ε) ∂law E := by
    refine integral_mono_ae (integrable_sliceDist μ ν) ((hi.const_mul _).mul_const _) ?_
    filter_upwards [law_good (E := E) (by omega)] with p hp
    exact slice_example hp a he (by omega)
  rw [integral_mul_const, integral_const_mul] at h
  have := capCost_pos n
  have h' := angle_average hd (by omega) a he
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' this.le)
    (by positivity)).trans ?_)
  rw [upperRate, show ε^n = ε^(n-1)*ε by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  exact le_of_eq (by ring)

end Sharp

open Sharp

private lemma small_power {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ b * ε^q < a := by
  have ht : Tendsto (fun ε : ℝ => b * ε^q) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ => b * ε^q) 0 := (continuous_const.mul (Real.continuous_rpow_const hq.le) :
      Continuous (fun ε : ℝ => b * ε^q)).continuousAt (x := 0)
    simpa only [Real.zero_rpow hq.ne', mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hc)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := (eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds
  exact Eventually.exists (by
    filter_upwards [self_mem_nhdsWithin, he, ht.eventually_lt_const ha] with ε h h' h''
    exact ⟨h,h'.le,h''⟩)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- No dimension-dependent constant yields a uniform inverse Hölder
estimate with exponent q greater than 1/n. -/
theorem optimal {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n)
    {q : ℝ} (hq : 1 < (n:ℝ)*q) (K : ℝ) :
    ∃ μ ν : Measure (sphere (0 : E) 1), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      K * sliced μ ν ^ q < chord μ ν := by
  obtain ⟨x,hx⟩ := (gaussian_ne_zero (E := E) (by omega)).exists
  let a : sphere (0:E) 1 := ⟨NormedSpace.normalize x, by
    rw [mem_sphere, dist_zero_right, NormedSpace.norm_normalize hx]⟩
  obtain ⟨ε,he,he',hh⟩ := small_power (sub_pos.mpr hq) (lowerRate_pos n (order n))
    (|K| * upperRate n ^ q)
  let μ := mix a ε (order n) 0 true
  let ν := mix a ε (order n) 0 false
  refine ⟨μ,ν,inferInstance,inferInstance,?_⟩
  obtain ⟨h1,h2⟩ := sharp_examples hd hn a he he'
  have hs := sliced_nonneg μ ν
  have hq' : 0 ≤ q := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h.le]
  refine lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul (le_abs_self K)
    (Real.rpow_le_rpow hs h2 hq') (by positivity) (abs_nonneg _)) ?_) h1
  rw [Real.mul_rpow (upperRate_nonneg n) (by positivity), ← Real.rpow_natCast_mul he.le,
    show (n:ℝ) * q = ((n:ℝ)*q-1)+1 by ring, Real.rpow_add he, Real.rpow_one,
    ← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hh he

end TruthMines.SphericalSlicing
