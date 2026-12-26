module

public import TruthMines.Results.TwistDivisors.Arch.Decay
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral

/-! # An integrable majorant on the product of the dual group and the height line -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open MeasureTheory Arch

scoped instance : TopologicalSpace Twist := ⊥
scoped instance : DiscreteTopology Twist := ⟨rfl⟩
scoped instance : MeasurableSpace Twist := borel Twist
scoped instance : BorelSpace Twist := ⟨rfl⟩

abbrev Index := Twist × ℝ
abbrev μ : Measure Index := Measure.count.prod volume

abbrev Values := BoundedContinuousFunction Index ℂ

def heightWeight (L : ℕ) (x : Index) := ℓ L x.1 x.2

/-- The integrand used as an envelope has one extra logarithm
beyond the weight used to normalize the input. -/
def major (L : ℕ) (x : Index) := E L x.1 x.2 * heightWeight L x ^ 2

def η (L : ℕ) := ∑' i, mass L i

lemma η_nonneg (L : ℕ) : 0 ≤ η L := tsum_nonneg (mass_nonneg L)
lemma major_nonneg (L : ℕ) (x : Index) : 0 ≤ major L x :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

variable {L : ℕ}

lemma major_cont (hL : 2 ≤ (L : ℝ)) : Continuous (major L) := by
  rw [continuous_prod_of_discrete_left]
  intro i
  have := ℓ_cont hL i
  unfold major heightWeight E
  dsimp only
  fun_prop

lemma major_integral (hL : 2 ≤ (L : ℝ)) : Integrable (major L) μ := by
  refine (integrable_prod_iff (major_cont hL).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun i => E_integrable hL i, ?_⟩
  simp_rw [Real.norm_of_nonneg (major_nonneg _ _)]
  rw [integrable_count_iff]
  exact (mass_sum hL).norm

lemma split_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Index → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑' i, ∫ t, f (i,t) := by
  rw [integral_prod f hf, integral_countable hf.integral_prod_left]
  simp [measureReal_def]

lemma major_mass (hL : 2 ≤ (L : ℝ)) : ∫ x, major L x ∂μ = η L :=
  split_integral (major_integral hL)

lemma bound_integral (hL : 2 ≤ (L : ℝ)) {g : Index → ℂ} {d : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ d * major L x) :
    ‖∫ x, g x ∂μ‖ ≤ d * η L := by
  rw [← major_mass hL, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((major_integral hL).const_mul d) (.of_forall hg)

lemma integrable_of (hL : 2 ≤ (L : ℝ)) {g : Index → ℂ} (hg : Continuous g) {d : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ d * major L x) :
    Integrable g μ := ((major_integral hL).const_mul d).mono' hg.aestronglyMeasurable
      (Eventually.of_forall hb)

end TruthMines.Results.TwistDivisors.Boundary
