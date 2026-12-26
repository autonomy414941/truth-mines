module

public import TruthMines.Results.NeumannCount.Moments
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure

/-!
# Frequencies on a fine lattice

The transverse frequencies are the points of `N⁻¹ ℤⁿ` in the open unit ball. The sum of
`1 - |q|²` over them, divided by `N^n`, tends to the corresponding integral.
-/

open MeasureTheory Filter Topology
open scoped Real Pointwise

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

variable {n : ℕ}

/-- Euclidean square of a vector of frequencies. -/
def freqSq (q : Fin n → ℝ) : ℝ := ∑ i, q i ^ 2

/-- Open Euclidean unit ball in coordinates. -/
def freqBall (n : ℕ) : Set (Fin n → ℝ) := {q | freqSq q < 1}

private lemma freqSq_norm (q : Fin n → ℝ) : freqSq q = ‖WithLp.toLp 2 q‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [freqSq]

private lemma freqBall_preimage :
    freqBall n = (WithLp.toLp 2 : (Fin n → ℝ) → Space n) ⁻¹' Metric.ball 0 1 := by
  ext q
  change freqSq q < 1 ↔ WithLp.toLp 2 q ∈ Metric.ball (0 : Space n) 1
  rw [mem_ball_zero_iff, freqSq_norm]
  exact sq_lt_one_iff₀ (norm_nonneg _)

private lemma freqSq_cont : Continuous (freqSq (n := n)) := by unfold freqSq; fun_prop

private lemma freqBall_sub : freqBall n ⊆ Metric.closedBall 0 1 := by
  intro q hq
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : q i ^ 2 ≤ freqSq q := Finset.single_le_sum (f := fun i => q i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have : freqSq q < 1 := hq
  rw [Real.norm_eq_abs]
  exact (sq_le_one_iff_abs_le_one _).mp (by linarith)

private lemma freqBall_bdd : Bornology.IsBounded (freqBall n) :=
  Metric.isBounded_closedBall.subset freqBall_sub

private lemma freqBall_convex : Convex ℝ (freqBall n) := by
  rw [freqBall_preimage]
  exact (convex_ball (0 : Space n) 1).linear_preimage
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm : (Fin n → ℝ) →ₗ[ℝ] Space n)

private lemma ball_integral :
    ∫ q in freqBall n, (1 - freqSq q) = ∫ x in Metric.ball (0 : Space n) 1, (1 - ‖x‖^2) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), freqBall_preimage]
  simp only [freqSq_norm]
  rfl

/-- Finite set of lattice frequencies. -/
def frequencies (n N : ℕ) : Set (Fin n → ℝ) :=
  freqBall n ∩ (N : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) : Set _)

private lemma mem_lattice {N : ℕ} {q : Fin n → ℝ}
    (hq : q ∈ (N : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) : Set _)) :
    ∃ k : Fin n → ℤ, ∀ i, q i = k i / N := by
  obtain ⟨v, hv, rfl⟩ := hq
  have h := ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ v).mp hv
  choose k hk using h
  refine ⟨k, fun i => ?_⟩
  have := hk i
  simp only [Pi.basisFun_repr] at this
  simp only [Pi.smul_apply, smul_eq_mul, ← this]
  simp
  ring

theorem frequencies_coord {N : ℕ} {q : Fin n → ℝ} (hq : q ∈ frequencies n N) :
    ∃ k : Fin n → ℤ, ∀ i, q i = k i / N := mem_lattice hq.2

theorem frequencies_lt {N : ℕ} {q : Fin n → ℝ} (hq : q ∈ frequencies n N) : freqSq q < 1 :=
  hq.1

theorem frequencies_finite {N : ℕ} (hN : 0 < N) : (frequencies n N).Finite := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine ((Set.Finite.pi' fun _ : Fin n => Set.finite_Icc (-(N:ℤ)) N).image
    (fun (k : Fin n → ℤ) i => (k i / N : ℝ))).subset ?_
  intro q hq
  obtain ⟨k, hk⟩ := frequencies_coord hq
  refine ⟨k, fun i => ?_, funext fun i => (hk i).symm⟩
  have h := freqBall_sub hq.1
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at h
  have h1 := abs_le.mp (h i)
  rw [hk i, le_div_iff₀ hN', div_le_iff₀ hN'] at h1
  constructor
  · have := h1.1
    rw [neg_one_mul] at this
    exact_mod_cast this
  · have := h1.2
    rw [one_mul] at this
    exact_mod_cast this

/-- The normalised lattice sum of `1 - |q|²` tends to the integral over the ball. -/
theorem lattice_limit [NeZero n] :
    Tendsto (fun N : ℕ => (∑' q : ↑(frequencies n N), (1 - freqSq q.1)) / (N:ℝ)^n) atTop
      (𝓝 (ballMass n 1 * (2 / ((n:ℝ) + 2)))) := by
  have h := tendsto_tsum_div_pow_atTop_integral (ι := Fin n) (F := fun q => 1 - freqSq q)
    (s := freqBall n) (continuous_const.sub freqSq_cont) freqBall_bdd
    (measurableSet_lt freqSq_cont.measurable measurable_const)
    (freqBall_convex.addHaar_frontier volume)
  have hm := first_moment n (R := 1) zero_le_one
  simp only [one_pow, meanGap, mul_one] at hm
  rw [ball_integral, hm, Fintype.card_fin] at h
  exact h

end TruthMines.Results.NeumannSlicing
