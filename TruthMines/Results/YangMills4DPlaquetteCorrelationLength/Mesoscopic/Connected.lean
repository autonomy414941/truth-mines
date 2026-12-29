module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.BlockComparison

/-!
# Connected correlations averaged over two blocks

Each block may have arbitrary geometry. Only within-block repetitions
are excluded. Dividing the normalized block estimate by m gives a gain
of √m for the average of m² correlations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N m : ℕ} {b : Fin 4 → ℕ}

/-- Connected covariance for the two scaled energies. -/
def infiniteCovariance (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (p q : BoxPlaquette b) : ℝ :=
  (∫ ω, infiniteEnergy β p ω * infiniteEnergy β q ω ∂(μ : Measure (InfiniteGaugeConfig N))) -
    (∫ ω, infiniteEnergy β p ω ∂(μ : Measure (InfiniteGaugeConfig N))) *
    (∫ ω, infiniteEnergy β q ω ∂(μ : Measure (InfiniteGaugeConfig N)))

private theorem wilson_block_covariance (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (p : Slots m → BoxPlaquette b) :
    blockTest β μ p (fun x => x 0 * x 1) -
      blockTest β μ p (fun x => x 0) * blockTest β μ p (fun x => x 1) =
      (∑ i : Fin m, ∑ j : Fin m, infiniteCovariance β μ (p (0, i)) (p (1, j))) / m := by
  let X := energyList (N := N) β p
  have hc (i : Slots m) : Continuous (fun ω => X ω i) := continuous_infiniteEnergy β (p i)
  have hi (i : Slots m) : Integrable (fun ω => X ω i) (μ : Measure (InfiniteGaugeConfig N)) :=
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact block_covariance (colourDim N / 4) 0 1 hi (fun i j =>
    ((hc i).mul (hc j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem block_error {x y z u v C t : ℝ} (hm : 0 < m) (ht : 0 < t) (h1 : Real.sqrt m * t ≤ 1)
    (hx : |x| ≤ C * (Real.sqrt m * t)) (hy : |y| ≤ C * (Real.sqrt m * t))
    (hz : |z - v / m| ≤ C * (Real.sqrt m * t))
    (hu : z - x * y = u / m) :
    |u / (m : ℝ) ^ 2 - v / (m : ℝ) ^ 2| ≤ (C + C ^ 2) * (t / Real.sqrt m) := by
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr := Real.sqrt_pos.mpr hmp
  let s := Real.sqrt m * t
  have hs : 0 ≤ s := mul_nonneg hr.le ht.le
  have hxy : |x * y| ≤ C ^ 2 * s := by
    rw [abs_mul]
    refine (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans ?_
    rw [← sq, mul_pow]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hs h1) (sq_nonneg _)
  rw [sq, ← div_div, ← div_div, ← sub_div, abs_div, abs_of_pos hmp, ← hu,
    show z - x * y - v / m = z - v / m - x * y from by ring]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hz hxy)) hmp.le).trans_eq ?_
  unfold s
  rw [← add_mul, mul_div_assoc,
    show Real.sqrt m * t / (m : ℝ) = t / Real.sqrt m from by
      rw [div_eq_div_iff hmp.ne' hr.ne', mul_right_comm, Real.mul_self_sqrt hmp.le, mul_comm]]

/-- An absolute comparison uniform over the pair of blocks, with
identical orientations allowed across the two blocks. -/
theorem covariance_limit (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, PeriodicLimit N β μ →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {m : ℕ}, 0 < m → Real.sqrt m * rate β ≤ 1 →
      ∀ (p : Slots m → BoxPlaquette b), (∀ a, Function.Injective (fun i => p (a, i))) →
        |(∑ i : Fin m, ∑ j : Fin m, infiniteCovariance β μ (p (0, i)) (p (1, j))) / (m : ℝ) ^ 2 -
          (∑ i : Fin m, ∑ j : Fin m, wickValue N (p (0, i)) (p (1, j))) / (m : ℝ) ^ 2| ≤
          C * (rate β / Real.sqrt m) := by
  obtain ⟨C, hc, hj⟩ := block_test hN
  refine ⟨C + C ^ 2, by positivity, ?_⟩
  filter_upwards [hj] with β hβ
  intro μ hμ b hb m hm h1 p hp
  have hx := hβ.2 hμ hb hm h1 p hp (evaluation 0)
  have hy := hβ.2 hμ hb hm h1 p hp (evaluation 1)
  have hz := hβ.2 hμ hb hm h1 p hp pair_product
  simp only [Function.comp_def, free_block_mean, sub_zero] at hx hy
  simp only [Function.comp_def, free_block_product] at hz
  exact block_error hm hβ.1 h1 hx hy hz (wilson_block_covariance β μ p)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
