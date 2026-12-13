module

public import TruthMines.FourierTransport.Means
public import TruthMines.FourierTransport.Comparison

/-!
# Quadratic transport from the Fourier metric
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


variable {d : ℕ} {μ ν : Measure (Space d)} {p q D : ℝ}

/-- The real-valued Fourier distance. Use under the hypothesis that some
finite uniform bound exists, as in the equal-barycentre case below. -/
def fourierDistance (μ ν : Measure (Space d)) (p : ℝ) :=
  ⨆ ξ : Space d, error μ ν ξ / ‖ξ‖^p

lemma Uniform.ratio (h : Uniform μ ν p D) (ξ : Space d) :
    error μ ν ξ / ‖ξ‖^p ≤ D := by
  by_cases hz : ‖ξ‖^p = 0
  · rw [hz,div_zero]
    exact h.1
  exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (h.2 ξ)

lemma Uniform.le (h : Uniform μ ν p D) : fourierDistance μ ν p ≤ D := ciSup_le h.ratio

lemma Uniform.optimal (h : Uniform μ ν p D) : Uniform μ ν p (fourierDistance μ ν p) := by
  have he (ξ : Space d) : error μ ν ξ / ‖ξ‖^p ≤ fourierDistance μ ν p :=
    le_ciSup ⟨D,forall_mem_range.mpr h.ratio⟩ ξ
  refine ⟨le_trans (by unfold error; positivity) (he 0),fun ξ => ?_⟩
  by_cases hz : ‖ξ‖^p = 0
  · simpa only [hz,mul_zero] using h.2 ξ
  exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mp (he ξ)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma second_of_moment (hq : 2 < q) (hμ : Integrable (fun x => ‖x‖^q) μ) : Second μ := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add hμ) (by fun_prop)
    (ae_of_all _ fun x => ?_)
  change ‖‖x‖^2‖ ≤ 1 + ‖x‖^q
  rw [Real.norm_of_nonneg (by positivity),← Real.rpow_two]
  rcases le_total ‖x‖ 1 with hx|hx
  · exact (Real.rpow_le_one (norm_nonneg _) hx (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le hx hq.le).trans (le_add_of_nonneg_left zero_le_one)

/-- The squared cost has exponent 4/(4+d) at every moment order q above two. -/
theorem quadratic (d : ℕ) [NeZero d] (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ},
    Integrable (fun x => ‖x‖^q) μ → Integrable (fun x => ‖x‖^q) ν →
    (∫ x, ‖x‖^q ∂μ) ≤ M → (∫ x, ‖x‖^q ∂ν) ≤ M →
    (∫ x, x ∂μ) = (∫ x, x ∂ν) →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ (2:ℕ)) η ∧
      ∫ z, dist z.1 z.2 ^ (2:ℕ) ∂η ≤
        C * M^((2 - 2 * (4/(4+d:ℝ)))/q) * fourierDistance μ ν 2 ^ (4/(4+d:ℝ)) := by
  obtain ⟨C,hC,h⟩ := same_order d (by norm_num) hq
  refine ⟨C,hC,?_⟩
  intro μ ν _ _ M hμ hν hM hN he
  have hf := common_mean (second_of_moment hq hμ) (second_of_moment hq hν) he
  have hq' : 0 < q := by linarith
  simpa only [Real.rpow_two,show (2:ℝ)*2 = 4 by norm_num] using
    h (Tails.of_moment hq' hμ hM) (Tails.of_moment hq' hν hN) hf.optimal.angular

end TruthMines.FourierTransport
