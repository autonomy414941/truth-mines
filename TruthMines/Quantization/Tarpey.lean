module

public import TruthMines.Quantization.Limit

/-!
# Tarpey's Gaussian simplex conjecture

For N labels and dimension at least N − 1 the centered regular simplex,
scaled to the optimal radius, minimizes mean squared error for standard
Gaussian quantization. The lower bound applies to arbitrary codebooks,
even with coincident centers. Uniqueness at zero noise is not asserted.

The question is attributed to Tarpey (1998, §5.1) by Gou and Long
(arXiv:2611.36858), who prove the triangle case. Jandhyala
(doi:10.5281/zenodo.25136814) treats four points. For related results on
spherical placement see Mulgund (arXiv:2609.28452) and Jin, Li, Tan and
Wang (arXiv:2612.06442). Their projective approach motivates the singular
axis comparison. We smooth first, varying the Gaussian support price of
a shared label (OpenAI, Euclidean Tensor Geometry, Family 379) through
an arbitrary family of penalized scores. All ingredients used here are
proved within the project and its existing dependencies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

/-- Mean squared distance to the nearest point of the codebook. -/
def distortion [Nonempty ι] (c : ι → E) : ℝ :=
  ∫ x, Finset.univ.inf' Finset.univ_nonempty (fun i => ‖x-c i‖^2) ∂γ

theorem standard_moment : (∫ x, ‖x‖^2 ∂γ) = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  conv_lhs =>
    enter [2, x]
    rw [← b.sum_sq_inner_right x]
  rw [integral_finsetSum _ (fun i _ => square_int (b i))]
  simp [square_mean]

theorem distortion_eq [Nonempty ι] (c : ι → E) :
    distortion c = (Module.finrank ℝ E : ℝ) - 2*value c := by
  have he (x : E) (i : ι) : ‖x-c i‖^2 = ‖x‖^2 - 2 * score 1 c x i := by
    rw [score, norm_sub_sq_real, real_inner_comm x (c i)]
    ring
  have hh (x : E) : Finset.univ.inf' Finset.univ_nonempty (fun i => ‖x-c i‖^2) =
      ‖x‖^2 - 2 * peak (score 1 c x) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := peak_attains (score 1 c x)
      rw [hi, ← he]
      exact inf'_le _ (mem_univ i)
    · apply le_inf'
      intro i _
      rw [he]
      linarith [peak_ge (score 1 c x) i]
  unfold distortion
  simp_rw [hh]
  rw [integral_sub norm_sq_int ((peak_int 1 c).const_mul 2), integral_const_mul, standard_moment]
  rfl

variable [Nontrivial ι]

theorem distortion_bound (c : ι → E) :
    (Module.finrank ℝ E : ℝ) - price ι ^ 2 / shape ι ≤ distortion c := by
  have he := value_le c
  rw [distortion_eq]
  unfold optimum at he
  rw [show price ι^2 / (2 * shape ι) = price ι^2 / shape ι / 2 by ring] at he
  linarith

theorem template_eq {c : ι → E} (hs : ∑ i, c i = 0)
    (hd : ∀ i j, i ≠ j → ‖c i-c j‖^2 = 2 * radiusFactor ι ^ 2) :
    value c = optimum ι := by
  rw [← radial_max]
  apply gram_value
  apply centered_gram hs (vertex_regular.scale _).center
  intro i j
  by_cases h : i = j
  · simp [h]
  rw [hd i j h, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, vertex_side h]
  ring

/-- The minimum is attained, and every centered regular simplex with the
stated edge length attains it. The comparison ranges over all N-tuples. -/
theorem tarpey (hd : Fintype.card ι ≤ Module.finrank ℝ E + 1) :
    0 < radiusFactor ι ∧
    (∃ c : ι → E, (∑ i, c i = 0) ∧
      ∀ i j, i ≠ j → ‖c i-c j‖^2 = 2 * radiusFactor ι ^ 2) ∧
    ∀ c : ι → E, (∑ i, c i = 0) →
      (∀ i j, i ≠ j → ‖c i-c j‖^2 = 2 * radiusFactor ι ^ 2) →
      distortion c = (Module.finrank ℝ E : ℝ) - price ι ^ 2 / shape ι ∧
      ∀ b : ι → E, distortion c ≤ distortion b := by
  refine ⟨radius_pos, ?_, ?_⟩
  · obtain ⟨d, hg⟩ := realization hd
    refine ⟨fun i => radiusFactor ι • d i, ?_, fun i j h => ?_⟩
    · rw [← smul_sum, gram_center hg vertex_sum, smul_zero]
    · rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        gram_side hg, vertex_side h]
      ring
  · intro c hs he
    have H : distortion c = (Module.finrank ℝ E : ℝ) - price ι ^ 2 / shape ι := by
      rw [distortion_eq, template_eq hs he, optimum]
      ring
    exact ⟨H, fun b => H.trans_le (distortion_bound b)⟩

end TruthMines.Quantization
