module

public import TruthMines.Results.NeumannCount.Frequency
public import TruthMines.Results.NeumannCount.Forms
public import TruthMines.Results.NeumannCount.Positive

/-!
# A dimension-free Neumann counting bound

For every finite-volume open set in Euclidean space and every positive energy,
the variational Neumann count below that energy is at least **one quarter** of the
Weyl term. The theorem gives the trial space explicitly in the min-max formulation.
In particular, no compact embedding or spectral estimate is an input. On a domain
with discrete Neumann spectrum this is the usual count with multiplicity.

Pólya conjectured factor one. Kröger's first Riesz mean bound (J. Funct. Anal.
106 (1992), 353–357) gives the fraction `2/(d+2)`, which is smaller for `d ≥ 7`.
Ji (arXiv:2612.21744, Lemma 2.1) uses a Hilbert–Schmidt estimate for plane waves
and obtains the sharp constant on an initial index range using spheres. Here a
frequency **ball** and a uniform bound on the weighted volume of its intersections
with translates give a constant for all indices. The construction adapts the squared midpoint inequality from
Euclidean Tensor Geometry (OpenAI, Family 379, Lemma 4.4). We pair the
frequency labels in the Hilbert square and fix their difference before bounding
the possible midpoints. In this Euclidean setting the parallelogram law suffices.
All estimates and the finite-dimensional index argument are proved here.
-/

open MeasureTheory Metric Matrix Finset
open scoped Real ContDiff

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

private lemma combine {d n m : ℕ} (p : Fin n → Space d)
    (V : Matrix (Fin n) (Fin m) ℂ) (c : Fin m → ℂ) :
    (fun x => ∑ i, c i * trial p (fun j => V j i) x) = trial p (V *ᵥ c) := by
  funext x
  simp only [trial, mulVec, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Every integer strictly below one quarter of the Weyl term admits one more
smooth trial state. Every nonzero coefficient vector yields positive squared
mass and Dirichlet energy strictly below `λ` times that mass. Thus the restrictions
are independent even modulo almost-everywhere equality. -/
theorem neumann_quarter_proof {d k : ℕ} [NeZero d] {Ω : Set (Space d)}
    (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) {Λ : ℝ} (hΛ : 0 < Λ)
    (hk : (k : ℝ) < volume.real Ω * volume.real (ball (0 : Space d) 1) *
        (Real.sqrt Λ / (2*π))^d / 4) :
    ∃ f : Fin (k+1) → Space d → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
      ∀ c : Fin (k+1) → ℂ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        IntegrableOn (fun x => ‖u x‖^2) Ω ∧
        (∀ j : Fin d, IntegrableOn
          (fun x => ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) Ω) ∧
        0 < (∫ x in Ω, ‖u x‖^2) ∧
        (∫ x in Ω, ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) <
          Λ * ∫ x in Ω, ‖u x‖^2 := by
  let R := Real.sqrt Λ / (2*π)
  have hR : 0 < R := by unfold R; positivity
  have he : (2*π*R)^2 = Λ := by
    unfold R
    rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0), Real.sq_sqrt hΛ.le]
  have hk' : (k : ℝ) < volume.real Ω * ballMass d R / 4 := by
    rw [mass_formula d hR.le]
    convert hk using 1
    unfold R ballMass
    ring
  obtain ⟨n, p, s, hs, hsample⟩ := frequency_sample hΩ hv hR hk'
  obtain ⟨V, hV⟩ := positive_space (k := k) (energy_hermitian hΩ R p) hs hsample
  refine ⟨fun i => trial p (fun j => V j i), fun _ => trial_smooth _ _, ?_⟩
  intro c hc u
  have hu : u = trial p (V *ᵥ c) := combine p V c
  rw [hu]
  refine ⟨trial_int hv _ _, ?_, ?_⟩
  · intro j
    simp_rw [trial_derivative]
    exact trial_int hv _ _
  · have hr := rayleigh hΩ hv R p (V *ᵥ c) (hV c hc)
    rw [he] at hr
    refine ⟨?_, hr⟩
    have hn := lt_of_le_of_lt (integral_nonneg (fun _ => sum_nonneg
      (fun _ _ => sq_nonneg _))) hr
    exact pos_of_mul_pos_right hn hΛ.le

end TruthMines.Results.NeumannCount
