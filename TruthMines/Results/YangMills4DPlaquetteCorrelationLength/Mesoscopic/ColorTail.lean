module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GaussianTail

/-!
# Uniform exponential moments for a Gaussian plaquette energy

The maximum of the squared colour coordinates controls their average.
Summing over the possible maximizers avoids an independence hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {κ : Type} [Fintype κ] {D : ℕ}

private theorem majorize_energy (hD : 1 ≤ D) (g : Fin D → ℝ) :
    Real.exp (gaussianHalfNormSq D g / (2 * D)) ≤ ∑ a, gaussMajorant (g a) := by
  let a : Fin D := ⟨0, hD⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image Finset.univ (fun k => (g k) ^ 2)
    ⟨a, Finset.mem_univ a⟩
  have hb : ∑ k, (g k) ^ 2 ≤ D * (g j) ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k hk => hm k hk)
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => gaussMajorant (g k))
    (fun k _ => (Real.exp_pos _).le) hj)
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ (by positivity)]
  unfold gaussianHalfNormSq
  linarith only [hb]

theorem colour_exp_bound (hD : 1 ≤ D) {v : κ → ℝ} (hv : ∑ k, (v k) ^ 2 ≤ 1) :
    let P := stdNormalPi (κ × Fin D)
    let f := fun z => Real.exp (gaussianHalfNormSq D (colorGaussianVec D v z) / (2 * D))
    Integrable f P ∧ (∫ z, f z ∂P) ≤ D * majorantIntegral := by
  intro P f
  let A := fun (a : Fin D) z => gaussMajorant (colorGaussianVec D v z a)
  have hi (a : Fin D) : Integrable (A a) P := (coordinate_bound a hv).1
  have hb (a : Fin D) : (∫ z, A a z ∂P) ≤ majorantIntegral := (coordinate_bound a hv).2
  have hsum := integrable_finsetSum Finset.univ fun a _ => hi a
  have hl (z) : f z ≤ ∑ a, A a z := majorize_energy hD _
  have hc : Continuous f := by unfold f gaussianHalfNormSq colorGaussianVec; fun_prop
  have hf : Integrable f P := hsum.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (show 0 ≤ f z from (Real.exp_pos _).le)]
    exact hl z)
  refine ⟨hf, (integral_mono hf hsum hl).trans ?_⟩
  rw [integral_finsetSum Finset.univ fun a _ => hi a]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => hb a

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
