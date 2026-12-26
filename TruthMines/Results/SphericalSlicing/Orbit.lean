module

public import TruthMines.Results.SphericalSlicing.Arc

/-!
# Averaging frame counts with an invariant parameter

The relative angle of the two hemisphere normals depends on the
Gaussian inputs. Holding it fixed while rotating those inputs gives a
uniform frame without requiring the angle to have an explicit density.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

open scoped TruthMines.PhaseOverlap.Frame

local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

lemma law_orbit {n : ℕ} (hd : Module.finrank ℝ E = n+2)
    {p : E × E} (hp : Good p) :
    (rotations E).map (fun u => act u⁻¹ p) = law E := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hm : Measurable fun u : O => act u⁻¹ p :=
    action_measurable.comp measurable_prodMk_right
  rw [law, lintegral_map hF hm, lintegral_map hF measurable_gram,
    orbit_mean measurable_gram gram_act (ae_good hd) hF hp]
  rfl

lemma equivariant_law {n : ℕ} (hd : Module.finrank ℝ E = n+2)
    {A : E × E → E × E} (ha : Measurable A) (he : ∀ (u : O) p, A (act u p) = act u (A p))
    (hg : ∀ᵐ p ∂G, Good (A p)) : (G).map A = law E := by
  obtain ⟨p,hp⟩ := (ae_good hd).exists
  apply Measure.ext_of_lintegral
  intro F hF
  rw [law, lintegral_map hF ha, lintegral_map hF measurable_gram,
    orbit_mean ha he hg hF hp, orbit_mean measurable_gram gram_act (ae_good hd) hF hp]

lemma invariant_average {n : ℕ} (hd : Module.finrank ℝ E = n+2)
    {D : E × E → ℝ} (hm : Measurable D) (hi : Integrable D G) (hp : ∀ p, 0 ≤ D p)
    (hd' : ∀ (u : O) p, D (act u p) = D p)
    {r : E × E → ℂ} (hr : Measurable r) (ha : ∀ (u : O) p, r (act u p) = r p)
    {F : ℂ → E × E → ℝ} (hf : Measurable (Function.uncurry F)) (hb : ∀ z q, |F z q| ≤ 2)
    {C : ℝ} (hC : ∀ p, (∫ q, F (r p) q ∂law E) ≤ C) :
    (∫ p, D p * F (r p) (gram p) ∂G) ≤ (∫ p, D p ∂G) * C := by
  have h (u : O) : (∫ p, D p * F (r p) (act u⁻¹ (gram p)) ∂G) =
      ∫ p, D p * F (r p) (gram p) ∂G := by
    have hu : MeasurePreserving (⇑u⁻¹) γ γ :=
      ⟨(u⁻¹).continuous.measurable, stdGaussian_map u⁻¹⟩
    have ht : MeasurePreserving (act u⁻¹) G G := hu.prod hu
    have hv := integral_map (μ := G) ht.measurable.aemeasurable
      (hm.mul (hf.comp (hr.prodMk measurable_gram))).aestronglyMeasurable
    simp only [ht.map_eq, Pi.mul_apply, Function.comp_apply, Function.uncurry, hd',
      gram_act, ha] at hv
    exact hv.symm
  have hj : Measurable (fun z : (O) × (E × E) => F (r z.2) (act z.1⁻¹ (gram z.2))) :=
    hf.comp ((hr.comp measurable_snd).prodMk (action_measurable.comp
      (measurable_fst.prodMk (measurable_gram.comp measurable_snd))))
  have H := (hi.comp_snd (rotations E)).mul_bdd hj.aestronglyMeasurable
    (c := 2) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _ _)
  calc
    _ = ∫ u, ∫ p, D p * F (r p) (act u⁻¹ (gram p)) ∂G ∂rotations E := by simp_rw [h]; simp
    _ ≤ _ := by
      rw [integral_integral_swap H, ← integral_mul_const]
      apply integral_mono_ae H.integral_prod_right (hi.mul_const _)
      filter_upwards [ae_good hd] with p hq
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (hp _)
      have hfm : Measurable (F (r p)) := hf.comp measurable_prodMk_left
      have ht : Measurable fun u : O => act u⁻¹ (gram p) :=
        action_measurable.comp measurable_prodMk_right
      rw [← integral_map ht.aemeasurable hfm.aestronglyMeasurable, law_orbit hd hq]
      exact hC p

end TruthMines.SphericalSlicing
