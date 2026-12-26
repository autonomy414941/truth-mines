module

public import TruthMines.Results.PhaseOverlap.Rotations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Rotation averaging for Gaussian pairs

A rotation-equivariant construction of an orthonormal pair from
independent Gaussians has the same law with the two columns exchanged.
Any rotation-invariant factor separates from functions of this pair.
-/

@[expose] public section

open Set Metric MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

local notation "O" => E ≃ₗᵢ[ℝ] E

def orbit (F : E × E → ℝ≥0∞) (p : E × E) :=
  ∫⁻ u, F (act u⁻¹ p) ∂rotations E

lemma orbit_eq {p q : E × E} (hp : Good p) (hq : Good q) (F : E × E → ℝ≥0∞) :
    orbit F p = orbit F q := by
  obtain ⟨v, rfl⟩ := transitive hp hq
  rw [orbit, orbit,
    ← lintegral_mul_left_eq_self (μ := rotations E) (fun u => F (act u⁻¹ p)) v⁻¹]
  simp only [mul_inv_rev, inv_inv]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

lemma action_measurable : Measurable fun z : (O) × (E × E) => act z.1⁻¹ z.2 :=
  ((continuous_action.comp (continuous_fst.inv.prodMk continuous_snd.fst)).prodMk
    (continuous_action.comp (continuous_fst.inv.prodMk continuous_snd.snd))).measurable

lemma orbit_factor {D : E × E → ℝ≥0∞} (hD : Measurable D)
    (hi : ∀ (u : O) p, D (act u p) = D p)
    {A : E × E → E × E} (ha : Measurable A) (he : ∀ (u : O) p, A (act u p) = act u (A p))
    (hg : ∀ᵐ p ∂G, Good (A p))
    {F : E × E → ℝ≥0∞} (hf : Measurable F) {q : E × E} (hq : Good q) :
    (∫⁻ p, D p * F (A p) ∂G) = (∫⁻ p, D p ∂G) * orbit F q := by
  have hm : Measurable fun z : (O) × (E × E) => D z.2 * F (act z.1⁻¹ (A z.2)) :=
    (hD.comp measurable_snd).mul (hf.comp (action_measurable.comp
      (measurable_fst.prodMk (ha.comp measurable_snd))))
  have h (u : O) : (∫⁻ p, D p * F (act u⁻¹ (A p)) ∂G) = ∫⁻ p, D p * F (A p) ∂G := by
    have hu : MeasurePreserving (⇑u⁻¹) (stdGaussian E) (stdGaussian E) :=
      ⟨(u⁻¹).continuous.measurable, stdGaussian_map u⁻¹⟩
    have hp : MeasurePreserving (act u⁻¹) G G := hu.prod hu
    have hv := lintegral_map (μ := G) (hD.mul (hf.comp ha)) hp.measurable
    simp only [hp.map_eq, Pi.mul_apply, Function.comp_apply, hi, he] at hv
    exact hv.symm
  calc
    _ = ∫⁻ u, ∫⁻ p, D p * F (act u⁻¹ (A p)) ∂G ∂rotations E := by simp_rw [h]; simp
    _ = ∫⁻ p, D p * orbit F q ∂G := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hg] with p hp
      have hm' : Measurable fun u : O => F (act u⁻¹ (A p)) :=
        hf.comp (action_measurable.comp measurable_prodMk_right)
      rw [lintegral_const_mul _ hm', ← orbit_eq hp hq]
      rfl
    _ = _ := lintegral_mul_const _ hD

lemma orbit_mean {A : E × E → E × E} (ha : Measurable A)
    (he : ∀ (u : O) p, A (act u p) = act u (A p)) (hg : ∀ᵐ p ∂G, Good (A p))
    {F : E × E → ℝ≥0∞} (hf : Measurable F) {q : E × E} (hq : Good q) :
    (∫⁻ p, F (A p) ∂G) = orbit F q := by
  simpa using orbit_factor (measurable_const (a := 1)) (fun _ _ => rfl) ha he hg hf hq

end TruthMines.PhaseOverlap.Frame
