module

public import TruthMines.Results.ZetaMultiplicity.Stieltjes
import Mathlib.Tactic.Linarith

/-! # Closure of the Stieltjes convergence class in a weighted uniform norm -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

variable {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ} {f g : ℝ → ℝ}

theorem Matches.add (hf : Matches l A d f) (hg : Matches l A d g) : Matches l A d (f + g) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  simp only [map_add, Pi.add_apply, integral_add hf.integrable hg.integrable, mul_add]
  exact hf.limit.add hg.limit

theorem Matches.sub (hf : Matches l A d f) (hg : Matches l A d g) : Matches l A d (f - g) := by
  refine ⟨hf.integrable.sub hg.integrable, ?_⟩
  simp only [map_sub, Pi.sub_apply, integral_sub hf.integrable hg.integrable, mul_sub]
  exact hf.limit.sub hg.limit

theorem Matches.smul (c : ℝ) (hf : Matches l A d f) : Matches l A d (c • f) := by
  refine ⟨hf.integrable.const_mul c, ?_⟩
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [mul_left_comm]
  exact hf.limit.const_mul c

theorem mean_le (hd : 0 ≤ d) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t, 0 < t → f t ≤ g t) :
    d / π * (∫ t in Ioi 0, f t) ≤ d / π * (∫ t in Ioi 0, g t) :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_Ioi h)
    (div_nonneg hd pi_pos.le)

theorem LogLaw.approx (h : LogLaw l A d) (hc : Continuous f)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ g, Matches l A d g ∧
      ∀ t, 0 < t → |f t - g t| ≤ ε * kernel 1 t) : Matches l A d f := by
  have hk := h.kernel_matches zero_lt_one
  have hi : IntegrableOn f (Ioi 0) := by
    obtain ⟨g, hg, he⟩ := happ 1 zero_lt_one
    have hi : IntegrableOn (f - g) (Ioi 0) := by
      refine Integrable.mono' hk.integrable
        (hc.aestronglyMeasurable.sub hg.integrable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs, Pi.sub_apply, one_mul] using he t ht
    simpa using hi.add hg.integrable
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let C := d / π * ∫ t in Ioi 0, kernel 1 t
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt hε (2 * C + 2)
  obtain ⟨g, hg, he⟩ := happ δ hδ
  have hlo (t : ℝ) (ht : 0 < t) : (g - δ • kernel 1) t ≤ f t := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_le.mp (he t ht)).1]
  have hhi (t : ℝ) (ht : 0 < t) : f t ≤ (g + δ • kernel 1) t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_le.mp (he t ht)).2]
  have hb₁ := mean_le h.nonneg (hg.sub (hk.smul δ)).integrable hi hlo
  have hb₂ := mean_le h.nonneg hi (hg.add (hk.smul δ)).integrable hhi
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    integral_sub hg.integrable (hk.integrable.const_mul δ),
    integral_add hg.integrable (hk.integrable.const_mul δ), integral_const_mul] at hb₁ hb₂
  filter_upwards [h.mono, hk.limit.eventually (gt_mem_nhds (show C < C + 1 by linarith)),
    (Metric.tendsto_nhds.mp hg.limit (δ / 2) (by positivity))] with i hmono hi₁ hi₂
  have l := hmono _ _ hlo
  have u := hmono _ _ hhi
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at l u
  rw [Real.dist_eq, abs_lt] at hi₂ ⊢
  change A i (kernel 1) < C + 1 at hi₁
  have hb := mul_lt_mul_of_pos_left hi₁ hδ
  dsimp only [C] at hb hδ'
  constructor <;> linarith

end TruthMines.ZetaMultiplicity.Tauberian
