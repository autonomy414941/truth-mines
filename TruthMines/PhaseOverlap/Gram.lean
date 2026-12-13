module

public import TruthMines.PhaseOverlap.Orbit
public import TruthMines.PhaseOverlap.Radial
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A random orthonormal two-frame

Gram–Schmidt on two standard Gaussian vectors gives a rotation-invariant
frame. The length of the orthogonal remainder has the Gaussian radius
law in one dimension less.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory NormedSpace
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "O" => E ≃ₗᵢ[ℝ] E

def perp (p : E × E) := p.2 - ⟪NormedSpace.normalize p.1,p.2⟫ • NormedSpace.normalize p.1

def gram (p : E × E) := (NormedSpace.normalize p.1, NormedSpace.normalize (perp p))

def scale (p : E × E) : ℝ := ‖p.1‖ / ‖perp p‖

lemma gram_good {p : E × E} (h : p.1 ≠ 0) (k : perp p ≠ 0) : Good (gram p) := by
  refine ⟨norm_normalize h, norm_normalize k, ?_⟩
  have he : ⟪NormedSpace.normalize p.1,perp p⟫ = 0 := by
    rw [perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_normalize h, one_pow, mul_one, sub_self]
  change ⟪NormedSpace.normalize p.1,‖perp p‖⁻¹ • perp p⟫ = 0
  rw [real_inner_smul_right, he, mul_zero]

lemma perp_act (u : O) (p : E × E) : perp (act u p) = u (perp p) := by
  have h (x : E) : NormedSpace.normalize (u x) = u (NormedSpace.normalize x) := by simp [NormedSpace.normalize]
  simp only [act, perp, h, u.inner_map_map, map_sub, map_smul]

lemma gram_act (u : O) (p : E × E) : gram (act u p) = act u (gram p) := by
  simp only [gram, perp_act]
  simp [act, NormedSpace.normalize]

lemma scale_act (u : O) (p : E × E) : scale (act u p) = scale p := by
  simp only [scale, perp_act]
  simp [act]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

lemma measurable_perp : Measurable (perp (E := E)) := by unfold perp NormedSpace.normalize; fun_prop

lemma measurable_gram : Measurable (gram (E := E)) := by
  unfold gram NormedSpace.normalize
  have := measurable_perp (E := E)
  fun_prop

lemma measurable_scale : Measurable (scale (E := E)) :=
  measurable_fst.norm.div measurable_perp.norm

lemma projection_map (V : Submodule ℝ E) :
    (stdGaussian E).map V.orthogonalProjectionOnto = stdGaussian V := by
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_apply, integral_map V.orthogonalProjectionOnto.continuous.aemeasurable
    (by fun_prop)]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← charFun_apply (μ := stdGaussian E), charFun_stdGaussian, charFun_stdGaussian]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma perp_eq {h : E} (hh : h ≠ 0) (g : E) :
    perp (h,g) = (↑((ℝ ∙ NormedSpace.normalize h)ᗮ.orthogonalProjectionOnto g) : E) := by
  rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (norm_normalize hh)]
  rfl

lemma gaussian_ne_zero (hd : 0 < Module.finrank ℝ E) : ∀ᵐ h ∂stdGaussian E, h ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos hd
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  filter_upwards [ReciprocalIsotropy.ae_inner_ne hu] with h hh
  exact fun he => hh (by rw [he, inner_zero_right])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dim_perp {n : ℕ} (hd : Module.finrank ℝ E = n+1) {h : E} (hh : h ≠ 0) :
    Module.finrank ℝ (ℝ ∙ NormedSpace.normalize h)ᗮ = n := by
  have : Fact (Module.finrank ℝ E = n+1) := ⟨hd⟩
  exact Submodule.finrank_orthogonal_span_singleton (by simpa using hh)

lemma ae_regular {n : ℕ} (hd : Module.finrank ℝ E = n+2) :
    ∀ᵐ p ∂G, p.1 ≠ 0 ∧ perp p ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae (by
    exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (measurableSet_eq_fun measurable_perp measurable_const).compl)).mpr
  filter_upwards [gaussian_ne_zero (by omega : 0 < Module.finrank ℝ E)] with h hh
  let V := (ℝ ∙ NormedSpace.normalize h)ᗮ
  have he := dim_perp (n := n+1) hd hh
  have hv := gaussian_ne_zero (E := V) (by rw [he]; omega)
  rw [← projection_map] at hv
  filter_upwards [ae_of_ae_map V.orthogonalProjectionOnto.continuous.aemeasurable hv] with g hg
  exact ⟨hh, by rw [perp_eq hh]; exact_mod_cast hg⟩

lemma ae_good {n : ℕ} (hd : Module.finrank ℝ E = n+2) :
    ∀ᵐ p ∂G, Good (gram p) := (ae_regular hd).mono fun _ h => gram_good h.1 h.2

/-- Distribution of the ordered orthonormal frame. -/
def law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] := (Measure.prod (stdGaussian E) (stdGaussian E)).map gram

instance : IsProbabilityMeasure (law E) := by
  constructor
  rw [law, Measure.map_apply measurable_gram .univ, preimage_univ, measure_univ]

lemma law_good (hd : 2 ≤ Module.finrank ℝ E) : ∀ᵐ p ∂law E, Good p := by
  have hm : MeasurableSet {p : E × E | Good p} := by
    unfold Good
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
      ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℝ E = n+2 := ⟨Module.finrank ℝ E-2, by omega⟩
  exact (ae_map_iff measurable_gram.aemeasurable hm).mpr (ae_good hn)

lemma act_law (u : E ≃ₗᵢ[ℝ] E) : (law E).map (act u) = law E := by
  have hu : MeasurePreserving (⇑u) (stdGaussian E) (stdGaussian E) :=
    ⟨u.continuous.measurable, stdGaussian_map u⟩
  have ht : MeasurePreserving (act u) G G := hu.prod hu
  rw [law, Measure.map_map ht.measurable measurable_gram,
    show act u ∘ gram = gram ∘ act u from funext (fun p => (gram_act u p).symm),
    ← Measure.map_map measurable_gram ht.measurable, ht.map_eq]

lemma swap {n : ℕ} (hd : Module.finrank ℝ E = n+2)
    {F : E × E → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F p.swap ∂law E) = ∫⁻ p, F p ∂law E := by
  obtain ⟨p, hp⟩ := (ae_good hd).exists
  have hs : Good (gram p).swap := ⟨hp.2.1, hp.1, by rw [Prod.fst_swap, Prod.snd_swap,
    real_inner_comm, hp.2.2]⟩
  have hm : Measurable (fun p : E × E => F p.swap) := hf.comp measurable_swap
  rw [law, lintegral_map hm measurable_gram, lintegral_map hf measurable_gram,
    orbit_mean measurable_gram gram_act (ae_good hd) hm hp,
    orbit_mean measurable_gram gram_act (ae_good hd) hf hs]
  rfl

end TruthMines.PhaseOverlap.Frame
