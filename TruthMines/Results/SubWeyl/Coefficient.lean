module

public import TruthMines.Results.SubWeyl.Band

/-!
# Uniform smooth coefficients

A smooth coefficient is allowed to depend jointly on any fixed finite
collection of parameters. We use both differentiation in the frequency and
differentiation in the variable of integration.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set MeasureTheory
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Coeff (E : Type) := E × ℝ → ℝ → ℂ

def dz (W : Coeff E) : Coeff E :=
  fun p x => deriv (fun t => W (p.1,t) x) p.2

def dx (W : Coeff E) : Coeff E :=
  fun p => deriv (W p)

variable {W V : Coeff E}

theorem Joint.product {f g : E → ℝ → ℂ} (hf : Joint f) (hg : Joint g) :
    Joint (fun p x => f p x*g p x) := ContDiff.mul hf hg

theorem Joint.section_z (h : Joint W) (e : E) :
    Joint (fun z x => W (e,z) x) := by
  unfold Joint at h
  exact h.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

theorem Joint.zsmooth (h : Joint W) : Joint (dz W) := by
  let g := fun (p : E × ℝ) (s : ℝ) => W (p.1,s) p.2
  have hg : Joint g := by
    unfold Joint at h
    exact h.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))
  have hh := hg.dx
  unfold Joint at hh
  exact hh.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst))

theorem param_deriv {F : ℝ → ℝ → ℂ} (h : Joint F) {K : Set ℝ} (hk : IsCompact K)
    (t : ℝ) :
    deriv (fun z => ∫ x in K, F z x) t = ∫ x in K, deriv (fun z => F z x) t := by
  rw [(h.integral_deriv hk t).hasDerivAt.deriv,ContinuousLinearMap.integral_apply]
  · rfl
  · exact ContinuousOn.integrableOn_compact hk
      (h.part_smooth.slice t).continuous.continuousOn

variable {L : Scale} {f : Window} {K : Set ℝ}

theorem coeff_bound {Φ : E → ℝ → ℂ} (hΦ : Joint Φ)
    {U : Set E} (hu : IsCompact U) (hk : IsCompact K) (hf : Light L f)
    (hi : Inside L f K) :
    ∃ D : Budget L, ∀ᶠ i in L.F, ∀ u ∈ U, ∀ x : ℝ, ‖f i x * Φ u x‖ ≤ D i := by
  obtain ⟨B,hb⟩ := hf.toSymbolOn.value
  obtain ⟨C,hc⟩ := (hu.prod hk).exists_bound_of_continuousOn hΦ.continuous.continuousOn
  let D := B.mul (Budget.const L C)
  refine ⟨D,?_⟩
  filter_upwards [hb,hi,B.nonneg,D.nonneg] with i bi si bn dn u hu' x
  by_cases hx : x ∈ K
  · rw [norm_mul]
    exact mul_le_mul (bi _ trivial) ((hc (u,x) ⟨hu',hx⟩).trans (le_max_left _ _))
      (norm_nonneg _) bn
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (si h)),zero_mul,norm_zero]
    exact dn

theorem coeff_grad {Φ : E → ℝ → ℂ} (hΦ : Joint Φ)
    {U : Set E} (hu : IsCompact U) (hk : IsCompact K) (hf : Light L f)
    (hi : Inside L f K) :
    ∃ D : Budget L, ∀ᶠ i in L.F, ∀ u ∈ U, ∀ x : ℝ,
      ‖deriv (fun y => f i y * Φ u y) x‖ ≤ D i := by
  obtain ⟨B,hb⟩ := coeff_bound hΦ hu hk (hf.jet_light 1) (hi.jet 1)
  obtain ⟨C,hc⟩ := coeff_bound hΦ.dx hu hk hf hi
  refine ⟨B.add C,?_⟩
  filter_upwards [hb,hc,hf.smooth] with i bi ci si u hi x
  rw [deriv_fun_mul (si.differentiable (by simp) _) (hΦ.diff u x)]
  apply (norm_add_le _ _).trans
  have hb' := bi u hi x
  simp only [jet,iteratedDeriv_one] at hb'
  exact add_le_add hb' (ci _ hi x)

theorem coeff_tilt {Φ : E → ℝ → ℂ} (hΦ : Joint Φ) {c : E → ℝ} (h : Continuous c)
    {U : Set E} (hu : IsCompact U) (hk : IsCompact K) (hf : Light L f)
    (hi : Inside L f K) :
    ∃ D : Budget L, ∀ᶠ i in L.F, ∀ u ∈ U, ∀ x : ℝ,
      ‖deriv (fun y => f i y * Φ u y) x‖ * |x-c u| + ‖f i x * Φ u x‖ ≤ D i := by
  obtain ⟨B,hb⟩ := coeff_grad hΦ hu hk hf hi
  obtain ⟨C,hc⟩ := coeff_bound hΦ hu hk hf hi
  obtain ⟨R,hr⟩ := (hu.prod hk).exists_bound_of_continuousOn
    (f := fun p => p.2 - c p.1) (by fun_prop)
  refine ⟨(B.mul (Budget.const L R)).add C,?_⟩
  filter_upwards [hb,hc,hi,B.nonneg] with i bi ci si bn u hui x
  refine add_le_add ?_ (ci _ hui x)
  have hh : ‖deriv (fun y => f i y * Φ u y) x‖ * |x-c u| ≤ B i * max R 1 := by
    by_cases hx : x ∈ K
    · exact mul_le_mul (bi _ hui x)
        ((hr (u,x) ⟨hui,hx⟩).trans (le_max_left _ _)) (abs_nonneg _) bn
    · have he : x ∉ tsupport (deriv (fun y => f i y * Φ u y)) :=
        fun e => hx (si (tsupport_mul_subset_left (tsupport_deriv_subset e)))
      rw [image_eq_zero_of_notMem_tsupport he,norm_zero,zero_mul]
      positivity
  exact hh

end TruthMines.Results.SubWeyl
