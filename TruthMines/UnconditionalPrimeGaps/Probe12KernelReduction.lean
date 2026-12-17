import TruthMines.UnconditionalPrimeGaps.Probe12L1Perturb
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Exact 1D-Integral Reduction of `probe2KernelR_trunc` on `0 ≤ y ≤ x` (`Probe12KernelReduction`)

Reduces all four lines (`probe2Line1R`, `probe2Line2R_trunc`, `probe2Line3R_trunc`,
`probe2Line4R_trunc`) of `probe2KernelR_trunc cMax b bp e ep x y` on the upper triangle
`0 ≤ y ≤ x` (for arbitrary continuous `b, bp, e, ep : ℝ → ℝ`) to pure 1D `intervalIntegral`
expressions with zero double or triple integrals, using 1D Leibniz differentiation
(`hasDerivAt_intervalIntegral_param`) and the Mean Value Theorem (`eq_of_hasDerivAt_zero_on_Icc`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Section 1: MVT Zero Lemma, Scaling Helpers, and 1D Parametric Leibniz Rule -/

private lemma ite_pos' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp [h]

private lemma integral_ite_Icc' {a b : ℝ} (f : ℝ → ℝ) :
    (∫ t : ℝ, if a ≤ t ∧ t ≤ b then f t else 0) = ∫ t in Icc a b, f t := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : a ≤ t ∧ t ≤ b
  · rw [ite_pos' ht, Set.indicator_of_mem (show t ∈ Icc a b from ht)]
  · rw [ite_neg' ht, Set.indicator_of_notMem (show t ∉ Icc a b from ht)]

private lemma setIntegral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma setIntegral_Ioc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in Ioc a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab]

private lemma hasDerivAt_integral_right {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ u in a..x, f u) (f t) t :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt).hasDerivAt

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : ∀ y, f y = g y) (hf' : f' = g') :
    HasDerivAt f f' x := by
  rw [show f = g from funext hf, hf']
  exact hg

private lemma intervalIntegral_scale_zero_one (f : ℝ → ℝ) (L : ℝ) :
    (∫ r in (0 : ℝ)..L, f r) = L * ∫ t in (0 : ℝ)..1, f (L * t) := by
  by_cases hL : L = 0
  · simp [hL]
  · have hc := intervalIntegral.integral_comp_mul_left f (a := 0) (b := 1) hL
    simp only [mul_zero, mul_one, smul_eq_mul] at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

private lemma intervalIntegral_scale_add (f : ℝ → ℝ) (a b : ℝ) :
    (∫ r in a..b, f r) = (b - a) * ∫ t in (0 : ℝ)..1, f (a + (b - a) * t) := by
  set d := b - a
  have hb : b = a + d := by dsimp [d]; ring
  rw [hb]
  have hsh := intervalIntegral.integral_comp_add_left f a (a := 0) (b := d)
  rw [add_zero] at hsh
  rw [← hsh, intervalIntegral_scale_zero_one (fun u => f (a + u)) d]

/-- Joint continuity of `p ↦ ∫ t in a..b, G p t` for fixed `a, b` and jointly continuous `G`. -/
private lemma continuous_intervalIntegral_fixed {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X]
    {G : X → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) (a b : ℝ) :
    Continuous (fun p : X => ∫ t in a..b, G p t) := by
  have hle : ∀ {u v : ℝ}, u ≤ v → Continuous (fun p : X => ∫ t in Ioc u v, G p t) := by
    intro u v _
    rw [continuous_iff_continuousAt]
    intro p0
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p0
    obtain ⟨C, hC⟩ := (hK_comp.prod (isCompact_Icc (a := u) (b := v))).exists_bound_of_continuousOn hG.continuousOn
    refine continuousAt_of_dominated (μ := volume.restrict (Ioc u v)) (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun p => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hK_nhds] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hC (p, t) ⟨hp, ⟨ht.1.le, ht.2⟩⟩).trans (le_max_left C 0)
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact (hG.comp (continuous_id.prodMk continuous_const)).continuousAt
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]; exact hle hab
  · simp_rw [intervalIntegral.integral_of_ge hba]; exact (hle hba).neg

private lemma eq_of_hasDerivAt_zero_on_Icc (φ : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hcont : ContinuousOn φ (Icc 0 T))
    (h0 : φ 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt φ 0 t) :
    φ T = 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact h0
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hT_pos hcont
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    have hdξ : deriv φ ξ = 0 := (hd ξ hξ).deriv
    rw [hdξ, h0, sub_zero, sub_zero] at hslope
    have h0div : φ T / T = 0 := hslope.symm
    rw [div_eq_zero_iff] at h0div
    rcases h0div with hφT | hT0
    · exact hφT
    · exact absurd hT0 hT_pos.ne'

/-- Fixed-endpoint 1D parametric derivative of `y ↦ ∫ u in a..b, F y u` for jointly continuous
`F` and `F_y`. -/
private lemma hasDerivAt_intervalIntegral_fixed {F F_y : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F))
    (hFy : Continuous (Function.uncurry F_y))
    (hderiv : ∀ y u : ℝ, HasDerivAt (fun s => F s u) (F_y y u) y)
    (a b y₀ : ℝ) :
    HasDerivAt (fun y => ∫ u in a..b, F y u) (∫ u in a..b, F_y y₀ u) y₀ := by
  have hle : ∀ {p q : ℝ}, p ≤ q →
      HasDerivAt (fun y => ∫ u in Ioc p q, F y u) (∫ u in Ioc p q, F_y y₀ u) y₀ := by
    intro p q _
    have hcomp : IsCompact (Icc (y₀ - 1) (y₀ + 1) ×ˢ Icc p q) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hFy.continuousOn
    let Bnd : ℝ := max C 0
    have h_nhds : Icc (y₀ - 1) (y₀ + 1) ∈ 𝓝 y₀ :=
      Icc_mem_nhds (by linarith) (by linarith)
    have h_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) (volume.restrict (Ioc p q)) :=
      Filter.Eventually.of_forall fun y =>
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have h_int : Integrable (F y₀) (volume.restrict (Ioc p q)) :=
      (hF.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
    have h_dmeas : AEStronglyMeasurable (F_y y₀) (volume.restrict (Ioc p q)) :=
      (hFy.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have h_bound : ∀ᵐ u ∂(volume.restrict (Ioc p q)),
        ∀ y ∈ Icc (y₀ - 1) (y₀ + 1), ‖F_y y u‖ ≤ Bnd := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu y hy
      exact (hC (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩).trans (le_max_left C 0)
    have h_b_int : Integrable (fun _ : ℝ => Bnd) (volume.restrict (Ioc p q)) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have h_diff : ∀ᵐ u ∂(volume.restrict (Ioc p q)),
        ∀ y ∈ Icc (y₀ - 1) (y₀ + 1), HasDerivAt (fun s => F s u) (F_y y u) y :=
      Filter.Eventually.of_forall fun u y _ => hderiv y u
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      h_nhds h_meas h_int h_dmeas h_bound h_b_int h_diff).2
  rcases le_total a b with hab | hba
  · simp only [intervalIntegral.integral_of_le hab]
    exact hle hab
  · simp only [intervalIntegral.integral_of_ge hba]
    exact (hle hba).neg

/-- Moving upper-endpoint remainder `y ↦ ∫ u in (β y₀)..(β y), (F y u - F y₀ u)` has derivative `0` at `y₀`. -/
private lemma hasDerivAt_moving_rem_zero {F F_y : ℝ → ℝ → ℝ}
    (_hF : Continuous (Function.uncurry F))
    (hFy : Continuous (Function.uncurry F_y))
    (hderiv : ∀ y u : ℝ, HasDerivAt (fun s => F s u) (F_y y u) y)
    {β : ℝ → ℝ} {β' y₀ : ℝ} (hβ : HasDerivAt β β' y₀) :
    HasDerivAt (fun y => ∫ u in (β y₀)..(β y), (F y u - F y₀ u)) 0 y₀ := by
  set b₀ := β y₀
  have hcomp : IsCompact (Icc (y₀ - 1) (y₀ + 1) ×ˢ Icc (b₀ - 1) (b₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hFy.continuousOn
  set M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hβ_cont : ContinuousAt β y₀ := hβ.continuousAt
  have hβ_in : ∀ᶠ y in 𝓝 y₀, β y ∈ Icc (b₀ - 1) (b₀ + 1) :=
    hβ_cont.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hβ_lip : ∀ᶠ y in 𝓝 y₀, |β y - b₀| ≤ (|β'| + 1) * |y - y₀| := by
    have ho := hβ.isLittleO
    have h1 : ∀ᶠ y in 𝓝 y₀, ‖β y - b₀ - (y - y₀) • β'‖ ≤ (1 : ℝ) * ‖y - y₀‖ :=
      Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h1] with y hy
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hy
    have htri : |β y - b₀| ≤ |β y - b₀ - (y - y₀) * β'| + |(y - y₀) * β'| :=
      calc |β y - b₀|
          = |(β y - b₀ - (y - y₀) * β') + (y - y₀) * β'| := by ring_nf
        _ ≤ |β y - b₀ - (y - y₀) * β'| + |(y - y₀) * β'| :=
          abs_add_le (β y - b₀ - (y - y₀) * β') ((y - y₀) * β')
    rw [abs_mul] at htri
    nlinarith [abs_nonneg (y - y₀), abs_nonneg β']
  have hy_in : ∀ᶠ y in 𝓝 y₀, y ∈ Icc (y₀ - 1) (y₀ + 1) :=
    Icc_mem_nhds (by linarith) (by linarith)
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  set δ : ℝ := ε / ((|β'| + 1) * (M + 1))
  have hδ_pos : 0 < δ := div_pos hε (mul_pos (by positivity) (by linarith))
  have hy_small : ∀ᶠ y in 𝓝 y₀, |y - y₀| ≤ δ := by
    have : Icc (y₀ - δ) (y₀ + δ) ∈ 𝓝 y₀ :=
      Icc_mem_nhds (sub_lt_self y₀ hδ_pos) (lt_add_of_pos_right y₀ hδ_pos)
    filter_upwards [this] with y hy
    rcases Set.mem_Icc.mp hy with ⟨hy1, hy2⟩
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  filter_upwards [hy_in, hβ_in, hβ_lip, hy_small] with y hy hβy hlip hsm
  have hsame : (∫ u in b₀..(β y₀), (F y₀ u - F y₀ u)) = 0 := intervalIntegral.integral_same
  rw [hsame]
  simp only [sub_zero, smul_zero, Real.norm_eq_abs]
  have hu_box : uIcc b₀ (β y) ⊆ Icc (b₀ - 1) (b₀ + 1) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ hβy
  have hF_mvt : ∀ u ∈ uIcc b₀ (β y), |F y u - F y₀ u| ≤ M * |y - y₀| := by
    intro u hu
    have hu' := hu_box hu
    rcases lt_trichotomy y y₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (fun s => F s u) hlt
        (fun s _ => (hderiv s u).continuousAt.continuousWithinAt)
        (fun s _ => (hderiv s u).differentiableAt.differentiableWithinAt)
      have hdξ : deriv (fun s => F s u) ξ = F_y ξ u := (hderiv ξ u).deriv
      have hsl' : (F y₀ u - F y u) / (y₀ - y) = F_y ξ u := by rw [← hdξ, hsl]
      rw [div_eq_iff (by linarith)] at hsl'
      have hξ_in : ξ ∈ Icc (y₀ - 1) (y₀ + 1) := ⟨by linarith [hy.1, hξ.1], by linarith [hξ.2]⟩
      have hbnd : |F_y ξ u| ≤ M := (hC (ξ, u) ⟨hξ_in, hu'⟩).trans (le_max_left C 0)
      have hsub : F y u - F y₀ u = -(F_y ξ u * (y₀ - y)) := by linarith
      rw [hsub, abs_neg, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)
    · simp
    · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (fun s => F s u) hgt
        (fun s _ => (hderiv s u).continuousAt.continuousWithinAt)
        (fun s _ => (hderiv s u).differentiableAt.differentiableWithinAt)
      have hdξ : deriv (fun s => F s u) ξ = F_y ξ u := (hderiv ξ u).deriv
      have hsl' : (F y u - F y₀ u) / (y - y₀) = F_y ξ u := by rw [← hdξ, hsl]
      rw [div_eq_iff (by linarith)] at hsl'
      have hξ_in : ξ ∈ Icc (y₀ - 1) (y₀ + 1) := ⟨by linarith [hξ.1], by linarith [hy.2, hξ.2]⟩
      have hbnd : |F_y ξ u| ≤ M := (hC (ξ, u) ⟨hξ_in, hu'⟩).trans (le_max_left C 0)
      have hsub : F y u - F y₀ u = F_y ξ u * (y - y₀) := by linarith
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)
  have hint_le : |∫ u in b₀..(β y), (F y u - F y₀ u)| ≤ (M * |y - y₀|) * |β y - b₀| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b₀) (b := β y) (C := M * |y - y₀|) (f := fun u => F y u - F y₀ u)
      (fun u hu => by
        rw [Real.norm_eq_abs]
        exact hF_mvt u (uIoc_subset_uIcc hu))
    simpa only [Real.norm_eq_abs] using this
  calc |∫ u in b₀..(β y), (F y u - F y₀ u)|
      ≤ (M * |y - y₀|) * |β y - b₀| := hint_le
    _ ≤ (M * |y - y₀|) * ((|β'| + 1) * |y - y₀|) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ((|β'| + 1) * M * |y - y₀|) * |y - y₀| := by ring
    _ ≤ ((|β'| + 1) * (M + 1) * (ε / ((|β'| + 1) * (M + 1)))) * |y - y₀| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc (|β'| + 1) * M * |y - y₀|
            ≤ (|β'| + 1) * (M + 1) * |y - y₀| := by
              nlinarith [abs_nonneg β', abs_nonneg (y - y₀)]
          _ ≤ (|β'| + 1) * (M + 1) * (ε / ((|β'| + 1) * (M + 1))) :=
              mul_le_mul_of_nonneg_left hsm (by positivity)
    _ = ε * |y - y₀| := by
        have hne : (|β'| + 1) * (M + 1) ≠ 0 := (mul_pos (by positivity) (by linarith)).ne'
        rw [mul_div_cancel₀ _ hne]

/-- **General 1D Parametric Leibniz Rule**:
Differentiates `y ↦ ∫ u in (α y)..(β y), F y u` at `y₀` when `F` and `F_y` are jointly continuous. -/
theorem hasDerivAt_intervalIntegral_param {F F_y : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F))
    (hFy : Continuous (Function.uncurry F_y))
    (hderiv : ∀ y u : ℝ, HasDerivAt (fun s => F s u) (F_y y u) y)
    {α β : ℝ → ℝ} {α' β' y₀ : ℝ}
    (hα : HasDerivAt α α' y₀) (hβ : HasDerivAt β β' y₀) :
    HasDerivAt (fun y => ∫ u in (α y)..(β y), F y u)
      (F y₀ (β y₀) * β' - F y₀ (α y₀) * α' + ∫ u in (α y₀)..(β y₀), F_y y₀ u) y₀ := by
  have hcont_y : ∀ y : ℝ, Continuous (F y) := fun y =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hdecomp : ∀ y : ℝ,
      (∫ u in (α y)..(β y), F y u) =
        (∫ u in (α y₀)..(β y₀), F y u) +
        ((∫ u in (β y₀)..(β y), F y₀ u) + (∫ u in (β y₀)..(β y), (F y u - F y₀ u))) -
        ((∫ u in (α y₀)..(α y), F y₀ u) + (∫ u in (α y₀)..(α y), (F y u - F y₀ u))) := by
    intro y
    have hi : ∀ p q : ℝ, IntervalIntegrable (F y) volume p q := fun p q =>
      (hcont_y y).intervalIntegrable p q
    have hi0 : ∀ p q : ℝ, IntervalIntegrable (F y₀) volume p q := fun p q =>
      (hcont_y y₀).intervalIntegrable p q
    have h1 : (∫ u in (β y₀)..(β y), F y₀ u) + (∫ u in (β y₀)..(β y), (F y u - F y₀ u)) =
        ∫ u in (β y₀)..(β y), F y u := by
      rw [← intervalIntegral.integral_add (hi0 _ _) ((hi _ _).sub (hi0 _ _))]
      exact intervalIntegral.integral_congr fun u _ => by ring
    have h2 : (∫ u in (α y₀)..(α y), F y₀ u) + (∫ u in (α y₀)..(α y), (F y u - F y₀ u)) =
        ∫ u in (α y₀)..(α y), F y u := by
      rw [← intervalIntegral.integral_add (hi0 _ _) ((hi _ _).sub (hi0 _ _))]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [h1, h2]
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (α y) (α y₀)) (hi (α y₀) (β y₀))
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hi (α y) (β y₀)) (hi (β y₀) (β y))
    have h5 : (∫ u in (α y)..(α y₀), F y u) = -∫ u in (α y₀)..(α y), F y u :=
      intervalIntegral.integral_symm (α y₀) (α y)
    linarith
  have hd_mid := hasDerivAt_intervalIntegral_fixed hF hFy hderiv (α y₀) (β y₀) y₀
  have hd_β0 : HasDerivAt (fun y => ∫ u in (β y₀)..(β y), F y₀ u) (F y₀ (β y₀) * β') y₀ :=
    (hasDerivAt_integral_right (hcont_y y₀) (β y₀) (β y₀)).comp y₀ hβ
  have hd_α0 : HasDerivAt (fun y => ∫ u in (α y₀)..(α y), F y₀ u) (F y₀ (α y₀) * α') y₀ :=
    (hasDerivAt_integral_right (hcont_y y₀) (α y₀) (α y₀)).comp y₀ hα
  have hd_βr := hasDerivAt_moving_rem_zero hF hFy hderiv hβ
  have hd_αr := hasDerivAt_moving_rem_zero hF hFy hderiv hα
  have hcomb := (hd_mid.add (hd_β0.add hd_βr)).sub (hd_α0.add hd_αr)
  have heq : (∫ u in (α y₀)..(β y₀), F_y y₀ u) + (F y₀ (β y₀) * β' + 0) - (F y₀ (α y₀) * α' + 0) =
      F y₀ (β y₀) * β' - F y₀ (α y₀) * α' + ∫ u in (α y₀)..(β y₀), F_y y₀ u := by ring
  rw [heq] at hcomb
  exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall hdecomp)

/-! ## Section 2: Double-Integral 1D Reductions (`double_integral_sum_arg` & `double_integral_sum_diff`) -/

/-- **Tent Reduction for Sum-Argument Double Integrals**:
 collapses `∫ a in Icc 0 q1, ∫ b in Icc 0 q2, f (a + b)` to three 1D `intervalIntegral`s. -/
theorem double_integral_sum_arg {f : ℝ → ℝ} (hf : Continuous f)
    {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    (∫ a in Icc (0 : ℝ) q1, ∫ b in Icc (0 : ℝ) q2, f (a + b)) =
      (∫ u in (0 : ℝ)..(q1 + q2), (q1 + q2 - u) * f u) -
      (∫ u in (0 : ℝ)..q1, (q1 - u) * f u) -
      (∫ u in (0 : ℝ)..q2, (q2 - u) * f u) := by
  let F1 : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, f u
  let F2 : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, (t - u) * f u
  have hdF1 : ∀ t : ℝ, HasDerivAt F1 (f t) t := fun t => hasDerivAt_integral_right hf 0 t
  have hdF2 : ∀ t : ℝ, HasDerivAt F2 (F1 t) t := by
    intro t
    have hp := hasDerivAt_intervalIntegral_param
      (F := fun s u => (s - u) * f u) (F_y := fun _ u => f u)
      (by fun_prop) (by fun_prop)
      (fun s u => hasDerivAt_of_eq (((hasDerivAt_id' s).sub_const u).mul_const (f u))
        (fun _ => rfl) (by ring))
      (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id' t)
    exact hasDerivAt_of_eq hp (fun _ => rfl) (by dsimp [F1]; ring)
  rw [setIntegral_Icc_eq_intervalIntegral hq1]
  have hinner : ∀ a : ℝ, (∫ b in Icc (0 : ℝ) q2, f (a + b)) = F1 (a + q2) - F1 a := by
    intro a
    rw [setIntegral_Icc_eq_intervalIntegral hq2]
    have hsh := intervalIntegral.integral_comp_add_left f a (a := 0) (b := q2)
    rw [add_zero] at hsh
    rw [hsh]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hdF1 u) (hf.intervalIntegrable a (a + q2))
  simp_rw [hinner]
  have hF1_cont : Continuous F1 :=
    continuous_iff_continuousAt.mpr fun t => (hdF1 t).continuousAt
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun a => F1 (a + q2)).intervalIntegrable 0 q1)
    (hF1_cont.intervalIntegrable 0 q1)]
  have h1 : (∫ a in (0 : ℝ)..q1, F1 (a + q2)) = F2 (q1 + q2) - F2 q2 := by
    have hsh : (∫ a in (0 : ℝ)..q1, F1 (a + q2)) = ∫ u in (0 + q2)..(q1 + q2), F1 u :=
      intervalIntegral.integral_comp_add_right F1 q2 (a := 0) (b := q1)
    rw [zero_add] at hsh
    rw [hsh]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hdF2 u) (hF1_cont.intervalIntegrable q2 (q1 + q2))
  have h2 : (∫ a in (0 : ℝ)..q1, F1 a) = F2 q1 - F2 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hdF2 u) (hF1_cont.intervalIntegrable 0 q1)
  have hF2_0 : F2 0 = 0 := by simp [F2]
  rw [h1, h2, hF2_0]
  dsimp [F2]; ring

/-- **Antiderivative Reduction for Difference-Argument Double Integrals (`0 ≤ y ≤ x`)**:
collapses `∫ a in Icc 0 x, ∫ b in Icc 0 y, g (a + b) * h |(x - a) - (y - b)|` to five 1D
`intervalIntegral`s against `B t = ∫ w in 0..t, h w`. -/
theorem double_integral_sum_diff {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    let B : ℝ → ℝ := fun t => ∫ w in (0 : ℝ)..t, h w
    (∫ a in Icc (0 : ℝ) x, ∫ b in Icc (0 : ℝ) y, g (a + b) * h |(x - a) - (y - b)|) =
      (1 / 2 : ℝ) *
        ((∫ u in (0 : ℝ)..y, g u * B (x - y + u)) +
         (∫ u in y..(x + y), g u * B (x + y - u)) -
         (∫ u in (0 : ℝ)..(x - y), g u * B (x - y - u)) +
         (∫ t in (0 : ℝ)..y, g (x - y + t) * B t) +
         (∫ u in x..(x + y), g u * B (x + y - u))) := by
  intro B
  set q : ℝ := x - y
  have hq : 0 ≤ q := sub_nonneg.mpr hyx
  have hx_eq : x = q + y := by dsimp [q]; ring
  have hs_eq : x + y = q + 2 * y := by dsimp [q]; ring
  have hdB : ∀ t : ℝ, HasDerivAt B (h t) t := fun t => hasDerivAt_integral_right hh 0 t
  have hB_cont : Continuous B :=
    continuous_iff_continuousAt.mpr fun t => (hdB t).continuousAt
  have hB0 : B 0 = 0 := by simp [B]
  let Inner : ℝ → ℝ → ℝ := fun s a => ∫ b in (0 : ℝ)..s, g (a + b) * h |q + b - a|
  let Inner_s : ℝ → ℝ → ℝ := fun s a => g (a + s) * h |q + s - a|
  have hInner_d : ∀ s a : ℝ, HasDerivAt (fun s' => Inner s' a) (Inner_s s a) s := fun s a => by
    have hc : Continuous (fun b => g (a + b) * h |q + b - a|) := by fun_prop
    exact hasDerivAt_integral_right hc 0 s
  have hInner_cont : Continuous (Function.uncurry Inner) := by
    have heq : Function.uncurry Inner =
        fun p : ℝ × ℝ => p.1 * ∫ t in (0 : ℝ)..1, g (p.2 + p.1 * t) * h |q + p.1 * t - p.2| := by
      ext ⟨s, a⟩
      dsimp [Function.uncurry, Inner]
      exact intervalIntegral_scale_zero_one (fun b => g (a + b) * h |q + b - a|) s
    rw [heq]
    refine continuous_fst.mul (continuous_intervalIntegral_fixed ?_ 0 1)
    have : Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) => g (p.2 + p.1 * t) * h |q + p.1 * t - p.2|) =
        fun w : (ℝ × ℝ) × ℝ => g (w.1.2 + w.1.1 * w.2) * h |q + w.1.1 * w.2 - w.1.2| := rfl
    rw [this]; fun_prop
  let Φ : ℝ → ℝ := fun s => ∫ a in (0 : ℝ)..(q + s), Inner s a
  have hdΦ : ∀ s : ℝ, HasDerivAt Φ
      (Inner s (q + s) + ∫ a in (0 : ℝ)..(q + s), Inner_s s a) s := fun s => by
    have hp := hasDerivAt_intervalIntegral_param hInner_cont
      (by
        have : Function.uncurry Inner_s = fun p : ℝ × ℝ => g (p.2 + p.1) * h |q + p.1 - p.2| := rfl
        rw [this]; fun_prop)
      hInner_d (hasDerivAt_const s 0) ((hasDerivAt_id' s).const_add q)
    exact hasDerivAt_of_eq hp (fun _ => rfl) (by ring)
  let Ψ : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) *
      ((∫ u in (0 : ℝ)..s, g u * B (q + u)) +
       (∫ u in s..(q + 2 * s), g u * B (q + 2 * s - u)) -
       (∫ u in (0 : ℝ)..q, g u * B (q - u)) +
       (∫ t in (0 : ℝ)..s, g (q + t) * B t) +
       (∫ u in (q + s)..(q + 2 * s), g u * B (q + 2 * s - u)))
  have hdΨ : ∀ s : ℝ, HasDerivAt Ψ
      ((∫ u in s..(q + 2 * s), g u * h (q + 2 * s - u)) +
       (∫ u in (q + s)..(q + 2 * s), g u * h (q + 2 * s - u))) s := by
    intro s
    have d1 : HasDerivAt (fun s' => ∫ u in (0 : ℝ)..s', g u * B (q + u)) (g s * B (q + s)) s :=
      hasDerivAt_integral_right (by fun_prop) 0 s
    have d2 : HasDerivAt (fun s' => ∫ u in s'..(q + 2 * s'), g u * B (q + 2 * s' - u))
        (g (q + 2 * s) * B 0 * 2 - g s * B (q + s) * 1 +
          ∫ u in s..(q + 2 * s), 2 * g u * h (q + 2 * s - u)) s := by
      have hp := hasDerivAt_intervalIntegral_param
        (F := fun s' u => g u * B (q + 2 * s' - u))
        (F_y := fun s' u => 2 * g u * h (q + 2 * s' - u))
        (by fun_prop) (by fun_prop)
        (fun s' u => by
          have hc := (hdB (q + 2 * s' - u)).comp s'
            (((hasDerivAt_id' s').const_mul 2 |>.const_add q).sub_const u)
          exact hasDerivAt_of_eq (hc.const_mul (g u)) (fun _ => rfl) (by ring))
        (hasDerivAt_id' s) ((hasDerivAt_id' s).const_mul 2 |>.const_add q)
      exact hasDerivAt_of_eq hp (fun _ => rfl) (by rw [sub_self]; congr 2 <;> ring)
    have d3 : HasDerivAt (fun _ : ℝ => ∫ u in (0 : ℝ)..q, g u * B (q - u)) 0 s :=
      hasDerivAt_const s _
    have d4 : HasDerivAt (fun s' => ∫ t in (0 : ℝ)..s', g (q + t) * B t) (g (q + s) * B s) s :=
      hasDerivAt_integral_right (by fun_prop) 0 s
    have d5 : HasDerivAt (fun s' => ∫ u in (q + s')..(q + 2 * s'), g u * B (q + 2 * s' - u))
        (g (q + 2 * s) * B 0 * 2 - g (q + s) * B s * 1 +
          ∫ u in (q + s)..(q + 2 * s), 2 * g u * h (q + 2 * s - u)) s := by
      have hp := hasDerivAt_intervalIntegral_param
        (F := fun s' u => g u * B (q + 2 * s' - u))
        (F_y := fun s' u => 2 * g u * h (q + 2 * s' - u))
        (by fun_prop) (by fun_prop)
        (fun s' u => by
          have hc := (hdB (q + 2 * s' - u)).comp s'
            (((hasDerivAt_id' s').const_mul 2 |>.const_add q).sub_const u)
          exact hasDerivAt_of_eq (hc.const_mul (g u)) (fun _ => rfl) (by ring))
        ((hasDerivAt_id' s).const_add q) ((hasDerivAt_id' s).const_mul 2 |>.const_add q)
      exact hasDerivAt_of_eq hp (fun _ => rfl) (by rw [sub_self]; congr 2 <;> ring)
    have hcomb := ((((d1.add d2).sub d3).add d4).add d5).const_mul (1 / 2 : ℝ)
    refine hasDerivAt_of_eq hcomb (fun _ => rfl) ?_
    rw [hB0]
    have hm1 : (∫ u in s..(q + 2 * s), 2 * g u * h (q + 2 * s - u)) =
        2 * ∫ u in s..(q + 2 * s), g u * h (q + 2 * s - u) := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul 2 _
    have hm2 : (∫ u in (q + s)..(q + 2 * s), 2 * g u * h (q + 2 * s - u)) =
        2 * ∫ u in (q + s)..(q + 2 * s), g u * h (q + 2 * s - u) := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul 2 _
    rw [hm1, hm2]; ring
  have hdiff0 : Φ 0 - Ψ 0 = 0 := by
    dsimp [Φ, Ψ, Inner]
    simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero, add_zero, mul_zero, zero_add]
    ring
  have hcont_diff : ContinuousOn (fun s => Φ s - Ψ s) (Icc 0 y) :=
    ((continuous_iff_continuousAt.mpr fun s => (hdΦ s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s => (hdΨ s).continuousAt)).continuousOn
  have hderiv_diff : ∀ s ∈ Ioo 0 y, HasDerivAt (fun s' => Φ s' - Ψ s') 0 s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hqs0 : 0 ≤ q + s := by linarith
    have heq1 : Inner s (q + s) = ∫ u in (q + s)..(q + 2 * s), g u * h (q + 2 * s - u) := by
      dsimp [Inner]
      have hcongr : (∫ b in (0 : ℝ)..s, g (q + s + b) * h |q + b - (q + s)|) =
          ∫ b in (0 : ℝ)..s, g (q + s + b) * h (s - b) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [uIcc_of_le hs0] at hb
        have : q + b - (q + s) = -(s - b) := by ring
        rw [this, abs_neg, abs_of_nonneg (by linarith [hb.2])]
      rw [hcongr]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun u => g u * h (q + 2 * s - u)) (q + s) (a := 0) (b := s)
      rw [add_zero, show q + s + s = q + 2 * s by ring] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun b _ => ?_
      have : q + 2 * s - (q + s + b) = s - b := by ring
      rw [this]
    have heq2 : (∫ a in (0 : ℝ)..(q + s), Inner_s s a) =
        ∫ u in s..(q + 2 * s), g u * h (q + 2 * s - u) := by
      dsimp [Inner_s]
      have hcongr : (∫ a in (0 : ℝ)..(q + s), g (a + s) * h |q + s - a|) =
          ∫ a in (0 : ℝ)..(q + s), g (a + s) * h (q + s - a) := by
        refine intervalIntegral.integral_congr fun a ha => ?_
        rw [uIcc_of_le hqs0] at ha
        rw [abs_of_nonneg (by linarith [ha.2])]
      rw [hcongr]
      have hsh : (∫ a in (0 : ℝ)..(q + s), g (a + s) * h (q + 2 * s - (a + s))) =
          ∫ u in (0 + s)..(q + s + s), g u * h (q + 2 * s - u) :=
        intervalIntegral.integral_comp_add_right (fun u => g u * h (q + 2 * s - u)) s (a := 0) (b := q + s)
      rw [zero_add, show q + s + s = q + 2 * s by ring] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun a _ => ?_
      have : q + 2 * s - (a + s) = q + s - a := by ring
      rw [this]
    have hd := (hdΦ s).sub (hdΨ s)
    rw [heq1, heq2] at hd
    exact hasDerivAt_of_eq hd (fun _ => rfl) (by ring)
  have hzero := eq_of_hasDerivAt_zero_on_Icc (fun s => Φ s - Ψ s) y hy hcont_diff hdiff0 hderiv_diff
  have hΦΨ : Φ y = Ψ y := sub_eq_zero.mp hzero
  have hLHS : (∫ a in Icc (0 : ℝ) x, ∫ b in Icc (0 : ℝ) y, g (a + b) * h |(x - a) - (y - b)|) = Φ y := by
    rw [setIntegral_Icc_eq_intervalIntegral (by linarith : 0 ≤ x), hx_eq]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [setIntegral_Icc_eq_intervalIntegral hy]
    dsimp [Inner]
    refine intervalIntegral.integral_congr fun b _ => ?_
    have : q + y - a - (y - b) = q + b - a := by ring
    rw [this]
  rw [hLHS, hΦΨ]
  dsimp [Ψ]
  rw [← hx_eq, ← hs_eq]

/-! ## Section 3: Line 1, Line 2, Line 3, and Line 4 Exact 1D Reductions on `0 ≤ y ≤ x` -/

/-- Exact 1D reduction of `probe2Line1R b e ep x y` on `0 ≤ y ≤ x`. -/
theorem probe2Line1R_eq_1d {b e ep : ℝ → ℝ} (hb : Continuous b) (he : Continuous e) (hep : Continuous ep)
    {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    let B : ℝ → ℝ := fun t => ∫ w in (0 : ℝ)..t, b w
    let q := x - y
    let s := x + y
    probe2Line1R b e ep x y =
      (1 / 2 : ℝ) * ((∫ a in (0 : ℝ)..q, e a * b (q - a)) +
        (∫ t in (0 : ℝ)..y, e (q + t) * b t) +
        (∫ a in (0 : ℝ)..x, e a * b (s - a))) +
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..y, e t * b (q + t)) +
        (∫ t in (0 : ℝ)..y, e t * b (s - t))) +
      (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..s, (s - u) * (ep u * b (s - u))) -
        (∫ u in (0 : ℝ)..x, (x - u) * (ep u * b (s - u))) -
        (∫ u in (0 : ℝ)..y, (y - u) * (ep u * b (s - u)))) +
      (1 / 4 : ℝ) * ((∫ u in (0 : ℝ)..y, ep u * B (q + u)) +
        (∫ u in y..s, ep u * B (s - u)) -
        (∫ u in (0 : ℝ)..q, ep u * B (q - u)) +
        (∫ t in (0 : ℝ)..y, ep (q + t) * B t) +
        (∫ u in x..s, ep u * B (s - u))) := by
  intro B q s
  have hx : 0 ≤ x := le_trans hy hyx
  have hq : 0 ≤ q := sub_nonneg.mpr hyx
  unfold probe2Line1R
  have hc1x : conv1DxR e (probe1KernelR b) x y =
      (1 / 2 : ℝ) * ((∫ a in (0 : ℝ)..q, e a * b (q - a)) +
        (∫ t in (0 : ℝ)..y, e (q + t) * b t) +
        (∫ a in (0 : ℝ)..x, e a * b (s - a))) := by
    unfold conv1DxR probe1KernelR
    have hite : (∫ a : ℝ, (if 0 ≤ a then e a else 0) *
        (if 0 ≤ x - a ∧ 0 ≤ y then (1 / 2 : ℝ) * b |x - a - y| + (1 / 2 : ℝ) * b (x - a + y) else 0)) =
        ∫ a in Icc (0 : ℝ) x, ((1 / 2 : ℝ) * (e a * b |q - a|) + (1 / 2 : ℝ) * (e a * b (s - a))) := by
      rw [← integral_ite_Icc']
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      dsimp only
      by_cases ha : 0 ≤ a ∧ a ≤ x
      · have hxa : 0 ≤ x - a := by linarith [ha.2]
        rw [ite_pos' ha.1, ite_pos' ⟨hxa, hy⟩, ite_pos' ha]
        dsimp [q, s]; ring_nf
      · rw [ite_neg' ha]
        by_cases ha0 : 0 ≤ a
        · have hxa : ¬(0 ≤ x - a ∧ 0 ≤ y) := fun h => ha ⟨ha0, by linarith [h.1]⟩
          rw [ite_neg' hxa, mul_zero]
        · rw [ite_neg' ha0, zero_mul]
    rw [hite, setIntegral_Icc_eq_intervalIntegral hx]
    have hi1 : Continuous (fun a => e a * b |q - a|) := by fun_prop
    have hi2 : Continuous (fun a => e a * b (s - a)) := by fun_prop
    rw [intervalIntegral.integral_add
      ((hi1.const_mul _).intervalIntegrable 0 x) ((hi2.const_mul _).intervalIntegrable 0 x),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi1.intervalIntegrable 0 q) (hi1.intervalIntegrable q x)]
    have hp1 : (∫ a in (0 : ℝ)..q, e a * b |q - a|) = ∫ a in (0 : ℝ)..q, e a * b (q - a) := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [uIcc_of_le hq] at ha; rw [abs_of_nonneg (by linarith [ha.2])]
    have hp2 : (∫ a in q..x, e a * b |q - a|) = ∫ t in (0 : ℝ)..y, e (q + t) * b t := by
      have hsh := intervalIntegral.integral_comp_add_left (fun a => e a * b |q - a|) q (a := 0) (b := y)
      rw [add_zero, show q + y = x by dsimp [q]; ring] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hy] at ht
      have : q - (q + t) = -t := by ring
      rw [this, abs_neg, abs_of_nonneg ht.1]
    rw [hp1, hp2]; ring
  have hc1y : conv1DyR e (probe1KernelR b) x y =
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..y, e t * b (q + t)) +
        (∫ t in (0 : ℝ)..y, e t * b (s - t))) := by
    unfold conv1DyR probe1KernelR
    have hite : (∫ t : ℝ, (if 0 ≤ t then e t else 0) *
        (if 0 ≤ x ∧ 0 ≤ y - t then (1 / 2 : ℝ) * b |x - (y - t)| + (1 / 2 : ℝ) * b (x + (y - t)) else 0)) =
        ∫ t in Icc (0 : ℝ) y, ((1 / 2 : ℝ) * (e t * b (q + t)) + (1 / 2 : ℝ) * (e t * b (s - t))) := by
      rw [← integral_ite_Icc']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : 0 ≤ t ∧ t ≤ y
      · have hyt : 0 ≤ y - t := by linarith [ht.2]
        have hpos : 0 ≤ x - (y - t) := by linarith [ht.1, hyx]
        rw [ite_pos' ht.1, ite_pos' ⟨hx, hyt⟩, ite_pos' ht, abs_of_nonneg hpos]
        dsimp [q, s]; ring_nf
      · rw [ite_neg' ht]
        by_cases ht0 : 0 ≤ t
        · have hyt : ¬(0 ≤ x ∧ 0 ≤ y - t) := fun h => ht ⟨ht0, by linarith [h.2]⟩
          rw [ite_neg' hyt, mul_zero]
        · rw [ite_neg' ht0, zero_mul]
    rw [hite, setIntegral_Icc_eq_intervalIntegral hy]
    have hi1 : Continuous (fun t => e t * b (q + t)) := by fun_prop
    have hi2 : Continuous (fun t => e t * b (s - t)) := by fun_prop
    rw [intervalIntegral.integral_add
      ((hi1.const_mul _).intervalIntegrable 0 y) ((hi2.const_mul _).intervalIntegrable 0 y),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hc2d : conv2DR (sumArg2DR ep) (probe1KernelR b) x y =
      (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..s, (s - u) * (ep u * b (s - u))) -
        (∫ u in (0 : ℝ)..x, (x - u) * (ep u * b (s - u))) -
        (∫ u in (0 : ℝ)..y, (y - u) * (ep u * b (s - u)))) +
      (1 / 4 : ℝ) * ((∫ u in (0 : ℝ)..y, ep u * B (q + u)) +
        (∫ u in y..s, ep u * B (s - u)) -
        (∫ u in (0 : ℝ)..q, ep u * B (q - u)) +
        (∫ t in (0 : ℝ)..y, ep (q + t) * B t) +
        (∫ u in x..s, ep u * B (s - u))) := by
    unfold conv2DR sumArg2DR probe1KernelR
    have hite : (∫ a : ℝ, ∫ b0 : ℝ,
        (if 0 ≤ a ∧ 0 ≤ b0 then ep (a + b0) else 0) *
          (if 0 ≤ x - a ∧ 0 ≤ y - b0 then
            (1 / 2 : ℝ) * b |(x - a) - (y - b0)| + (1 / 2 : ℝ) * b ((x - a) + (y - b0)) else 0)) =
        (1 / 2 : ℝ) * (∫ a in Icc (0 : ℝ) x, ∫ b0 in Icc (0 : ℝ) y, ep (a + b0) * b |(x - a) - (y - b0)|) +
        (1 / 2 : ℝ) * (∫ a in Icc (0 : ℝ) x, ∫ b0 in Icc (0 : ℝ) y, (fun u => ep u * b (s - u)) (a + b0)) := by
      have houter : (∫ a : ℝ, ∫ b0 : ℝ,
          (if 0 ≤ a ∧ 0 ≤ b0 then ep (a + b0) else 0) *
            (if 0 ≤ x - a ∧ 0 ≤ y - b0 then
              (1 / 2 : ℝ) * b |(x - a) - (y - b0)| + (1 / 2 : ℝ) * b ((x - a) + (y - b0)) else 0)) =
          ∫ a in Icc (0 : ℝ) x, ∫ b0 in Icc (0 : ℝ) y,
            ((1 / 2 : ℝ) * (ep (a + b0) * b |(x - a) - (y - b0)|) +
             (1 / 2 : ℝ) * (ep (a + b0) * b (s - (a + b0)))) := by
        rw [← integral_ite_Icc']
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        dsimp only
        by_cases ha : 0 ≤ a ∧ a ≤ x
        · rw [ite_pos' ha, ← integral_ite_Icc']
          refine integral_congr_ae (Filter.Eventually.of_forall fun b0 => ?_)
          dsimp only
          by_cases hb0 : 0 ≤ b0 ∧ b0 ≤ y
          · have hxa : 0 ≤ x - a := by linarith [ha.2]
            have hyb : 0 ≤ y - b0 := by linarith [hb0.2]
            rw [ite_pos' ⟨ha.1, hb0.1⟩, ite_pos' ⟨hxa, hyb⟩, ite_pos' hb0]
            have : x - a + (y - b0) = s - (a + b0) := by dsimp [s]; ring
            rw [this]; ring
          · rw [ite_neg' hb0]
            by_cases hb00 : 0 ≤ b0
            · have hyb : ¬(0 ≤ x - a ∧ 0 ≤ y - b0) := fun h => hb0 ⟨hb00, by linarith [h.2]⟩
              rw [ite_neg' hyb, mul_zero]
            · have hab0 : ¬(0 ≤ a ∧ 0 ≤ b0) := fun h => hb00 h.2
              rw [ite_neg' hab0, zero_mul]
        · rw [ite_neg' ha]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b0 => ?_)
          dsimp only [Pi.zero_apply]
          by_cases ha0 : 0 ≤ a
          · have hxa : ¬(0 ≤ x - a ∧ 0 ≤ y - b0) := fun h => ha ⟨ha0, by linarith [h.1]⟩
            rw [ite_neg' hxa, mul_zero]
          · have hab0 : ¬(0 ≤ a ∧ 0 ≤ b0) := fun h => ha0 h.1
            rw [ite_neg' hab0, zero_mul]
      rw [houter]
      have hinner_add : ∀ a : ℝ,
          (∫ b0 in Icc (0 : ℝ) y,
            ((1 / 2 : ℝ) * (ep (a + b0) * b |(x - a) - (y - b0)|) +
             (1 / 2 : ℝ) * (ep (a + b0) * b (s - (a + b0))))) =
          (1 / 2 : ℝ) * (∫ b0 in Icc (0 : ℝ) y, ep (a + b0) * b |(x - a) - (y - b0)|) +
          (1 / 2 : ℝ) * (∫ b0 in Icc (0 : ℝ) y, ep (a + b0) * b (s - (a + b0))) := by
        intro a
        have j1 : IntegrableOn (fun b0 => (1 / 2 : ℝ) * (ep (a + b0) * b |(x - a) - (y - b0)|)) (Icc 0 y) :=
          Continuous.integrableOn_Icc (by fun_prop)
        have j2 : IntegrableOn (fun b0 => (1 / 2 : ℝ) * (ep (a + b0) * b (s - (a + b0)))) (Icc 0 y) :=
          Continuous.integrableOn_Icc (by fun_prop)
        rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
      simp_rw [hinner_add]
      have k1 : IntegrableOn (fun a => (1 / 2 : ℝ) * ∫ b0 in Icc (0 : ℝ) y, ep (a + b0) * b |(x - a) - (y - b0)|) (Icc 0 x) := by
        simp_rw [setIntegral_Icc_eq_intervalIntegral hy]
        refine (continuous_const.mul (continuous_intervalIntegral_fixed ?_ 0 y)).integrableOn_Icc
        have : Function.uncurry (fun a b0 : ℝ => ep (a + b0) * b |(x - a) - (y - b0)|) =
          fun p : ℝ × ℝ => ep (p.1 + p.2) * b |(x - p.1) - (y - p.2)| := rfl
        rw [this]; fun_prop
      have k2 : IntegrableOn (fun a => (1 / 2 : ℝ) * ∫ b0 in Icc (0 : ℝ) y, ep (a + b0) * b (s - (a + b0))) (Icc 0 x) := by
        simp_rw [setIntegral_Icc_eq_intervalIntegral hy]
        refine (continuous_const.mul (continuous_intervalIntegral_fixed ?_ 0 y)).integrableOn_Icc
        have : Function.uncurry (fun a b0 : ℝ => ep (a + b0) * b (s - (a + b0))) =
          fun p : ℝ × ℝ => ep (p.1 + p.2) * b (s - (p.1 + p.2)) := rfl
        rw [this]; fun_prop
      rw [integral_add k1 k2, integral_const_mul, integral_const_mul]
    rw [hite,
      double_integral_sum_diff hep hb hy hyx,
      double_integral_sum_arg (by fun_prop : Continuous fun u => ep u * b (s - u)) hx hy]
    dsimp [B, q, s]; ring
  rw [hc1x, hc1y, hc2d]; ring

private lemma corr1DR_shift_eq_interval (u v : ℝ → ℝ) (r q : ℝ) (hq : 0 ≤ q) :
    conv1DR (shift1DR u r) (shift1DR v r) q = ∫ a in (0 : ℝ)..q, u (r + a) * v (r + q - a) := by
  unfold conv1DR shift1DR
  rw [← setIntegral_Icc_eq_intervalIntegral hq, ← integral_ite_Icc']
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  by_cases ha : 0 ≤ a ∧ a ≤ q
  · have hqa : 0 ≤ q - a := by linarith [ha.2]
    rw [ite_pos' ha.1, ite_pos' hqa, ite_pos' ha]; ring_nf
  · rw [ite_neg' ha]
    by_cases h1 : 0 ≤ a
    · have hqa : ¬(0 ≤ q - a) := fun h => ha ⟨h1, by linarith⟩
      rw [ite_neg' hqa, mul_zero]
    · rw [ite_neg' h1, zero_mul]

private lemma corr1DxR_shift_eq_interval (u v : ℝ → ℝ) (r q1 q2 : ℝ) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    conv1DxR (shift1DR u r) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ a in (0 : ℝ)..q1, u (r + a) * v (r + q1 + q2 - a) := by
  unfold conv1DxR shift1DR sumArg2DR
  rw [← setIntegral_Icc_eq_intervalIntegral hq1, ← integral_ite_Icc']
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  by_cases ha : 0 ≤ a ∧ a ≤ q1
  · have hqa : 0 ≤ q1 - a := by linarith [ha.2]
    rw [ite_pos' ha.1, ite_pos' ⟨hqa, hq2⟩, ite_pos' ha]; ring_nf
  · rw [ite_neg' ha]
    by_cases h1 : 0 ≤ a
    · have hqa : ¬(0 ≤ q1 - a ∧ 0 ≤ q2) := fun h => ha ⟨h1, by linarith [h.1]⟩
      rw [ite_neg' hqa, mul_zero]
    · rw [ite_neg' h1, zero_mul]

private lemma corr1DyR_shift_eq_interval (u v : ℝ → ℝ) (r q1 q2 : ℝ) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    conv1DyR (shift1DR u r) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ b in (0 : ℝ)..q2, u (r + b) * v (r + q1 + q2 - b) := by
  unfold conv1DyR shift1DR sumArg2DR
  rw [← setIntegral_Icc_eq_intervalIntegral hq2, ← integral_ite_Icc']
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  dsimp only
  by_cases hb : 0 ≤ b ∧ b ≤ q2
  · have hqb : 0 ≤ q2 - b := by linarith [hb.2]
    rw [ite_pos' hb.1, ite_pos' ⟨hq1, hqb⟩, ite_pos' hb]; ring_nf
  · rw [ite_neg' hb]
    by_cases h1 : 0 ≤ b
    · have hqb : ¬(0 ≤ q1 ∧ 0 ≤ q2 - b) := fun h => hb ⟨h1, by linarith [h.2]⟩
      rw [ite_neg' hqb, mul_zero]
    · rw [ite_neg' h1, zero_mul]

private lemma corr2DR_shift_eq_Icc (u v : ℝ → ℝ) (r q1 q2 : ℝ) :
    conv2DR (sumArg2DR (shift1DR u r)) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ a in Icc (0 : ℝ) q1, ∫ b in Icc (0 : ℝ) q2,
        (fun w => u (r + w) * v (r + q1 + q2 - w)) (a + b) := by
  unfold conv2DR shift1DR sumArg2DR
  rw [← integral_ite_Icc']
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  by_cases ha : 0 ≤ a ∧ a ≤ q1
  · rw [ite_pos' ha, ← integral_ite_Icc']
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    by_cases hb : 0 ≤ b ∧ b ≤ q2
    · have hqa : 0 ≤ q1 - a := by linarith [ha.2]
      have hqb : 0 ≤ q2 - b := by linarith [hb.2]
      rw [ite_pos' ⟨ha.1, hb.1⟩, ite_pos' ⟨hqa, hqb⟩, ite_pos' hb]; ring_nf
    · rw [ite_neg' hb]
      by_cases hb1 : 0 ≤ b
      · have hqb : ¬(0 ≤ q1 - a ∧ 0 ≤ q2 - b) := fun h => hb ⟨hb1, by linarith [h.2]⟩
        rw [ite_neg' hqb, mul_zero]
      · have hab : ¬(0 ≤ a ∧ 0 ≤ b) := fun h => hb1 h.2
        rw [ite_neg' hab, zero_mul]
  · rw [ite_neg' ha]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only [Pi.zero_apply]
    by_cases h1 : 0 ≤ a
    · have hqa : ¬(0 ≤ q1 - a ∧ 0 ≤ q2 - b) := fun h => ha ⟨h1, by linarith [h.1]⟩
      rw [ite_neg' hqa, mul_zero]
    · have hab : ¬(0 ≤ a ∧ 0 ≤ b) := fun h => h1 h.1
      rw [ite_neg' hab, zero_mul]

/-- Diagonal `z`-integral reduction for tail correlations (`z < r` on `r ∈ (0, cMax]`, `0 ≤ y ≤ x`). -/
theorem int_corrTail_eq_1d {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    {cMax x y : ℝ} (hcMax : 0 ≤ cMax) (hy : 0 ≤ y) (hyx : y ≤ x) :
    let ym := min y cMax
    (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        (∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0)
      else 0) =
    (∫ w in (0 : ℝ)..(cMax - ym), ym * H (w + x) (w + y)) +
    (∫ w in (cMax - ym)..cMax, (cMax - w) * H (w + x) (w + y)) := by
  intro ym
  have hym0 : 0 ≤ ym := le_min hy hcMax
  have hym_c : ym ≤ cMax := min_le_right y cMax
  have houter :
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          (∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0)
        else 0) =
      ∫ z in Icc (0 : ℝ) y,
        (∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0) := by
    rw [← integral_ite_Icc']
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hiff : (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) ↔ (0 ≤ z ∧ z ≤ y) := by
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩
    by_cases h : 0 ≤ z ∧ z ≤ y
    · rw [ite_pos' (hiff.mpr h), ite_pos' h]
    · rw [ite_neg' (mt hiff.mp h), ite_neg' h]
  have hinner : ∀ z : ℝ, 0 ≤ z →
      (∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0) =
      ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z)) := by
    intro z hz0
    rw [intervalIntegral.integral_of_le (min_le_right z cMax),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hrc : r ≤ cMax
    · by_cases hzr : z < r
      · have hr0 : 0 < r := lt_of_le_of_lt hz0 hzr
        have hm : min z cMax < r := lt_of_le_of_lt (min_le_left z cMax) hzr
        simp [Set.indicator, Set.mem_Ioc, hr0, hrc, hzr, hm]
      · have hnot : ¬(min z cMax < r) := by
          intro h
          rcases min_cases z cMax with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1] at h; exact hzr h
          · rw [h1] at h; linarith
        simp [Set.indicator, Set.mem_Ioc, hrc, hzr, hnot]
    · simp [Set.indicator, Set.mem_Ioc, hrc]
  rw [houter, setIntegral_Icc_eq_intervalIntegral hy]
  have hcongr : (∫ z in (0 : ℝ)..y, ∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0) =
      ∫ z in (0 : ℝ)..y, ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z)) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hy] at hz; exact hinner z hz.1
  rw [hcongr]
  have hcont_fn : Continuous (fun z : ℝ => ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z))) := by
    have heq : (fun z : ℝ => ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z))) =
        fun z : ℝ => (cMax - min z cMax) *
          ∫ t in (0 : ℝ)..1, H ((min z cMax + (cMax - min z cMax) * t) + (x - z))
            ((min z cMax + (cMax - min z cMax) * t) + (y - z)) := by
      ext z
      exact intervalIntegral_scale_add (fun r => H (r + (x - z)) (r + (y - z))) (min z cMax) cMax
    rw [heq]
    refine (continuous_const.sub (continuous_id.min continuous_const)).mul
      (continuous_intervalIntegral_fixed ?_ 0 1)
    exact hH.comp (show Continuous (fun p : ℝ × ℝ =>
      ((min p.1 cMax + (cMax - min p.1 cMax) * p.2) + (x - p.1),
       (min p.1 cMax + (cMax - min p.1 cMax) * p.2) + (y - p.1))) by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_fn.intervalIntegrable 0 ym) (hcont_fn.intervalIntegrable ym y)]
  have htail_zero : (∫ z in ym..y, ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z))) = 0 := by
    by_cases hcy : cMax ≤ y
    · have hym_eq : ym = cMax := min_eq_right hcy
      rw [hym_eq]
      calc (∫ z in cMax..y, ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z)))
          = ∫ _ in cMax..y, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun z hz => ?_
            rw [uIcc_of_le hcy] at hz
            rw [min_eq_right hz.1, intervalIntegral.integral_same]
        _ = 0 := intervalIntegral.integral_zero
    · have hym_eq : ym = y := min_eq_left (le_of_not_ge hcy)
      rw [hym_eq, intervalIntegral.integral_same]
  rw [htail_zero, add_zero]
  have hhead_sh : (∫ z in (0 : ℝ)..ym, ∫ r in (min z cMax)..cMax, H (r + (x - z)) (r + (y - z))) =
      ∫ z in (0 : ℝ)..ym, ∫ w in (0 : ℝ)..(cMax - z), H (w + x) (w + y) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hym0] at hz
    have hzc : z ≤ cMax := le_trans hz.2 hym_c
    rw [min_eq_left hzc]
    have hsh : (∫ w in (0 : ℝ)..(cMax - z), H (w + z + (x - z)) (w + z + (y - z))) =
        ∫ r in (0 + z)..(cMax - z + z), H (r + (x - z)) (r + (y - z)) :=
      intervalIntegral.integral_comp_add_right (fun r => H (r + (x - z)) (r + (y - z))) z (a := 0) (b := cMax - z)
    rw [zero_add, sub_add_cancel] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun w _ => ?_
    have h1 : w + z + (x - z) = w + x := by ring
    have h2 : w + z + (y - z) = w + y := by ring
    rw [h1, h2]
  rw [hhead_sh]
  let g : ℝ → ℝ := fun w => H (w + x) (w + y)
  have hg : Continuous g := hH.comp (show Continuous (fun w : ℝ => (w + x, w + y)) by fun_prop)
  let G : ℝ → ℝ := fun z => ∫ w in (0 : ℝ)..(cMax - z), g w
  have hdG : ∀ z : ℝ, HasDerivAt G (-g (cMax - z)) z := fun z => by
    have hp := hasDerivAt_intervalIntegral_param
      (F := fun _ w => g w) (F_y := fun _ _ => 0)
      (hg.comp continuous_snd) continuous_const (fun s w => hasDerivAt_const s (g w))
      (hasDerivAt_const z 0) ((hasDerivAt_const z cMax).sub (hasDerivAt_id' z))
    exact hasDerivAt_of_eq hp (fun _ => rfl) (by rw [intervalIntegral.integral_zero]; dsimp; ring)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z => (hdG z).continuousAt
  let Φ : ℝ → ℝ := fun s => ∫ z in (0 : ℝ)..s, G z
  have hdΦ : ∀ s : ℝ, HasDerivAt Φ (G s) s := fun s => hasDerivAt_integral_right hG_cont 0 s
  let Ψ : ℝ → ℝ := fun s =>
    (∫ w in (0 : ℝ)..(cMax - s), s * g w) + (∫ w in (cMax - s)..cMax, (cMax - w) * g w)
  have hdΨ : ∀ s : ℝ, HasDerivAt Ψ (G s) s := fun s => by
    have d1 := hasDerivAt_intervalIntegral_param
      (F := fun s' w => s' * g w) (F_y := fun _ w => g w)
      (continuous_fst.mul (hg.comp continuous_snd)) (hg.comp continuous_snd)
      (fun s' w => hasDerivAt_of_eq ((hasDerivAt_id' s').mul_const (g w)) (fun _ => rfl) (by ring))
      (hasDerivAt_const s 0) ((hasDerivAt_const s cMax).sub (hasDerivAt_id' s))
    have d2 := hasDerivAt_intervalIntegral_param
      (F := fun _ w => (cMax - w) * g w) (F_y := fun _ _ => 0)
      (((continuous_const.sub continuous_snd)).mul (hg.comp continuous_snd)) continuous_const
      (fun s' _ => hasDerivAt_const s' _)
      ((hasDerivAt_const s cMax).sub (hasDerivAt_id' s)) (hasDerivAt_const s cMax)
    refine hasDerivAt_of_eq (d1.add d2) (fun _ => rfl) ?_
    dsimp [G]
    rw [intervalIntegral.integral_zero]
    ring
  have hzero := eq_of_hasDerivAt_zero_on_Icc (fun s => Φ s - Ψ s) ym hym0
    (((continuous_iff_continuousAt.mpr fun s => (hdΦ s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s => (hdΨ s).continuousAt)).continuousOn)
    (by dsimp [Φ, Ψ]; simp)
    (fun s _ => hasDerivAt_of_eq ((hdΦ s).sub (hdΨ s)) (fun _ => rfl) (by ring))
  exact sub_eq_zero.mp hzero

/-- Diagonal `z`-integral reduction for `min r z` correlations (`0 ≤ y ≤ x`). -/
theorem int_corrMin_eq_1d {S : ℝ → ℝ → ℝ} (hS : Continuous (Function.uncurry S))
    {cMax x y : ℝ} (hcMax : 0 ≤ cMax) (hy : 0 ≤ y) (hyx : y ≤ x) :
    let ym := min y cMax
    let q := x - y
    (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        (∫ r in Ioc (0 : ℝ) cMax, min r z * S (r + (x - z)) (r + (y - z)))
      else 0) =
    (1 / 2 : ℝ) *
      ((∫ t in (0 : ℝ)..ym, t ^ 2 * S (q + t) t) +
       (∫ t in ym..y, cMax ^ 2 * S (q + t) t) +
       (∫ w in (0 : ℝ)..(cMax - ym), ym ^ 2 * S (w + x) (w + y)) +
       (∫ w in (cMax - ym)..cMax, (cMax - w) ^ 2 * S (w + x) (w + y))) := by
  intro ym q
  have hym0 : 0 ≤ ym := le_min hy hcMax
  have hym_y : ym ≤ y := min_le_left y cMax
  have houter :
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          (∫ r in Ioc (0 : ℝ) cMax, min r z * S (r + (x - z)) (r + (y - z)))
        else 0) =
      ∫ z in (0 : ℝ)..y, ∫ r in (0 : ℝ)..cMax, min r z * S (r + (x - z)) (r + (y - z)) := by
    rw [← setIntegral_Icc_eq_intervalIntegral hy, ← integral_ite_Icc']
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hiff : (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) ↔ (0 ≤ z ∧ z ≤ y) := by
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩
    by_cases h : 0 ≤ z ∧ z ≤ y
    · rw [ite_pos' (hiff.mpr h), ite_pos' h, setIntegral_Ioc_eq_intervalIntegral hcMax]
    · rw [ite_neg' (mt hiff.mp h), ite_neg' h]
  rw [houter]
  let K : ℝ → ℝ → ℝ := fun c z => ∫ r in (0 : ℝ)..c, min r z * S (r + (x - z)) (r + (y - z))
  let K_c : ℝ → ℝ → ℝ := fun c z => min c z * S (c + (x - z)) (c + (y - z))
  have hK_d : ∀ c z : ℝ, HasDerivAt (fun c' => K c' z) (K_c c z) c := fun c z => by
    have hc : Continuous (fun r => min r z * S (r + (x - z)) (r + (y - z))) :=
      (continuous_id.min continuous_const).mul
        (hS.comp (show Continuous (fun r : ℝ => (r + (x - z), r + (y - z))) by fun_prop))
    exact hasDerivAt_integral_right hc 0 c
  have hK_cont : Continuous (Function.uncurry K) := by
    have heq : Function.uncurry K = fun p : ℝ × ℝ =>
        p.1 * ∫ t in (0 : ℝ)..1, min (p.1 * t) p.2 * S (p.1 * t + (x - p.2)) (p.1 * t + (y - p.2)) := by
      ext ⟨c, z⟩; dsimp [Function.uncurry, K]
      exact intervalIntegral_scale_zero_one (fun r => min r z * S (r + (x - z)) (r + (y - z))) c
    rw [heq]
    refine continuous_fst.mul (continuous_intervalIntegral_fixed ?_ 0 1)
    exact ((continuous_fst.fst.mul continuous_snd).min continuous_fst.snd).mul
      (hS.comp (show Continuous (fun w : (ℝ × ℝ) × ℝ =>
        (w.1.1 * w.2 + (x - w.1.2), w.1.1 * w.2 + (y - w.1.2))) by fun_prop))
  have hKc_cont : Continuous (Function.uncurry K_c) :=
    (continuous_fst.min continuous_snd).mul
      (hS.comp (show Continuous (fun p : ℝ × ℝ => (p.1 + (x - p.2), p.1 + (y - p.2))) by fun_prop))
  let Φ : ℝ → ℝ := fun c => ∫ z in (0 : ℝ)..y, K c z
  have hdΦ : ∀ c : ℝ, HasDerivAt Φ (∫ z in (0 : ℝ)..y, K_c c z) c := fun c =>
    hasDerivAt_intervalIntegral_fixed hK_cont hKc_cont hK_d 0 y c
  let Ψ1 : ℝ → ℝ := fun c =>
    (1 / 2 : ℝ) *
      ((∫ t in (0 : ℝ)..c, t ^ 2 * S (q + t) t) +
       (∫ t in c..y, c ^ 2 * S (q + t) t) +
       (∫ w in (0 : ℝ)..c, (c - w) ^ 2 * S (w + x) (w + y)))
  have hdΨ1 : ∀ c : ℝ, HasDerivAt Ψ1
      ((∫ t in c..y, c * S (q + t) t) + (∫ w in (0 : ℝ)..c, (c - w) * S (w + x) (w + y))) c := by
    intro c
    have hc1 : Continuous (fun t => t ^ 2 * S (q + t) t) :=
      (continuous_id.pow 2).mul (hS.comp (show Continuous (fun t : ℝ => (q + t, t)) by fun_prop))
    have d1 : HasDerivAt (fun c' => ∫ t in (0 : ℝ)..c', t ^ 2 * S (q + t) t) (c ^ 2 * S (q + c) c) c :=
      hasDerivAt_integral_right hc1 0 c
    have d2 := hasDerivAt_intervalIntegral_param
      (F := fun c' t => c' ^ 2 * S (q + t) t) (F_y := fun c' t => 2 * c' * S (q + t) t)
      (by refine Continuous.mul (by fun_prop) (hS.comp (show Continuous (fun p : ℝ × ℝ => (q + p.2, p.2)) by fun_prop)))
      (by refine Continuous.mul (by fun_prop) (hS.comp (show Continuous (fun p : ℝ × ℝ => (q + p.2, p.2)) by fun_prop)))
      (fun c' t => hasDerivAt_of_eq (((hasDerivAt_id' c').pow 2).mul_const (S (q + t) t)) (fun _ => rfl) (by push_cast; ring))
      (hasDerivAt_id' c) (hasDerivAt_const c y)
    have d3 := hasDerivAt_intervalIntegral_param
      (F := fun c' w => (c' - w) ^ 2 * S (w + x) (w + y))
      (F_y := fun c' w => 2 * (c' - w) * S (w + x) (w + y))
      (by refine Continuous.mul (by fun_prop) (hS.comp (show Continuous (fun p : ℝ × ℝ => (p.2 + x, p.2 + y)) by fun_prop)))
      (by refine Continuous.mul (by fun_prop) (hS.comp (show Continuous (fun p : ℝ × ℝ => (p.2 + x, p.2 + y)) by fun_prop)))
      (fun c' w => hasDerivAt_of_eq ((((hasDerivAt_id' c').sub_const w).pow 2).mul_const (S (w + x) (w + y))) (fun _ => rfl) (by push_cast; ring))
      (hasDerivAt_const c 0) (hasDerivAt_id' c)
    have hcomb := ((d1.add d2).add d3).const_mul (1 / 2 : ℝ)
    refine hasDerivAt_of_eq hcomb (fun _ => rfl) ?_
    have hm1 : (∫ t in c..y, 2 * c * S (q + t) t) = 2 * ∫ t in c..y, c * S (q + t) t := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul 2 _
    have hm2 : (∫ w in (0 : ℝ)..c, 2 * (c - w) * S (w + x) (w + y)) =
        2 * ∫ w in (0 : ℝ)..c, (c - w) * S (w + x) (w + y) := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul 2 _
    rw [hm1, hm2]; ring
  have hΦ_ym : Φ ym = Ψ1 ym := by
    refine sub_eq_zero.mp (eq_of_hasDerivAt_zero_on_Icc (fun c => Φ c - Ψ1 c) ym hym0
      (((continuous_iff_continuousAt.mpr fun c => (hdΦ c).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun c => (hdΨ1 c).continuousAt)).continuousOn)
      (by dsimp [Φ, Ψ1, K]; simp)
      fun c hc => ?_)
    have hc0 : 0 ≤ c := hc.1.le
    have hcy : c ≤ y := le_trans hc.2.le hym_y
    have heq1 : (∫ w in (0 : ℝ)..c, (c - w) * S (w + x) (w + y)) =
        ∫ z in (0 : ℝ)..c, K_c c z := by
      have hsh : (∫ w in (0 : ℝ)..c, K_c c (c - w)) = ∫ z in (c - c)..(c - 0), K_c c z :=
        intervalIntegral.integral_comp_sub_left (fun z => K_c c z) c (a := 0) (b := c)
      rw [sub_self, sub_zero] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le hc0] at hw
      dsimp [K_c]
      have hmin : min c (c - w) = c - w := min_eq_right (by linarith [hw.1])
      have h1 : c + (x - (c - w)) = w + x := by ring
      have h2 : c + (y - (c - w)) = w + y := by ring
      rw [hmin, h1, h2]
    have heq2 : (∫ t in c..y, c * S (q + t) t) = ∫ z in c..y, K_c c z := by
      have hsh : (∫ t in c..y, K_c c (c + y - t)) = ∫ z in (c + y - y)..(c + y - c), K_c c z :=
        intervalIntegral.integral_comp_sub_left (fun z => K_c c z) (c + y) (a := c) (b := y)
      rw [show c + y - c = y by ring, show c + y - y = c by ring] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hcy] at ht
      dsimp [K_c]
      have hmin : min c (c + y - t) = c := min_eq_left (by linarith [ht.2])
      have h1 : c + (x - (c + y - t)) = q + t := by dsimp [q]; ring
      have h2 : c + (y - (c + y - t)) = t := by ring
      rw [hmin, h1, h2]
    have hKcz_cont : Continuous (K_c c) := hKc_cont.comp (continuous_const.prodMk continuous_id)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hKcz_cont.intervalIntegrable (μ := volume) 0 c) (hKcz_cont.intervalIntegrable (μ := volume) c y)
    have hd := (hdΦ c).sub (hdΨ1 c)
    rw [heq1, heq2, ← hsplit] at hd
    exact hasDerivAt_of_eq hd (fun _ => rfl) (by ring)
  by_cases hcy : cMax ≤ y
  · have hym_eq : ym = cMax := min_eq_right hcy
    have hΦ_eq : Φ cMax = Ψ1 cMax := by rwa [hym_eq] at hΦ_ym
    dsimp [Φ, K] at hΦ_eq
    rw [hΦ_eq]
    dsimp [Ψ1]
    rw [hym_eq, sub_self, intervalIntegral.integral_same]
    ring
  · have hyc : y ≤ cMax := le_of_not_ge hcy
    have hym_eq : ym = y := min_eq_left hyc
    have hΦ_y : Φ y = Ψ1 y := by rwa [hym_eq] at hΦ_ym
    let Ψ2 : ℝ → ℝ := fun δ =>
      (1 / 2 : ℝ) *
        ((∫ t in (0 : ℝ)..y, t ^ 2 * S (q + t) t) +
         (∫ w in (0 : ℝ)..δ, y ^ 2 * S (w + x) (w + y)) +
         (∫ w in δ..(y + δ), (y + δ - w) ^ 2 * S (w + x) (w + y)))
    have hdΨ2 : ∀ δ : ℝ, HasDerivAt Ψ2
        (∫ w in δ..(y + δ), (y + δ - w) * S (w + x) (w + y)) δ := by
      intro δ
      have d1 : HasDerivAt (fun _ : ℝ => ∫ t in (0 : ℝ)..y, t ^ 2 * S (q + t) t) 0 δ :=
        hasDerivAt_const δ _
      have hc2 : Continuous (fun w => y ^ 2 * S (w + x) (w + y)) :=
        continuous_const.mul (hS.comp (show Continuous (fun w : ℝ => (w + x, w + y)) by fun_prop))
      have d2 : HasDerivAt (fun δ' => ∫ w in (0 : ℝ)..δ', y ^ 2 * S (w + x) (w + y))
          (y ^ 2 * S (δ + x) (δ + y)) δ :=
        hasDerivAt_integral_right hc2 0 δ
      have d3 := hasDerivAt_intervalIntegral_param
        (F := fun δ' w => (y + δ' - w) ^ 2 * S (w + x) (w + y))
        (F_y := fun δ' w => 2 * (y + δ' - w) * S (w + x) (w + y))
        (by refine Continuous.mul (by fun_prop) (hS.comp (show Continuous (fun p : ℝ × ℝ => (p.2 + x, p.2 + y)) by fun_prop)))
        (by refine Continuous.mul (by fun_prop) (hS.comp (show Continuous (fun p : ℝ × ℝ => (p.2 + x, p.2 + y)) by fun_prop)))
        (fun δ' w => hasDerivAt_of_eq
          (((((hasDerivAt_id' δ').const_add y).sub_const w).pow 2).mul_const (S (w + x) (w + y)))
          (fun _ => rfl) (by push_cast; ring))
        (hasDerivAt_id' δ) ((hasDerivAt_id' δ).const_add y)
      have hcomb := ((d1.add d2).add d3).const_mul (1 / 2 : ℝ)
      refine hasDerivAt_of_eq hcomb (fun _ => rfl) ?_
      have hm : (∫ w in δ..(y + δ), 2 * (y + δ - w) * S (w + x) (w + y)) =
          2 * ∫ w in δ..(y + δ), (y + δ - w) * S (w + x) (w + y) := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul 2 _
      rw [hm]; ring
    have hdΦ_sh : ∀ δ : ℝ, HasDerivAt (fun δ' => Φ (y + δ'))
        (∫ z in (0 : ℝ)..y, K_c (y + δ) z) δ := fun δ =>
      hasDerivAt_of_eq ((hdΦ (y + δ)).comp δ ((hasDerivAt_id' δ).const_add y))
        (fun _ => rfl) (by ring)
    have hzero := eq_of_hasDerivAt_zero_on_Icc (fun δ' => Φ (y + δ') - Ψ2 δ') (cMax - y) (sub_nonneg.mpr hyc)
      (((continuous_iff_continuousAt.mpr fun δ => (hdΦ_sh δ).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun δ => (hdΨ2 δ).continuousAt)).continuousOn)
      (by
        have hΨ12 : Ψ2 0 = Ψ1 y := by dsimp [Ψ1, Ψ2]; simp
        rw [add_zero, hΨ12, hΦ_y, sub_self])
      (fun δ hδ => by
        have hδ0 : 0 ≤ δ := hδ.1.le
        have heq : (∫ w in δ..(y + δ), (y + δ - w) * S (w + x) (w + y)) =
            ∫ z in (0 : ℝ)..y, K_c (y + δ) z := by
          have hsh : (∫ w in δ..(y + δ), K_c (y + δ) (y + δ - w)) =
              ∫ z in (y + δ - (y + δ))..(y + δ - δ), K_c (y + δ) z :=
            intervalIntegral.integral_comp_sub_left (fun z => K_c (y + δ) z) (y + δ) (a := δ) (b := y + δ)
          rw [show y + δ - δ = y by ring, sub_self] at hsh
          rw [← hsh]
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [uIcc_of_le (by linarith : δ ≤ y + δ)] at hw
          dsimp [K_c]
          have hmin : min (y + δ) (y + δ - w) = y + δ - w := min_eq_right (by linarith [hw.1, hδ0])
          have h1 : y + δ + (x - (y + δ - w)) = w + x := by ring
          have h2 : y + δ + (y - (y + δ - w)) = w + y := by ring
          rw [hmin, h1, h2]
        have hd := (hdΦ_sh δ).sub (hdΨ2 δ)
        rw [heq] at hd
        exact hasDerivAt_of_eq hd (fun _ => rfl) (by ring))
    have hfin : Φ (y + (cMax - y)) = Ψ2 (cMax - y) := sub_eq_zero.mp hzero
    rw [add_sub_cancel] at hfin
    dsimp [Φ, K] at hfin
    rw [hfin]
    dsimp [Ψ2]
    rw [hym_eq, intervalIntegral.integral_same, add_sub_cancel]
    ring

/-- Exact 1D reduction of `probe2Line2R_trunc cMax bp ep x y` on `0 ≤ y ≤ x`. -/
theorem probe2Line2R_trunc_eq_1d {bp ep : ℝ → ℝ} (hbp : Continuous bp) (hep : Continuous ep)
    {cMax x y : ℝ} (hcMax : 0 ≤ cMax) (hy : 0 ≤ y) (hyx : y ≤ x) :
    let ym := min y cMax
    let q := x - y
    let S := fun u v : ℝ => bp u * ep v + ep u * bp v
    probe2Line2R_trunc cMax bp ep x y =
      -(1 / 4 : ℝ) *
        (((∫ r in (0 : ℝ)..ym, r * ∫ a in (0 : ℝ)..q, bp (r + a) * ep (r + q - a)) +
          (∫ r in ym..cMax, y * ∫ a in (0 : ℝ)..q, bp (r + a) * ep (r + q - a))) -
         (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..ym, t ^ 2 * S (q + t) t) +
           (∫ t in ym..y, cMax ^ 2 * S (q + t) t) +
           (∫ w in (0 : ℝ)..(cMax - ym), ym ^ 2 * S (w + x) (w + y)) +
           (∫ w in (cMax - ym)..cMax, (cMax - w) ^ 2 * S (w + x) (w + y)))) := by
  intro ym q S
  have hq : 0 ≤ q := sub_nonneg.mpr hyx
  have hym0 : 0 ≤ ym := le_min hy hcMax
  unfold probe2Line2R_trunc
  have hnot_yx : ¬(0 ≤ x ∧ 0 < y - x) := fun h => by linarith [h.2]
  have hy_xy : 0 ≤ y ∧ 0 ≤ x - y := ⟨hy, hq⟩
  rw [ite_pos' hy_xy, ite_neg' hnot_yx, add_zero]
  have hd1 : corrMinConv1DR cMax bp ep y q =
      (∫ r in (0 : ℝ)..ym, r * ∫ a in (0 : ℝ)..q, bp (r + a) * ep (r + q - a)) +
      (∫ r in ym..cMax, y * ∫ a in (0 : ℝ)..q, bp (r + a) * ep (r + q - a)) := by
    unfold corrMinConv1DR
    rw [setIntegral_Ioc_eq_intervalIntegral hcMax]
    simp_rw [corr1DR_shift_eq_interval bp ep _ q hq]
    have hcont : Continuous (fun r : ℝ => min r y * ∫ a in (0 : ℝ)..q, bp (r + a) * ep (r + q - a)) := by
      refine (continuous_id.min continuous_const).mul ?_
      exact continuous_intervalIntegral_fixed (by
        have : Function.uncurry (fun r a : ℝ => bp (r + a) * ep (r + q - a)) =
          fun p : ℝ × ℝ => bp (p.1 + p.2) * ep (p.1 + q - p.2) := rfl
        rw [this]; fun_prop) 0 q
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 ym) (hcont.intervalIntegrable ym cMax)]
    congr 1
    · refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hym0] at hr
      rw [min_eq_left (le_trans hr.2 (min_le_left y cMax))]
    · by_cases hyc : y ≤ cMax
      · have hym_eq : ym = y := min_eq_left hyc
        rw [hym_eq]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hyc] at hr
        rw [min_eq_right hr.1]
      · have hym_eq : ym = cMax := min_eq_right (le_of_not_ge hyc)
        rw [hym_eq, intervalIntegral.integral_same, intervalIntegral.integral_same]
  have hS_cont : Continuous (Function.uncurry S) := by
    have : Function.uncurry S = fun p : ℝ × ℝ => bp p.1 * ep p.2 + ep p.1 * bp p.2 := rfl
    rw [this]; fun_prop
  have hcd := int_corrMin_eq_1d hS_cont hcMax hy hyx
  dsimp [corrMinSymTensorR]
  rw [hd1, hcd]

/-- Exact 1D reduction of `probe2Line3R_trunc cMax b bp b bp x y` (self-pair) on `0 ≤ y ≤ x`. -/
theorem probe2Line3R_trunc_self_eq_1d {b bp : ℝ → ℝ} (hb : Continuous b) (hbp : Continuous bp)
    {cMax x y : ℝ} (hcMax : 0 ≤ cMax) (hy : 0 ≤ y) (hyx : y ≤ x) :
    let ym := min y cMax
    let q := x - y
    let H := fun u v : ℝ => b u * bp v + bp u * b v
    probe2Line3R_trunc cMax b bp b bp x y =
      (1 / 2 : ℝ) * (∫ r in ym..cMax, ∫ a in (0 : ℝ)..q, bp (r + a) * b (r + q - a)) -
      (1 / 2 : ℝ) *
        ((∫ w in (0 : ℝ)..(cMax - ym), ym * H (w + x) (w + y)) +
         (∫ w in (cMax - ym)..cMax, (cMax - w) * H (w + x) (w + y))) := by
  intro ym q H
  have hq : 0 ≤ q := sub_nonneg.mpr hyx
  unfold probe2Line3R_trunc
  have hnot_yx : ¬(0 ≤ x ∧ 0 < y - x) := fun h => by linarith [h.2]
  have hy_xy : 0 ≤ y ∧ 0 ≤ x - y := ⟨hy, hq⟩
  rw [ite_pos' hy_xy, ite_neg' hnot_yx, mul_zero, add_zero]
  have hd1 : corrTailConv1DR cMax bp b y q =
      ∫ r in ym..cMax, ∫ a in (0 : ℝ)..q, bp (r + a) * b (r + q - a) := by
    unfold corrTailConv1DR
    simp_rw [corr1DR_shift_eq_interval bp b _ q hq]
    rw [intervalIntegral.integral_of_le (min_le_right y cMax),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hrc : r ≤ cMax
    · by_cases hyr : y < r
      · have hr0 : 0 < r := lt_of_le_of_lt hy hyr
        have hm : min y cMax < r := lt_of_le_of_lt (min_le_left y cMax) hyr
        simp [Set.indicator, Set.mem_Ioc, hr0, hrc, hyr, hm]
      · have hnot : ¬(min y cMax < r) := by
          intro h
          rcases min_cases y cMax with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1] at h; exact hyr h
          · rw [h1] at h; linarith
        simp [Set.indicator, Set.mem_Ioc, hrc, hyr, hnot]
    · simp [Set.indicator, Set.mem_Ioc, hrc]
  have hcd : (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrTailH2dR cMax b bp b bp z (x - z) (y - z) else 0) =
      -(1 / 2 : ℝ) *
        ((∫ w in (0 : ℝ)..(cMax - ym), ym * H (w + x) (w + y)) +
         (∫ w in (cMax - ym)..cMax, (cMax - w) * H (w + x) (w + y))) := by
    have hpt : ∀ z : ℝ,
        (if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax b bp b bp z (x - z) (y - z) else 0) =
        -(1 / 2 : ℝ) * (if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          (∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0) else 0) := by
      intro z
      by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
      · rw [ite_pos' hz, ite_pos' hz]
        unfold corrTailH2dR
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hzr : z < r
        · rw [ite_pos' hzr, ite_pos' hzr, probe2H2dR_self]; dsimp [shift1DR, H]
        · rw [ite_neg' hzr, ite_neg' hzr, mul_zero]
      · rw [ite_neg' hz, ite_neg' hz, mul_zero]
    simp_rw [hpt, integral_const_mul]
    have hH_cont : Continuous (Function.uncurry H) := by
      have : Function.uncurry H = fun p : ℝ × ℝ => b p.1 * bp p.2 + bp p.1 * b p.2 := rfl
      rw [this]; fun_prop
    rw [int_corrTail_eq_1d hH_cont hcMax hy hyx]
  rw [hd1, hcd]
  dsimp only [q]
  ring

/-- Exact 1D reduction of `probe2Line3R_trunc cMax b bp e ep x y + probe2Line3R_trunc cMax e ep b bp x y`
(symmetrized pair) on `0 ≤ y ≤ x`. -/
theorem probe2Line3R_trunc_symm_eq_1d {b bp e ep : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (he : Continuous e) (hep : Continuous ep)
    {cMax x y : ℝ} (hcMax : 0 ≤ cMax) (hy : 0 ≤ y) (hyx : y ≤ x) :
    let ym := min y cMax
    let q := x - y
    let H := fun u v : ℝ => e u * bp v + ep u * b v + b u * ep v + bp u * e v
    probe2Line3R_trunc cMax b bp e ep x y + probe2Line3R_trunc cMax e ep b bp x y =
      (1 / 2 : ℝ) * (∫ r in ym..cMax, ∫ a in (0 : ℝ)..q, bp (r + a) * e (r + q - a)) +
      (1 / 2 : ℝ) * (∫ r in ym..cMax, ∫ a in (0 : ℝ)..q, ep (r + a) * b (r + q - a)) -
      (1 / 2 : ℝ) *
        ((∫ w in (0 : ℝ)..(cMax - ym), ym * H (w + x) (w + y)) +
         (∫ w in (cMax - ym)..cMax, (cMax - w) * H (w + x) (w + y))) := by
  intro ym q H
  have hq : 0 ≤ q := sub_nonneg.mpr hyx
  unfold probe2Line3R_trunc
  have hnot_yx : ¬(0 ≤ x ∧ 0 < y - x) := fun h => by linarith [h.2]
  have hy_xy : 0 ≤ y ∧ 0 ≤ x - y := ⟨hy, hq⟩
  simp_rw [ite_pos' hy_xy, ite_neg' hnot_yx, mul_zero, add_zero]
  have hd_gen : ∀ (u v : ℝ → ℝ),
      corrTailConv1DR cMax u v y q =
      ∫ r in ym..cMax, ∫ a in (0 : ℝ)..q, u (r + a) * v (r + q - a) := by
    intro u v
    unfold corrTailConv1DR
    simp_rw [corr1DR_shift_eq_interval u v _ q hq]
    rw [intervalIntegral.integral_of_le (min_le_right y cMax),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hrc : r ≤ cMax
    · by_cases hyr : y < r
      · have hr0 : 0 < r := lt_of_le_of_lt hy hyr
        have hm : min y cMax < r := lt_of_le_of_lt (min_le_left y cMax) hyr
        simp [Set.indicator, Set.mem_Ioc, hr0, hrc, hyr, hm]
      · have hnot : ¬(min y cMax < r) := by
          intro h
          rcases min_cases y cMax with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1] at h; exact hyr h
          · rw [h1] at h; linarith
        simp [Set.indicator, Set.mem_Ioc, hrc, hyr, hnot]
    · simp [Set.indicator, Set.mem_Ioc, hrc]
  have hint_z : ∀ (u1 u2 u3 u4 : ℝ → ℝ), Continuous u1 → Continuous u2 → Continuous u3 → Continuous u4 →
      Integrable (fun z : ℝ => if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrTailH2dR cMax u1 u2 u3 u4 z (x - z) (y - z) else 0) volume := by
    intro u1 u2 u3 u4 hu1 hu2 hu3 hu4
    have hiff_eq : (fun z : ℝ => if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrTailH2dR cMax u1 u2 u3 u4 z (x - z) (y - z) else 0) =
      Set.indicator (Icc 0 y) (fun z => corrTailH2dR cMax u1 u2 u3 u4 z (x - z) (y - z)) := by
      ext z
      have hiff : (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) ↔ z ∈ Icc 0 y := by
        simp only [Set.mem_Icc]; constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩
      by_cases h : z ∈ Icc 0 y
      · rw [ite_pos' (hiff.mpr h), Set.indicator_of_mem h]
      · rw [ite_neg' (mt hiff.mp h), Set.indicator_of_notMem h]
    rw [hiff_eq, integrable_indicator_iff measurableSet_Icc]
    have hEqOn : Set.EqOn (fun z => corrTailH2dR cMax u1 u2 u3 u4 z (x - z) (y - z))
        (fun z => ∫ r in (min z cMax)..cMax,
          (-(1 / 2 : ℝ) * (u3 (r + (x - z)) * u2 (r + (y - z)) + u4 (r + (x - z)) * u1 (r + (y - z))) +
           (1 / 4 : ℝ) * ((∫ a in (0 : ℝ)..(x - z), u2 (r + a) * u4 (r + (x - z) + (y - z) - a)) -
                          (∫ a in (0 : ℝ)..(x - z), u4 (r + a) * u2 (r + (x - z) + (y - z) - a))) +
           (1 / 4 : ℝ) * ((∫ b0 in (0 : ℝ)..(y - z), u4 (r + b0) * u2 (r + (x - z) + (y - z) - b0)) -
                          (∫ b0 in (0 : ℝ)..(y - z), u2 (r + b0) * u4 (r + (x - z) + (y - z) - b0))))) (Icc 0 y) := by
      intro z hz
      dsimp only
      have hxz : 0 ≤ x - z := by linarith [hz.2]
      have hyz : 0 ≤ y - z := by linarith [hz.2]
      unfold corrTailH2dR
      rw [intervalIntegral.integral_of_le (min_le_right z cMax),
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hrc : r ≤ cMax
      · by_cases hzr : z < r
        · have hr0 : 0 < r := lt_of_le_of_lt hz.1 hzr
          have hm : min z cMax < r := lt_of_le_of_lt (min_le_left z cMax) hzr
          simp only [Set.indicator, Set.mem_Ioc, hr0, hrc, hzr, hm, and_self, ↓reduceIte]
          unfold probe2H2dR
          rw [corr1DxR_shift_eq_interval u2 u4 r (x - z) (y - z) hxz hyz,
            corr1DxR_shift_eq_interval u4 u2 r (x - z) (y - z) hxz hyz,
            corr1DyR_shift_eq_interval u4 u2 r (x - z) (y - z) hxz hyz,
            corr1DyR_shift_eq_interval u2 u4 r (x - z) (y - z) hxz hyz]
          dsimp [shift1DR]
        · have hnot : ¬(min z cMax < r) := by
            intro h
            rcases min_cases z cMax with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1] at h; exact hzr h
            · rw [h1] at h; linarith
          simp [Set.indicator, Set.mem_Ioc, hrc, hzr, hnot]
      · simp [Set.indicator, Set.mem_Ioc, hrc]
    refine IntegrableOn.congr_fun ?_ hEqOn.symm measurableSet_Icc
    refine Continuous.integrableOn_Icc ?_
    let Jr : ℝ → ℝ → ℝ := fun z r =>
      -(1 / 2 : ℝ) * (u3 (r + (x - z)) * u2 (r + (y - z)) + u4 (r + (x - z)) * u1 (r + (y - z))) +
      (1 / 4 : ℝ) * ((x - z) * (∫ t in (0 : ℝ)..1, u2 (r + (x - z) * t) * u4 (r + (x - z) + (y - z) - (x - z) * t)) -
                     (x - z) * (∫ t in (0 : ℝ)..1, u4 (r + (x - z) * t) * u2 (r + (x - z) + (y - z) - (x - z) * t))) +
      (1 / 4 : ℝ) * ((y - z) * (∫ t in (0 : ℝ)..1, u4 (r + (y - z) * t) * u2 (r + (x - z) + (y - z) - (y - z) * t)) -
                     (y - z) * (∫ t in (0 : ℝ)..1, u2 (r + (y - z) * t) * u4 (r + (x - z) + (y - z) - (y - z) * t)))
    have hJr_cont : Continuous (Function.uncurry Jr) := by
      have hscale_cont : ∀ (va vb : ℝ → ℝ), Continuous va → Continuous vb →
          Continuous (fun p : ℝ × ℝ =>
            ∫ t in (0 : ℝ)..1, va (p.2 + (x - p.1) * t) * vb (p.2 + (x - p.1) + (y - p.1) - (x - p.1) * t)) :=
        fun va vb hva hvb => continuous_intervalIntegral_fixed (by
          have : Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) =>
              va (p.2 + (x - p.1) * t) * vb (p.2 + (x - p.1) + (y - p.1) - (x - p.1) * t)) =
            fun w : (ℝ × ℝ) × ℝ =>
              va (w.1.2 + (x - w.1.1) * w.2) * vb (w.1.2 + (x - w.1.1) + (y - w.1.1) - (x - w.1.1) * w.2) := rfl
          rw [this]; fun_prop) 0 1
      have hscale_cont_y : ∀ (va vb : ℝ → ℝ), Continuous va → Continuous vb →
          Continuous (fun p : ℝ × ℝ =>
            ∫ t in (0 : ℝ)..1, va (p.2 + (y - p.1) * t) * vb (p.2 + (x - p.1) + (y - p.1) - (y - p.1) * t)) :=
        fun va vb hva hvb => continuous_intervalIntegral_fixed (by
          have : Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) =>
              va (p.2 + (y - p.1) * t) * vb (p.2 + (x - p.1) + (y - p.1) - (y - p.1) * t)) =
            fun w : (ℝ × ℝ) × ℝ =>
              va (w.1.2 + (y - w.1.1) * w.2) * vb (w.1.2 + (x - w.1.1) + (y - w.1.1) - (y - w.1.1) * w.2) := rfl
          rw [this]; fun_prop) 0 1
      have c1 := hscale_cont u2 u4 hu2 hu4
      have c2 := hscale_cont u4 u2 hu4 hu2
      have c3 := hscale_cont_y u4 u2 hu4 hu2
      have c4 := hscale_cont_y u2 u4 hu2 hu4
      have : Function.uncurry Jr = fun p : ℝ × ℝ =>
          -(1 / 2 : ℝ) * (u3 (p.2 + (x - p.1)) * u2 (p.2 + (y - p.1)) + u4 (p.2 + (x - p.1)) * u1 (p.2 + (y - p.1))) +
          (1 / 4 : ℝ) * ((x - p.1) * (∫ t in (0 : ℝ)..1, u2 (p.2 + (x - p.1) * t) * u4 (p.2 + (x - p.1) + (y - p.1) - (x - p.1) * t)) -
                         (x - p.1) * (∫ t in (0 : ℝ)..1, u4 (p.2 + (x - p.1) * t) * u2 (p.2 + (x - p.1) + (y - p.1) - (x - p.1) * t))) +
          (1 / 4 : ℝ) * ((y - p.1) * (∫ t in (0 : ℝ)..1, u4 (p.2 + (y - p.1) * t) * u2 (p.2 + (x - p.1) + (y - p.1) - (y - p.1) * t)) -
                         (y - p.1) * (∫ t in (0 : ℝ)..1, u2 (p.2 + (y - p.1) * t) * u4 (p.2 + (x - p.1) + (y - p.1) - (y - p.1) * t))) := rfl
      rw [this]; fun_prop
    have h_eq_Jr : ∀ z r : ℝ,
        (-(1 / 2 : ℝ) * (u3 (r + (x - z)) * u2 (r + (y - z)) + u4 (r + (x - z)) * u1 (r + (y - z))) +
         (1 / 4 : ℝ) * ((∫ a in (0 : ℝ)..(x - z), u2 (r + a) * u4 (r + (x - z) + (y - z) - a)) -
                        (∫ a in (0 : ℝ)..(x - z), u4 (r + a) * u2 (r + (x - z) + (y - z) - a))) +
         (1 / 4 : ℝ) * ((∫ b0 in (0 : ℝ)..(y - z), u4 (r + b0) * u2 (r + (x - z) + (y - z) - b0)) -
                        (∫ b0 in (0 : ℝ)..(y - z), u2 (r + b0) * u4 (r + (x - z) + (y - z) - b0)))) = Jr z r := by
      intro z r
      dsimp only [Jr]
      rw [intervalIntegral_scale_zero_one _ (x - z),
        intervalIntegral_scale_zero_one _ (x - z),
        intervalIntegral_scale_zero_one _ (y - z),
        intervalIntegral_scale_zero_one _ (y - z)]
    simp_rw [h_eq_Jr]
    have h_res : (fun z : ℝ => ∫ r in (min z cMax)..cMax, Jr z r) =
        fun z : ℝ => (cMax - min z cMax) * ∫ t in (0 : ℝ)..1, Jr z (min z cMax + (cMax - min z cMax) * t) := by
      ext z
      exact intervalIntegral_scale_add (Jr z) (min z cMax) cMax
    rw [h_res]
    refine (continuous_const.sub (continuous_id.min continuous_const)).mul
      (continuous_intervalIntegral_fixed ?_ 0 1)
    exact hJr_cont.comp (show Continuous (fun p : ℝ × ℝ =>
      (p.1, min p.1 cMax + (cMax - min p.1 cMax) * p.2)) by fun_prop)
  have hsum_z :
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax b bp e ep z (x - z) (y - z) else 0) +
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax e ep b bp z (x - z) (y - z) else 0) =
      -(1 / 2 : ℝ) *
        ((∫ w in (0 : ℝ)..(cMax - ym), ym * H (w + x) (w + y)) +
         (∫ w in (cMax - ym)..cMax, (cMax - w) * H (w + x) (w + y))) := by
    rw [← integral_add (hint_z b bp e ep hb hbp he hep) (hint_z e ep b bp he hep hb hbp)]
    have hpt : ∀ z : ℝ,
        (if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax b bp e ep z (x - z) (y - z) else 0) +
        (if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax e ep b bp z (x - z) (y - z) else 0) =
        -(1 / 2 : ℝ) * (if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
          (∫ r in Ioc (0 : ℝ) cMax, if z < r then H (r + (x - z)) (r + (y - z)) else 0) else 0) := by
      intro z
      by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
      · rw [ite_pos' hz, ite_pos' hz, ite_pos' hz]
        unfold corrTailH2dR
        have hi_r : ∀ (u1 u2 u3 u4 : ℝ → ℝ), Continuous u1 → Continuous u2 → Continuous u3 → Continuous u4 →
            IntegrableOn (fun r : ℝ => if z < r then
              probe2H2dR (shift1DR u1 r) (shift1DR u2 r) (shift1DR u3 r) (shift1DR u4 r) (x - z) (y - z) else 0)
              (Ioc 0 cMax) := by
          intro u1 u2 u3 u4 hu1 hu2 hu3 hu4
          have hcont_r : Continuous (fun r : ℝ =>
              probe2H2dR (shift1DR u1 r) (shift1DR u2 r) (shift1DR u3 r) (shift1DR u4 r) (x - z) (y - z)) := by
            unfold probe2H2dR
            simp_rw [corr1DxR_shift_eq_interval _ _ _ (x - z) (y - z) hz.2.1 hz.2.2,
              corr1DyR_shift_eq_interval _ _ _ (x - z) (y - z) hz.2.1 hz.2.2]
            have cx1 : Continuous (fun r : ℝ => ∫ a in (0 : ℝ)..(x - z), u2 (r + a) * u4 (r + (x - z) + (y - z) - a)) :=
              continuous_intervalIntegral_fixed (by
                have : Function.uncurry (fun r a : ℝ => u2 (r + a) * u4 (r + (x - z) + (y - z) - a)) =
                  fun p : ℝ × ℝ => u2 (p.1 + p.2) * u4 (p.1 + (x - z) + (y - z) - p.2) := rfl
                rw [this]; fun_prop) 0 (x - z)
            have cx2 : Continuous (fun r : ℝ => ∫ a in (0 : ℝ)..(x - z), u4 (r + a) * u2 (r + (x - z) + (y - z) - a)) :=
              continuous_intervalIntegral_fixed (by
                have : Function.uncurry (fun r a : ℝ => u4 (r + a) * u2 (r + (x - z) + (y - z) - a)) =
                  fun p : ℝ × ℝ => u4 (p.1 + p.2) * u2 (p.1 + (x - z) + (y - z) - p.2) := rfl
                rw [this]; fun_prop) 0 (x - z)
            have cy1 : Continuous (fun r : ℝ => ∫ b0 in (0 : ℝ)..(y - z), u4 (r + b0) * u2 (r + (x - z) + (y - z) - b0)) :=
              continuous_intervalIntegral_fixed (by
                have : Function.uncurry (fun r b0 : ℝ => u4 (r + b0) * u2 (r + (x - z) + (y - z) - b0)) =
                  fun p : ℝ × ℝ => u4 (p.1 + p.2) * u2 (p.1 + (x - z) + (y - z) - p.2) := rfl
                rw [this]; fun_prop) 0 (y - z)
            have cy2 : Continuous (fun r : ℝ => ∫ b0 in (0 : ℝ)..(y - z), u2 (r + b0) * u4 (r + (x - z) + (y - z) - b0)) :=
              continuous_intervalIntegral_fixed (by
                have : Function.uncurry (fun r b0 : ℝ => u2 (r + b0) * u4 (r + (x - z) + (y - z) - b0)) =
                  fun p : ℝ × ℝ => u2 (p.1 + p.2) * u4 (p.1 + (x - z) + (y - z) - p.2) := rfl
                rw [this]; fun_prop) 0 (y - z)
            dsimp [shift1DR]; fun_prop
          exact (hcont_r.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
            (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
        rw [← integral_add (hi_r b bp e ep hb hbp he hep) (hi_r e ep b bp he hep hb hbp),
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        by_cases hzr : z < r
        · rw [ite_pos' hzr, ite_pos' hzr, ite_pos' hzr, probe2H2dR_symm_add]; dsimp [shift1DR, H]
        · rw [ite_neg' hzr, ite_neg' hzr, ite_neg' hzr, add_zero, mul_zero]
      · rw [ite_neg' hz, ite_neg' hz, ite_neg' hz, add_zero, mul_zero]
    simp_rw [hpt, integral_const_mul]
    have hH_cont : Continuous (Function.uncurry H) := by
      have : Function.uncurry H = fun p : ℝ × ℝ =>
          e p.1 * bp p.2 + ep p.1 * b p.2 + b p.1 * ep p.2 + bp p.1 * e p.2 := rfl
      rw [this]; fun_prop
    rw [int_corrTail_eq_1d hH_cont hcMax hy hyx]
  rw [hd_gen bp e, hd_gen ep b]
  linarith [hsum_z]

/-- Exact 1D reduction of `probe2Line4R_trunc cMax b bp e ep x y` on `0 ≤ y ≤ x`. -/
theorem probe2Line4R_trunc_eq_1d {b bp e ep : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (he : Continuous e) (hep : Continuous ep)
    {cMax x y : ℝ} (hcMax : 0 ≤ cMax) (hy : 0 ≤ y) (hyx : y ≤ x) :
    let ym := min y cMax
    let s := x + y
    let Fbp := fun t : ℝ => bp t * ep (s - t)
    probe2Line4R_trunc cMax b bp e ep x y =
      (∫ r in (0 : ℝ)..cMax,
        (e (r + x) * b (r + y) +
         (1 / 2 : ℝ) * (∫ a in (0 : ℝ)..x, e (r + a) * bp (r + s - a)) +
         (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..y, b (r + t) * ep (r + s - t)) +
         (1 / 4 : ℝ) *
           ((∫ u in (0 : ℝ)..s, (s - u) * (bp (r + u) * ep (r + s - u))) -
            (∫ u in (0 : ℝ)..x, (x - u) * (bp (r + u) * ep (r + s - u))) -
            (∫ u in (0 : ℝ)..y, (y - u) * (bp (r + u) * ep (r + s - u)))))) -
      (ym * (e x * b y) +
       (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..ym, t * (e t * bp (s - t))) +
                      (∫ t in ym..x, ym * (e t * bp (s - t)))) +
       (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..ym, t * (b t * ep (s - t))) +
                      (∫ t in ym..y, ym * (b t * ep (s - t)))) +
       (1 / 4 : ℝ) *
         ((∫ t in (0 : ℝ)..ym, ((1 / 2 : ℝ) * t ^ 2) * Fbp t) +
          (∫ t in ym..y, (ym * t - (1 / 2 : ℝ) * ym ^ 2) * Fbp t) +
          (∫ t in y..x, (ym * y - (1 / 2 : ℝ) * ym ^ 2) * Fbp t) +
          (∫ t in x..(s - ym), (ym * (s - t) - (1 / 2 : ℝ) * ym ^ 2) * Fbp t) +
          (∫ t in (s - ym)..s, ((1 / 2 : ℝ) * (s - t) ^ 2) * Fbp t))) := by
  intro ym s Fbp
  have hx : 0 ≤ x := le_trans hy hyx
  have hym0 : 0 ≤ ym := le_min hy hcMax
  have hym_y : ym ≤ y := min_le_left y cMax
  unfold probe2Line4R_trunc
  congr 1
  · rw [setIntegral_Ioc_eq_intervalIntegral hcMax]
    refine intervalIntegral.integral_congr fun r _ => ?_
    unfold probe2G2dR
    rw [corr1DxR_shift_eq_interval e bp r x y hx hy,
      corr1DyR_shift_eq_interval b ep r x y hx hy,
      corr2DR_shift_eq_Icc bp ep r x y,
      double_integral_sum_arg (by fun_prop : Continuous fun w => bp (r + w) * ep (r + x + y - w)) hx hy]
    dsimp [shift1DR, s]
    have hadd : r + x + y = r + (x + y) := by ring
    simp_rw [hadd]
  · have houter : (∫ r in Ioc (0 : ℝ) cMax,
        if 0 ≤ x - r ∧ 0 ≤ y - r then
          probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r)
        else 0) =
        ∫ r in (0 : ℝ)..ym,
          probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r) := by
      rw [intervalIntegral.integral_of_le hym0,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr0 : 0 < r
      · by_cases hrym : r ≤ ym
        · have hrc : r ≤ cMax := le_trans hrym (min_le_right y cMax)
          have hry : r ≤ y := le_trans hrym hym_y
          have hxyr : 0 ≤ x - r ∧ 0 ≤ y - r := ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem (show r ∈ Ioc 0 cMax from ⟨hr0, hrc⟩), ite_pos' hxyr,
            Set.indicator_of_mem (show r ∈ Ioc 0 ym from ⟨hr0, hrym⟩)]
        · by_cases hrc : r ≤ cMax
          · have hnot : ¬(0 ≤ x - r ∧ 0 ≤ y - r) := fun h => hrym (le_min (by linarith [h.2]) hrc)
            rw [Set.indicator_of_mem (show r ∈ Ioc 0 cMax from ⟨hr0, hrc⟩), ite_neg' hnot,
              Set.indicator_of_notMem (show r ∉ Ioc 0 ym from fun h => hrym h.2)]
          · rw [Set.indicator_of_notMem (show r ∉ Ioc 0 cMax from fun h => hrc h.2),
              Set.indicator_of_notMem (show r ∉ Ioc 0 ym from fun h => hrym h.2)]
      · rw [Set.indicator_of_notMem (show r ∉ Ioc 0 cMax from fun h => hr0 h.1),
          Set.indicator_of_notMem (show r ∉ Ioc 0 ym from fun h => hr0 h.1)]
    rw [houter]
    let g4 : ℝ → ℝ := fun r =>
      e x * b y +
      (1 / 2 : ℝ) * (∫ t in r..x, e t * bp (s - t)) +
      (1 / 2 : ℝ) * (∫ t in r..y, b t * ep (s - t)) +
      (1 / 4 : ℝ) *
        ((∫ t in r..(s - r), (s - r - t) * Fbp t) -
         (∫ t in r..x, (x - t) * Fbp t) -
         (∫ t in r..y, (y - t) * Fbp t))
    have hg4_eq : ∀ r ∈ uIcc (0 : ℝ) ym,
        probe2G2dR (shift1DR b r) (shift1DR bp r) (shift1DR e r) (shift1DR ep r) (x - r) (y - r) = g4 r := by
      intro r hr
      rw [uIcc_of_le hym0] at hr
      have hry : r ≤ y := le_trans hr.2 hym_y
      have hrx : r ≤ x := le_trans hry hyx
      have hxr0 : 0 ≤ x - r := by linarith
      have hyr0 : 0 ≤ y - r := by linarith
      unfold probe2G2dR
      rw [corr1DxR_shift_eq_interval e bp r (x - r) (y - r) hxr0 hyr0,
        corr1DyR_shift_eq_interval b ep r (x - r) (y - r) hxr0 hyr0,
        corr2DR_shift_eq_Icc bp ep r (x - r) (y - r),
        double_integral_sum_arg (by fun_prop : Continuous fun w => bp (r + w) * ep (r + (x - r) + (y - r) - w)) hxr0 hyr0]
      dsimp [shift1DR, g4, Fbp, s]
      have hten : e (r + (x - r)) * b (r + (y - r)) = e x * b y := by ring_nf
      have hcx : (∫ a in (0 : ℝ)..(x - r), e (r + a) * bp (r + (x - r) + (y - r) - a)) =
          ∫ t in r..x, e t * bp (x + y - t) := by
        have hsh := intervalIntegral.integral_comp_add_left (fun t => e t * bp (x + y - t)) r (a := 0) (b := x - r)
        rw [add_zero, add_sub_cancel] at hsh; rw [← hsh]
        exact intervalIntegral.integral_congr fun a _ => by ring_nf
      have hcy : (∫ b0 in (0 : ℝ)..(y - r), b (r + b0) * ep (r + (x - r) + (y - r) - b0)) =
          ∫ t in r..y, b t * ep (x + y - t) := by
        have hsh := intervalIntegral.integral_comp_add_left (fun t => b t * ep (x + y - t)) r (a := 0) (b := y - r)
        rw [add_zero, add_sub_cancel] at hsh; rw [← hsh]
        exact intervalIntegral.integral_congr fun b0 _ => by ring_nf
      have hct1 : (∫ u in (0 : ℝ)..(x - r + (y - r)), (x - r + (y - r) - u) * (bp (r + u) * ep (r + (x - r) + (y - r) - u))) =
          ∫ t in r..(x + y - r), (x + y - r - t) * (bp t * ep (x + y - t)) := by
        have hsh := intervalIntegral.integral_comp_add_left
          (fun t => (x + y - r - t) * (bp t * ep (x + y - t))) r (a := 0) (b := x - r + (y - r))
        rw [add_zero, show r + (x - r + (y - r)) = x + y - r by ring] at hsh; rw [← hsh]
        exact intervalIntegral.integral_congr fun u _ => by ring_nf
      have hct2 : (∫ u in (0 : ℝ)..(x - r), (x - r - u) * (bp (r + u) * ep (r + (x - r) + (y - r) - u))) =
          ∫ t in r..x, (x - t) * (bp t * ep (x + y - t)) := by
        have hsh := intervalIntegral.integral_comp_add_left
          (fun t => (x - t) * (bp t * ep (x + y - t))) r (a := 0) (b := x - r)
        rw [add_zero, add_sub_cancel] at hsh; rw [← hsh]
        exact intervalIntegral.integral_congr fun u _ => by ring_nf
      have hct3 : (∫ u in (0 : ℝ)..(y - r), (y - r - u) * (bp (r + u) * ep (r + (x - r) + (y - r) - u))) =
          ∫ t in r..y, (y - t) * (bp t * ep (x + y - t)) := by
        have hsh := intervalIntegral.integral_comp_add_left
          (fun t => (y - t) * (bp t * ep (x + y - t))) r (a := 0) (b := y - r)
        rw [add_zero, add_sub_cancel] at hsh; rw [← hsh]
        exact intervalIntegral.integral_congr fun u _ => by ring_nf
      rw [hten, hcx, hcy, hct1, hct2, hct3]
    rw [intervalIntegral.integral_congr hg4_eq]
    have hFbp_cont : Continuous Fbp := by dsimp [Fbp]; fun_prop
    have hdg4 : ∀ r : ℝ, DifferentiableAt ℝ g4 r := fun r => by
      dsimp [g4]
      have c1 : Continuous (fun t => e t * bp (s - t)) := by fun_prop
      have c2 : Continuous (fun t => b t * ep (s - t)) := by fun_prop
      have c3 : Continuous (fun t => (x - t) * Fbp t) := by fun_prop
      have c4 : Continuous (fun t => (y - t) * Fbp t) := by fun_prop
      have d_cx := (hasDerivAt_intervalIntegral_param (F := fun _ t => e t * bp (s - t)) (F_y := fun _ _ => 0)
        (c1.comp continuous_snd) continuous_const (fun r' _ => hasDerivAt_const r' _)
        (hasDerivAt_id' r) (hasDerivAt_const r x)).differentiableAt
      have d_cy := (hasDerivAt_intervalIntegral_param (F := fun _ t => b t * ep (s - t)) (F_y := fun _ _ => 0)
        (c2.comp continuous_snd) continuous_const (fun r' _ => hasDerivAt_const r' _)
        (hasDerivAt_id' r) (hasDerivAt_const r y)).differentiableAt
      have d_ct1 := (hasDerivAt_intervalIntegral_param (F := fun r' t => (s - r' - t) * Fbp t) (F_y := fun _ t => -Fbp t)
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        ((hFbp_cont.comp continuous_snd).neg)
        (fun r' t => hasDerivAt_of_eq
          ((((hasDerivAt_const r' s).sub (hasDerivAt_id' r')).sub_const t).mul_const (Fbp t))
          (fun _ => rfl) (by ring))
        (hasDerivAt_id' r) ((hasDerivAt_const r s).sub (hasDerivAt_id' r))).differentiableAt
      have d_ct2 := (hasDerivAt_intervalIntegral_param (F := fun _ t => (x - t) * Fbp t) (F_y := fun _ _ => 0)
        (c3.comp continuous_snd) continuous_const (fun r' _ => hasDerivAt_const r' _)
        (hasDerivAt_id' r) (hasDerivAt_const r x)).differentiableAt
      have d_ct3 := (hasDerivAt_intervalIntegral_param (F := fun _ t => (y - t) * Fbp t) (F_y := fun _ _ => 0)
        (c4.comp continuous_snd) continuous_const (fun r' _ => hasDerivAt_const r' _)
        (hasDerivAt_id' r) (hasDerivAt_const r y)).differentiableAt
      exact ((differentiableAt_const _).add (d_cx.const_mul _)).add (d_cy.const_mul _) |>.add
        (((d_ct1.sub d_ct2).sub d_ct3).const_mul _)
    have hg4_cont : Continuous g4 := continuous_iff_continuousAt.mpr fun r => (hdg4 r).continuousAt
    let Φ4 : ℝ → ℝ := fun lam => ∫ r in (0 : ℝ)..lam, g4 r
    have hdΦ4 : ∀ lam : ℝ, HasDerivAt Φ4 (g4 lam) lam := fun lam =>
      hasDerivAt_integral_right hg4_cont 0 lam
    let Ψ4 : ℝ → ℝ := fun lam =>
      lam * (e x * b y) +
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..lam, t * (e t * bp (s - t))) +
                     (∫ t in lam..x, lam * (e t * bp (s - t)))) +
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..lam, t * (b t * ep (s - t))) +
                     (∫ t in lam..y, lam * (b t * ep (s - t)))) +
      (1 / 4 : ℝ) *
        ((∫ t in (0 : ℝ)..lam, ((1 / 2 : ℝ) * t ^ 2) * Fbp t) +
         (∫ t in lam..y, (lam * t - (1 / 2 : ℝ) * lam ^ 2) * Fbp t) +
         (∫ t in y..x, (lam * y - (1 / 2 : ℝ) * lam ^ 2) * Fbp t) +
         (∫ t in x..(s - lam), (lam * (s - t) - (1 / 2 : ℝ) * lam ^ 2) * Fbp t) +
         (∫ t in (s - lam)..s, ((1 / 2 : ℝ) * (s - t) ^ 2) * Fbp t))
    have hdΨ4 : ∀ lam : ℝ, HasDerivAt Ψ4 (g4 lam) lam := by
      intro lam
      have ceb : Continuous (fun t => e t * bp (s - t)) := by fun_prop
      have cbe : Continuous (fun t => b t * ep (s - t)) := by fun_prop
      have d0 : HasDerivAt (fun l => l * (e x * b y)) (e x * b y) lam :=
        hasDerivAt_of_eq ((hasDerivAt_id' lam).mul_const (e x * b y)) (fun _ => rfl) (by ring)
      have d_x1 : HasDerivAt (fun l => ∫ t in (0 : ℝ)..l, t * (e t * bp (s - t))) (lam * (e lam * bp (s - lam))) lam :=
        hasDerivAt_integral_right (continuous_id.mul ceb) 0 lam
      have d_x2 := hasDerivAt_intervalIntegral_param
        (F := fun l t => l * (e t * bp (s - t))) (F_y := fun _ t => e t * bp (s - t))
        (continuous_fst.mul (ceb.comp continuous_snd)) (ceb.comp continuous_snd)
        (fun l t => hasDerivAt_of_eq ((hasDerivAt_id' l).mul_const (e t * bp (s - t))) (fun _ => rfl) (by ring))
        (hasDerivAt_id' lam) (hasDerivAt_const lam x)
      have d_y1 : HasDerivAt (fun l => ∫ t in (0 : ℝ)..l, t * (b t * ep (s - t))) (lam * (b lam * ep (s - lam))) lam :=
        hasDerivAt_integral_right (continuous_id.mul cbe) 0 lam
      have d_y2 := hasDerivAt_intervalIntegral_param
        (F := fun l t => l * (b t * ep (s - t))) (F_y := fun _ t => b t * ep (s - t))
        (continuous_fst.mul (cbe.comp continuous_snd)) (cbe.comp continuous_snd)
        (fun l t => hasDerivAt_of_eq ((hasDerivAt_id' l).mul_const (b t * ep (s - t))) (fun _ => rfl) (by ring))
        (hasDerivAt_id' lam) (hasDerivAt_const lam y)
      have dt1 : HasDerivAt (fun l => ∫ t in (0 : ℝ)..l, ((1 / 2 : ℝ) * t ^ 2) * Fbp t)
          (((1 / 2 : ℝ) * lam ^ 2) * Fbp lam) lam :=
        hasDerivAt_integral_right ((continuous_const.mul (continuous_id.pow 2)).mul hFbp_cont) 0 lam
      have dt2 := hasDerivAt_intervalIntegral_param
        (F := fun l t => (l * t - (1 / 2 : ℝ) * l ^ 2) * Fbp t)
        (F_y := fun l t => (t - l) * Fbp t)
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        (fun l t => hasDerivAt_of_eq
          ((((hasDerivAt_id' l).mul_const t).sub (((hasDerivAt_id' l).pow 2).const_mul (1 / 2 : ℝ))).mul_const (Fbp t))
          (fun _ => rfl) (by push_cast; ring))
        (hasDerivAt_id' lam) (hasDerivAt_const lam y)
      have dt3 := hasDerivAt_intervalIntegral_param
        (F := fun l t => (l * y - (1 / 2 : ℝ) * l ^ 2) * Fbp t)
        (F_y := fun l t => (y - l) * Fbp t)
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        (fun l t => hasDerivAt_of_eq
          ((((hasDerivAt_id' l).mul_const y).sub (((hasDerivAt_id' l).pow 2).const_mul (1 / 2 : ℝ))).mul_const (Fbp t))
          (fun _ => rfl) (by push_cast; ring))
        (hasDerivAt_const lam y) (hasDerivAt_const lam x)
      have dt4 := hasDerivAt_intervalIntegral_param
        (F := fun l t => (l * (s - t) - (1 / 2 : ℝ) * l ^ 2) * Fbp t)
        (F_y := fun l t => (s - t - l) * Fbp t)
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        (fun l t => hasDerivAt_of_eq
          ((((hasDerivAt_id' l).mul_const (s - t)).sub (((hasDerivAt_id' l).pow 2).const_mul (1 / 2 : ℝ))).mul_const (Fbp t))
          (fun _ => rfl) (by push_cast; ring))
        (hasDerivAt_const lam x) ((hasDerivAt_const lam s).sub (hasDerivAt_id' lam))
      have dt5 := hasDerivAt_intervalIntegral_param
        (F := fun _ t => ((1 / 2 : ℝ) * (s - t) ^ 2) * Fbp t)
        (F_y := fun _ _ => 0)
        (by refine Continuous.mul (by fun_prop) (hFbp_cont.comp continuous_snd))
        continuous_const
        (fun l _ => hasDerivAt_const l _)
        ((hasDerivAt_const lam s).sub (hasDerivAt_id' lam)) (hasDerivAt_const lam s)
      have hcomb := ((d0.add ((d_x1.add d_x2).const_mul (1 / 2 : ℝ))).add
        ((d_y1.add d_y2).const_mul (1 / 2 : ℝ))).add
        (((((dt1.add dt2).add dt3).add dt4).add dt5).const_mul (1 / 4 : ℝ))
      refine hasDerivAt_of_eq hcomb (fun _ => rfl) ?_
      dsimp [g4]
      have hiA : ∀ p q : ℝ, IntervalIntegrable (fun t => (s - lam - t) * Fbp t) volume p q :=
        fun p q => (by fun_prop : Continuous fun t => (s - lam - t) * Fbp t).intervalIntegrable p q
      have hiB : ∀ p q : ℝ, IntervalIntegrable (fun t => (x - t) * Fbp t) volume p q :=
        fun p q => (by fun_prop : Continuous fun t => (x - t) * Fbp t).intervalIntegrable p q
      have hiC : ∀ p q : ℝ, IntervalIntegrable (fun t => (y - t) * Fbp t) volume p q :=
        fun p q => (by fun_prop : Continuous fun t => (y - t) * Fbp t).intervalIntegrable p q
      have hA1 := intervalIntegral.integral_add_adjacent_intervals (hiA lam y) (hiA y x)
      have hA2 := intervalIntegral.integral_add_adjacent_intervals (hiA lam x) (hiA x (s - lam))
      have hB1 := intervalIntegral.integral_add_adjacent_intervals (hiB lam y) (hiB y x)
      rw [← hA2, ← hA1, ← hB1]
      have h1 : (∫ t in lam..y, (s - lam - t) * Fbp t) - (∫ t in lam..y, (x - t) * Fbp t) -
          (∫ t in lam..y, (y - t) * Fbp t) = ∫ t in lam..y, (t - lam) * Fbp t := by
        rw [← intervalIntegral.integral_sub (hiA lam y) (hiB lam y),
          ← intervalIntegral.integral_sub ((hiA lam y).sub (hiB lam y)) (hiC lam y)]
        exact intervalIntegral.integral_congr fun t _ => by dsimp [s]; ring
      have h2 : (∫ t in y..x, (s - lam - t) * Fbp t) - (∫ t in y..x, (x - t) * Fbp t) =
          ∫ t in y..x, (y - lam) * Fbp t := by
        rw [← intervalIntegral.integral_sub (hiA y x) (hiB y x)]
        exact intervalIntegral.integral_congr fun t _ => by dsimp [s]; ring
      have h3 : (∫ t in x..(s - lam), (s - lam - t) * Fbp t) =
          ∫ t in x..(s - lam), (s - t - lam) * Fbp t :=
        intervalIntegral.integral_congr fun t _ => by ring
      have h0_int : (∫ _ in (s - lam)..s, (0 : ℝ)) = 0 := intervalIntegral.integral_zero
      rw [h0_int]
      linarith [h1, h2, h3]
    have hΨ4_0 : Ψ4 0 = 0 := by
      dsimp [Ψ4]
      simp [intervalIntegral.integral_same]
    have hzero := eq_of_hasDerivAt_zero_on_Icc (fun l => Φ4 l - Ψ4 l) ym hym0
      (((continuous_iff_continuousAt.mpr fun l => (hdΦ4 l).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun l => (hdΨ4 l).continuousAt)).continuousOn)
      (by dsimp [Φ4]; rw [intervalIntegral.integral_same, hΨ4_0, sub_self])
      (fun l _ => hasDerivAt_of_eq ((hdΦ4 l).sub (hdΨ4 l)) (fun _ => rfl) (by ring))
    exact sub_eq_zero.mp hzero

end

end TruthMines.UnconditionalPrimeGaps
