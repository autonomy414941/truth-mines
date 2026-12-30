module

public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Results.EuclideanRamseySimplices.Defs
public import TruthMines.Results.EuclideanRamseySimplices.IsotropicFrame

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Link-Sphere Clique-Free Codes and Spherical Bessel Spectral Dual for Simplex-Avoiding Sets

Bridges finite unit-sphere codes `W : Fin N → S^{d - 1}` avoiding unit-chord `m`-cliques with
full `O(d)` frame rotational averaging (`IsotropicFrame`) and torus Fourier spectral duality
(`TruthMines.Core.Geometry.TorusSpectralDual`), establishing the master dimension- and arity-generic upper
bound on `unitSimplexSupremeDensity d (m + 1)` (`α(ℝ^d, m + 1)`):

`unitSimplexSupremeDensity d (m + 1) ≤ ((A : ℝ) / (N : ℝ) - m_min) / (1 - m_min)`

whenever `W` is an `N`-point code on `S^{d - 1}` whose unit-chord `m`-clique-free subsets have
cardinality at most `A`, and `∀ t : ℝ, m_min ≤ sphericalOmega d t` (`m_min ≤ 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open scoped ComplexConjugate ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology
open TruthMines.Core.Geometry.EuclideanPeriodization
open TruthMines.Core.Geometry.TorusSpectralDual
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-! ## Section 1: Unit-Sphere `m`-Clique-Free Codes -/

/-- A finite configuration `W : Fin N → ℝ^d` is a unit-sphere `m`-clique-free-bounded code with
cap `A` if every `W i` has Euclidean norm `1` and every subset `S ⊆ Fin N` containing no `m`-tuple
of pairwise Euclidean distance `1` has cardinality at most `A`. -/
def IsSphericalCliqueFreeCode {d : ℕ} (m N : ℕ) (W : Fin N → Space d) (A : ℕ) : Prop :=
  (∀ i : Fin N, ‖W i‖ = 1) ∧
    ∀ S : Finset (Fin N),
      (∀ g : Fin m → Fin N,
        (∀ a : Fin m, g a ∈ S) →
        ¬ (∀ a b : Fin m, a ≠ b → dist (W (g a)) (W (g b)) = 1)) →
      S.card ≤ A

/-! ## Section 2: `O(d)` Frame Torus Correlation and Link-Sphere Spectral Inequality -/

/-- **Full `O(d)` Frame Torus Correlation Formula** (`d ≥ 2`):
Integrating the torus autocorrelation of `S ⊆ (ℝ / ℤ)^d` over `p ∈ frameDomain d` at displacement
`rotFrame p v` (`v ∈ ℝ^d`) yields
`(volume (frameDomain d)).toReal * ∑' n, ‖f̂(n)‖² * sphericalOmega d (‖freqVec L n‖ * ‖v‖)`. -/
theorem frame_isotropic_correlation_eq_tsum {d : ℕ} (hd : 2 ≤ d) (L : ℝ)
    {S : Set (UnitAddTorus (Fin d))} (hS : MeasurableSet S) (v : Space d) :
    (∫ p in frameDomain d,
      ∫ u : UnitAddTorus (Fin d),
        S.indicator (fun _ => (1 : ℝ)) u *
          S.indicator (fun _ => (1 : ℝ))
            (u + torusProj ((L + 2)⁻¹ • rotFrame p v))) =
      (volume (frameDomain d)).toReal *
        ∑' n : Fin d → ℤ,
          ‖UnitAddTorus.mFourierCoeff (S.indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
            sphericalOmega d (‖freqVec L n‖ * ‖v‖) := by
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let w_n : (Fin d → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_sum : Summable w_n := (hasSum_sq_mFourierCoeff_indicator hS).summable
  let G : (Fin d → ℤ) → (Fin d → Space d) → ℝ := fun n p =>
    w_n n * Real.cos (inner ℝ (freqVec L n) (rotFrame p v))
  let g : (Fin d → Space d) → ℝ := fun p =>
    ∫ u : UnitAddTorus (Fin d),
      S.indicator (fun _ => (1 : ℝ)) u *
        S.indicator (fun _ => (1 : ℝ))
          (u + torusProj ((L + 2)⁻¹ • rotFrame p v))
  let μR : Measure (Fin d → Space d) := volume.restrict (frameDomain d)
  have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, volume_frameDomain_lt_top d]⟩
  have hG_meas : ∀ n : Fin d → ℤ, AEStronglyMeasurable (G n) μR := by
    intro n
    have hm : Measurable (G n) :=
      measurable_const.mul
        (Real.continuous_cos.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_rotFrame d v)))
    exact hm.aestronglyMeasurable
  have h_bound : ∀ n : Fin d → ℤ, ∀ᵐ p ∂μR, ‖G n p‖ ≤ w_n n := by
    intro n
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have bound_summable : ∀ᵐ _ ∂μR, Summable w_n := Filter.Eventually.of_forall fun _ => hw_sum
  have bound_integrable : Integrable (fun _ : Fin d → Space d => ∑' n, w_n n) μR :=
    integrable_const _
  have h_lim : ∀ᵐ p ∂μR, HasSum (fun n => G n p) (g p) :=
    Filter.Eventually.of_forall fun p => torus_autocorrelation_hasSum L hS (rotFrame p v)
  have hhasSum :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ => w_n n) hG_meas h_bound bound_summable bound_integrable h_lim
  have hterm_int : ∀ n : Fin d → ℤ,
      (∫ p, G n p ∂μR) =
        (volume (frameDomain d)).toReal *
          (w_n n * sphericalOmega d (‖freqVec L n‖ * ‖v‖)) := by
    intro n
    dsimp only [G, μR]
    rw [MeasureTheory.integral_const_mul, setIntegral_frameDomain_cos_inner hd (freqVec L n) v]
    ring
  simp_rw [hterm_int] at hhasSum
  rw [← hhasSum.tsum_eq, tsum_mul_left]

/-- **Link-Sphere Unit-Shell Spectral Correlation Bound**:
For any compact unit-`(m + 1)`-simplex-avoiding `K ⊆ centeredCube d L` (`0 < L`) and any
`IsSphericalCliqueFreeCode m N W A` (`1 ≤ N`, `2 ≤ d`),
`∑' n, ‖f̂(n)‖² * sphericalOmega d ‖freqVec L n‖ ≤ (A / N) * ∫ u, 1_S(u)`. -/
theorem linkSphere_tsum_sphericalOmega_le {d m N A : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {W : Fin N → Space d} (hW : IsSphericalCliqueFreeCode m N W A)
    {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (hK_avoid : IsUnitSimplexAvoiding (m + 1) K) :
    (∑' n : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff
        ((scaledTorusSet L K).indicator (fun _ => (1 : ℂ))) n‖ ^ 2 *
        sphericalOmega d ‖freqVec L n‖) ≤
      ((A : ℝ) / (N : ℝ)) *
        ∫ u : UnitAddTorus (Fin d), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u := by
  classical
  let S : Set (UnitAddTorus (Fin d)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hfR_meas : Measurable fR := measurable_const.indicator hS_meas
  let δ : ℝ := ∫ u : UnitAddTorus (Fin d), fR u
  have hpt : ∀ p ∈ frameDomain d, ∀ u : UnitAddTorus (Fin d),
      (∑ i : Fin N, fR u * fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)))) ≤
        (A : ℝ) * fR u := by
    intro p hp u
    by_cases hu : u ∈ S
    · have hfu : fR u = 1 := Set.indicator_of_mem hu _
      rw [hfu, mul_one]
      let Su : Finset (Fin N) :=
        Finset.univ.filter fun i => u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)) ∈ S
      have hsum_card :
          (∑ i : Fin N, (1 : ℝ) * fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)))) =
          (Su.card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [fR]
        by_cases hm : u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)) ∈ S <;> simp [hm]
      rw [hsum_card]
      have hcard_le : Su.card ≤ A := by
        refine hW.2 Su fun g hg hdist => ?_
        refine scaledTorusSet_no_centered_unit_clique hL hK_cube hK_avoid hu
          (w := fun a => rotFrame p (W (g a)))
          (fun a => (norm_rotFrame hp (W (g a))).trans (hW.1 (g a)))
          (fun a b hab => (dist_rotFrame hp (W (g a)) (W (g b))).trans (hdist a b hab)) ?_
        intro a
        exact (Finset.mem_filter.mp (hg a)).2
      exact_mod_cast hcard_le
    · have hfu : fR u = 0 := Set.indicator_of_notMem hu _
      simp [hfu]
  have hint_u_i : ∀ (p : Fin d → Space d) (i : Fin N),
      Integrable (fun u : UnitAddTorus (Fin d) =>
        fR u * fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)))) volume := by
    intro p i
    have hm_shift : Measurable (fun u : UnitAddTorus (Fin d) =>
        fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)))) :=
      hfR_meas.comp (continuous_id.add continuous_const).measurable
    refine Integrable.of_bound (hfR_meas.mul hm_shift).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [fR]
    by_cases h1 : u ∈ S <;>
      by_cases h2 : u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)) ∈ S <;>
      simp [h1, h2]
  have hint_fR : Integrable fR volume := by
    refine Integrable.of_bound hfR_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [fR]; by_cases h1 : u ∈ S <;> simp [h1]
  have htorus_le : ∀ p ∈ frameDomain d,
      (∑ i : Fin N,
        ∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)))) ≤
      (A : ℝ) * δ := by
    intro p hp
    rw [← integral_finsetSum _ (fun i _ => hint_u_i p i)]
    have h1 := integral_mono (integrable_finsetSum _ (fun i _ => hint_u_i p i))
      (hint_fR.const_mul (A : ℝ)) (hpt p hp)
    rwa [integral_const_mul] at h1
  have hint_p_i : ∀ i : Fin N,
      IntegrableOn (fun p : Fin d → Space d =>
        ∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i))))
        (frameDomain d) volume := by
    intro i
    let μR : Measure (Fin d → Space d) := volume.restrict (frameDomain d)
    have hμR_fin : IsFiniteMeasure μR := ⟨by simp [μR, volume_frameDomain_lt_top d]⟩
    let Φ : (Fin d → Space d) × UnitAddTorus (Fin d) → ℝ := fun pu =>
      fR pu.2 * fR (pu.2 + torusProj ((L + 2)⁻¹ • rotFrame pu.1 (W i)))
    have hΦ_meas : Measurable Φ := by
      have hm_shift : Measurable (fun pu : (Fin d → Space d) × UnitAddTorus (Fin d) =>
          pu.2 + torusProj ((L + 2)⁻¹ • rotFrame pu.1 (W i))) :=
        measurable_snd.add
          ((continuous_torusProj d).measurable.comp
            ((continuous_const_smul ((L + 2)⁻¹)).measurable.comp
              ((measurable_rotFrame d (W i)).comp measurable_fst)))
      exact (hfR_meas.comp measurable_snd).mul (hfR_meas.comp hm_shift)
    have hΦ_int : Integrable Φ (μR.prod volume) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun pu => ?_)
      dsimp only [Φ, fR]
      by_cases h1 : pu.2 ∈ S <;>
        by_cases h2 : pu.2 + torusProj ((L + 2)⁻¹ • rotFrame pu.1 (W i)) ∈ S <;>
        simp [h1, h2]
    exact hΦ_int.integral_prod_left
  have hint_const : IntegrableOn (fun _ : Fin d → Space d => (A : ℝ) * δ)
      (frameDomain d) volume :=
    integrableOn_const (volume_frameDomain_lt_top d).ne
  have hint_le := setIntegral_mono_on
    (integrable_finsetSum _ fun i _ => hint_p_i i)
    hint_const (measurableSet_frameDomain d) htorus_le
  rw [integral_finsetSum _ (fun i _ => hint_p_i i),
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real] at hint_le
  let T_val : ℝ := ∑' n : Fin d → ℤ,
    ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 * sphericalOmega d ‖freqVec L n‖
  have heval_i : ∀ i : Fin N,
      (∫ p in frameDomain d,
        ∫ u : UnitAddTorus (Fin d),
          fR u * fR (u + torusProj ((L + 2)⁻¹ • rotFrame p (W i)))) =
      (volume (frameDomain d)).toReal * T_val := by
    intro i
    dsimp only [fR, fC, T_val]
    rw [frame_isotropic_correlation_eq_tsum hd L hS_meas (W i), hW.1 i]
    simp only [mul_one]
  simp_rw [heval_i] at hint_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint_le
  have hV_pos : 0 < (volume (frameDomain d)).toReal :=
    volume_frameDomain_toReal_pos (by omega : 1 ≤ d)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNV_pos : 0 < (N : ℝ) * (volume (frameDomain d)).toReal := mul_pos hN_pos hV_pos
  rw [← mul_assoc] at hint_le
  have hdiv : T_val ≤ ((volume (frameDomain d)).toReal * ((A : ℝ) * δ)) /
      ((N : ℝ) * (volume (frameDomain d)).toReal) :=
    (le_div_iff₀' hNV_pos).mpr hint_le
  have hsimp : ((volume (frameDomain d)).toReal * ((A : ℝ) * δ)) /
      ((N : ℝ) * (volume (frameDomain d)).toReal) = ((A : ℝ) / (N : ℝ)) * δ := by
    field_simp [hV_pos.ne', hN_pos.ne']
  rwa [hsimp] at hdiv

/-! ## Section 3: Master Link-Sphere + Spherical Bessel Euclidean Ramsey Density Bound -/

/-- **Master Compact Volume Bound for Unit-`(m + 1)`-Simplex-Avoiding Sets in `ℝ^d`** (`d ≥ 2`). -/
theorem compact_simplex_volume_le_of_sphericalCode_and_omegaMin
    {d m N A : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {W : Fin N → Space d} (hW : IsSphericalCliqueFreeCode m N W A)
    {m_min B : ℝ} (hm_nonpos : m_min ≤ 0)
    (hm_omega : ∀ t : ℝ, m_min ≤ sphericalOmega d t)
    (hB : ((A : ℝ) / (N : ℝ) - m_min) / (1 - m_min) ≤ B)
    {L : ℝ} (hL : 0 < L) {K : Set (Space d)}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube d L)
    (hK_avoid : IsUnitSimplexAvoiding (m + 1) K) :
    (volume K).toReal ≤ B * (L + 2) ^ d := by
  have h1m_pos : 0 < 1 - m_min := by linarith
  have hAN_nn : 0 ≤ (A : ℝ) / (N : ℝ) := by positivity
  have hB0_nn : 0 ≤ ((A : ℝ) / (N : ℝ) - m_min) / (1 - m_min) :=
    div_nonneg (by linarith) h1m_pos.le
  have hB_nn : 0 ≤ B := hB0_nn.trans hB
  let H : ℝ → ℝ := fun t => (-m_min + sphericalOmega d t) / (1 - m_min)
  have hH_bdd : ∃ M : ℝ, ∀ t : ℝ, |H t| ≤ M := by
    refine ⟨(|m_min| + 1) / (1 - m_min), fun t => ?_⟩
    dsimp only [H]
    rw [abs_div, abs_of_pos h1m_pos]
    refine div_le_div_of_nonneg_right ?_ h1m_pos.le
    calc |-m_min + sphericalOmega d t|
      _ ≤ |-m_min| + |sphericalOmega d t| := abs_add_le _ _
      _ ≤ |m_min| + 1 := by rw [abs_neg]; linarith [abs_sphericalOmega_le_one d t]
  have hH_zero : 1 ≤ H 0 := by
    dsimp only [H]
    rw [sphericalOmega_zero]
    have : (-m_min + 1) / (1 - m_min) = 1 := by
      rw [show -m_min + 1 = 1 - m_min by ring]
      exact div_self h1m_pos.ne'
    linarith
  have hH_pos : ∀ t : ℝ, 0 < t → 0 ≤ H t := by
    intro t _
    dsimp only [H]
    exact div_nonneg (by linarith [hm_omega t]) h1m_pos.le
  refine compact_volume_le_of_spectralDual hB_nn hH_bdd hH_zero hH_pos hL hK_comp hK_cube ?_
  let S : Set (UnitAddTorus (Fin d)) := scaledTorusSet L K
  have hS_meas : MeasurableSet S := measurableSet_scaledTorusSet L hK_comp
  let fR : UnitAddTorus (Fin d) → ℝ := S.indicator (fun _ => (1 : ℝ))
  let fC : UnitAddTorus (Fin d) → ℂ := S.indicator (fun _ => (1 : ℂ))
  let δ : ℝ := ∫ u : UnitAddTorus (Fin d), fR u
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ, fR, S]
    rw [integral_indicator_scaledTorusSet hL hK_comp hK_cube]
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) d)
  let w_n : (Fin d → ℤ) → ℝ := fun n => ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2
  have hw_nn : ∀ n, 0 ≤ w_n n := fun _ => sq_nonneg _
  have hw_hasSum : HasSum w_n δ := hasSum_sq_mFourierCoeff_indicator hS_meas
  have hw_sum : Summable w_n := hw_hasSum.summable
  have hsum_om : Summable (fun n : Fin d → ℤ => w_n n * sphericalOmega d ‖freqVec L n‖) := by
    refine Summable.of_norm_bounded hw_sum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn n)]
    exact mul_le_of_le_one_right (hw_nn n) (abs_sphericalOmega_le_one d _)
  have hsum_const : Summable (fun n : Fin d → ℤ => w_n n * (-m_min)) := hw_sum.mul_right (-m_min)
  have hexp : (fun n : Fin d → ℤ => w_n n * H ‖freqVec L n‖) =
      fun n => (1 - m_min)⁻¹ * (w_n n * (-m_min) + w_n n * sphericalOmega d ‖freqVec L n‖) := by
    ext n; dsimp only [H]; ring
  change (∑' n : Fin d → ℤ, w_n n * H ‖freqVec L n‖) ≤ B * δ
  rw [hexp, tsum_mul_left, Summable.tsum_add hsum_const hsum_om]
  have hc_eval : (∑' n : Fin d → ℤ, w_n n * (-m_min)) = (-m_min) * δ := by
    have : (fun n : Fin d → ℤ => w_n n * (-m_min)) = fun n => (-m_min) * w_n n := by ext n; ring
    rw [this, tsum_mul_left, hw_hasSum.tsum_eq]
  rw [hc_eval]
  have hlink : (∑' n : Fin d → ℤ, w_n n * sphericalOmega d ‖freqVec L n‖) ≤
      ((A : ℝ) / (N : ℝ)) * δ :=
    linkSphere_tsum_sphericalOmega_le hd hN hW hL hK_comp hK_cube hK_avoid
  calc (1 - m_min)⁻¹ * ((-m_min) * δ + ∑' n : Fin d → ℤ, w_n n * sphericalOmega d ‖freqVec L n‖)
    _ ≤ (1 - m_min)⁻¹ * ((-m_min) * δ + ((A : ℝ) / (N : ℝ)) * δ) :=
        mul_le_mul_of_nonneg_left (by linarith [hlink]) (inv_nonneg.mpr h1m_pos.le)
    _ = (((A : ℝ) / (N : ℝ) - m_min) / (1 - m_min)) * δ := by ring
    _ ≤ B * δ := mul_le_mul_of_nonneg_right hB hδ_nn

/-- **Master Measurable Set Upper Density Bound (`d̄(A) ≤ B`) for Unit-`(m + 1)`-Simplex-Avoiding
Sets in `ℝ^d`**. -/
theorem upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin
    {d m N A : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {W : Fin N → Space d} (hW : IsSphericalCliqueFreeCode m N W A)
    {m_min B : ℝ} (hm_nonpos : m_min ≤ 0)
    (hm_omega : ∀ t : ℝ, m_min ≤ sphericalOmega d t)
    (hB : ((A : ℝ) / (N : ℝ) - m_min) / (1 - m_min) ≤ B)
    {E : Set (Space d)} (hE_meas : NullMeasurableSet E volume)
    (hE_avoid : IsUnitSimplexAvoiding (m + 1) E) :
    upperCubeDensity E ≤ B :=
  upperCubeDensity_le_of_compact_simplex_volume_bound
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_simplex_volume_le_of_sphericalCode_and_omegaMin hd hN hW hm_nonpos hm_omega hB
        hL hK_comp hK_cube hK_avoid)
    hE_meas hE_avoid

/-- **Master Supreme Density Bound (`α(ℝ^d, m + 1) ≤ B`) for Unit-`(m + 1)`-Simplex-Avoiding Sets
in `ℝ^d`**. -/
theorem unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin
    {d m N A : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {W : Fin N → Space d} (hW : IsSphericalCliqueFreeCode m N W A)
    {m_min B : ℝ} (hm_nonpos : m_min ≤ 0)
    (hm_omega : ∀ t : ℝ, m_min ≤ sphericalOmega d t)
    (hB : ((A : ℝ) / (N : ℝ) - m_min) / (1 - m_min) ≤ B) :
    unitSimplexSupremeDensity d (m + 1) ≤ B :=
  unitSimplexSupremeDensity_le_of_compact_volume_bound (Nat.succ_pos m)
    (fun hL _ hK_comp hK_cube hK_avoid =>
      compact_simplex_volume_le_of_sphericalCode_and_omegaMin hd hN hW hm_nonpos hm_omega hB
        hL hK_comp hK_cube hK_avoid)

end

end TruthMines.Results.EuclideanRamseySimplices
