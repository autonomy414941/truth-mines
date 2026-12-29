/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodLevels
public import TruthMines.Results.TripleProductBasic.SpectralFibers

/-!
# Fourier inversion on joint balls and angular units
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Joint additive balls on each Iwasawa frame
-/

section

open IsUltrametricDist

variable (x : Base) (w : Angles v) (n : ℤ)

@[expose] public def window : Set (Free v) :=
  {z | joint v x w z.1 z.2 ∈ lattice v (orderAt x n)}

public lemma in_window (z : Free v) :
    z ∈ window v x w n ↔ ‖joint v x w z.1 z.2‖ ≤ v.step ^ orderAt x n :=
  mem_lattice_iff v _ _

public lemma window_phase (z : Free v) :
    z ∈ window v x w n ↔
      ‖power v (orderAt x n) * joint v x w z.1 z.2‖ ≤ 1 := by
  rw [in_window,norm_mul,norm_power,zpow_neg,← div_eq_inv_mul,
    div_le_iff₀ (zpow_pos v.step_pos _),one_mul]

public lemma chart_clopen :
    IsClopen {a : Domain v | a.2 ∈ window v x a.1 n} := by
  change IsClopen ((fun a : Domain v => joint v x a.1 a.2.1 a.2.2) ⁻¹'
    (lattice v (orderAt x n) : Set (LocalField v)))
  rw [lattice_eq_ball]
  exact (isClopen_closedBall _ (zpow_pos v.step_pos _).ne').preimage (joint_continuous v x)

public lemma window_clopen : IsClopen (window v x w n) :=
  (chart_clopen v x n).preimage (continuous_const.prodMk continuous_id)

variable {n}

public lemma window_mono {m : ℤ} (hm : m ≤ n) :
    window v x w m ⊆ window v x w n := by
  intro z hz
  rw [in_window] at hz ⊢
  exact hz.trans ((step_cmp v _ _).mpr (by unfold orderAt; omega))

public lemma window_max (hn : upperBound x ≤ n) :
    rectangle v x.b ⊆ window v x w n := by
  intro z hz
  obtain ⟨hy,hd⟩ := (rectangle_mem v x.b z).mp hz
  obtain ⟨hn,ht⟩ := upper_iff.mp hn
  rw [in_window,joint]
  apply (norm_add_le_max _ _).trans
  refine max_le (hd.trans (one_le_zpow₀ v.one_lt_step.le (by unfold orderAt; omega))) ?_
  apply norm_sum_le_of_forall_le_of_nonneg (zpow_pos v.step_pos _).le
  intro i _
  rw [norm_mul,norm_fiber]
  apply (mul_le_mul_of_nonneg_left (hy i) (zpow_pos v.step_pos _).le).trans
  rw [← zpow_natCast,← zpow_add₀ v.step_pos.ne',step_cmp]
  have := ht i
  unfold orderAt
  omega

end

/-!
## Fourier inversion for the annulus of units
-/

@[expose] public def annulus : Set (LocalField v) :=
  (lattice v 0 : Set (LocalField v)) \ lattice v (-1)

public lemma nextLattice : (lattice v (-1) : Set (LocalField v)) ⊆ lattice v 0 := by
  intro z hz
  exact (mem_lattice_iff v 0 z).mpr (((mem_lattice_iff v (-1) z).mp hz).trans
    ((step_cmp v _ _).mpr (by decide)))

public lemma annulus_measurable : MeasurableSet (annulus v) :=
  (lattice_measurable v _).diff (lattice_measurable v _)

public lemma annulus_finite : IsFiniteMeasure ((unitAdditiveHaar v).restrict (annulus v)) :=
  isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt
    (measure_mono (show annulus v ⊆ lattice v 0 from Set.sdiff_subset))
    (by rw [cutoff_mass]; exact ENNReal.ofReal_lt_top)))

public lemma annulus_lift {t : LocalField v} (ht : t ∈ annulus v) :
    ∃ z : Angular v, z.val.val = t := by
  have ho : ¬ ‖t‖ ≤ v.step ^ (-1 : ℤ) :=
    fun h => ht.2 ((mem_lattice_iff v _ t).mpr h)
  have hp := (mem_lattice_iff v 0 t).mp ht.1
  have hn : t ≠ 0 := by
    intro he
    exact ho (by rw [he,norm_zero]; exact (zpow_pos v.step_pos _).le)
  let z := Units.mk0 t hn
  refine ⟨⟨z,(Place.mem_subgroup_fin v _).mpr ?_⟩,rfl⟩
  change ¬ ‖z.val‖ ≤ _ at ho
  change ‖z.val‖ ≤ _ at hp
  rw [v.norm_eq,step_cmp] at ho hp
  rw [v.norm_eq,show -v.ord z = 0 by omega,zpow_zero]

public lemma annulus_transform (ξ : Scale v) (l : LocalField v) :
    (∫ t in annulus v, phase v ξ (l*t) ∂unitAdditiveHaar v) =
      (if ‖l‖ ≤ 1 then 1 else 0) -
      (if ‖l‖ * v.step ^ (-1 : ℤ) ≤ 1 then (q v)⁻¹ else 0) := by
  have h : IntegrableOn (fun t => phase v ξ (l*t))
      (lattice v 0 : Set (LocalField v)) (unitAdditiveHaar v) := by
    have : IsFiniteMeasure ((unitAdditiveHaar v).restrict (lattice v 0)) :=
      isFiniteMeasure_restrict.mpr (by rw [cutoff_mass]; exact ENNReal.ofReal_ne_top)
    exact (integrable_const (1 : ℝ)).mono'
      ((phase_continuous v ξ).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (phase_norm v ξ _).le)
  rw [annulus,setIntegral_sdiff (lattice_measurable v _) h (nextLattice v),
    ball_transform,ball_transform,zpow_zero,zpow_zero,mul_one,zpow_neg_one,zpow_neg_one]

public lemma annulus_volume (ξ : Scale v) :
    ((unitAdditiveHaar v).real (annulus v) : ℂ) = 1 - (q v)⁻¹ := by
  simpa [Complex.real_smul] using annulus_transform v ξ 0

/-!
## One radial step from angular averaging

The recurrence holds for the actual free-coordinate integrals, with
the conductor fixed by the input character.
-/

section

attribute [local instance] free_sigma annulus_finite

@[expose] public def kernel (ξ : Scale v) (x : Base) (n : ℤ)
    (c : Free v) (t : LocalField v) : ℂ :=
  phase v ξ (power v (orderAt x n) * joint v x 1 c.1 c.2 * t)

@[expose] public def waveIntegral (ξ : Scale v) (x : Base) (n : ℤ)
    (h : Free v → ℂ) : ℂ :=
  ∫ c, h c * kernel v ξ x n c 1 ∂freeMeasure v

variable {v} (ξ : Scale v) (x : Base) (n : ℤ) {h : Free v → ℂ}

public lemma kernel_diff (h : Free v → ℂ) (c : Free v) :
    (∫ t in annulus v, h c * kernel v ξ x n c t ∂unitAdditiveHaar v) =
    (window v x 1 n).indicator h c -
    (q v)⁻¹ * (window v x 1 (n+1)).indicator h c := by
  let a := power v (orderAt x n) * joint v x 1 c.1 c.2
  have ha : c ∈ window v x 1 (n+1) ↔ ‖a‖ * v.step ^ (-1 : ℤ) ≤ 1 := by
    rw [window_phase,show orderAt x (n+1) = orderAt x n + 1 by unfold orderAt; omega,
      norm_mul,norm_power,neg_add,zpow_add₀ v.step_pos.ne']
    simp only [a,norm_mul,norm_power]
    rw [mul_right_comm]
  unfold kernel
  rw [integral_const_mul,annulus_transform]
  rw [Set.indicator_apply,Set.indicator_apply,ha,window_phase]
  dsimp only [a]
  split_ifs <;> ring

public lemma kernel_fixed
    (hu : ∀ (z : Angular v) c, h (unitChange v z 1 c) = h c)
    {t : LocalField v} (ht : t ∈ annulus v) :
    (∫ c, h c * kernel v ξ x n c t ∂freeMeasure v) = waveIntegral v ξ x n h := by
  obtain ⟨z,rfl⟩ := annulus_lift v ht
  conv_rhs => rw [waveIntegral,← (unit_change v z 1).integral_comp (unit_embedding v z 1)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun c => ?_
  dsimp only
  rw [hu]
  have he := unit_phase x z 1 ξ (orderAt x n) c
  simp only [oscillator,entry,Subgroup.coe_one,Units.val_one,mul_one] at he
  simp only [kernel,mul_one,he,mul_right_comm (power v (orderAt x n)) _ z.val.val]

public lemma kernel_integrable (hi : Integrable h (freeMeasure v)) :
    Integrable (Function.uncurry (fun c t => h c * kernel v ξ x n c t))
      ((freeMeasure v).prod ((unitAdditiveHaar v).restrict (annulus v))) := by
  have hc : Continuous (fun z : Free v × LocalField v => kernel v ξ x n z.1 z.2) :=
    (phase_continuous v ξ).comp ((continuous_const.mul ((joint_continuous v x).comp
      (continuous_const.prodMk continuous_fst))).mul continuous_snd)
  exact (hi.comp_fst _).mul_bdd (c := 1) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (phase_norm v ξ _).le)

public theorem invert_wave (hi : Integrable h (freeMeasure v))
    (hu : ∀ (z : Angular v) c, h (unitChange v z 1 c) = h c) :
    q v * (∫ c in window v x 1 n, h c ∂freeMeasure v) -
      (∫ c in window v x 1 (n+1), h c ∂freeMeasure v) =
      (q v - 1) * waveIntegral v ξ x n h := by
  have hm (m : ℤ) := (window_clopen v x 1 m).isClosed.measurableSet
  have he := integral_integral_swap (kernel_integrable ξ x n hi)
  have ha : Set.EqOn (fun t =>
      ∫ c, h c * kernel v ξ x n c t ∂freeMeasure v)
      (fun _ => waveIntegral v ξ x n h) (annulus v) :=
    fun _ ht => kernel_fixed ξ x n hu ht
  simp only [kernel_diff] at he
  rw [setIntegral_congr_fun (annulus_measurable v) ha,setIntegral_const,
    Complex.real_smul,annulus_volume v ξ,integral_sub (hi.indicator (hm _))
      ((hi.indicator (hm _)).const_mul _),integral_const_mul,integral_indicator (hm _),
    integral_indicator (hm _)] at he
  have hn := q_ne_zero v
  field_simp at he
  linear_combination he

end

/-!
## Normalized free-coordinate measures and truncated integrals
-/

section

@[expose] public def law (x : Base) : Measure (Free v) :=
  Q v (-(size x.b : ℤ)) • (freeMeasure v).restrict (rectangle v x.b)

public lemma probability (x : Base) : IsProbabilityMeasure (law v x) := by
  rw [isProbabilityMeasure_iff,law,Measure.smul_apply,Measure.restrict_apply_univ,
    rectangle_mass,smul_eq_mul,← Q_add,show widthSum x.b = (size x.b : ℤ) by simp [widthSum,size],
    neg_add_cancel,Q_zero]

public lemma box_ae (x : Base) : ∀ᵐ c ∂law v x, c ∈ rectangle v x.b := by
  rw [ae_iff,law,Measure.smul_apply,smul_eq_mul,
    ae_iff.mp (ae_restrict_mem (μ := freeMeasure v) (rectangle_measurable v x.b)),mul_zero]

@[expose] public def cumulative (x : Base) (n : ℤ) (h : Free v → ℂ) : ℂ :=
  ∫ c in window v x 1 n, h c ∂law v x

variable {v} (x : Base) (n : ℤ) (h : Free v → ℂ)

public lemma cumulative_indicator :
    cumulative v x n h = q v ^ (-(size x.b : ℤ)) *
    ∫ c in window v x 1 n, (rectangle v x.b).indicator h c ∂freeMeasure v := by
  rw [cumulative,law,Measure.restrict_smul,integral_smul_measure,Complex.real_smul,Q_complex,
    setIntegral_indicator (rectangle_measurable v _),Measure.restrict_restrict
    (window_clopen v x 1 n).isClosed.measurableSet]

public lemma cumulative_tail (hn : upperBound x ≤ n) :
    cumulative v x n h = ∫ c, h c ∂law v x := by
  rw [cumulative,← integral_indicator (window_clopen v x 1 n).isClosed.measurableSet]
  exact integral_congr_ae ((box_ae v x).mono fun _ he =>
    Set.indicator_of_mem (window_max v x 1 hn he) h)

variable (ξ : Scale v)

public lemma cumulative_step
    (hi : Integrable ((rectangle v x.b).indicator h) (freeMeasure v))
    (hu : ∀ (z : Angular v) c, (rectangle v x.b).indicator h (unitChange v z 1 c) =
      (rectangle v x.b).indicator h c) :
    q v * cumulative v x n h - cumulative v x (n+1) h =
      (q v - 1) * (q v ^ (-(size x.b : ℤ)) *
        waveIntegral v ξ x n ((rectangle v x.b).indicator h)) := by
  rw [cumulative_indicator,cumulative_indicator,mul_left_comm,← mul_sub,
    invert_wave ξ x n hi hu,mul_left_comm (q v ^ _)]

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
