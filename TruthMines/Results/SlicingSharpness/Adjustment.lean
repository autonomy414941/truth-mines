module

public import TruthMines.Results.SlicingSharpness.PileBounds

/-!
# Continuous adjustment of the projected distance by moving target mass to zero
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d : ℕ} {μ ν : Measure (Space d)} {t u q M : ℝ}

def adjust (ν : Measure (Space d)) (t : ℝ) :=
  ENNReal.ofReal t • ν + ENNReal.ofReal (1-t) • Measure.dirac (0:Space d)

lemma adjust_prob [IsProbabilityMeasure ν] (ht : t ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (adjust ν t) := by
  constructor
  simp only [adjust,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2),add_sub_cancel,ENNReal.ofReal_one]

lemma adjust_ae {p : Space d → Prop} (hp : ∀ᵐ y ∂ν, p y) (h0 : p 0) :
    ∀ᵐ y ∂adjust ν t, p y :=
  ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hp _,Measure.ae_smul_measure (by simpa using h0) _⟩

lemma adjust_inside (hν : Inside ν M) (hM : 0 ≤ M) :
    Inside (adjust ν t) M :=
  adjust_ae hν (by rw [norm_zero]; exact hM)

lemma adjust_tails_scaled (hν : Tails ν q M) (ht : 0 ≤ t) :
    Tails (adjust ν t) q (t * M) := by
  intro r hr
  have h0 : (0 : Space d) ∉ {x | r ≤ ‖x‖} := by simpa using hr.not_ge
  simp only [Measure.real_def,adjust,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply,indicator_of_notMem h0,mul_zero,add_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hν r hr) ht

lemma adjust_tails (hν : Tails ν q M) (ht : t ∈ Icc (0:ℝ) 1) :
    Tails (adjust ν t) q M :=
  Weak.mono (adjust_tails_scaled hν ht.1) (mul_le_of_le_one_left (Weak.nonneg hν) ht.2)

lemma adjust_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Space d → F} (hi : Integrable f ν) (ht : 0 ≤ t) :
    (∫ x, f x ∂adjust ν t) = t • (∫ x, f x ∂ν) + (ENNReal.ofReal (1-t)).toReal • f 0 := by
  rw [adjust,integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ht]

lemma adjust_first (hν : First ν) (t : ℝ) : First (adjust ν t) :=
  (Integrable.smul_measure hν ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

variable (V : Submodule ℝ (Space d))

lemma adjust_mean (hν : First ν) (ht : 0 ≤ t) (p : Probe d) (g : Orth d) :
    mean (adjust ν t) V p g = t * mean ν V p g := by
  rw [mean,adjust_integral (hν.probe V p g) ht]
  simp [project,p.zero,mean]

private lemma adjust_le (hμ : First μ) (hν : First ν) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    average μ (adjust ν t) V - average μ (adjust ν u) V ≤
      (∫ x, ‖x‖ ∂ν) * |t-u| := by
  have ha := adjust_first hν t
  have hb := adjust_first hν u
  unfold TruthMines.Core.Analysis.SlicedTransport.average
  rw [← integral_sub (direction_int V hμ ha) (direction_int V hμ hb)]
  refine (integral_mono ((direction_int V hμ ha).sub (direction_int V hμ hb))
    (integrable_const ((∫ x, ‖x‖ ∂ν) * |t-u|)) (fun g => ?_)).trans_eq (by simp)
  apply sub_le_iff_le_add'.mpr
  refine ciSup_le fun p => ?_
  have h := le_ciSup (pair_bdd V hμ hb g) p
  rw [adjust_mean V hν hu] at h
  rw [adjust_mean V hν ht]
  have hl := mul_le_mul_of_nonneg_right (hν.mean_bound V p g) (abs_nonneg (t-u))
  rw [← abs_mul,abs_le] at hl
  unfold direction
  linarith

lemma adjust_cont (hμ : First μ) (hν : First ν) :
    ContinuousOn (fun t => average μ (adjust ν t) V) (Icc 0 1) := by
  let K : NNReal := ⟨∫ x, ‖x‖ ∂ν,integral_nonneg (fun _ => norm_nonneg _)⟩
  apply LipschitzOnWith.continuousOn (K := K)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have hl := adjust_le V hμ hν hu.1 ht.1
  rw [abs_sub_comm] at hl
  change -((∫ x, ‖x‖ ∂ν) * |t-u|) ≤ _ ∧ _
  exact ⟨by linarith,adjust_le V hμ hν ht.1 hu.1⟩

lemma prescribe (hμ : First μ) (hν : First ν) {S : ℝ} (hl : average μ ν V ≤ S)
    (hu : S ≤ average μ (Measure.dirac 0) V) :
    ∃ t ∈ Icc (0:ℝ) 1, average μ (adjust ν t) V = S := by
  apply intermediate_value_Icc' zero_le_one (adjust_cont V hμ hν)
  simpa [adjust] using (show S ∈ Icc (average μ ν V) (average μ (Measure.dirac 0) V) from
    ⟨hl,hu⟩)

end TruthMines.SlicingSharpness
