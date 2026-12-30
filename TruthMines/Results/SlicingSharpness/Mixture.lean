module

public import TruthMines.Results.SlicingSharpness.Parameters

/-!
# A finite dyadic mixture with the remaining mass at the origin
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d N : ℕ} {q C : ℝ} (M : ℕ → Measure (Space d))

def layers (q : ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, ENNReal.ofReal (mass q i) • M i) +
    ENNReal.ofReal (residue q N) • Measure.dirac (0:Space d)

lemma layers_prob [∀ i, IsProbabilityMeasure (M i)] (hq : 0 < q) (N : ℕ) :
    IsProbabilityMeasure (layers M q N) := by
  constructor
  have hp (i : ℕ) (_ : i ∈ Finset.range N) : 0 ≤ mass q i := (mass_pos_of_pos hq _).le
  simp only [layers,Measure.add_apply,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,
    smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg hp,← ENNReal.ofReal_add
    (Finset.sum_nonneg hp) (residue_pos ..).le,mass_sum,ENNReal.ofReal_one]

lemma ae_layers {p : Space d → Prop} (h0 : p 0) (h : ∀ i < N, ∀ᵐ x ∂M i, p x) :
    ∀ᵐ x ∂layers M q N, p x := by
  rw [layers,ae_add_measure_iff,ae_finsetSum_measure_iff]
  exact ⟨fun i hi => Measure.ae_smul_measure (h i (Finset.mem_range.mp hi)) _,
    Measure.ae_smul_measure (by simpa using h0) _⟩

lemma layers_inside (hc : 0 ≤ C) (h : ∀ i < N, Inside (M i) (C * radius i)) :
    Inside (layers M q N) (C * radius N) := by
  refine ae_layers M (by rw [norm_zero]; exact (mul_nonneg hc (radius_pos' _).le))
    (fun i hi => ?_)
  filter_upwards [h i hi] with x hx using
    hx.trans (mul_le_mul_of_nonneg_left (radius_mono hi.le) hc)

lemma layers_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hq : 0 < q) {f : Space d → F} (h : ∀ i < N, Integrable f (M i)) :
    (∫ x, f x ∂layers M q N) =
      (∑ i ∈ Finset.range N, mass q i • ∫ x, f x ∂M i) + residue q N • f 0 := by
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      Integrable f (ENNReal.ofReal (mass q i) • M i) :=
    (h i (Finset.mem_range.mp hi)).smul_measure ENNReal.ofReal_ne_top
  rw [layers,integral_add_measure (integrable_finsetSum_measure.mpr hi)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_finsetSum_measure hi]
  simp only [integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (mass_pos_of_pos hq _).le,ENNReal.toReal_ofReal (residue_pos ..).le]

variable [∀ i, IsProbabilityMeasure (M i)]

lemma layers_real (N : ℕ) (hq : 0 < q) (s : Set (Space d)) (h : 0 ∉ s) :
    (layers M q N).real s =
      ∑ i ∈ Finset.range N, mass q i * (M i).real s := by
  simp only [Measure.real_def,layers,Measure.add_apply,Measure.finsetSum_apply,
    Measure.smul_apply,smul_eq_mul]
  rw [Measure.dirac_apply,indicator_of_notMem h,mul_zero,add_zero,ENNReal.toReal_sum
    (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mass_pos_of_pos hq _).le]

private lemma account {i : ℕ} (hq : 0 < q) (hc : 0 < C) (h : Inside (M i) (C * radius i))
    {t : ℝ} (ht : 0 < t) :
    mass q i * (M i).real {x | t ≤ ‖x‖} ≤
      min (residue q i) (C^q/t^q) - min (residue q (i+1)) (C^q/t^q) := by
  have hw := mass_pos_of_pos hq i
  have hl : residue q (i+1) ≤ residue q i := by rw [mass_eq] at hw; linarith
  by_cases hh : t ≤ C * radius i
  · have hr := radius_pos' i
    have he : residue q i ≤ C^q/t^q := by
      rw [residue,Real.rpow_neg hr.le,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul,← Real.mul_rpow hc.le hr.le]
      exact Real.rpow_le_rpow ht.le hh hq.le
    rw [min_eq_left he,min_eq_left (hl.trans he),← mass_eq]
    exact mul_le_of_le_one_right hw.le measureReal_le_one
  have h0 : M i {x | t ≤ ‖x‖} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h)
    exact fun hb => hh (le_trans hx hb)
  rw [Measure.real_def,h0,ENNReal.toReal_zero,mul_zero]
  exact sub_nonneg.mpr (min_le_min hl le_rfl)

theorem layers_tails (hq : 0 < q) (hc : 0 < C) (h : ∀ i < N, Inside (M i) (C * radius i)) :
    Tails (layers M q N) q (C^q) := by
  intro t ht
  rw [layers_real M N hq _ (by simpa using ht.not_ge),← le_div_iff₀' (by positivity)]
  let F (i : ℕ) := min (residue q i) (C^q/t^q)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (F i - F (i+1)) :=
      Finset.sum_le_sum fun i hi => account M hq hc (h i (Finset.mem_range.mp hi)) ht
    _ = _ := Finset.sum_range_sub' F N
    _ ≤ _ := (sub_le_self _ (le_min (residue_pos ..).le
      (div_nonneg (Real.rpow_nonneg hc.le _) (by positivity)))).trans (min_le_right ..)

end TruthMines.SlicingSharpness
