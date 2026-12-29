module

public import TruthMines.Results.VacuumHarmonicContinuation.PastAttained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A prefix inequality for excursions above a level -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {a b t l m : ℝ} {f : ℝ → ℝ}

lemma tilted (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) (he : 0 < m)
    (h : ∀ t ∈ Ioc a b, ∃ u ∈ Ico a t, -m/2 * (t-u) ≤ ∫ s in u..t, f s) :
    0 ≤ (∫ s in a..b, f s) + m * (b-a) := by
  let H (t : ℝ) := (∫ s in a..t, f s) + m*(t-a)
  have h₀ : ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval
      (f := f) (a := a) (b := b) (μ := volume) (by rwa [uIcc_of_le hab])
  have hc : ContinuousOn H (Icc a b) :=
    h₀.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  rcases eq_or_lt_of_le ht.1 with rfl|ht'
  · have hn := hm (right_mem_Icc.mpr hab)
    simpa [H] using hn
  obtain ⟨u,hu,hl⟩ := h t ⟨ht',ht.2⟩
  have hi := hm (show u ∈ Icc a b from ⟨hu.1,hu.2.le.trans ht.2⟩)
  have h₁ : IntervalIntegrable f volume a u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
      (hf.mono_set (Icc_subset_Icc_right (hu.2.le.trans ht.2)))
  have h₂ : IntervalIntegrable f volume u t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2.le).mpr
      (hf.mono_set (Icc_subset_Icc hu.1 ht.2))
  change H t ≤ H u at hi
  unfold H at hi
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂] at hi
  exfalso
  nlinarith [mul_pos he (sub_pos.mpr hu.2)]

def excess (a b : ℝ) (f : ℝ → ℝ) (m : ℝ) :=
  {s | s ∈ Icc a b ∧ m ≤ peak a f s}.indicator (fun s => f s - m)

theorem excess_int (hf : ContinuousOn f (Icc a b)) (m : ℝ) :
    IntegrableOn (excess a b f m) (Icc a b) :=
  (hf.sub continuousOn_const).integrableOn_Icc.indicator
    (isClosed_Icc.isClosed_le continuousOn_const (peak_cont hf)).measurableSet

theorem excess_ge (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    f t-m ≤ excess a b f m t := by
  by_cases h : m ≤ peak a f t
  · rw [excess,indicator_of_mem (show t ∈ {s | s ∈ Icc a b ∧ m ≤ peak a f s} from ⟨ht,h⟩)]
  rw [excess,indicator_of_notMem (show t ∉ {s | s ∈ Icc a b ∧ m ≤ peak a f s} from
    fun k => h k.2)]
  exact sub_nonpos.mpr ((peak_self hf ht).trans (le_of_not_ge h))

theorem excess_left (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioc a b)
    {e : ℝ} (he : 0 < e) (m : ℝ) :
    ∃ u ∈ Ico a t, -e/2 * (t-u) ≤ ∫ s in u..t, excess a b f m s := by
  have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hi (u : ℝ) (hu : u ∈ Ico a t) : IntervalIntegrable (excess a b f m) volume u t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2.le).mpr <|
      (excess_int hf m).mono_set (Icc_subset_Icc hu.1 ht.2)
  by_cases h : m ≤ peak a f t ∧ f t < m
  · obtain ⟨u,hu,hl⟩ := earlier hf ht' h.1 h.2
    have hc := (hf.mono (Icc_subset_Icc hu.1 ht.2)).intervalIntegrable_of_Icc
      (μ := volume) hu.2.le
    refine ⟨u,hu,le_trans ?_ (intervalIntegral.integral_mono_on hu.2.le
      (hc.sub (intervalIntegrable_const (c := m))) (hi u hu)
      (fun _ hz => excess_ge hf (Icc_subset_Icc hu.1 ht.2 hz)))⟩
    simp only [intervalIntegral.integral_sub hc intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
    nlinarith [mul_pos he (sub_pos.mpr hu.2)]
  have hn : ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc a b, dist s t < d → -e/2 ≤ excess a b f m s := by
    rcases lt_or_ge (peak a f t) m with hm|hm
    · obtain ⟨d,hd,hk⟩ := Metric.continuousWithinAt_iff.mp (peak_cont hf t ht') _
        (sub_pos.mpr hm)
      refine ⟨d,hd,fun s hs hd' => ?_⟩
      have hv := hk hs hd'
      rw [Real.dist_eq,abs_lt] at hv
      have he' : s ∉ {s | s ∈ Icc a b ∧ m ≤ peak a f s} := fun g => by linarith [g.2]
      rw [excess,indicator_of_notMem he']
      linarith
    obtain ⟨d,hd,hk⟩ := Metric.continuousWithinAt_iff.mp (hf t ht') (e/2) (by positivity)
    refine ⟨d,hd,fun s hs hd' => le_trans ?_ (excess_ge hf hs)⟩
    have hv := hk hs hd'
    rw [Real.dist_eq,abs_lt] at hv
    linarith [le_of_not_gt (show ¬f t < m from fun h' => h ⟨hm,h'⟩)]
  obtain ⟨d,hd,hk⟩ := hn
  let u := max a (t-d/2)
  have hu : u ∈ Ico a t := ⟨le_max_left _ _,max_lt ht.1 (by linarith)⟩
  refine ⟨u,hu,?_⟩
  have hh := intervalIntegral.integral_mono_on hu.2.le
    (intervalIntegrable_const (c := -e/2)) (hi u hu) fun s hs =>
      hk s (Icc_subset_Icc hu.1 ht.2 hs) (by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [hs.1,hs.2,show t-d/2 ≤ u from le_max_right _ _])
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh

theorem threshold (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (m : ℝ) :
    0 ≤ ∫ s in a..b, excess a b f m s := by
  by_contra! h
  let e := -(∫ s in a..b, excess a b f m s)/(b-a+1)
  have hp : 0 < e := div_pos (neg_pos.mpr h) (by linarith)
  have ht := tilted hab (excess_int hf m) hp (fun _ h' => excess_left hf h' hp m)
  have he : e*(b-a+1) = -(∫ s in a..b, excess a b f m s) := div_mul_cancel₀ _ (by linarith)
  linarith

end Past

end TruthMines.Results.VacuumHarmonicContinuation
