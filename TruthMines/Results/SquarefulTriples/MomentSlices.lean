module

public import TruthMines.Results.SquarefulTriples.ParityEstimate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moments of counting functions by horizontal slices

Integrate after the substitution that parametrizes the complementary
length by a power. This avoids endpoint singularities in partial summation.
-/

open Filter Finset Real Topology MeasureTheory

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def moment (P : ℕ → Prop) (p : ℕ) (t : ℝ) :=
  ∑ m ∈ pop P t, (t-(m:ℝ))^((p:ℝ)⁻¹)

def threshold (p : ℕ) (t : ℝ) (m : ℕ) := ((t-(m:ℝ))/t)^((p:ℝ)⁻¹)

def sliceCount (P : ℕ → Prop) (p : ℕ) (t u : ℝ) :=
  ∑ m ∈ pop P t, ({x : ℝ | x ≤ threshold p t m}.indicator (fun _ => (1:ℝ))) u

variable {t u : ℝ} {p m : ℕ} {P : ℕ → Prop}

lemma slice_limits (hu : u ∈ Set.Icc (0:ℝ) 1) (p : ℕ) :
    0 ≤ 1 - u^p ∧ 1 - u^p ≤ 1 := by
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2), sub_le_self _ (pow_nonneg hu.1 _)⟩

lemma threshold_mem (ht : 0 < t) (hm : m ∈ pop P t) (p : ℕ) :
    threshold p t m ∈ Set.Icc (0:ℝ) 1 := by
  have ha := sub_nonneg.mpr (mem_pop.mp hm).1.2
  exact ⟨rpow_nonneg (div_nonneg ha ht.le) _,rpow_le_one (div_nonneg ha ht.le)
    ((div_le_iff₀ ht).mpr (by simp)) (by positivity)⟩

lemma threshold_iff (hp : 0 < p) (ht : 0 < t) (hu : u ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ pop P t) :
    u ≤ threshold p t m ↔ (m:ℝ) ≤ t*(1-u^p) := by
  unfold threshold
  have ha := sub_nonneg.mpr (mem_pop.mp hm).1.2
  rw [le_rpow_inv_iff_of_pos hu.1 (div_nonneg ha ht.le) (by positivity),rpow_natCast,
    le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

lemma slice_formula (P : ℕ → Prop) (hp : 0 < p) (ht : 0 < t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    sliceCount P p t u = total P (t*(1-u^p)) := by
  classical
  have hf : (pop P t).filter (fun m => u ≤ threshold p t m) = pop P (t*(1-u^p)) := by
    ext m
    rw [mem_filter]
    constructor
    · rintro ⟨hm,h⟩
      exact mem_pop.mpr ⟨⟨(mem_pop.mp hm).1.1,(threshold_iff hp ht hu hm).mp h⟩,(mem_pop.mp hm).2⟩
    · intro h
      obtain ⟨⟨hm,hl⟩,hP⟩ := mem_pop.mp h
      have h' : m ∈ pop P t := mem_pop.mpr ⟨⟨hm,hl.trans (mul_le_of_le_one_right ht.le
        (slice_limits hu p).2)⟩,hP⟩
      exact ⟨h',(threshold_iff hp ht hu h').mpr hl⟩
  simp only [sliceCount, Set.indicator, Set.mem_ofPred_eq, sum_boole, hf, total]

lemma threshold_integrable (p : ℕ) (t : ℝ) (m : ℕ) :
    IntervalIntegrable ({x : ℝ | x ≤ threshold p t m}.indicator (fun _ => (1:ℝ))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact (integrableOn_const (measure_Icc_lt_top (μ := volume) (a := 0) (b := 1)).ne).indicator
    measurableSet_Iic

lemma slice_integrable (P : ℕ → Prop) (p : ℕ) (t : ℝ) :
    IntervalIntegrable (sliceCount P p t) volume 0 1 := by
  have h := IntervalIntegrable.sum (pop P t) (fun m _ => threshold_integrable p t m)
  convert h using 1
  ext u
  rw [Finset.sum_apply]
  rfl

lemma moment_identity (P : ℕ → Prop) (p : ℕ) (ht : 0 < t) :
    moment P p t = t^((p:ℝ)⁻¹) * ∫ u in (0:ℝ)..1, sliceCount P p t u := by
  unfold sliceCount moment
  rw [intervalIntegral.integral_finsetSum (fun m _ => threshold_integrable p t m),mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [intervalIntegral.integral_indicator (threshold_mem ht hm p), intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one,threshold,div_rpow (sub_nonneg.mpr (mem_pop.mp hm).1.2) ht.le,
    mul_div_cancel₀ _ (by positivity)]

end SquarefulTriples.Hyperbola
