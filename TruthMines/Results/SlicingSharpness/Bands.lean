module

public import TruthMines.Results.SlicingSharpness.Cloud

/-!
# Alternating parallel layers realized by probability laws
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Probability.ProbabilityMixtures

variable {d : ℕ} [NeZero d] {R h : ℝ}

def start (R h : ℝ) (b : Bool) := if b then R else R+h

def band (d : ℕ) [NeZero d] (R h : ℝ) : ℕ → Bool → Measure (Space d)
  | 0,b => Measure.dirac (axis d (start R h b))
  | k+1,b => half (cloud R 0 (band d R h k b)) (cloud R h (band d R h k (!b)))

instance band_prob (d : ℕ) [NeZero d] (R h : ℝ) (k : ℕ) (b : Bool) :
    IsProbabilityMeasure (band d R h k b) := by
  induction k generalizing b with
  | zero => rw [band]; infer_instance
  | succ k ih =>
    rw [band]
    have h₁ := ih b
    have h₂ := ih (!b)
    infer_instance

def extent (k : ℕ) := 3*(k:ℝ)+2

lemma extent_pos (k : ℕ) : 0 < extent k := by unfold extent; positivity

lemma band_inside (d : ℕ) [NeZero d] (R h : ℝ) (k : ℕ) (b : Bool) :
    Inside (band d R h k b) (extent k * max |R| |h|) := by
  set M := max |R| |h|
  have hR : |R| ≤ M := le_max_left ..
  have hh : |h| ≤ M := le_max_right ..
  induction k generalizing b with
  | zero =>
    simp only [Inside,band,ae_dirac_eq,Filter.eventually_pure,norm_axis,extent,Nat.cast_zero]
    cases b <;> simp only [start,Bool.false_eq_true,↓reduceIte] <;> linarith [abs_add_le R h,abs_nonneg R]
  | succ k ih =>
    rw [band]
    apply ae_half
    · filter_upwards [inside_cloud (ih b) R 0] with x hx
      simp only [extent,Nat.cast_succ,abs_zero] at hx ⊢
      linarith [abs_nonneg h]
    filter_upwards [inside_cloud (ih (!b)) R h] with x hx
    simp only [extent,Nat.cast_succ] at hx ⊢
    linarith

lemma band_coords (d : ℕ) [NeZero d] (R : ℝ) (hh : 0 ≤ h) (k : ℕ) (b : Bool) :
    ∀ᵐ x ∂band d R h k b, coord x ∈ Icc (start R h b) (R+((k:ℝ)+1)*h) := by
  induction k generalizing b with
  | zero =>
    simp only [band,ae_dirac_eq,Filter.eventually_pure,coord_axis,mem_Icc,Nat.cast_zero]
    cases b <;> simp [start,hh]
  | succ k ih =>
    rw [band]
    have hm : MeasurableSet {x : Space d | coord x ∈
        Icc (start R h b) (R+((↑(k+1:ℕ):ℝ)+1)*h)} :=
      coord_cont.measurable measurableSet_Icc
    apply ae_half
    · apply ae_cloud hm
      filter_upwards [ih b] with x hx z _
      simp only [coord_add,coord_lateral,coord_axis,add_zero,mem_Icc,Nat.cast_succ]
      exact ⟨hx.1,by linarith [hx.2]⟩
    apply ae_cloud hm
    filter_upwards [ih (!b)] with x hx z _
    simp only [coord_add,coord_lateral,coord_axis,add_zero,mem_Icc,Nat.cast_succ]
    refine ⟨?_,by linarith [hx.2]⟩
    have he := hx.1
    cases b <;> simp only [Bool.not_false,Bool.not_true,start,Bool.false_eq_true,↓reduceIte] at he ⊢ <;>
      linarith

lemma band_atom (d : ℕ) [NeZero d] (R h : ℝ) (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ t, 0 ≤ f t) :
    f R / (2:ℝ)^k ≤ ∫ x, f (coord x) ∂band d R h k true := by
  induction k with
  | zero => simp [band,start]
  | succ k ih =>
    have h₁ := band_inside d R h k true
    have h₂ := band_inside d R h k false
    have hc : Continuous (fun x : Space d => f (coord x)) := by fun_prop
    rw [band,Bool.not_true,half_integral_of_integrable ((inside_cloud h₁ R 0).int hc)
      ((inside_cloud h₂ R h).int hc),cloud_integral h₁ R 0 hc,pow_succ,← div_div]
    simp only [coord_add,coord_axis,coord_lateral,add_zero,integral_const,
      probReal_univ,one_smul]
    exact div_le_div_of_nonneg_right (ih.trans (le_add_of_nonneg_right
      (integral_nonneg (fun _ => hp _)))) (by norm_num)

end TruthMines.SlicingSharpness
