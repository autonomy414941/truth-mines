module

public import TruthMines.Results.DigitIndependence.Scale

/-!
# Rational points of linear logarithmic height

On these sequences, equality in the field is exactly equality of germs.
The rate bounds from the Subspace Theorem therefore apply unchanged.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.ExpScale (samplingScale)
open scoped Classical

variable [Sampling] {x y : ℕ → ℚ} {r : ℝ}

theorem mild_rat (h : Moderate x) : samplingScale.Mild (fun n => (x n : ℝ)) := by
  have hc : samplingScale.Mild (fun n => (x n : ℂ)) :=
    ExpScale.HeightO.mild (Rat.castHom ℂ) h
  apply (samplingScale.mild_norm).mp
  exact hc.norm.congr fun n => by
    rw [Complex.norm_ratCast, Real.norm_eq_abs]

/-- Only the values on moderate sequences enter the argument. -/
def value (x : ℕ → ℚ) : Limit :=
  if h : Moderate x then takeSeq ⟨_,mild_rat h⟩ else 0

theorem value_def (h : Moderate x) : value x = takeSeq ⟨_,mild_rat h⟩ :=
  dite_eq_left h

theorem value_add (h : Moderate x) (h' : Moderate y) : value (x+y) = value x + value y := by
  rw [value_def (h.add h'), value_def h, value_def h', ← map_add]
  congr 1
  ext n
  exact Rat.cast_add ..

theorem value_sub (h : Moderate x) (h' : Moderate y) : value (x-y) = value x - value y := by
  rw [value_def (moderate_sub h h'), value_def h, value_def h', ← map_sub]
  congr 1
  ext n
  exact Rat.cast_sub ..

theorem value_mul (h : Moderate x) (h' : Moderate y) : value (x*y) = value x * value y := by
  rw [value_def (h.mul h'), value_def h, value_def h', ← map_mul]
  congr 1
  ext n
  exact Rat.cast_mul ..

@[simp] theorem value_const (a : ℚ) : value (fun _ => a) = (a : Limit) := by
  rw [value_def (Moderate.const _),← map_ratCast real]
  rfl

@[simp] theorem value_zero : value 0 = 0 := (value_const 0).trans Rat.cast_zero
@[simp] theorem value_one : value 1 = 1 := (value_const 1).trans Rat.cast_one

theorem value_sum {I : Type} [Fintype I] {f : I → ℕ → ℚ} (h : ∀ i, Moderate (f i)) :
    value (∑ i, f i) = ∑ i, value (f i) := by
  suffices ∀ s : Finset I, Moderate (∑ i ∈ s, f i) ∧
      value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) from (this _).2
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact ⟨Moderate.const 0,value_zero⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,value_add (h i) ih.1, ih.2]
    exact ⟨(h i).add ih.1,rfl⟩

theorem value_small (h : Moderate x) : Small r (value x) ↔ x ∈ slower realPlace r := by
  rw [value_def h]
  constructor
  · intro hs
    obtain ⟨g,c,hg,hc,h'⟩ := hs
    obtain ⟨d,hcd,hd⟩ := exists_between hc
    have hu : Small d (takeSeq ⟨_,mild_rat h⟩) := ⟨g,c,hg,hcd,h'⟩
    have ht : Tiny realPlace (-d) x := by
      filter_upwards [hu.bound] with n hn
      rw [real_abv,eq_ratCast,neg_mul,neg_neg]
      exact hn
    exact ⟨h,fun hx => (rate_le_of_tiny h ht hx).trans_lt (by rwa [neg_neg])⟩
  · intro hx
    by_cases hn : atScale x = 0
    · refine ⟨_,r-1,rfl,by linarith,?_⟩
      filter_upwards [atScale_eq.mp (hn.trans (map_zero _).symm)] with n he
      rw [he,Pi.zero_apply,Rat.cast_zero,norm_zero]
      exact (scale_pos _ _).le
    obtain ⟨c,hc,h'⟩ := exists_between (hx.2 hn)
    refine ⟨_,c,rfl,h',?_⟩
    filter_upwards [tiny_of_below (show x ∈ slower realPlace c from ⟨h,fun _ => hc⟩)] with n ht
    rw [real_abv,eq_ratCast,neg_mul,neg_neg] at ht
    exact ht

theorem value_eq_zero (h : Moderate x) : value x = 0 ↔ atScale x = 0 := by
  constructor
  · intro he
    by_contra hn
    exact ((value_small h (r := rate realPlace x) |>.mp (he ▸ Small.zero _)).2 hn).false
  · exact fun hz => Small.vanish fun _ => (value_small h).mpr ⟨h,fun hn => (hn hz).elim⟩

theorem value_eq (h : Moderate x) (h' : Moderate y) : value x = value y ↔ atScale x = atScale y := by
  rw [← sub_eq_zero,← value_sub h h',value_eq_zero (moderate_sub h h'), map_sub,sub_eq_zero]

theorem value_real (h : Moderate x) (z : ℝ) : value x = real z ↔ allOrders (algebraMap ℚ ℝ) z x := by
  rw [value_def h,real,RingHom.comp_apply,takeSeq_eq,allOrders,and_iff_right h]
  simp only [eq_ratCast]
  rfl

end TruthMines.DigitIndependence
