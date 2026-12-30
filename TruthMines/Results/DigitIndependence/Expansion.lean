module

public import TruthMines.Results.DigitIndependence.Packed

/-!
# Passage to Hahn series by stabilization of each coefficient
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open HahnSeries

variable [Sampling]

variable {x y : Limit} {f g : Expansion} {r : ℝ}

theorem Packed.rat (a : ℚ) : Packed (a:Limit) (single 0 a) :=
  .atom _ _ (.rat neg_zero a)

theorem Packed.one : Packed 1 1 := by
  simpa only [Rat.cast_one,single_zero_one] using rat 1

theorem Packed.smul (h : Packed x f) (a : ℚ) : Packed (a • x) (a • f) := by
  have he : a • f = single 0 (a:Limit) * f := by
    ext t
    rw [coeff_smul,coeff_single_zero_mul,Rat.smul_def]
  rw [he,Rat.smul_def]
  exact (rat a).mul h

theorem InBand.pack {w : Place ℚ} {P : ℝ → ℝ → Prop} (hx : InBand w P x) :
    ∃ f : Expansion, Packed x f ∧ ∀ t ∈ f.support, ∃ b, P (-t) b := by
  obtain ⟨u,hu,rfl⟩ := hx
  unfold band at hu
  induction hu using Submodule.span_induction with
  | zero => rw [value_zero]; exact ⟨0,.zero,by simp⟩
  | mem u hu =>
    refine ⟨_,.atom (-rate realPlace u) _ ⟨u,Submodule.subset_span ⟨hu.1,rfl⟩,rfl⟩,?_⟩
    intro t ht
    have he : t = -rate realPlace u := support_single_subset ht
    rw [he,neg_neg]
    exact ⟨_,hu.2⟩
  | add u v hu hv h h' =>
    obtain ⟨f,hf,hs⟩ := h
    obtain ⟨g,hg,ht⟩ := h'
    rw [value_add (coeff_moderate (band_coeff hu)) (coeff_moderate (band_coeff hv))]
    exact ⟨_,hf.add hg,fun t h => (support_add_subset f g h).elim (hs t) (ht t)⟩
  | smul a u hu h =>
    obtain ⟨f,hf,hs⟩ := h
    rw [value_smul (coeff_moderate (band_coeff hu))]
    exact ⟨_,hf.smul a, fun t ht => hs t (support_smul_subset a f ht)⟩

/-- At every prescribed real precision, the series agrees with the
expansion of a finite shifted sum approximating the given point. -/
def Expands (x : Limit) (f : Expansion) :=
  ∀ r : ℝ, ∃ y g, Packed y g ∧ Small r (x-y) ∧ ∀ t ≤ -r, f.coeff t = g.coeff t

theorem Packed.expands (h : Packed x f) : Expands x f :=
  fun _ => ⟨_,_,h,by rw [sub_self]; exact Small.zero _,fun _ _ => rfl⟩

theorem exists_expansion (h : ∀ r : ℝ, ∃ y g, Packed y g ∧ Small r (x-y)) :
    ∃ f, Expands x f := by
  choose y g hg hy using h
  let c (t : ℝ) := (g (-t)).coeff t
  have he (r t : ℝ) (ht : t ≤ -r) : c t = (g r).coeff t := by
    have hs : Small (-t) (y (-t) - y r) := by
      simpa only [sub_sub_sub_cancel_left] using (hy r |>.mono (by linarith : r ≤ -t)).sub (hy (-t))
    have hu := ((hg (-t)).sub (hg r)).small_iff.mp hs
    by_contra hn
    have hv := hu t (by rwa [mem_support, coeff_sub, ne_eq, sub_eq_zero])
    linarith
  have hw : (Function.support c).IsPWO := by
    rw [Set.isPWO_iff_isWF,Set.isWF_iff_no_descending_seq]
    intro u hu hh
    apply Set.isWF_iff_no_descending_seq.mp (g (-(u 0))).isPWO_support.isWF u hu
    intro n
    rw [mem_support, ← he _ _ (by rw [neg_neg]; exact hu.antitone (Nat.zero_le n))]
    exact hh n
  exact ⟨⟨c,hw⟩,fun r => ⟨_,_,hg r,hy r,he r⟩⟩

end TruthMines.DigitIndependence
