module

public import TruthMines.Core.NumberTheory.Transcendence.Arith.Scale.Residue
public import TruthMines.Results.IndependentBases.Slopes
public import TruthMines.Core.NumberTheory.Transcendence.Shared.SamplingScale

/-!
# Exponential precision in a common field

The field contains the real constants as well as all sampled rational
sequences of linear logarithmic height. A strict rate bound ignores
multiplicative constants.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling]

open TruthMines.Core.NumberTheory.Transcendence.ExpScale (samplingScale)

abbrev Limit := samplingScale.Residue ℝ
abbrev MildSeq := samplingScale.mildAlgebra ℝ
abbrev takeSeq := samplingScale.residue ℝ

def real : ℝ →+* Limit := takeSeq.comp (algebraMap ℝ MildSeq)

instance : CharZero Limit := by
  constructor
  intro m n h
  apply Nat.cast_injective (R := ℝ)
  apply real.injective
  rwa [map_natCast,map_natCast]

theorem takeSeq_eq {x y : MildSeq} : takeSeq x = takeSeq y ↔
    ∀ c : ℝ, ∀ᶠ n in along, ‖x.val n - y.val n‖ ≤ scale c n := by
  rw [← sub_eq_zero,← map_sub,ExpScale.residue_eq_zero,samplingScale.tiny_iff]
  constructor
  · intro h c
    have ht := h (-c)
    rw [neg_neg] at ht
    exact ht
  · exact fun h c => h (-c)

def Small (r : ℝ) (x : Limit) :=
  ∃ (y : MildSeq) (c : ℝ), takeSeq y = x ∧ c < r ∧ ∀ᶠ n in along, ‖y.val n‖ ≤ scale c n

variable {x y : Limit} {r s : ℝ}

theorem Small.mono (h : Small r x) (hrs : r ≤ s) : Small s x := by
  obtain ⟨f,c,hf,hc,h⟩ := h
  exact ⟨f,c,hf,hc.trans_le hrs,h⟩

theorem Small.zero (r : ℝ) : Small r 0 :=
  ⟨0,r-1,map_zero _,by linarith,.of_forall fun n => by
    change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    exact (scale_pos _ _).le⟩

theorem Small.bound {f : MildSeq} (h : Small r (takeSeq f)) :
    ∀ᶠ n in along, ‖f.val n‖ ≤ scale r n := by
  obtain ⟨g,c,hg,hc,h⟩ := h
  filter_upwards [takeSeq_eq.mp hg.symm c,h,(absorb hc 2).filter_mono along_le] with n he hn ht
  rw [two_mul] at ht
  exact (norm_le_norm_sub_add _ (g.val n)).trans ((add_le_add he hn).trans ht)

theorem Small.neg (h : Small r x) : Small r (-x) := by
  obtain ⟨f,c,rfl,hc,h⟩ := h
  exact ⟨-f,c,map_neg _ _,hc,h.mono fun n hn => by
    change ‖-f.val n‖ ≤ _
    rwa [norm_neg]⟩

theorem Small.add (hx : Small r x) (hy : Small r y) : Small r (x+y) := by
  obtain ⟨f,c,rfl,hc,h⟩ := hx
  obtain ⟨g,d,rfl,hd,h'⟩ := hy
  obtain ⟨e,he,he'⟩ := exists_between (max_lt hc hd)
  refine ⟨f+g,e,map_add _ _ _,he',?_⟩
  filter_upwards [h,h',(absorb he 2).filter_mono along_le] with n hf hg h₂
  rw [two_mul] at h₂
  exact (norm_add_le (f.val n) (g.val n)).trans
    ((add_le_add (hf.trans (scale_mono (le_max_left ..) _))
      (hg.trans (scale_mono (le_max_right ..) _))).trans h₂)

theorem Small.sub (hx : Small r x) (hy : Small r y) : Small r (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Small.mul (hx : Small r x) (hy : Small s y) : Small (r+s) (x*y) := by
  obtain ⟨f,c,rfl,hc,h⟩ := hx
  obtain ⟨g,d,rfl,hd,h'⟩ := hy
  refine ⟨f*g,c+d,map_mul _ _ _,add_lt_add hc hd,?_⟩
  filter_upwards [h,h'] with n hf hg
  change ‖f.val n * g.val n‖ ≤ _
  rw [scale_add,norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (scale_pos _ _).le

theorem Small.sum {I : Type} {s : Finset I} {f : I → Limit}
    (h : ∀ i ∈ s, Small r (f i)) : Small r (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem bounded (x : Limit) : ∃ r, Small r x := by
  obtain ⟨f,rfl⟩ := samplingScale.residue_surjective ℝ x
  obtain ⟨c,-,h⟩ := samplingScale.mild_iff.mp (show samplingScale.Mild f.val from f.property)
  exact ⟨c+1,f,c,rfl,lt_add_one _,h⟩

theorem Small.vanish (h : ∀ r, Small r x) : x = 0 := by
  obtain ⟨f,rfl⟩ := samplingScale.residue_surjective ℝ x
  rw [ExpScale.residue_eq_zero,samplingScale.tiny_iff]
  exact fun c => (h (-c)).bound

end TruthMines.DigitIndependence
