module

public import TruthMines.Results.DigitIndependence.Expansion

/-!
# The expansion preserves products and detects equality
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

variable {x y : Limit} {f g : Expansion} {r s : ℝ}

private def Late (r : ℝ) (f : Expansion) := ∀ t ∈ f.support, -r < t

private theorem late_sub : Late r (f-g) ↔ ∀ t ≤ -r, f.coeff t = g.coeff t := by
  constructor
  · intro h t ht
    by_contra hn
    exact ht.not_gt (h t (by rwa [mem_support, coeff_sub, ne_eq, sub_eq_zero]))
  · intro h t ht
    rw [mem_support, coeff_sub, ne_eq, sub_eq_zero] at ht
    exact lt_of_not_ge fun hn => ht (h t hn)

private theorem Late.add (hf : Late r f) (hg : Late r g) : Late r (f+g) :=
  fun t ht => (support_add_subset f g ht).elim (hf t) (hg t)

private theorem Late.mul (hf : Late r f) (hg : Late s g) : Late (r+s) (f*g) := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp (support_mul_subset ht)
  rw [neg_add]
  exact add_lt_add (hf a ha) (hg b hb)

namespace Expands

theorem small_iff (hf : Expands x f) : Small r x ↔ ∀ t ∈ f.support, -r < t := by
  obtain ⟨u,F,hF,hu,he⟩ := hf r
  have ha : Small r x ↔ Small r u :=
    ⟨fun h => by simpa using h.sub hu, fun h => by simpa using hu.add h⟩
  rw [ha,hF.small_iff]
  constructor
  · intro h t ht
    by_contra! hle
    exact hle.not_gt (h t (by rwa [mem_support, ← he t hle]))
  · intro h t ht
    by_contra! hle
    exact hle.not_gt (h t (by rwa [mem_support, he t hle]))

theorem zero_iff (hf : Expands x f) : x = 0 ↔ f = 0 := by
  constructor
  · rintro rfl
    ext t
    rw [coeff_zero]
    by_contra h
    have := hf.small_iff.mp (Small.zero (-t)) t h
    linarith
  · rintro rfl
    exact Small.vanish fun _ => hf.small_iff.mpr (by simp)

theorem add (hf : Expands x f) (hg : Expands y g) : Expands (x+y) (f+g) := by
  intro r
  obtain ⟨u,F,hF,hu,he⟩ := hf r
  obtain ⟨v,G,hG,hv,he'⟩ := hg r
  refine ⟨_,_,hF.add hG,by rw [add_sub_add_comm]; exact hu.add hv,fun t ht => ?_⟩
  rw [coeff_add,coeff_add,he t ht,he' t ht]

theorem sub (hf : Expands x f) (hg : Expands y g) : Expands (x-y) (f-g) := by
  intro r
  obtain ⟨u,F,hF,hu,he⟩ := hf r
  obtain ⟨v,G,hG,hv,he'⟩ := hg r
  refine ⟨_,_,hF.sub hG,by rw [sub_sub_sub_comm]; exact hu.sub hv,fun t ht => ?_⟩
  rw [coeff_sub,coeff_sub,he t ht,he' t ht]

theorem mul (hf : Expands x f) (hg : Expands y g) : Expands (x*y) (f*g) := by
  intro r
  obtain ⟨a,ha⟩ := bounded x
  obtain ⟨b,hb⟩ := bounded y
  obtain ⟨u,F,hF,hu,_⟩ := hf (min (r-b) a)
  obtain ⟨v,G,hG,hv,_⟩ := hg (r-a)
  have ht : Small a u := by simpa using ha.sub (hu.mono (min_le_right ..))
  have hl := hu.mono (min_le_left ..)
  have h1 := hl.mul hb
  have h2 := ht.mul hv
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel] at h2
  refine ⟨_,_,hF.mul hG,by rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]; exact h1.add h2,
    late_sub.mp ?_⟩
  have h3 : Late (r-b) (f-F) := (hf.sub hF.expands).small_iff.mp hl
  have h4 : Late (r-a) (g-G) := (hg.sub hG.expands).small_iff.mp hv
  have h5 : Late a F := hF.small_iff.mp ht
  have h6 : Late b g := hg.small_iff.mp hb
  have he := h3.mul h6
  have he' := h5.mul h4
  rw [sub_add_cancel] at he
  rw [add_sub_cancel] at he'
  rw [show f*g-F*G = (f-F)*g + F*(g-G) by rw [sub_mul,mul_sub,sub_add_sub_cancel]]
  exact he.add he'

theorem eq_iff (hf : Expands x f) (hg : Expands y g) : x = y ↔ f = g := by
  rw [← sub_eq_zero, (hf.sub hg).zero_iff, sub_eq_zero]

theorem pow (hf : Expands x f) (n : ℕ) : Expands (x^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Packed.one.expands
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem sum {I : Type} {s : Finset I} {x : I → Limit} {f : I → Expansion}
    (h : ∀ i ∈ s, Expands (x i) (f i)) : Expands (∑ i ∈ s, x i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Packed.zero.expands
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Expands

end TruthMines.DigitIndependence
