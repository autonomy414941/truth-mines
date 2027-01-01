module

public import TruthMines.Results.DigitIndependence.Blocks

/-!
# Closure of a band at all exponential orders
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {w : Place ℚ} {P Q R : ℝ → ℝ → Prop} {x y : Limit} {c : ℝ}

/-- Approximation to arbitrary precision by sums supported in a given region. -/
def ClosedBand (w : Place ℚ) (P : ℝ → ℝ → Prop) (x : Limit) :=
  ∀ r : ℝ, ∃ z, InBand w P z ∧ Small r (x-z)

theorem InBand.close (hx : InBand w P x) : ClosedBand w P x :=
  fun _ => ⟨_,hx,by rw [sub_self]; exact Small.zero _⟩

namespace ClosedBand

theorem mono (hx : ClosedBand w P x) (h : ∀ a b, P a b → Q a b) : ClosedBand w Q x := by
  intro r
  obtain ⟨z,hz,he⟩ := hx r
  exact ⟨z,hz.mono h,he⟩

theorem zero : ClosedBand w P 0 := InBand.zero.close

theorem add (hx : ClosedBand w P x) (hy : ClosedBand w P y) : ClosedBand w P (x+y) := by
  intro r
  obtain ⟨u,hu,he⟩ := hx r
  obtain ⟨v,hv,he'⟩ := hy r
  exact ⟨_,hu.add hv,by rw [add_sub_add_comm]; exact he.add he'⟩

theorem neg (hx : ClosedBand w P x) : ClosedBand w P (-x) := by
  intro r
  obtain ⟨u,hu,he⟩ := hx r
  exact ⟨_,InBand.zero.sub hu,by simpa only [zero_sub,neg_sub_neg,neg_sub] using he.neg⟩

theorem mul (hx : ClosedBand w P x) (hy : ClosedBand w Q y)
    (h : ∀ a b c d, P a b → Q c d → R (a+c) (b+d)) : ClosedBand w R (x*y) := by
  intro r
  obtain ⟨a,ha⟩ := bounded x
  obtain ⟨b,hb⟩ := bounded y
  obtain ⟨u,hu,he⟩ := hx (min (r-b) a)
  obtain ⟨v,hv,he'⟩ := hy (r-a)
  have ht : Small a u := by simpa using ha.sub (he.mono (min_le_right ..))
  have h1 := (he.mono (min_le_left ..)).mul hb
  have h2 := ht.mul he'
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel] at h2
  exact ⟨_,hu.mul hv h,by rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]; exact h1.add h2⟩

theorem sum {I : Type} {s : Finset I} {f : I → Limit}
    (h : ∀ i ∈ s, ClosedBand w P (f i)) : ClosedBand w P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem sub (hx : ClosedBand w P x) (hy : ClosedBand w P y) : ClosedBand w P (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem separate (hx : ClosedBand w P x) (hy : ClosedBand w Q y)
    (h : ∀ a b, P a b → Q a b → False) {r : ℝ} (he : Small r (x-y)) : Small r x := by
  obtain ⟨u,hu,hu'⟩ := hx r
  obtain ⟨v,hv,hv'⟩ := hy r
  have hs := hu.separate hv h (r := r) (by
    rw [show u-v = (x-y)+(y-v)-(x-u) by ring]
    exact (he.add hv').sub hu')
  simpa using hu'.add hs

theorem disjoint (hx : ClosedBand w P x) (hy : ClosedBand w Q x)
    (h : ∀ a b, P a b → Q a b → False) : x = 0 :=
  Small.vanish fun r => hx.separate hy h (by rw [sub_self]; exact Small.zero r)

theorem of_limits (hx : x ∈ limits (sums w c)) : ClosedBand w (line c) x := by
  obtain ⟨u,hu,h⟩ := hx
  intro r
  obtain ⟨j,hj⟩ := (h r).exists
  exact ⟨_,mem_sums.mp (hu j),by simpa only [neg_sub] using hj.neg⟩

theorem in_limits (hx : ClosedBand w P x) : x ∈ limits allSums := by
  choose u hu he using fun i : ℕ => hx (-(i:ℝ))
  refine ⟨u,fun i => (hu i).all, fun r => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-r))] with i hi
  simpa only [neg_sub] using (he i).neg.mono (by linarith : -(i:ℝ) ≤ r)

end ClosedBand

end TruthMines.DigitIndependence
