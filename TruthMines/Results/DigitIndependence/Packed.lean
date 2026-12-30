module

public import TruthMines.Results.DigitIndependence.Band
public import TruthMines.Results.DigitIndependence.Gap

/-!
# Separating the real rates in a finite sum of shifts

Each rational shift is recorded as a monomial of degree minus its
real logarithmic rate. Its coefficient is the entire shift in the
sequence field. Recording the coefficient retains subexponential data.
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

abbrev Expansion := Limit⟦ℝ⟧

/-- Finite expansion of a sum of shifts. The relation is independent
of the second place and of any chosen representation of the sum. -/
inductive Packed : Limit → Expansion → Prop
  | atom (t : ℝ) (x : Limit) (h : InBand realPlace (fun a _ => -a = t) x) :
    Packed x (single t x)
  | add {x y : Limit} {f g : Expansion} : Packed x f → Packed y g → Packed (x+y) (f+g)

namespace Packed

variable {x y : Limit} {f g : Expansion}

theorem zero : Packed 0 0 := by
  simpa only [map_zero] using atom 0 0 .zero

theorem finite (h : Packed x f) : f.support.Finite := by
  induction h with
  | atom t => exact (Set.finite_singleton t).subset support_single_subset
  | add _ _ h h' => exact (h.union h').subset (support_add_subset _ _)

theorem mul (h : Packed x f) (h' : Packed y g) : Packed (x*y) (f*g) := by
  induction h with
  | add _ _ ha hb => rw [add_mul,add_mul]; exact ha.add hb
  | atom r x hx =>
    induction h' with
    | add _ _ ha hb => rw [mul_add,mul_add]; exact ha.add hb
    | atom t y hy =>
      rw [single_mul_single]
      exact atom _ _ (hx.mul hy fun a b c d ha hc => by rw [neg_add,ha,hc])

theorem neg (h : Packed x f) : Packed (-x) (-f) := by
  induction h with
  | atom t x hx =>
    rw [show -single t x = single t (-x) by ext a; simp [coeff_neg,coeff_single]]
    exact atom _ _ (by simpa only [zero_sub] using InBand.zero.sub hx)
  | add _ _ ha hb => rw [neg_add,neg_add]; exact ha.add hb

theorem sub (h : Packed x f) (h' : Packed y g) : Packed (x-y) (f-g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add h'.neg

theorem homogeneous (h : Packed x f) (t : ℝ) :
    InBand realPlace (fun a _ => -a = t) (f.coeff t) := by
  induction h with
  | atom s x hx =>
    rw [coeff_single]
    split
    · subst t; exact hx
    · exact .zero
  | add _ _ ha hb => rw [coeff_add]; exact ha.add hb

theorem total (h : Packed x f) (s : Finset ℝ) (hs : f.support ⊆ s) :
    ∑ t ∈ s, f.coeff t = x := by
  induction h generalizing s with
  | atom t x hx =>
    by_cases h : x = 0
    · simp [h]
    have ht : t ∈ s := hs (by rwa [mem_support, coeff_single_same])
    simp [coeff_single, ht]
  | @add x y f g hf hg ha hb =>
    let u := s ∪ (hf.finite.toFinset ∪ hg.finite.toFinset)
    have hfu : f.support ⊆ u := fun t ht => by simp [u,ht]
    have hgu : g.support ⊆ u := fun t ht => by simp [u,ht]
    rw [Finset.sum_subset (show s ⊆ u from Finset.subset_union_left) (fun t _ hn =>
      by_contra fun ht => hn (hs ht))]
    simp only [coeff_add, Finset.sum_add_distrib, ha u hfu, hb u hgu]

theorem cut (h : Packed x f) {P : ℝ → Prop} (hp : ∀ t ∈ f.support, P t) :
    InBand realPlace (fun a _ => P (-a)) x := by
  rw [← h.total h.finite.toFinset (by simp)]
  exact InBand.sum fun i hi => (h.homogeneous i).mono fun _ _ he =>
    he.symm ▸ hp i (h.finite.mem_toFinset.mp hi)

theorem small_iff (h : Packed x f) {r : ℝ} :
    Small r x ↔ ∀ t ∈ f.support, -r < t := by
  constructor
  · intro hs t ht
    let s := h.finite.toFinset
    have hu : f.support ⊆ s := by simp [s]
    have he : x - f.coeff t = ∑ i ∈ s.erase t, f.coeff i := by
      exact sub_eq_of_eq_add (by rw [Finset.sum_erase_add _ _ (hu ht),h.total s hu])
    have hd : InBand realPlace (fun a _ => -a ≠ t) (x-f.coeff t) := by
      rw [he]
      exact InBand.sum fun i hi => (h.homogeneous i).mono fun _ _ ha =>
        ha.symm ▸ (Finset.mem_erase.mp hi).1
    have hm := (h.homogeneous t).separate (InBand.zero.sub hd) (fun _ _ h h' => h' h)
      (r := r) (by simpa only [zero_sub,sub_neg_eq_add,add_sub_cancel] using hs)
    by_contra! hle
    exact ht ((h.homogeneous t).vanish hm fun a _ ha => by linarith)
  · intro hr
    exact (h.cut hr).small fun a _ ha => by linarith

end Packed

end TruthMines.DigitIndependence
