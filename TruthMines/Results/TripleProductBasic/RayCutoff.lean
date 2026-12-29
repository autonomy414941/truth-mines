/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Capping
import Mathlib.Tactic.FinCases

/-!
# Choosing the ray and its initial shells
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

/-!
## The final integral allocation

On an initial slice use the capped shares, with the one exceptional
adjustment. For a ray only its lower rows matter. We store one
representative at the first available nonnegative scalar order.
-/

section

namespace Raw

variable (r : Raw)

public structure Usable : Prop where
  low : r.lower
  fit : r.fits
  order : r.early → r.ordered

@[expose] public def anchor : Prop :=
  r.Usable ∧ r.1.n ≤ max r.E r.start

@[expose] public def alloc : Orders :=
  if r.early then (if r.exception then r.reduced else r.capped) else r.shares

@[expose] public def shift := size r.alloc

public lemma usable_of_ordered (h : r.ordered) (hf : r.fits) : r.Usable :=
  ⟨r.lower_of_ordered h,hf,fun _ => h⟩

public lemma safe (h : r.Usable) : r.Safe r.alloc := by
  by_cases he : r.early
  · rw [alloc,ite_eq_left he]
    split
    next hx => exact (r.reduced_properties (h.order he) h.fit he hx).1
    next => exact r.capped_safe (h.order he) h.fit
  · rw [alloc,ite_eq_right he]
    exact r.shares_safe h.fit

public lemma stable (he : ¬r.early) : r.shift = r.E := by
  rw [shift,alloc,ite_eq_right he]
  rfl

public lemma initial (h : r.Usable) (he : r.early) :
    r.1.n < r.shift ∧ r.shift < r.cost ∧ r.shift ≤ size r.capped := by
  have ho := h.order he
  have ht := r.capped_total ho h.fit
  have hl := r.capped_large h.fit he
  rw [shift,alloc,ite_eq_left he]
  split
  next hx =>
    obtain ⟨_,hh,hc⟩ := r.reduced_properties ho h.fit he hx
    unfold exception at hx
    omega
  next hx =>
    unfold exception cost at hx
    unfold cost
    omega

public lemma early_iff (h : r.Usable) : r.early ↔ r.1.n < r.shift := by
  by_cases he : r.early
  · exact iff_of_true he (r.initial h he).1
  · rw [r.stable he]
    rfl

public lemma saving (h : r.Usable) (he : r.early) :
    2 * r.shift + size r.1.k + size r.1.l < 160 * (r.cost - r.shift) := by
  obtain ⟨_,h₁,h₂⟩ := r.initial h he
  have h₃ := r.capped_total (h.order he) h.fit
  have h₄ := r.capped_bound
  unfold cost at *
  omega

public lemma alloc_stable (he : ¬r.early) : r.alloc = r.shares := ite_eq_right he

end Raw

public abbrev Atom := {r : Raw // r.anchor}

end

/-!
## Integral coordinates of a signed table

The two lower rows fix the two bottom orders and the auxiliary order.
The balancing inequalities are exactly what is needed for the three
tensor orders to be nonnegative.
-/

section

open Finset

namespace Raw

variable (r : Raw)

@[expose] public def point : Base where
  T i := r.alloc i + r.1.l i
  κ i := r.1.k i + r.shift - 2 * r.alloc i
  a i := r.alloc i + r.1.l i - r.u i
  b i := r.tail i - r.alloc i

@[expose] public def J (i : B) :=
  max (r.point.b i - r.point.a i) (min (r.point.b i) (r.1.n - r.shift))

public lemma orders (h : r.Usable) (i : B) :
    r.point.T i = r.alloc i + r.1.l i ∧
    r.point.κ i + 2 * r.alloc i = r.1.k i + r.shift ∧
    r.point.a i + r.u i = r.point.T i ∧
    r.point.b i + r.alloc i = r.tail i ∧
    r.point.a i + r.point.b i = r.v i := by
  have hu := (r.safe h).room i
  have ht := (r.safe h).limit i
  have he := r.tail_add h.low i
  have hb : 2 * r.alloc i ≤ r.1.k i + r.shift := (r.safe h).balance i
  refine ⟨rfl,Nat.sub_add_cancel hb,Nat.sub_add_cancel hu,Nat.sub_add_cancel ht,?_⟩
  simp only [point]
  omega

public lemma integral (h : r.Usable) : r.point.integral := by
  intro i
  obtain ⟨_,_,ha,_,hb⟩ := r.orders h i
  have hv := r.v_le h.low i
  omega

public lemma tensor_sum (h : r.Usable) : size r.point.κ = size r.1.k + r.shift := by
  have he : ∑ i, (r.point.κ i + 2 * r.alloc i) = ∑ i, (r.1.k i + r.shift) :=
    sum_congr rfl fun i _ => (r.orders h i).2.1
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  change size r.point.κ + 2 * r.shift = size r.1.k + (3 : ℕ) * r.shift at he
  omega

public lemma column_sum : size r.point.T = r.shift + size r.1.l := by
  change (∑ i, (r.alloc i + r.1.l i)) = _
  rw [sum_add_distrib]
  rfl

public lemma mass (h : r.Usable) :
    r.point.mass = 2 * r.shift + size r.1.k + size r.1.l := by
  rw [Base.mass,sum_add_distrib]
  change size r.point.κ + size r.point.T = _
  rw [tensor_sum _ h,column_sum]
  omega

public lemma tail_sum (h : r.Usable) : r.total = size r.point.b + r.shift := by
  have hs : ∑ i, r.tail i = ∑ i, (r.point.b i + r.alloc i) :=
    sum_congr rfl fun i _ => (r.orders h i).2.2.2.1.symm
  rw [sum_add_distrib] at hs
  exact hs

public lemma anchor_bound (h : r.anchor) : r.1.n ≤ r.point.mass := by
  have hm := r.mass h.1
  by_cases he : r.early
  · have := (r.initial h.1 he).1
    omega
  have hs := r.stable he
  have ht := r.tail_sum h.1
  have hb : size r.point.b ≤ size r.point.T := by
    apply sum_le_sum
    intro i _
    have := r.integral h.1 i
    omega
  rw [column_sum] at hb
  have := r.start_le_total h.1.low
  have := h.2
  omega

public lemma J_bounds (i : B) :
    r.point.b i - r.point.a i ≤ r.J i ∧ r.J i ≤ r.point.b i := by
  unfold J
  omega

public lemma J_small (h : r.Usable) (he : r.early) (i : B) :
    r.J i = r.point.b i - r.point.a i := by
  have := (r.initial h he).1
  unfold J
  omega

end Raw

end

/-!
## The moving first row of the Whittaker weight

The scalar order p gives tensor degree p plus the common shift.
For that degree, the remaining dominance condition is precisely the
strict ordering of the top two shifted exponents.
-/

namespace Raw

variable {r s : Raw} {p : ℤ}

public structure Match (r : Raw) (p : ℤ) (s : Raw) : Prop where
  frame : r.reset 0 = s.reset 0
  degree : (s.1.n : ℤ) = p + r.shift

namespace Match

variable (h : r.Match p s)
include h

public lemma start : r.start = s.start := congrArg (fun t : Raw => t.1.n) h.frame

public lemma shares : r.shares = s.shares := by
  simpa only [reset_shares] using congrArg Raw.shares h.frame

public lemma E : r.E = s.E := by rw [Raw.E,Raw.E,h.shares]

public lemma u : r.u = s.u := by simpa only [reset_u] using congrArg Raw.u h.frame

public lemma v : r.v = s.v := by simpa only [reset_v] using congrArg Raw.v h.frame

public lemma k : r.1.k = s.1.k := by
  simpa only [reset_k] using congrArg (fun t : Raw => t.1.k) h.frame

public lemma l : r.1.l = s.1.l := by
  simpa only [reset_l] using congrArg (fun t : Raw => t.1.l) h.frame

public lemma lower (hr : r.lower) : s.lower :=
  (s.reset_lower 0).mp (h.frame ▸ (r.reset_lower 0).mpr hr)

public lemma fits (hr : r.fits) : s.fits :=
  (s.reset_fits 0).mp (h.frame ▸ (r.reset_fits 0).mpr hr)

public lemma first (hr : r.Usable) (i : B) :
    (r.point.T i : ℤ) + p + r.point.κ i - r.point.b i + 2 = (s.wt i 0 : ℤ) := by
  have ht := s.first_row (h.lower hr.low) i
  rw [← h.u,← h.v,← h.k,← h.l] at ht
  have hn := h.degree
  obtain ⟨ha,hb,_,hc,_⟩ := r.orders hr i
  have hh := r.tail_add hr.low i
  omega

public lemma dominance (hr : r.Usable) : r.point.dominant p ↔ s.ordered := by
  have hl := h.lower hr.low
  rw [Base.dominant,ordered_iff]
  apply forall_congr'
  intro i
  have ht := h.first hr i
  obtain ⟨_,_,ha,_,_⟩ := r.orders hr i
  rw [h.u] at ha
  unfold Raw.u at ha
  have hh := hl i
  omega

public lemma highest (hr : r.Usable) (i : B) : r.point.highest p i = s.shape i := by
  obtain ⟨_,_,ha,_,hb⟩ := r.orders hr i
  rw [h.u] at ha
  rw [h.v] at hb
  have ht := h.first hr i
  funext j
  fin_cases j
  · change ((r.point.T i : ℤ) + p + r.point.κ i - r.point.b i).toNat = s.wt i 0 - 2
    omega
  · change r.point.T i - r.point.a i = s.u i
    omega
  · exact hb

end Match

public lemma own (r : Raw) : r.Match ((r.1.n : ℤ) - r.shift) r :=
  ⟨rfl,by omega⟩

public lemma admissible_slice (h : r.Usable) (he : r.early) :
    r.point.dominant ((r.1.n : ℤ) - r.shift) :=
  ((r.own).dominance h).mpr (h.order he)

public lemma slice_cutoff (h : r.Usable) (he : r.early) (i : B) :
    r.J i ≤ r.point.κ i := by
  have hd := admissible_slice h he i
  rw [r.J_small h he]
  have hl := (r.initial h he).1
  omega

end Raw

/-!
## A single ray for every tail

A positive bottom order occurs in at most one block. In that block
the tensor coordinate is a unit, so the integral over the corresponding
last root can delay the ray to its exact starting degree.
-/

section

open Finset

namespace Raw

variable {r : Raw} {p : ℤ}

public lemma unique_bottom (h : r.Usable) (he : ¬r.early) {i : B}
    (hi : r.point.b i ≠ 0) : r.point.κ i = 0 ∧ size r.point.b = r.point.b i := by
  obtain ⟨_,hk,_,hb,_⟩ := r.orders h i
  rw [r.alloc_stable he] at hb hk
  rw [r.stable he] at hk
  have hs : r.shares i < r.tail i := by omega
  have ht := r.tight hs
  refine ⟨by omega,?_⟩
  apply sum_eq_single i
  · intro j _ hj
    have hl := (r.orders h j).2.2.2.1
    rw [r.alloc_stable he,r.other_full hs j hj] at hl
    omega
  · simp

public lemma anchor_limit (ha : r.anchor) (he : ¬r.early) :
    r.1.n ≤ r.shift + size r.point.b := by
  have hs := r.stable he
  have hn := ha.2
  have ht := r.tail_sum ha.1
  have hh := r.start_le_total ha.1.low
  omega

@[expose] public def guard (r : Raw) (p : ℤ) : Prop :=
  0 ≤ p ∧ ∀ i, (r.J i : ℤ) ≤ p + r.point.κ i

@[expose] public def emits (r : Raw) (p : ℤ) : Prop :=
  if r.early then p = (r.1.n : ℤ) - r.shift else r.guard p

public lemma guard_iff (ha : r.anchor) (he : ¬r.early) :
    r.guard p ↔ 0 ≤ p ∧ (r.1.n : ℤ) ≤ p + r.shift ∧ r.point.dominant p := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_,?_⟩
    · have hs := anchor_limit ha he
      by_cases hz : ∀ i, r.point.b i = 0
      · rw [show size r.point.b = 0 by simp [size,hz]] at hs
        omega
      push Not at hz
      obtain ⟨i,hi⟩ := hz
      obtain ⟨hc,hb⟩ := unique_bottom ha.1 he hi
      have hj := h i
      unfold J at hj
      omega
    · intro i
      have := (r.J_bounds i).1
      have := h i
      omega
  · rintro ⟨hp,hl,hd⟩
    refine ⟨hp,fun i => ?_⟩
    have := hd i
    unfold J
    omega

public lemma emits_dominant (ha : r.anchor) (hp : r.emits p) : r.point.dominant p := by
  unfold emits at hp
  split at hp
  next he => exact hp.symm ▸ admissible_slice ha.1 he
  next he => exact ((guard_iff ha he).mp hp).2.2

public lemma emits_start (ha : r.anchor) (hp : r.emits p) :
    (r.1.n : ℤ) ≤ p + r.shift := by
  unfold emits at hp
  split at hp
  next => omega
  next he => exact ((guard_iff ha he).mp hp).2.1

end Raw

end

end TruthMines.Results.TripleProductBasic
