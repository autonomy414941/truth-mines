/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Choice

/-!
# Integral coordinates of a signed table

The two lower rows fix the two bottom orders and the auxiliary order.
The balancing inequalities are exactly what is needed for the three
tensor orders to be nonnegative.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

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

end TruthMines.Results.TripleProductBasic
