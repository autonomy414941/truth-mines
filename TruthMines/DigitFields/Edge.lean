module

public import TruthMines.DigitFields.Recenter

/-!
# Intervals of local rates for leading residues

Represent a residue by a fraction whose denominator has a single
second rate at its leading real level. Measure the numerator relative
to that rate. Different fractions can be used for the same residue.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {w : Place ℚ} {C L H L' H' : ℝ} {r s : Leading}

private theorem good_rat (q : ℚ) : Good w C (q:Limit) 0 0 0 := by
  refine ⟨Unit,inferInstance,1,one_pos,?_⟩
  intro τ D f u
  let t (_ : Unit) (_ : ℕ) := q
  rw [map_ratCast,mul_zero]
  refine ⟨t,(q:Limit),?_,?_,by rw [sub_self]; exact Small.zero _⟩
  · intro j
    filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (height q))] with n hn
    rwa [one_mul]
  · have h : InBand w (Cone C 0 0 0) 1 :=
      by simpa using InBand.rat (w := w) (P := Cone C 0 0 0) (by simp [Cone]) 1
    have ht : Printed t w (Cone C 0 0 0) (value (t ()) * 1) := Written.entry _ () h
    simpa [t] using ht

def Edge (w : Place ℚ) (C : ℝ) (r : Leading) (L H : ℝ) : Prop :=
  ∃ x : finiteRing, reduce x = r ∧ ∃ (d : Limit) (u v : ℝ),
    Level u d ∧ Good w C d u v v ∧ Good w C (d*x.val) u (v+L) (v+H)

namespace Edge

theorem widen (h : Edge w C r L H) (hl : L' ≤ L) (hh : H ≤ H') : Edge w C r L' H' := by
  obtain ⟨x,rfl,d,u,v,hd,gd,hx⟩ := h
  exact ⟨x,rfl,d,u,v,hd,gd,hx.widen (by linarith) (by linarith)⟩

theorem add (h : Edge w C r L H) (g : Edge w C s L H) : Edge w C (r+s) L H := by
  obtain ⟨x,rfl,d,u,v,hd,gd,hx⟩ := h
  obtain ⟨y,rfl,e,a,b,he,ge,hy⟩ := g
  refine ⟨x+y,map_add _ _ _,d*e,u+a,v+b,hd.mul he,gd.mul ge,?_⟩
  change Good w C (d*e*(x.val+y.val)) _ _ _
  rw [show d*e*(x.val+y.val) = d*x.val*e+d*(e*y.val) by ring]
  apply Good.add
  · simpa only [add_right_comm v b,add_assoc] using hx.mul ge
  · simpa only [add_assoc] using gd.mul hy

theorem mul (h : Edge w C r L H) (g : Edge w C s L' H') :
    Edge w C (r*s) (L+L') (H+H') := by
  obtain ⟨x,rfl,d,u,v,hd,gd,hx⟩ := h
  obtain ⟨y,rfl,e,a,b,he,ge,hy⟩ := g
  refine ⟨x*y,map_mul _ _ _,d*e,u+a,v+b,hd.mul he,gd.mul ge,?_⟩
  change Good w C (d*e*(x.val*y.val)) _ _ _
  rw [mul_mul_mul_comm,add_add_add_comm v b L,add_add_add_comm v b H]
  exact hx.mul hy

private theorem rat {x : finiteRing} {q : ℚ} (hq : x.val = (q:Limit)) :
    Edge w C (reduce x) 0 0 := by
  refine ⟨x,rfl,1,0,0,level_one,by simpa using good_rat (w := w) (C := C) 1,?_⟩
  rw [hq,one_mul,zero_add]
  exact good_rat _

theorem zero : Edge w C 0 0 0 := by
  simpa only [map_zero] using rat (x := 0) (q := 0) (w := w) (C := C) Rat.cast_zero.symm

theorem one : Edge w C 1 0 0 := by
  simpa only [map_one] using rat (x := 1) (q := 1) (w := w) (C := C) Rat.cast_one.symm

theorem neg (h : Edge w C r L H) : Edge w C (-r) L H := by
  have hh : Edge w C (-1) 0 0 := by
    simpa only [map_neg,map_one] using rat (x := -1) (q := -1) (w := w) (C := C)
      (by rw [Rat.cast_neg,Rat.cast_one]; rfl)
  simpa using hh.mul h

theorem inv (h : Edge w C r 0 0) : Edge w C r⁻¹ 0 0 := by
  obtain rfl|hne := eq_or_ne r 0
  · rw [inv_zero]; exact zero
  obtain ⟨x,rfl,d,u,v,hd,gd,hx⟩ := h
  have hl := reduce_ne.mp hne
  let y : finiteRing := ⟨x.val⁻¹,hl.unit.2⟩
  have he : x*y = 1 := Subtype.ext (mul_inv_cancel₀ hl.ne)
  rw [add_zero] at hx
  refine ⟨y,(inv_eq_of_mul_eq_one_right (by rw [← map_mul,he,map_one])).symm,d*x.val,u,v,
    by simpa only [add_zero] using hd.mul hl,hx,?_⟩
  change Good w C (d*x.val*x.val⁻¹) _ _ _
  rw [mul_inv_cancel_right₀ hl.ne,add_zero]
  exact gd

end Edge

def basal (w : Place ℚ) (C : ℝ) : Subfield Leading where
  carrier := {r | Edge w C r 0 0}
  zero_mem' := Edge.zero
  one_mem' := Edge.one
  neg_mem' := Edge.neg
  add_mem' := Edge.add
  mul_mem' h g := by simpa using Edge.mul h g
  inv_mem' _ h := Edge.inv h

end TruthMines.DigitFields
