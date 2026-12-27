module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeCalculus
public import Mathlib.Tactic.LinearCombination

/-!
# Eliminating the lapse without solving an auxiliary boundary problem
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


abbrev twice (p f : A) := L p (L p f)
abbrev thrice (p f : A) := L p (twice p f)
abbrev powerFour (p f : A) := L p (thrice p f)

@[simp] lemma D_zero : D 0 = 0 := by simpa using D_C 0
@[simp] lemma L_zero (p : A) : L p 0 = 0 := by simp [L]
lemma L_sub (p f g : A) : L p (f-g) = L p f - L p g := by simp [L, mul_sub]; ring
lemma L_add (p f g : A) : L p (f+g) = L p f + L p g := by simp [L, mul_add]; ring
lemma L_shift (p q f : A) : L p f = L q f + (p-q)*f := by unfold L; ring

lemma shift_twice {u : A} (du : D u = -u*u) (v f : A) :
    twice (v+u) f = twice v f + u * L v f + u * L v f := by
  simp only [twice, L, D_add, D_mul, du]
  ring

lemma shift_thrice {u : A} (du : D u = -u*u) (v f : A) :
    thrice (v+u) f = L (v+3*u) (twice v f) := by
  unfold thrice
  rw [shift_twice du, L_add, L_add, L_mul, du, L_shift (v+u) v, L_shift (v+u) v,
    L_shift (v+3*u) v]
  unfold twice
  ring

/-- Four scalar differential identities used by one of the two helicities.
They are independent of the incident fields. -/
structure Relations (x y v u p c : A) : Prop where
  du : D u = -u*u
  dp : D p + (v+3*u-y)*p = 0
  mix : D (x-y) + (v+3*u-y)*(x-y) - p = c
  dc : D c + (v+u-y)*c = 0

/-- One shear equation together with the trace equation. -/
structure Sources (x y v p a g w : A) : Prop where
  shear : L y (L x a) + p*a = twice y w
  trace : twice x a + twice v g = L x (L y w) - p*w

namespace Sources
variable {x y v u p c a g w : A} (h : Sources x y v p a g w)

include h in
lemma first : L y (L y w - L x a) = p*a := by
  rw [L_sub]
  exact sub_eq_iff_eq_add'.mpr h.shear.symm

include h in
lemma second : twice v g = p*(a-w) + (x-y)*(L y w - L x a) := by
  have ht : twice x a + twice v g = L x (L y w) - p*w := h.trace
  have he := h.first
  rw [← sub_eq_iff_eq_add'.mpr (show L x (L y w) - p*w = twice x a + twice v g from ht.symm)]
  unfold twice
  rw [sub_right_comm, ← L_sub, L_shift x y, he]
  ring

include h in
theorem third (r : Relations x y v u p c) :
    thrice (v+u) g = c * (L y w - L x a) := by
  rw [shift_thrice r.du, h.second, L_add, L_mul, L_mul, L_shift (v+3*u) y (a-w),
    L_shift (v+3*u) y (L y w - L x a), h.first, L_sub, L_shift y x a]
  linear_combination (a-w)*r.dp + (L y w - L x a)*r.mix

include h in
theorem fourth (r : Relations x y v u p c) :
    powerFour (v+u) g = c*p*a := by
  rw [powerFour, h.third r, L_mul, L_shift (v+u) y, h.first]
  linear_combination (L y w - L x a)*r.dc

include h in
theorem lapse (r : Relations x y v u p c)
    (hp : ∀ z, ev z p ≠ 0) (hc : ∀ z, ev z c ≠ 0)
    (ha : a = 0) (hg : g = 0) : w = 0 := by
  have h₃ := h.third r
  have h₂ := h.second
  subst a g
  simp only [thrice, twice, L_zero, sub_zero] at h₃ h₂
  have hy : L y w = 0 := by
    apply ext
    intro z
    have he := congrArg (ev z) h₃.symm
    rw [map_mul, map_zero, mul_eq_zero] at he
    rw [map_zero]
    exact he.resolve_left (hc z)
  simp only [hy, mul_zero, add_zero, zero_sub] at h₂
  apply ext
  intro z
  have he := congrArg (ev z) h₂
  simp only [map_mul, map_zero, map_neg, mul_eq_zero, neg_eq_zero, eq_comm (a := (0:ℂ))] at he
  rw [map_zero]
  exact he.resolve_left (hp z)

end Sources

end TruthMines.SubextremalKerrHorizonGluing.Latitude
