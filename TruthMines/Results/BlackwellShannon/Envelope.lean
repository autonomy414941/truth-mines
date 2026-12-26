module

public import TruthMines.Results.BlackwellShannon.Cubes
public import TruthMines.Results.BlackwellPerfect.Support

/-!
# A convex set of admissible mass pairs

The first terminal uses constant amplitudes 782/1000 and 805/1000.
On the other side the inactive and active masses c,r are measured
in units of 10⁻⁷. To admit a prediction, the active mass must cover
two scaled amplitudes u,v under a cubic budget. Each of the two
local inputs gives one linear inequality.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical

def power (x : ℝ) : ℝ := x ^ (10/9 : ℝ)

theorem power_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ power x := Real.rpow_nonneg h _

@[simp] theorem power_zero : power 0 = 0 := zero_rpow (by norm_num)

@[simp] theorem power_one : power 1 = 1 := one_rpow _

theorem power_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    power (x * y) = power x * power y := Real.mul_rpow hx hy

theorem support {x D C M Q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : 0 < D) (hc : 0 < C) (hm : 0 < M) (hq : 0 < Q)
    (h : M^9 * (D^9 + C^9) ≤ (D * C * Q)^9) :
    M ≤ D * (Q * power (1-x)) + C * (Q * power x) := by
  convert power_support (k := 9) (by decide) hx hx' hd hc hm hq h using 1
  norm_num [power]

def Admits (c r : ℝ) : Prop :=
  ∃ u v : ℝ, Cone u v r ∧ 5800000 ≤ c + u ∧ 5800000 * 1000000 ≤ 782^2 * c + 805^2 * v

namespace Admits

variable {c r c' r' : ℝ}

theorem mono (h : Admits c r) (hc : c ≤ c') (hr : r ≤ r') : Admits c' r' := by
  obtain ⟨u,v,⟨hu,hv,hn,he⟩,h₀,h₁⟩ := h
  exact ⟨u,v,⟨hu,hv,hn.trans hr,he.trans (pow_le_pow_left₀ hn hr 3)⟩,by linarith,by linarith⟩

theorem mix (h : Admits c r) (h' : Admits c' r') {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Admits ((1-t)*c + t*c') ((1-t)*r + t*r') := by
  obtain ⟨u,v,hs,h₀,h₁⟩ := h
  obtain ⟨u',v',hs',h₀',h₁'⟩ := h'
  have hw := sub_nonneg.mpr ht'
  refine ⟨_,_,(hs.scale hw).add (hs'.scale ht),?_,?_⟩
  · linear_combination (1-t) * h₀ + t * h₀'
  · linear_combination (1-t) * h₁ + t * h₁'

/-- Intersect a polygon side with the vertical line through the
available inactive mass C. The active mass R is above this side. -/
theorem segment (h : Admits c r) (h' : Admits c' r') {C R : ℝ} (hc : c' < c)
    (hl : c' ≤ C) (hr : C ≤ c)
    (he : (r'-r)*c + (c-c')*r ≤ (r'-r)*C + (c-c')*R) : Admits C R := by
  have hd := sub_pos.mpr hc
  let t := (c-C)/(c-c')
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have heq : (1-t)*c + t*c' = C := by unfold t; field_simp; ring
  apply (h.mix h' ht ht').mono heq.le
  apply le_of_mul_le_mul_left _ hd
  linear_combination he - (r'-r) * heq

end Admits


end TruthMines.BMC.Asymmetric
