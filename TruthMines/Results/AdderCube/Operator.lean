module

public import TruthMines.Results.AdderCube.Parameters

/-!
# Hölder duality for a mixture of three evaluations
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

abbrev Row := Fin 4 → ℝ

/-- Use zero and a conjugate pair ±i r, with total probability β for the pair. -/
structure Sample where
  r : ℝ
  beta : ℝ
  nonneg : 0 ≤ beta
  le : beta ≤ 1

def total (f : Row) := f 0+f 1+f 2+f 3

namespace Sample

variable (s : Sample)

def re (f : Row) :=
  (1-3*s.r^2)*(f 0+f 3)+(1+s.r^2)*(f 1+f 2)

def im (f : Row) :=
  (3-s.r^2)*s.r*(f 3-f 0)+(1+s.r^2)*s.r*(f 2-f 1)

def energy (f : Row) := (1-s.beta)*total f^2 + s.beta*(s.re f^2+s.im f^2)

theorem energy_nonneg (f : Row) : 0 ≤ s.energy f :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr s.le) (sq_nonneg _))
    (mul_nonneg s.nonneg (by positivity))

def Bounded (v : Index) := ∀ f : Row, s.energy f ≤ v.bound^2*v.size f^2

end Sample

namespace Index

variable (v : Index)

/-- Supply a dual test whose pairing is the energy and whose norm has
the matching bound. At zero energy no division is needed. -/
theorem by_duality {E : ℝ} (hE : 0 ≤ E) (f g : Row) (he : E = ∑ i, f i*g i)
    (hg : |g 0|^v.q + |g 1|^v.q + |g 2|^v.q + |g 3|^v.q ≤ v.m^v.q*v.Z*E^(v.q/2)) :
    E ≤ v.bound^2*v.size f^2 := by
  rcases hE.eq_or_lt with hz|hp
  · rw [← hz]; positivity
  have hm := v.m_pos
  have hZ := v.Z_pos
  have hq := v.q_pos
  have hh : (∑ i, |g i| ^ v.q) ^ (1 / v.q) ≤ v.bound*√E := by
    have h := rpow_le_rpow (by positivity) hg (inv_nonneg.mpr hq.le)
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      rpow_rpow_inv hm.le hq.ne', ← rpow_mul hp.le,
      show v.q/2*v.q⁻¹ = 1/2 by field_simp, ← sqrt_eq_rpow] at h
    norm_num [Fin.sum_univ_succ, one_div, ← add_assoc]
    exact h
  have hi : E ≤ v.size f*(v.bound*√E) := by
    refine he.trans_le ((Real.inner_le_Lp_mul_Lq univ f g v.holder).trans ?_)
    rw [one_div v.a]
    exact mul_le_mul_of_nonneg_left hh (v.size_nonneg f)
  have hb : √E ≤ v.bound*v.size f := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hp)
    rw [← sq, sq_sqrt hE]
    exact hi.trans_eq (by ring)
  simpa only [sq_sqrt hE, mul_pow] using pow_le_pow_left₀ (sqrt_nonneg _) hb 2

end Index

end TruthMines.Results.AdderCube
