/- SPDX-License-Identifier: MIT -/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
public import TruthMines.Geometry.HorizonLatitudeRigidity.Statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace TruthMines.Geometry.HorizonLatitudeRigidity

/- Choose w = 1 + (t + ik)(x-c). Use |w| as test, or w itself for k=0. -/
private theorem probe (c t k : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u c = 1 ∧
      ∀ x, u x ^ 2 = (1 + t * (x-c)) ^ 2 + (k * (x-c)) ^ 2 ∧
        0 ≤ t ^ 2 + k ^ 2 - deriv u x ^ 2 ∧
        (u x ^ 2) * (t ^ 2 + k ^ 2 - deriv u x ^ 2) = k ^ 2 := by
  by_cases hk : k = 0
  · subst k
    refine ⟨fun x => 1 + t * (x-c), by fun_prop, by simp, fun x => ?_⟩
    rw [((((hasDerivAt_id' x).sub_const c).const_mul t).const_add 1).deriv]
    simp
  let G := fun x => (1 + t * (x-c)) ^ 2 + (k * (x-c)) ^ 2
  have pos : ∀ x, 0 < G x := by
    intro x
    by_cases h : x = c
    · simp [h,G]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr h)))
  have sg : ContDiff ℝ 1 G := by unfold G; fun_prop
  refine ⟨fun x => Real.sqrt (G x), sg.sqrt (fun x => (pos x).ne'), by simp [G], fun x => ?_⟩
  have d := (hasDerivAt_id' x).sub_const c
  have hd : HasDerivAt G (2 * ((1 + t * (x-c)) * t + (k * (x-c)) * k)) x := by
    convert (((d.const_mul t).const_add 1).pow 2).add ((d.const_mul k).pow 2) using 1
    norm_num
    ring
  rw [Real.sq_sqrt (pos x).le, (hd.sqrt (pos x).ne').deriv]
  refine ⟨rfl, ?_⟩
  have he : G x * (t ^ 2 + k ^ 2 -
      (2 * ((1 + t * (x-c)) * t + k * (x-c) * k) / (2 * Real.sqrt (G x))) ^ 2) = k ^ 2 := by
    rw [div_pow, mul_pow (2:ℝ) (Real.sqrt _), Real.sq_sqrt (pos x).le]
    have h := pos x
    field_simp
    unfold G
    ring
  exact ⟨nonneg_of_mul_nonneg_right (he.symm ▸ sq_nonneg k) (pos x), he⟩

/-- Primitive for the two completed squares. M,N are the constant trial
derivatives of the real and imaginary components of w(E+iB). -/
@[expose] public noncomputable def flux (m : Data) (c t k M N x : ℝ) : ℝ :=
  let a := 1 + t * (x-c)
  let b := k * (x-c)
  (-m.p x) * (a^2 + b^2) + (m.F x + m.E x ^ 2 + m.B x ^ 2) * (a*t+b*k)
    - 2*k*m.J x - 2*M*(a*m.E x-b*m.B x) - 2*N*(a*m.B x+b*m.E x)
    + (x-c)*(M^2 + N^2)

private theorem algebra (F p dp o E B e b a d t k M N U v : ℝ)
    (hf : 0 ≤ F) (hU : U = a^2 + d^2) (hk : a*k-d*t = k)
    (hs : 0 ≤ t^2+k^2-v) (he : U * (t^2+k^2-v) = k^2) :
    F*v - (dp + F*o^2 + e^2 + b^2)*U ≤
      -dp*(a^2+d^2) + -p*(2*a*t+2*d*k) +
      ((2*p+2*E*e+2*B*b)*(a*t+d*k) + (F+E^2+B^2)*(t^2+k^2))
      - 2*k*(F*o+B*e-E*b) - 2*M*(t*E+a*e-(k*B+d*b)) -
      2*N*(t*B+a*b+(k*E+d*e)) + (M^2 + N^2) := by
  have hg : 0 ≤ t^2+k^2-v + U*o^2-2*k*o := by
    rcases (show 0 ≤ U by rw [hU]; positivity).eq_or_lt with h | h
    · have : k = 0 := by rw [← h] at he; nlinarith
      simpa [this, ← h] using hs
    apply nonneg_of_mul_nonneg_right _ h
    nlinarith only [he, sq_nonneg (U*o-k)]
  have h1 := sq_nonneg (t*E+a*e-(k*B+d*b)-M)
  have h2 := sq_nonneg (t*B+a*b+(k*E+d*e)-N)
  rw [hU] at hg ⊢
  linarith only [mul_nonneg hf hg, h1, h2,
    congrArg (fun z : ℝ => 2*z*(B*e-E*b)) hk]

private theorem deriv_bound (m : Data) (c t k M N x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1)
    (u : ℝ → ℝ)
    (hu : u x ^ 2 = (1 + t * (x-c)) ^ 2 + (k * (x-c)) ^ 2 ∧
        0 ≤ t ^ 2 + k ^ 2 - deriv u x ^ 2 ∧
        (u x ^ 2) * (t ^ 2 + k ^ 2 - deriv u x ^ 2) = k ^ 2) :
    m.F x * deriv u x ^ 2 -
    (deriv m.p x + m.F x * m.rot x ^ 2 + deriv m.E x ^ 2 + deriv m.B x ^ 2) * u x ^ 2 ≤
    deriv (flux m c t k M N) x := by
  have hf : 0 ≤ m.F x := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h, m.axis.1]
    rcases hx.2.eq_or_lt with h'|h'
    · rw [h', m.axis.2.1]
    exact (m.pos x ⟨h,h'⟩).le
  have dp := (m.regp.differentiable (by simp) x).hasDerivAt
  have de := (m.regE.differentiable (by simp) x).hasDerivAt
  have db := (m.regB.differentiable (by simp) x).hasDerivAt
  have dx := (hasDerivAt_id' x).sub_const c
  have da := (dx.const_mul t).const_add 1
  have dd := dx.const_mul k
  have d1 := dp.neg.mul ((da.pow 2).add (dd.pow 2))
  have d2 := (((m.metric x hx).add (de.pow 2)).add (db.pow 2)).mul
    ((da.mul_const t).add (dd.mul_const k))
  have d3 := (m.momentum x hx).const_mul (2*k)
  have d4 := ((da.mul de).sub (dd.mul db)).const_mul (2*M)
  have d5 := ((da.mul db).add (dd.mul de)).const_mul (2*N)
  have df := ((((d1.add d2).sub d3).sub d4).sub d5).add (dx.mul_const (M^2 + N^2))
  unfold flux
  erw [df.deriv]
  apply le_trans (algebra (m.F x) (m.p x) (deriv m.p x) (m.rot x) (m.E x) (m.B x)
    (deriv m.E x) (deriv m.B x) (1+t*(x-c)) (k*(x-c)) t k M N _ _ hf hu.1
    (by ring) hu.2.1 hu.2.2)
  norm_num [Pi.pow_apply, Pi.add_apply, Pi.neg_apply]
  exact le_of_eq (by ring)

public theorem cap (m : Data) (c t k M N l r : ℝ) (hl : -1 ≤ l) (hr : r ≤ 1)
    (hlr : l ≤ r) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u c = 1 ∧
    energy m u l r ≤ flux m c t k M N r - flux m c t k M N l := by
  obtain ⟨u, su, hu, h⟩ := probe c t k
  refine ⟨u, su, hu, ?_⟩
  have f := m.regF
  have p := m.regp
  have e := m.regE
  have b := m.regB
  have j := m.regJ
  have sf : ContDiff ℝ ∞ (flux m c t k M N) := by unfold flux; fun_prop
  have hi := (sf.continuous_deriv (by simp)).intervalIntegrable l r (μ := volume)
  rw [← intervalIntegral.integral_deriv_eq_sub (fun x _ => sf.differentiable (by simp) x) hi]
  have co := m.regrot.continuous
  have cu := su.continuous_deriv_one
  have cp := p.continuous_deriv (by simp)
  have ce := e.continuous_deriv (by simp)
  have cb := b.continuous_deriv (by simp)
  exact intervalIntegral.integral_mono_on hlr (Continuous.intervalIntegrable
    (by fun_prop) _ _) hi (fun x hx => deriv_bound m c t k M N x
      ⟨hl.trans hx.1, hx.2.trans hr⟩ u (h x))

end TruthMines.Geometry.HorizonLatitudeRigidity
