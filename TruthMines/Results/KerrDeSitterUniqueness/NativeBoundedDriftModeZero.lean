/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticPDE.Operator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Elimination of bounded positive angular modes on the line

A genuine bounded C² solution of the homogeneous mode ODE with
drift bounded by two and spectral parameter greater than three
vanishes. The cosh barrier has a strict opposite operator sign.
A positive maximum of the barrier-subtracted function must be
interior to a large compact interval, in contradiction with the
pointwise second-derivative maximum test.

The boundedness and the ODE are explicit hypotheses here; no
Legendre coefficient projection or angular energy inference is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticPDE

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem mode_cosh_barrier_sign {a lam:ℝ}(hlam:3<lam)(ha:|a|≤2)(t:ℝ):
    0<lam*Real.cosh t-Real.cosh t-a*Real.sinh t:=by
  have hs:|Real.sinh t|≤Real.cosh t:=abs_le.mpr
    ⟨by linarith [Real.cosh_add_sinh t,Real.exp_pos t],
      by linarith [Real.cosh_sub_sinh t,Real.exp_pos (-t)]⟩
  have H:a*Real.sinh t≤2*Real.cosh t:=by
    calc
      _≤|a*Real.sinh t|:=le_abs_self _
      _=|a| * |Real.sinh t|:=abs_mul _ _
      _≤2*|Real.sinh t|:=mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _≤2*Real.cosh t:=mul_le_mul_of_nonneg_left hs (by norm_num)
  have hg:0<(lam-3)*Real.cosh t:=mul_pos (by linarith) (Real.cosh_pos _)
  nlinarith only [hg,H]

private theorem bounded_drift_mode_nonpos {a h:ℝ→ℝ}{lam M:ℝ}
    (hlam:3<lam)(hh:ContDiff ℝ 2 h)(hbound:∀t,|h t|≤M)(ha:∀t,|a t|≤2)
    (hEq:∀t,deriv (deriv h) t+a t*deriv h t-lam*h t=0):
    ∀x,h x≤0:=by
  intro x
  by_contra hpos
  have hx:0<h x:=lt_of_not_ge hpos
  let δ:=h x/(2*Real.cosh x)
  have hδ:0<δ:=div_pos hx (by positivity)
  let u:=fun t=>h t-δ*Real.cosh t
  have hux:0<u x:=by
    have H:δ*Real.cosh x=h x/2:=by
      dsimp [δ]
      field_simp [(Real.cosh_pos x).ne']
    change 0<h x-δ*Real.cosh x
    rw [H]
    linarith
  have us:ContDiff ℝ 2 u:=hh.sub (contDiff_const.mul Real.contDiff_cosh)
  obtain ⟨T,hTx,hTex⟩:=((eventually_gt_atTop |x|).and
    (Real.tendsto_exp_atTop.eventually_gt_atTop (2*M/δ))).exists
  have hT:0<T:=(abs_nonneg x).trans_lt hTx
  have hB:M<δ*Real.cosh T:=by
    have E:= (div_lt_iff₀ hδ).mp hTex
    rw [Real.cosh_eq]
    nlinarith only [E,mul_pos hδ (Real.exp_pos (-T))]
  have hends:u T<0∧u (-T)<0:=by
    unfold u
    rw [Real.cosh_neg]
    exact ⟨by linarith [(le_abs_self (h T)).trans (hbound T)],
      by linarith [(le_abs_self (h (-T))).trans (hbound (-T))]⟩
  have hxI:x∈Icc (-T) T:=Ioo_subset_Icc_self
    (abs_lt.mp hTx)
  obtain ⟨z,hz,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨x,hxI⟩ us.continuous.continuousOn
  have huz:0<u z:=hux.trans_le (hmax hxI)
  have hzi:z∈Ioo (-T) T:=by
    refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
    · intro E
      rw [←E] at huz
      exact (not_lt_of_ge hends.2.le huz)
    · intro E
      rw [E] at huz
      exact (not_lt_of_ge hends.1.le huz)
  have hloc:IsLocalMax u z:=hmax.isLocalMax
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hzi) Ioo_subset_Icc_self)
  have hd0:deriv u z=0:=hloc.deriv_eq_zero
  have hdd:deriv (deriv u) z≤0:=SecondOrderLinearOperator.isLocalMax_deriv_deriv_nonpos us.contDiffAt hloc
  have dU:deriv u=fun t=>deriv h t-δ*Real.sinh t:=by
    funext t
    exact (((hh.differentiable two_ne_zero t).hasDerivAt).sub
      ((Real.hasDerivAt_cosh t).const_mul δ)).deriv
  have hds:Differentiable ℝ (deriv h):=hh.differentiable_deriv_two
  have dU2:deriv (deriv u) z=deriv (deriv h) z-δ*Real.cosh z:=by
    rw [dU]
    exact (((hds z).hasDerivAt).sub ((Real.hasDerivAt_sinh z).const_mul δ)).deriv
  have hLu:deriv (deriv u) z+a z*deriv u z-lam*u z=
      δ*(lam*Real.cosh z-Real.cosh z-a z*Real.sinh z):=by
    rw [dU2,dU]
    change deriv (deriv h) z-δ*Real.cosh z+a z*(deriv h z-δ*Real.sinh z)-
      lam*(h z-δ*Real.cosh z)=_
    linear_combination hEq z
  have hlpos:0<deriv (deriv u) z+a z*deriv u z-lam*u z:=by
    rw [hLu]
    exact mul_pos hδ (mode_cosh_barrier_sign hlam (ha z) z)
  rw [hd0,mul_zero,add_zero] at hlpos
  nlinarith only [hdd,hlpos,mul_pos (show 0<lam by linarith) huz]

/-- A bounded, genuine C² homogeneous mode with bounded drift and
strictly positive spectral gap is identically zero. -/
theorem bounded_drift_positive_mode_zero {a h:ℝ→ℝ}{lam M:ℝ}
    (hlam:3<lam)(hh:ContDiff ℝ 2 h)(hbound:∀t,|h t|≤M)(ha:∀t,|a t|≤2)
    (hEq:∀t,deriv (deriv h) t+a t*deriv h t-lam*h t=0):
    h=fun _=>0:=by
  have H:=bounded_drift_mode_nonpos hlam hh hbound ha hEq
  have hneg:ContDiff ℝ 2 (-h):=hh.neg
  have hn:∀t,|(-h) t|≤M:=fun t=>by simpa using hbound t
  have E:deriv (-h)=-(deriv h):=funext fun _=>deriv.neg
  have hEq':∀t,deriv (deriv (-h)) t+a t*deriv (-h) t-lam*(-h) t=0:=by
    intro t
    rw [E,deriv.neg]
    simp only [Pi.neg_apply]
    linear_combination -(hEq t)
  have H':=bounded_drift_mode_nonpos hlam hneg hn ha hEq'
  exact funext fun t=>le_antisymm (H t) (neg_nonpos.mp (H' t))

/-- The exact positive Legendre-mode spectral parameters in the
corner cylinder, with j≥1. -/
theorem bounded_legendre_mode_zero (j:ℕ)(hj:0<j){a h:ℝ→ℝ}{M:ℝ}
    (hh:ContDiff ℝ 2 h)(hbound:∀t,|h t|≤M)(ha:∀t,|a t|≤2)
    (hEq:∀t,deriv (deriv h) t+a t*deriv h t-4*(j:ℝ)*((j:ℝ)+1)*h t=0):
    h=fun _=>0:=by
  have hj':(1:ℝ)≤j:=by exact_mod_cast hj
  apply bounded_drift_positive_mode_zero (lam:=4*(j:ℝ)*((j:ℝ)+1)) (M:=M) _ hh hbound ha hEq
  nlinarith [sq_nonneg ((j:ℝ)-1)]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
