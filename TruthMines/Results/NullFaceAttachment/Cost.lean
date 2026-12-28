module

public import TruthMines.Results.NullFaceAttachment.CostRate
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The energy hypotheses supply longitudinal control automatically -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical

namespace Longitudinal

variable {g : Optical} {p : Event} {C H : ℝ}

lemma cost_eq (g : Optical) (p : Event) (w : Plane) :
    cost g p w = g.metric p (direction w) (direction w) / (4*g.a p) := by
  simp [cost,metric,screen,direction]

lemma rate {v u : ℝ} {x : Plane} (hc : 1 ≤ C)
    (ho : OpticalBounds g C) (hp : (v,x,u) ∈ interiorBox)
    (hr : g.RegularAt (v,x,u)) (hn : g.NullAt (v,x,u)) (hb : g.BoundedAt C H (v,x,u))
    (w : Plane) :
    ∃ d : ℝ, HasDerivAt (fun t => cost g (v,x,t) w) d u ∧
      |d| ≤ modulus C * (1 + ‖w‖^2) := by
  let p : Event := (v,x,u)
  let V := direction w
  have hs : HasDerivAt (fun t => (v,x,t)) U u :=
    (hasDerivAt_const u v).prodMk ((hasDerivAt_const u x).prodMk (hasDerivAt_id' u))
  have h1 : HasDerivAt (fun t => g.metric (v,x,t) V V) (g.dg p U V V) u :=
    by
      have hd := ((zoom.smooth_metric hr V V).differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt (f := fun t => (v,x,t)) u hs
  have h2 : HasDerivAt (fun t => g.a (v,x,t)) (fderiv ℝ g.a p U) u :=
    (hr.lapse.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hs
  have ha : (4:ℝ)*g.a (v,x,u) ≠ 0 := mul_ne_zero (by norm_num) (hb.apos hc).ne'
  have hc' := zero_lt_one.trans_le hc
  refine ⟨_,(h1.div (h2.const_mul 4) ha).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => cost_eq _ _ _),?_⟩
  have hx : |g.metric p V V| ≤ majorant C * ‖V‖^2 := by
    rw [sq,← mul_assoc]; exact metric_bound hc' ho hp V V
  exact (quotient hc hb.lower hb.upper hb.daU hx (dg_bound hc ho hp hr hn hb w)).trans
    (mul_le_mul_of_nonneg_left (direction_sq w) (modulus_pos hc').le)

lemma cost_control (hg : g.admissible) : longitudinal g := by
  obtain ⟨hr,hn,_,C,h,hc,_,_,_,hb,_⟩ := hg
  have ho := bounds hr hb
  let M := modulus C
  have hM : 0 < M := modulus_pos (zero_lt_one.trans_le hc)
  refine ⟨fun r => Real.log r / M,fun r => r⁻¹ / M,
    Real.tendsto_log_nhdsGT_zero.atBot_div_const hM,fun r h => ⟨(Real.hasDerivAt_log h.ne').div_const _,
      by positivity⟩,?_⟩
  intro v x u s hu hs hsu w
  let f := fun t => cost g (v,x,t) w
  have hd (t : ℝ) (ht : t ∈ Icc s u) :
      ∃ d, HasDerivAt f d t ∧ |d| ≤ M * (1 + ‖w‖ ^ 2) := by
    have hp : (v,x,t) ∈ interiorBox := ⟨hu.1,hu.2.1,hu.2.2.1,
      abs_lt.mpr ⟨(abs_lt.mp (coord_u hs)).1.trans_le ht.1,ht.2.trans_lt
        (abs_lt.mp (coord_u hu)).2⟩⟩
    have hm := interior_slab hp
    exact rate hc ho hp (hr _ hm) (hn _ hm) (hb _ hm) w
  choose! d hd' he using hd
  obtain ⟨c,ht,heq⟩ := exists_hasDerivAt_eq_slope f d hsu
    (fun t h => (hd' _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd' _ (Ioo_subset_Icc_self h))
  have hh := (abs_le.mp (he _ (Ioo_subset_Icc_self ht))).1
  rw [heq] at hh
  have h1 : -(1+‖w‖^2) ≤ ((f u - f s)/(u-s))/M := (le_div_iff₀ hM).mpr
    (by linarith only [hh])
  change _ ≤ (u-s)⁻¹ / M * (f u - f s)
  rw [show (u-s)⁻¹ / M * (f u - f s) = ((f u - f s)/(u-s))/M by ring]
  exact h1

end Longitudinal

end TruthMines.Results.NullFaceAttachment
