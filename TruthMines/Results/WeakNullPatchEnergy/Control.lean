module

public import TruthMines.Results.WeakNullPatchEnergy.RestHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A square-integrable majorant for the rest-screen formula -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event}

namespace Data

variable (d : Data g Y)

/-- One square-integrable majorant for every lower-order term, including
the fraction inside the still uncontrolled longitudinal derivative. -/
def restCost (p : Event) :=
  d.G p * (d.K * d.C)^2 +
    (1 + d.C + d.C ^ 2 + shiftCost d.C) * (k Y p + ell g Y p)

lemma restCost_cont : ContinuousOn d.restCost slab := by
  intro z hz
  have h : ContinuousAt (fun p => g.L p) z :=
    continuousAt_const.prodMk ((d.reg _ hz).shift.continuousAt.prodMk continuousAt_const)
  have he : ContinuousAt (ell g Y) z :=
    ((d.attach.J_smooth hz).continuousAt.clm_apply h).fst
  exact ((d.cg z hz).mul_const _).add
    (continuousWithinAt_const.mul
      ((smooth_k d.attach hz).continuousAt.add he).continuousWithinAt)

lemma rest_major (hp : p ∈ slab) :
    0 ≤ d.restCost p ∧ k Y p ≤ d.restCost p ∧
      (∀ i : Plane, ‖i‖ = 1 → |w Y i p| ≤ d.restCost p) ∧
      (∀ i j : Plane, ‖i‖ = 1 → ‖j‖ = 1 → |frac Y i j p| ≤ d.restCost p) ∧
      (∀ i j : Plane, ‖i‖ = 1 → ‖j‖ = 1 →
        |fderiv ℝ (w Y i) p (ang j) - fderiv ℝ (frac Y i j) p U -
          k Y p * g.Q p i j| ≤ d.restCost p) := by
  have hu := d.unif _ hp
  have hg := d.bd _ hp
  have hP := k_pos hu
  have hl := ell_pos hu
  have hc := d.cpos
  have hS := shiftCost_pos d.hc
  have hG := (d.conn _ hp).1
  have h1 := mul_nonneg hG (sq_nonneg (d.K * d.C))
  have h2 := mul_nonneg hc.le (add_pos hP hl).le
  have h3 := mul_nonneg (sq_nonneg d.C) (add_pos hP hl).le
  have h4 := mul_nonneg hS.le (add_pos hP hl).le
  unfold restCost
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · linarith only [hl, h1, h2, h3, h4]
  · intro i hi
    linarith only [hP, hl, h1, h3, h4, w_unit hu hg d.hc d.hk hi]
  · intro i j hi hj
    linarith only [hP, hl, h1, h2, h4, mul_pos (sq_pos_of_pos hc) hP,
      frac_bound hu hg d.hc d.hk hi hj]
  intro i j hi hj
  have hR := rest_error d.attach hp hu hg d.hc d.hk (d.conn _ hp).2 hG hi hj
  have hT := tangent_connection_bound (d.reg _ hp) (d.null _ hp) hu hg d.hc d.hk hi hj
  apply (abs_sub_le _ (dt Y p (g.Γ p (tangent Y p i) (tangent Y p j))) _).trans
  linarith only [hR, hT, hP, hl, h2, h3]

lemma time_speed (hp : p ∈ slab) :
    k Y p + ell g Y p ≤ (2 * d.K * (1 + d.C)) * speed g Y p := by
  have hu := d.unif _ hp
  have hk := d.kpos
  have ha := d.apos hp
  have h1 := (le_abs_self _).trans ((abs_v _).trans (norm_JU hu ha))
  have h2 := (le_abs_self _).trans ((abs_v _).trans (norm_JL hu ha))
  have h3 := mul_le_mul_of_nonneg_left (d.bd _ hp).upper
    (mul_pos hk hu.futureU).le
  unfold k ell dt speed
  linarith only [h1, h2, h3, mul_pos hk hu.futureU,
    mul_pos (mul_pos (mul_pos hk d.cpos) ha) hu.futureV]

lemma rest_integrable :
    ∃ r ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun p => d.restCost p ^ 2) (box r) := by
  obtain ⟨r, hr, hi⟩ := d.speed_integrable
  let A := (d.K * d.C)^2
  let B := 1 + d.C + d.C^2 + shiftCost d.C
  let D := 2 * d.K * (1 + d.C)
  have h := ((d.ig.mono_set (box_slab hr.2)).mul_const (2*A^2)).add
    (hi.mul_const (2*(B*D)^2))
  refine ⟨r, hr, h.mono' (((d.restCost_cont.mono (box_slab hr.2)).pow 2).aestronglyMeasurable
    (measurableSet_box r)) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_box r)] with z hz
  have hp := box_slab hr.2 hz
  have hc := d.cpos
  have hS := shiftCost_pos d.hc
  have hb : 0 ≤ B := by unfold B; positivity
  have hT : d.restCost z ≤ d.G z * A + B * (D * speed g Y z) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.time_speed hp) hb)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (d.rest_major hp).1 hT 2).trans ?_
  change _ ≤ d.G z ^ 2 * (2*A^2) + speed g Y z ^ 2 * (2*(B*D)^2)
  nlinarith only [sq_nonneg (d.G z * A - B * (D * speed g Y z))]

end Data

end TruthMines.Results.WeakNullPatchEnergy
