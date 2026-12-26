module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The maximum of Δ/U² locates the obstruction, even for a Killing field
co-rotating with one of the ends. The latter would force an equatorial zero. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

variable {b : Parameters} {l u ω r : ℝ}

private theorem endpoint_rate (hb : b.U ω r = 0) :
    HasDerivAt (fun t => b.B ω t 0) (-deriv b.Δ r * (1-b.a*ω)^2) r := by
  simp_rw [equator]
  have h := ((b.dU ω r).pow 2).sub
    ((b.dDelta r).differentiableAt.hasDerivAt.mul_const ((1-b.a*ω)^2))
  convert h using 1
  rw [hb]
  norm_num

private theorem gap (h : b.Exterior l u) (hr : r ∈ Icc l u) (z : b.U ω r = 0) :
    0 < (1-b.a*ω)^2 := by
  apply sq_pos_of_ne_zero
  intro e
  have x : ω ≠ 0 := by intro t; rw [t] at e; norm_num at e
  apply mul_ne_zero x (sq_pos_of_pos (h.rad hr)).ne'
  unfold U A at z
  linear_combination b.a * e - z

theorem nonzero (h : b.Exterior l u) (pos : ∀ s ∈ Ioo l u, 0 < b.B ω s 0)
    (hr : r ∈ Icc l u) : b.U ω r ≠ 0 := by
  have ltu := h.2.2.2.1
  intro z
  have d := endpoint_rate z
  have p := gap h hr z
  rcases hr.1.eq_or_lt with e | lt
  · subst r
    have a := d.tendsto_slope_zero_right.eventually
      (gt_mem_nhds (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.2.2.2.2.2.2.1) p))
    obtain ⟨s,m,v⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr ltu))).and a).exists
    have i : l+s ∈ Ioo l u := ⟨by linarith [m.1],by linarith [m.2]⟩
    have zero : b.B ω l 0 = 0 := by rw [equator,z,h.2.2.2.2.1]; ring
    simp only [zero,sub_zero,smul_eq_mul] at v
    exact (mul_pos (inv_pos.mpr m.1) (pos _ i)).not_ge v.le
  rcases hr.2.eq_or_lt with e | gt
  · subst r
    have a := d.tendsto_slope_zero_left.eventually
      (lt_mem_nhds (mul_pos (neg_pos.mpr h.2.2.2.2.2.2.2.1) p))
    obtain ⟨s,m,v⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (sub_neg.mpr ltu))).and a).exists
    have i : u+s ∈ Ioo l u := ⟨by linarith [m.1],by linarith [m.2]⟩
    have zero : b.B ω u 0 = 0 := by rw [equator,z,h.2.2.2.2.2.1]; ring
    simp only [zero,sub_zero,smul_eq_mul] at v
    exact (mul_neg_of_neg_of_pos (inv_lt_zero.mpr m.2) (pos _ i)).not_ge v.le
  have a := pos r ⟨lt,gt⟩
  rw [equator,z,zero_pow (by decide : 2 ≠ 0),zero_sub] at a
  exact (neg_nonpos.mpr (mul_pos (h.delta ⟨lt,gt⟩) p).le).not_gt a

/-- A critical level of the separated radial potential. No assertion
about uniqueness of its critical point is needed. -/
theorem radius (h : b.Exterior l u) (pos : ∀ s ∈ Ioo l u, 0 < b.B ω s 0) :
    ∃ r ∈ Ioo l u, b.U ω r ≠ 0 ∧
      4*r*ω*b.Δ r + b.U ω r * deriv b.Δ r = 0 := by
  let f := fun s => b.Δ s / (b.U ω s)^2
  have at_s (s) (hs : s ∈ Icc l u) : HasDerivAt f
      ((deriv b.Δ s * (b.U ω s)^2 - b.Δ s * (2 * b.U ω s * (-2*s*ω))) /
        ((b.U ω s)^2)^2) s := by
    have d := ((b.dDelta s).differentiableAt.hasDerivAt).div
      ((b.dU ω s).pow 2) (pow_ne_zero 2 (nonzero h pos hs))
    simpa [f,Pi.div_def,Pi.pow_def] using d
  have lt := h.2.2.2.1
  obtain ⟨r,hr,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lt.le)
    (show ContinuousOn f (Icc l u) from fun s hs =>
      (at_s _ hs).continuousAt.continuousWithinAt)
  obtain ⟨s,a,c⟩ := exists_between lt
  have m : 0 < f r := lt_of_lt_of_le (show 0 < f s from
    div_pos (h.delta ⟨a,c⟩) (sq_pos_of_ne_zero (nonzero h pos ⟨a.le,c.le⟩))) (mx ⟨a.le,c.le⟩)
  have ri : r ∈ Ioo l u := by
    constructor
    · exact hr.1.lt_of_ne fun e => by rw [← e] at m; simp [f,h.2.2.2.2.1] at m
    · exact hr.2.lt_of_ne fun e => by rw [e] at m; simp [f,h.2.2.2.2.2.1] at m
  have z := (at_s r hr).deriv.symm.trans (mx.isLocalMax (Icc_mem_nhds ri.1 ri.2)).deriv_eq_zero
  have n := nonzero h pos hr
  refine ⟨r,ri,n,?_⟩
  have num := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero 2 (pow_ne_zero 2 n))
  apply (mul_eq_zero.mp (by linarith only [num] :
    b.U ω r * (4*r*ω*b.Δ r + b.U ω r * deriv b.Δ r) = 0)).resolve_left n

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
