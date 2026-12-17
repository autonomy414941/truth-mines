import TruthMines.PlanarPhoton.Radial
import TruthMines.PlanarPhoton.Rigidity

/-!
# Characterization of minimizers

Simplicity bounds the change in polar angle by one turn. The photon
inequality forces a full turn for a curve lying on a circle.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

open Complex

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

theorem circular {o : ℂ} {r : ℝ} (hr : 0 < r) (ho : ∀ t, ‖z t-o‖ = r) :
    photonNumber z = 2 * π^2 ∧ range z = Metric.sphere o r := by
  obtain ⟨a,ha,a0,polar,energy⟩ := h.polar hr ho
  let g (u : ℝ) := exp (u * I)
  have covers : uIcc 0 (a 1) ⊆ a '' Icc 0 1 := by
    simpa only [a0, uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using
      intermediate_value_uIcc (a := 0) (b := 1) ha.continuousOn
  have full (u : ℝ) (hu : u ∈ uIcc 0 (a 1)) (hn : u ≠ 0) (hg : g u = 1) :
      a 1 = u := by
    obtain ⟨s,hs,rfl⟩ := covers hu
    by_cases h1 : s = 1
    · rw [h1]
    have h0 : s ≠ 0 := by rintro rfl; exact hn a0
    have e := polar s
    rw [show exp (a s * I) = 1 from hg, mul_one] at e
    exact False.elim (h.simple 0 s (lt_of_le_of_ne hs.1 h0.symm)
      (by simpa using lt_of_le_of_ne hs.2 h1) (sub_left_inj.mp e).symm)
  have lower := planar_photon_lower_bound h
  rw [energy] at lower
  have e : g (2*π) = 1 := by simp [g]
  have hp := Real.two_pi_pos
  have turn : a 1 = 2*π ∨ a 1 = -(2*π) := by
    rcases le_total 0 (a 1) with le | ge
    · left
      apply full _ _ hp.ne' e
      rw [uIcc_of_le le]
      exact ⟨hp.le, by nlinarith⟩
    · right
      refine full _ ?_ (neg_ne_zero.mpr hp.ne') ?_
      · rw [uIcc_of_ge ge]
        exact ⟨by nlinarith, neg_nonpos.mpr hp.le⟩
      · simp only [g, ofReal_neg, neg_mul, exp_neg, show exp (↑(2*π) * I) = 1 from e, inv_one]
  constructor
  · rw [energy]
    rcases turn with t | t <;> rw [t] <;> ring
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    simpa only [Metric.mem_sphere, dist_eq_norm] using ho s
  intro w hw
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  have hg : Function.Periodic g (2*π) := by
    intro u
    rw [show g (u + 2*π) = g u * g (2*π) by simp only [g, ofReal_add, add_mul, exp_add],
      e, mul_one]
  have range_g : g '' uIcc 0 (a 1) = range g := by
    rcases turn with t | t
    · simpa only [t, zero_add] using hg.image_uIcc hp.ne' 0
    · simpa only [t, zero_add] using hg.neg.image_uIcc (neg_ne_zero.mpr hp.ne') 0
  let q := (w - o) / (z 0 - o)
  have hq : ‖q‖ = 1 := by unfold q; rw [norm_div, hw, ho, div_self hr.ne']
  have mq : q ∈ g '' uIcc 0 (a 1) := by
    rw [range_g]
    exact ⟨q.arg, by simpa only [hq, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I q⟩
  obtain ⟨u,hu,eq⟩ := mq
  obtain ⟨s,_,rfl⟩ := covers hu
  refine ⟨s, sub_left_inj.mp (show z s - o = w-o from ?_)⟩
  have nz : z 0-o ≠ 0 := norm_ne_zero_iff.mp (by rw [ho]; exact hr.ne')
  rw [polar, show exp (a s * I) = q from eq, mul_comm]
  exact div_mul_cancel₀ _ nz

theorem equality_iff :
    photonNumber z = 2 * π^2 ↔ ∃ (o : ℂ) (r : ℝ), 0 < r ∧ range z = Metric.sphere o r := by
  constructor
  · intro he
    obtain ⟨o,r,hr,ho⟩ := h.on_circle he
    refine ⟨o, r, hr, (h.circular hr ?_).2⟩
    intro t
    have ht : z t ∈ range z := mem_range_self t
    rw [← h.periodic.image_Ioc zero_lt_one 0, zero_add] at ht
    obtain ⟨s,hs,eq⟩ := ht
    exact eq ▸ ho s hs
  · rintro ⟨o,r,hr,ho⟩
    apply (h.circular (o := o) hr _).1
    intro t
    rw [← dist_eq_norm, ← Metric.mem_sphere, ← ho]
    exact mem_range_self t

end Curve

end TruthMines.PlanarPhoton
