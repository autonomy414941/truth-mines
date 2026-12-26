module
public import TruthMines.Results.WilsonAdjointEdge.Draw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Sharp trial functions supported in grid balls for both localization and counting. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


def unitVolume := volume.real (ball (0 : X) 1)

theorem unitVolume_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem grid_ball (r : ℝ) : ∃ s : Finset Grid, ∀ z : Grid, z ∈ s ↔ ‖point z‖ < r := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  let b : Finset Grid := Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) n
  refine ⟨b.filter (fun z => ‖point z‖ < r), fun z => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : ‖((z i):ℝ)‖ < n := lt_of_le_of_lt (PiLp.norm_apply_le (point z) i)
    (h.trans hn)
  rw [Real.norm_eq_abs, abs_lt] at hi
  apply Finset.mem_Icc.mpr
  exact ⟨by exact_mod_cast hi.1.le, by exact_mod_cast hi.2.le⟩

theorem grid_volume {s : Finset Grid} {R : ℝ} (hr : 0 < R)
    (hs : ∀ z ∈ s, ‖point z‖ < R+2) :
    (s.card : ℝ) ≤ unitVolume * (R+4)^4 := by
  have ht : (⋃ z ∈ s, cell z) ⊆ ball 0 (R+4) := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp hx
    have hp := point_diff x
    rw [show base x = z from hx'] at hp
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle x (point z) 0)
    rw [dist_zero_right]
    linarith [hs _ hz]
  have hh := ENNReal.toReal_mono (measure_ball_lt_top (μ := volume) (x := (0:X))
    (r := R+4)).ne (measure_mono ht)
  rw [union_cells, ENNReal.toReal_natCast, Measure.addHaar_ball volume _ (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
  simpa [unitVolume, Measure.real, X, mul_comm] using hh

theorem approx_ball_test {lam : ℝ} (hlam : ballEigenvalue < lam) :
    ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ ball 0 1 ∧ sqMass f = 1 ∧ gradEnergy f < lam := by
  obtain ⟨g,hg,hs,ht,hm⟩ := ball_test_exists
  unfold ballEigenvalue at hlam
  have he := exists_lt_of_csInf_lt (s := {q : ℝ | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ tsupport f ⊆ ball 0 1 ∧ sqMass f = 1 ∧ q = gradEnergy f})
    ⟨gradEnergy g,g,hg,hs,ht,hm,rfl⟩ hlam
  obtain ⟨q,⟨f,hf,hs',ht',hm',rfl⟩,hq⟩ := he
  exact ⟨f,hf,hs',ht',hm',hq⟩

theorem scaled_trial {lam R : ℝ} (hlam : ballEigenvalue < lam) (hr : 0 < R) :
    ∃ f : X → ℝ, ContDiff ℝ 1 f ∧ (∀ x, R ≤ ‖x‖ → f x = 0) ∧
      gradEnergy f < (lam/R^2) * sqMass f := by
  obtain ⟨f,hf,hs,ht,hm,hg⟩ := approx_ball_test hlam
  let g := fun x : X => f (R⁻¹ • x)
  let J := ((R⁻¹)^Module.finrank ℝ X)⁻¹
  have hj : 0 < J := by unfold J; positivity
  refine ⟨g, (show ContDiff ℝ ∞ g by unfold g; fun_prop).of_le (by simp), ?_, ?_⟩
  · intro x hx
    by_contra h
    have hh : R⁻¹ • x ∈ ball (0:X) 1 :=
      ht (subset_tsupport f (show R⁻¹ • x ∈ Function.support f from h))
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
      inv_mul_lt_iff₀ hr, mul_one] at hh
    exact hx.not_gt hh
  · have hgm : sqMass g = J * sqMass f :=
      Measure.integral_comp_smul_of_nonneg volume (fun x => f x ^ 2) R⁻¹ (hR := by positivity)
    have he : gradEnergy g = (R⁻¹)^2 * (J * gradEnergy f) := by
      have hd (x : X) : fderiv ℝ g x = R⁻¹ • fderiv ℝ f (R⁻¹ • x) := by
        have hu := ((hf.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt
        have ht' : HasFDerivAt (fun z : X => R⁻¹ • z) (R⁻¹ • ContinuousLinearMap.id ℝ X) x :=
          (hasFDerivAt_id x).const_smul R⁻¹
        have hc := (hu.comp x ht').fderiv
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at hc
        exact hc
      unfold gradEnergy
      simp_rw [hd, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), mul_pow,
        integral_const_mul]
      exact congrArg ((R⁻¹)^2 * ·) (Measure.integral_comp_smul_of_nonneg volume
        (fun x => ‖fderiv ℝ f x‖^2) R⁻¹ (hR := by positivity))
    rw [hgm,hm,he,mul_one,inv_pow,div_eq_mul_inv]
    calc
      _ < (R^2)⁻¹ * (J * lam) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg hj) (by positivity)
      _ = _ := by ring

structure Trial (R E : ℝ) (s : Finset Grid) (g : Grid → ℝ) : Prop where
  radius : ∀ z ∈ s, ‖point z‖ < R+2
  volume : (s.card : ℝ) ≤ unitVolume * (R+4)^4
  outside : Outside s g
  positive : ∀ z, 0 ≤ g z
  unit : sizeSq s g = 1
  energy : free s g ≤ E

theorem exists_trial {lam R : ℝ} (hlam : ballEigenvalue < lam) (hr : 0 < R) :
    ∃ (s : Finset Grid) (g : Grid → ℝ), Trial R (lam/R^2) s g := by
  obtain ⟨s,hs⟩ := grid_ball (R+2)
  obtain ⟨f,hf,ht,he⟩ := scaled_trial hlam hr
  have ho (x) (hx : x ∈ cell 0) : Outside s (draw f x) := by
    intro z hz
    have hm := not_lt.mp (mt (hs z).mpr hz)
    have hv := norm_sub_le (x + point z) x
    rw [add_sub_cancel_left] at hv
    have h : R ≤ ‖x+point z‖ := by linarith [cell_zero_norm hx]
    rw [draw,ht _ h,abs_zero]
  obtain ⟨b,hb,hn,h⟩ := choose_sample hf (compact_out ht) he s ho
  have hlam := ballEigenvalue_pos.trans hlam
  obtain ⟨g,hg,hp,hu,he'⟩ := normalize_grid (by positivity) hb hn h
  exact ⟨s,g,fun z => (hs z).mp,grid_volume hr (fun z => (hs z).mp),hg,hp,hu,he'⟩

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
