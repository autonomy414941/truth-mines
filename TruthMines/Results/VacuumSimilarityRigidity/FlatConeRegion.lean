module

public import TruthMines.Results.VacuumSimilarityRigidity.CausalRate
public import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence
public import TruthMines.Results.VacuumSimilarityRigidity.FlatCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The regular axis and base of the Minkowski cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
namespace ConeExample
open AtlasConnection
open scoped RealInnerProductSpace
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

/-! ## Compact exhaustion from a smooth cutoff across the regular past rim -/

/-- Compactly switch off the base band, keeping the smaller zooms. -/
def cutoff (x : V) :=
  1 - ramp (1/2048) (‖x‖^2) * (1 - ramp (1/128) (‖x‖^2))

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  contDiff_const.sub (((ramp_smooth _).comp (contDiff_norm_sq ℝ)).mul
    (contDiff_const.sub ((ramp_smooth _).comp (contDiff_norm_sq ℝ))))

theorem cutoff_range (x : V) : 0 ≤ cutoff x ∧ cutoff x ≤ 1 := by
  obtain ⟨h0,h1⟩ := ramp_range (1/2048) (‖x‖^2)
  obtain ⟨k0,k1⟩ := ramp_range (1/128) (‖x‖^2)
  unfold cutoff
  constructor <;> nlinarith

theorem small_cutoff (x : V) (hx : ‖x‖^2 ≤ 1/2048) : cutoff x = 1 := by
  rw [cutoff,ramp_zero (by norm_num) hx,zero_mul,sub_zero]

theorem cutoff_support : HasCompactSupport (fun x => 1 - cutoff x) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have he : 2*(1/128 : ℝ) ≤ ‖x‖^2 := by nlinarith
  apply hx
  change 1 - cutoff x = 0
  rw [cutoff,ramp_one (by norm_num) he,sub_self,mul_zero,sub_zero,sub_self]

theorem truncation (a : ℝ) (ha : 0 < a) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ U ∧
      ∀ x ∈ U, 0 < cutoff x → a ≤ level x → x ∈ K := by
  let K := Metric.closedBall (0:V) 1 ∩
    {x | -(1/32) ≤ time x ∧ time x ≤ 0 ∧ a ≤ level x}
  refine ⟨K, (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const time.continuous).inter
      ((isClosed_le time.continuous continuous_const).inter
        (isClosed_le continuous_const level_smooth.continuous))),?_,?_⟩
  · rintro x ⟨-,hl,ht,hq⟩
    have hp := ha.trans_le hq
    refine ⟨by linarith,ht.lt_of_ne ?_,hp⟩
    intro he
    unfold level at hp
    rw [he] at hp
    linarith [sqR_nonneg x]
  intro x hx hf hs
  have hb : ‖x‖^2 ≤ 1/128 := by
    have h := hx.2.2
    unfold level sqR at h
    nlinarith [hx.1,hx.2.1]
  refine ⟨?_,?_,hx.2.1.le,hs⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith
  by_contra! h
  have he : 2*(1/2048 : ℝ) ≤ ‖x‖^2 := by
    have hz := sqR_nonneg x
    unfold sqR at hz
    nlinarith
  rw [cutoff,ramp_zero (by norm_num) hb,ramp_one (by norm_num) he] at hf
  norm_num at hf

/-! ## The weight inequalities on the regular axis and the entire flat cone -/

/-- The even formula for height has the right derivative at the center,
where neither of the individual optical coordinates is smooth. -/
theorem axis_deriv {x : V} (hx : x ∈ U) (he : x ∉ side) (Y : V) :
    fderiv ℝ level x Y = -time x/2 * η T Y ∧
    fderiv ℝ height x Y = (height x)⁻¹ * η T Y := by
  have hz : sqR x = 0 := (sqR_nonneg x).antisymm' (not_lt.mp fun h => he ⟨hx,h⟩)
  have hr := hz
  rw [radial_sq, sq_eq_zero_iff,norm_eq_zero,radial,sub_eq_zero] at hr
  have hs : Real.sqrt (level x) = -time x/2 := by
    rw [Real.sqrt_eq_iff_eq_sq hx.2.2.le (half_pos (neg_pos.mpr hx.2.1)).le, level,hz]
    ring
  have h : fderiv ℝ level x Y = -time x/2 * η T Y := by
    rw [rate_level,show η x = time x • η T from by conv => lhs;rw [hr,map_smul],
      smul_apply,smul_eq_mul]
    ring
  refine ⟨h,?_⟩
  have dl := (level_smooth.differentiable (by simp) x).hasFDerivAt.sqrt hx.2.2.ne'
  have dh := (time.hasFDerivAt.neg.add (dl.const_smul (2 : ℝ))).sqrt (inner_pos hx).ne'
  change fderiv ℝ (fun y => Real.sqrt ((-⇑time + (2 : ℝ) •
    (fun z => Real.sqrt (level z))) y)) x Y = _
  rw [dh.fderiv]
  change (1 / (2 * height x)) * (-time Y + 2 *
    (1 / (2 * Real.sqrt (level x)) * (fderiv ℝ level x Y))) = _
  rw [h,hs,T_form]
  have hn := hx.2.1.ne
  have hh := (height_range hx).1.ne'
  field_simp
  ring

def region : Region flat ∂₀ where
  domain := U
  chart := OpenPartialHomeomorph.refl V
  observer := observer
  h := height
  s := level
  φ := cutoff
  c := 0
  chart_ok := IsManifold.subset_maximalAtlas (chart_mem_atlas V (0:V))
  domain_open := U_open
  in_chart := subset_univ _
  smooth_T := by
    intro x
    rw [contMDiffAt_section]
    simp only [trivializationAt_model_space_apply, observer]
    exact contMDiffAt_const
  unit := fun x _ => (T_form T).trans (by rw [time_T])
  smooth_h := fun x hx => (height_smooth hx).contMDiffAt.contMDiffWithinAt
  smooth_s := level_smooth.contMDiff.contMDiffOn
  smooth_φ := cutoff_smooth.contMDiff
  h_range := fun _ => height_range
  s_pos := fun _ hx => hx.2.2
  φ_range := cutoff_range
  base_compact := cutoff_support
  base_in_chart := subset_univ _
  truncate := truncation
  rate := by norm_num
  collar := collar
  core := by
    intro x hx he
    have hu : flat.form x T T = -1 := (T_form T).trans (by rw [time_T])
    have ht : flat.FutureCausalAt (x := x) T T := ⟨hu.le.trans (by norm_num),hu.le.trans (by norm_num)⟩
    refine ⟨(height x)⁻¹ • T, (-time x/2) • T, ?_, ?_, ?_, ?_, ?_⟩
    · intro Y
      rw [mvfderiv_eq_fderiv, map_smul,smul_apply,smul_eq_mul]
      exact (axis_deriv hx he Y).2
    · intro Y
      rw [mvfderiv_eq_fderiv, map_smul,smul_apply,smul_eq_mul]
      exact (axis_deriv hx he Y).1
    · obtain ⟨hh,hle⟩ := height_range hx
      have hb : 0 ≤ (height x)⁻¹ - 1 :=
        sub_nonneg.mpr ((one_le_inv₀ hh).mpr hle)
      simpa only [sub_smul, one_smul,observer] using Collar.causal_smul hb ht
    · exact Collar.causal_smul (half_pos (neg_pos.mpr hx.2.1)).le ht
    · intro X _
      have hz := Collar.causal_smul (le_refl (0:ℝ)) ht
      simp only [parallel, zero_apply,smul_zero,zero_mul,zero_smul,add_zero,sub_zero,observer]
      exact ⟨by simpa using hz, by simpa using hz⟩

end ConeExample

end TruthMines.Results.VacuumSimilarityRigidity
