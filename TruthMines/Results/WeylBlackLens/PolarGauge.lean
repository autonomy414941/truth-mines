module

public import TruthMines.Results.WeylBlackLens.Foci
public import TruthMines.Results.WeylBlackLens.LocalTrace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the physical angular profile at the puncture
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Polar

variable {w : Weyl} {K : ℝ → Vec} {n : Vec} {p : Plane}

/-- Choose the left value at the omitted origin. -/
def angle (p : Plane) := if p = (0,0) then -1 else cs 0 p

def integral (K : ℝ → Vec) (t : ℝ) := ∫ u in (-1:ℝ)..t, K u

def primitive (K : ℝ → Vec) (n : Vec) (t : ℝ) := vecMulVec (integral K t) n

def profile (K : ℝ → Vec) (n : Vec) (t : ℝ) := vecMulVec (K t) n

def gauge (K : ℝ → Vec) (n : Vec) : Collar where
  W p := primitive K n (angle p)
  Wy p := (-(p.2*p.1) / rad 0 p^3) • profile K n (cs 0 p)
  Wx p := (p.1^2 / rad 0 p^3) • profile K n (cs 0 p)
  difference := primitive K n 1

theorem integral_orthogonal (h : w.PolarBounds n K) (t : ℝ) : n ⬝ᵥ integral K t = 0 := by
  let L : Vec →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun a => n ⬝ᵥ a
      map_add' := fun v u => dotProduct_add n v u
      map_smul' := fun r v => dotProduct_smul r n v }
  change L (∫ u in (-1:ℝ)..t, K u) = _
  rw [← L.intervalIntegral_comp_comm (h.regular.intervalIntegrable _ _)]
  change (∫ u in (-1:ℝ)..t, n ⬝ᵥ K u) = _
  simp [h.transverse]

theorem orthogonal_product (h : w.PolarBounds n K) (v : Vec) (t : ℝ) :
    vecMulVec v n * primitive K n t = 0 := by
  rw [primitive,vecMulVec_mul_vecMulVec,integral_orthogonal h,zero_smul,vecMulVec_zero]

theorem primitive_rate (h : w.PolarBounds n K) (t : ℝ) :
    HasDerivAt (primitive K n) (profile K n t) t :=
  dyad_rate (intervalIntegral.integral_hasDerivAt_right
    (h.regular.intervalIntegrable _ _) (h.regular.stronglyMeasurableAtFilter _ _)
    h.regular.continuousAt) n

theorem away (hp : p ≠ (0,0)) : angle =ᶠ[𝓝 p] cs 0 := by
  filter_upwards [eventually_ne_nhds hp] with q hq using ite_eq_right hq

theorem angle_axis (x : ℝ) : angle (0,x) = if 0 < x then 1 else -1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [angle,cs,rad_axis,hx.ne,abs_of_neg hx,hx.not_gt]
  · simp [angle]
  · simp [angle,cs,rad_axis,hx.ne',abs_of_pos hx,hx]

theorem trace (K : ℝ → Vec) (n : Vec) (x : ℝ) :
    (gauge K n).W (0,x) = if 0 < x then (gauge K n).difference else 0 := by
  simp only [gauge,angle_axis]
  split
  · rfl
  · simp [primitive,integral]

theorem regular (h : w.PolarBounds n K) (hp : p ≠ (0,0)) :
    ContinuousAt (gauge K n).W p := by
  have hn : rad 0 p ≠ 0 := by
    intro hz
    have he := rad_sq 0 p
    rw [hz,sub_zero] at he
    exact hp (Prod.ext (by nlinarith [sq_nonneg p.2]) (by nlinarith [sq_nonneg p.1]))
  have hd : ContinuousAt angle p :=
    (cs_diff hn).continuousAt.congr_of_eventuallyEq (away hp)
  exact (primitive_rate h _).continuousAt.comp hd

theorem rate (h : w.PolarBounds n K) (hp : 0 < p.1) :
    HasFDerivAt (gauge K n).W (jet ((gauge K n).Wy p) ((gauge K n).Wx p)) p := by
  have hx := away (p := p) (fun he => hp.ne' (congrArg Prod.fst he))
  have hd := (primitive_rate h (cs 0 p)).hasFDerivAt.comp p (cs_diff (rad_open 0 hp).ne')
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (hx.fun_comp (primitive K n))
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [gauge,jet_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    partials_apply,sub_zero]
  module

end Polar

/-! ## Compact bounds for the angle primitive and the subtracted currents -/

namespace Polar

variable {w : Weyl} {K : ℝ → Vec} {n : Vec} {p : Plane}

private theorem profiles_cont (h : w.PolarBounds n K) : Continuous (profile K n) :=
  (dyad n).continuous.comp h.regular

theorem derivatives_cont (h : w.PolarBounds n K) (hp : 0 < p.1) :
    ContinuousAt (gauge K n).Wy p ∧ ContinuousAt (gauge K n).Wx p := by
  have hn := (rad_open 0 hp).ne'
  have hc : ContinuousAt (fun q => profile K n (cs 0 q)) p :=
    (profiles_cont h).continuousAt.comp (cs_diff hn).continuousAt
  have hd : ContinuousAt (fun p : Plane => rad 0 p ^ 3) p := by fun_prop
  have he := pow_ne_zero 3 hn
  exact ⟨((show ContinuousAt (fun q : Plane => -(q.2*q.1)) p by fun_prop).div hd he).smul hc,
    ((show ContinuousAt (fun q : Plane => q.1^2) p by fun_prop).div hd he).smul hc⟩

theorem angle_mem (p : Plane) : angle p ∈ Icc (-1:ℝ) 1 := by
  unfold angle
  split
  · exact ⟨le_rfl,by norm_num⟩
  exact abs_le.mp (trig_bound _ _).1

theorem derivative_bounds (K : ℝ → Vec) (n : Vec) (p : Plane) :
    ‖p.1 • (gauge K n).Wx p‖ ≤ ‖profile K n (cs 0 p)‖ ∧
    ‖p.2 • (gauge K n).Wy p‖ ≤ ‖profile K n (cs 0 p)‖ := by
  obtain ⟨hx,hy⟩ := trig_bound 0 p
  have h₁ : p.1*(p.1^2/rad 0 p^3) = sn 0 p ^ 3 := by
    rw [sn,div_pow,← mul_div_assoc]
    ring
  have h₂ : p.2*(-(p.2*p.1)/rad 0 p^3) = -(cs 0 p ^ 2 * sn 0 p) := by
    rw [cs,sn,sub_zero,div_pow,div_mul_div_comm,← mul_div_assoc]
    ring
  simp only [gauge,smul_smul,h₁,h₂,norm_smul,Real.norm_eq_abs,abs_neg,abs_mul,abs_pow]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hy),
    mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans hy)⟩

theorem bounded (h : w.PolarBounds n K) (C : ℝ) :
    ∃ M : ℝ, ∀ p, 0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C →
      ‖(gauge K n).W p‖ ≤ M ∧
      ‖w.U p - (2:ℝ) • (gauge K n).Wx p‖ ≤ M ∧
      ‖w.V p + (2:ℝ) • (gauge K n).Wy p‖ ≤ M ∧
      ‖p.1 • (gauge K n).Wx p‖ ≤ M ∧ ‖p.2 • (gauge K n).Wy p‖ ≤ M := by
  have hc : Continuous (primitive K n) :=
    continuous_iff_continuousAt.mpr fun x => (primitive_rate h x).continuousAt
  let I := Icc (-1:ℝ) 1
  have hi : IsCompact I := isCompact_Icc
  obtain ⟨A,hA⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn (profiles_cont h).continuousOn
  obtain ⟨D,hD⟩ := h.bounded C
  let M := max A (max B D)
  have hb : B ≤ M := (le_max_left B D).trans (le_max_right _ _)
  have hd : D ≤ M := (le_max_right B D).trans (le_max_right _ _)
  refine ⟨M,fun p hp hy hx => ?_⟩
  obtain ⟨hu,hv⟩ := hD p hp hy hx
  have he := derivative_bounds K n p
  have ht := (hB _ (abs_le.mp (trig_bound 0 p).1)).trans hb
  refine ⟨(hA _ (angle_mem p)).trans (le_max_left _ _),?_,?_,he.1.trans ht,he.2.trans ht⟩
  · simpa only [gauge,profile,smul_smul,← mul_div_assoc] using! hu.trans hd
  · simpa only [gauge,profile,smul_smul,neg_div,mul_neg,neg_smul,smul_neg,← mul_div_assoc,
      ← mul_assoc,sub_eq_add_neg] using! hv.trans hd

theorem control (h : w.PolarBounds n K) : (gauge K n).Regular w := by
  refine ⟨h.axisBound,⟨_,n,integral_orthogonal h 1,rfl⟩,trace K n,?_,fun _ _ hp => regular h hp,?_,bounded h⟩
  · intro p _
    exact orthogonal_product h _ _
  intro p hp
  obtain ⟨hu,hv⟩ := derivatives_cont h hp
  refine ⟨rate h hp,hu,hv,?_,?_⟩ <;>
    simp only [gauge,profile,smul_mul_assoc,orthogonal_product h,smul_zero]

end Polar

end

end TruthMines.Results.WeylBlackLens
