module

public import TruthMines.Results.WeylBlackLens.Meridian
public import TruthMines.Results.WeylBlackLens.RotationVacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lapse bounds and the polar profile of the extremal rotating solution
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace ExtremeMP

open Weyl Sphere

variable {r : ℝ} {p : Plane}

def dualTime (r : ℝ) : Vec := ![-(r^2+4*r+8)/r^2,4/r^2,4/r^2]

theorem dual (hr : 0 < r) (t : ℝ) : G r t *ᵥ dualTime r = time := by
  rw [G_form]
  ext i
  fin_cases i <;> simp [time,dualTime,H,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem inverse_time (hp : 0 < p.1) :
    field.inverseGram p 0 0 = -(rad 0 p^2+4*rad 0 p+8)/rad 0 p^2 := by
  have hh : field.g p *ᵥ dualTime (rad 0 p) = time := dual (rad_open _ hp) _
  have he := congrArg (fun v => (field.g p)⁻¹ *ᵥ v) hh
  simp only [mulVec_mulVec,nonsing_inv_mul _ (chart.unit hp),one_mulVec] at he
  have h0 := congrFun he.symm 0
  simpa [time,dualTime,mulVec,dotProduct,Fin.sum_univ_succ,inverseGram] using h0

theorem spatial (hp : 0 < p.1) (v : Vec) (hv : v 0 = 0) :
    0 ≤ v ⬝ᵥ field.g p *ᵥ v := by
  have hr := rad_open 0 hp
  have hh : 0 ≤ H (rad 0 p) := by unfold H; positivity
  obtain ⟨hu,hl⟩ := abs_le.mp (trig_bound 0 p).1
  have he : v ⬝ᵥ field.g p *ᵥ v =
      (rad 0 p+2)/2*((1-cs 0 p)*v 1^2 + (1+cs 0 p)*v 2^2) +
        H (rad 0 p)*((1-cs 0 p)*v 1+(1+cs 0 p)*v 2)^2 := by
    simp [field,gram,G_form,dotProduct,mulVec,Fin.sum_univ_succ,hv]
    ring
  rw [he]
  have ha := sub_nonneg.mpr hl
  have hb : 0 ≤ 1 + cs 0 p := by linarith
  positivity

theorem lapse_strip (hp : 0 < p.1) (ht : p.2 ∈ Ioo (-1:ℝ) 1) :
    field.lapseSq (meridian 0 p) = p.1^2/(p.1^2+4*p.1+8) := by
  have hs : p ∈ TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate.domain 0 := ⟨hp,ht⟩
  have hg : rad 0 (meridian 0 p) = p.1 := by
    have he := rad_sq 0 (meridian 0 p)
    change _ = (p.1*sine p)^2+(0/2+p.1*p.2-0)^2 at he
    rw [mul_pow,sine_sq hs] at he
    nlinarith [rad_open 0 (meridian_pos 0 hs)]
  rw [lapseSq,inverse_time (meridian_pos 0 hs),hg,inv_div,div_neg,neg_neg]

theorem lapse_bound (hp : 0 < p.1) (ht : p.2 ∈ Ioo (-1:ℝ) 1) :
    field.lapseSq (meridian 0 p) ≤ 1 := by
  rw [lapse_strip hp ht,div_le_iff₀ (by positivity)]
  linarith

theorem slices : field.TimeSlices 0 where
  temporal p hp := by
    have hr := rad_open 0 hp
    rw [inverse_time hp]
    exact div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by positivity)
  spatial _ hp _ hv := spatial hp _ hv
  bounded _ _ := ⟨1,fun _ hp ht _ => lapse_bound hp ht⟩
  horizon := by
    refine ⟨1,zero_lt_one,fun p hp ht hr => ?_⟩
    rw [lapse_strip hp ht,div_le_iff₀ (by positivity)]
    nlinarith
  far _ he := ⟨0,fun _ hp ht _ => (lapse_bound hp ht).trans (by linarith)⟩

end ExtremeMP

/-! ## The extremal polar estimate with a nonzero profile -/

namespace ExtremeMP

variable {p : Plane} {r : ℝ}

def remainder (a t : ℝ) := D - (a/2) • drag.slope t
def cross (a t : ℝ) := E - t • D + a^2 • drag.val t

theorem principal (t : ℝ) :
    P 0 t = (2:ℝ) • vecMulVec (profile t) generator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,H,drag,column,D,Angular.val,Angular.slope,profile,generator] <;> ring

theorem regular_part (hr : 0 ≤ r) (t : ℝ) :
    P r t = (2:ℝ) • vecMulVec (profile t) generator + r • remainder (H r) t := by
  rw [← principal,P,P,remainder]
  unfold H
  match_scalars <;> first | ring1 | (field_simp; ring)

def remainderU (z : ℝ × Plane) :=
  z.2.2^2 • remainder z.1 z.2.1 - z.2.1 • cross z.1 z.2.1

def remainderV (z : ℝ × Plane) :=
  (z.2.2*z.2.1) • remainder z.1 z.2.1 + z.2.2 • cross z.1 z.2.1

def parameters (p : Plane) := (H (rad 0 p),cs 0 p,sn 0 p)

theorem residual (p : Plane) :
    let A := vecMulVec (profile (cs 0 p)) generator
    field.U p - (2*p.1^2/rad 0 p^3) • A = remainderU (parameters p) ∧
      field.V p - (2*p.2*p.1/rad 0 p^3) • A = remainderV (parameters p) := by
  have h : 0 ≤ rad 0 p := Real.sqrt_nonneg _
  simp only [field,radial,axial,U,V,remainderU,remainderV,parameters,regular_part h,
    Q,cross,sn,cs,sub_zero]
  rcases h.eq_or_lt with he|he
  · simp [← he]
  constructor <;> match_scalars <;> field_simp <;> ring

theorem polar : field.PolarBounds generator profile := by
  constructor
  · unfold profile
    fun_prop
  · intro t
    simp [profile,generator,dotProduct,Fin.sum_univ_succ]
    ring
  intro C
  let T := Icc (-1:ℝ) 1
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ T ×ˢ T) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu : Continuous remainderU := by
    unfold remainderU remainder cross Angular.slope Angular.val
    fun_prop
  have hv : Continuous remainderV := by
    unfold remainderV remainder cross Angular.slope Angular.val
    fun_prop
  obtain ⟨M,hm⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨N,hn⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨max M N,fun p _ _ _ => ?_⟩
  have h : 0 ≤ rad 0 p := Real.sqrt_nonneg _
  have ha : parameters p ∈ Icc (0:ℝ) 1 ×ˢ T ×ˢ T := by
    refine ⟨?_,abs_le.mp (trig_bound 0 p).1,abs_le.mp (trig_bound 0 p).2⟩
    change H (rad 0 p) ∈ Icc (0:ℝ) 1
    unfold H
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  dsimp only
  rw [(residual p).1,(residual p).2]
  exact ⟨(hm _ ha).trans (le_max_left _ _),(hn _ ha).trans (le_max_right _ _)⟩

end ExtremeMP

end

end TruthMines.Results.WeylBlackLens
