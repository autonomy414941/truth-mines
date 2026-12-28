module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundAngular
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundFlows
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Stereographic coordinates and their actual tangent fields -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
namespace Round
open ConeExample AtlasConnection
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ V


def weight (s n : ℝ) := 1 + (s^2+n^2)/4

theorem weight_lower (s n : ℝ) : 1 ≤ weight s n := by
  unfold weight
  linarith only [sq_nonneg s,sq_nonneg n]

theorem weight_pos (s n : ℝ) : 0 < weight s n := zero_lt_one.trans_le (weight_lower s n)

theorem weight_first (s n : ℝ) :
    HasDerivAt (fun x => weight x n) (s/2) s := by
  have h := (((hasDerivAt_id' s).fun_pow 2).add_const (n^2)).div_const (4:ℝ)
  convert h.const_add 1 using 1
  · rfl
  norm_num
  ring

theorem weight_second (s n : ℝ) :
    HasDerivAt (weight s) (n/2) n := by
  have h := (((hasDerivAt_id' n).fun_pow 2).const_add (s^2)).div_const (4:ℝ)
  convert h.const_add 1 using 1
  · rfl
  norm_num
  ring

namespace Pole
variable (a : Pole) (s n : ℝ)

def proj : V := (weight s n)⁻¹ • ((2:ℝ) • a.n + s • a.i + n • a.j) - a.n

theorem proj_time : time (a.proj s n) = 0 := by
  simp [proj,a.tn,a.ti,a.tj]

theorem proj_len : η (a.proj s n) (a.proj s n) = 1 := by
  have e₁ := ConeExample.symm a.i a.n
  have e₂ := ConeExample.symm a.j a.n
  have e₃ := ConeExample.symm a.j a.i
  simp only [proj,map_add,map_smul,map_sub,add_apply,sub_apply,smul_apply,smul_eq_mul,
    e₁,e₂,e₃,a.nn,a.ni,a.nj,a.ii,a.ij,a.jj]
  have h := weight_pos s n
  field_simp
  unfold weight
  ring

theorem proj_den : a.den (a.proj s n) = 2 / weight s n := by
  simp only [den,proj,map_add,map_smul,map_sub,smul_eq_mul,a.nn,a.ni,a.nj]
  ring

theorem proj_h₁ : a.h (a.proj s n) a.i = s/2 := by
  rw [h,a.proj_den]
  simp only [proj,map_add,map_smul,map_sub,smul_eq_mul,ConeExample.symm a.i a.n,
    a.ni,a.ii,a.ij]
  have h := weight_pos s n
  field_simp
  ring

theorem proj_h₂ : a.h (a.proj s n) a.j = n/2 := by
  rw [h,a.proj_den]
  simp only [proj,map_add,map_smul,map_sub,smul_eq_mul,ConeExample.symm a.j a.n,
    ConeExample.symm a.j a.i,a.nj,a.ij,a.jj]
  have h := weight_pos s n
  field_simp
  ring

theorem proj_center : a.proj 0 0 = a.n := by
  norm_num [proj,weight]
  module

theorem proj_first : HasDerivAt (fun x => a.proj x n)
    ((weight s n)⁻¹ • a.turn (a.proj s n) a.i) s := by
  have h := ((weight_first s n).inv (weight_pos s n).ne').smul
    ((((hasDerivAt_id' s).smul_const a.i).const_add ((2:ℝ) • a.n)).add_const (n • a.j))
  rw [turn,a.proj_h₁]
  convert h.sub_const a.n using 1
  · rfl
  simp only [proj,Pi.inv_apply,div_eq_mul_inv,← inv_pow]
  module

theorem proj_second : HasDerivAt (a.proj s)
    ((weight s n)⁻¹ • a.turn (a.proj s n) a.j) n := by
  have h := ((weight_second s n).inv (weight_pos s n).ne').smul
    (((hasDerivAt_id' n).smul_const a.j).const_add ((2:ℝ) • a.n + s • a.i))
  rw [turn,a.proj_h₂]
  convert h.sub_const a.n using 1
  · rfl
  simp only [proj,Pi.inv_apply,div_eq_mul_inv,← inv_pow]
  module

end Pole

theorem angle_motion {x : ℝ → V} {s b c : ℝ} {y : V} (h : HasDerivAt x y s) (X : V)
    (he : (b-c) • y = X) : Moves (fun v => pt (x v) b c) s X := by
  have e := (((h.const_sub T).const_smul (-b)).add ((h.const_add T).const_smul (-c)))
  rw [show -b • -y + -c • y = X by rw [← he];module] at e
  exact hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp e)

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
