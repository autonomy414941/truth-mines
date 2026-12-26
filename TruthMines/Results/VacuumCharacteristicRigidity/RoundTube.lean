module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundMarking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive-width round tube and its interior cut -/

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

def small : ℝ := 1/10^8
def width : ℝ := small / 16
def tube : Set V := {x | x ∈ side ∧ r x ≤ 1/32 ∧ q x ≤ width^4}
theorem sp : 0 < small := by norm_num [small]
theorem wp : 0 < width := by norm_num [width,small]
theorem wq : width^4 < 1 := by norm_num [width,small]

variable {x : V}

theorem zbound (hx : x ∈ tube) : z x ≤ width := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) wp.le
  rw [fourth hx.1]
  exact hx.2.2

theorem ratio_eq (hx : x ∈ side) : radius x / r x = 1 - q x := by
  have hp := (rpos hx).ne'
  rw [rho,show w x - u x = w x + r x by rfl,q]
  field_simp
  ring

theorem ratio_inv (hx : x ∈ side) : ratio x = (1-q x)⁻¹ :=
  (inv_div (radius x) (r x)).symm.trans (congrArg Inv.inv (ratio_eq hx))

theorem ratio_bounds (hx : x ∈ tube) :
    1 ≤ ratio x ∧ ratio x ≤ 2 ∧ |(-2)*ratio x + 2| ≤ small := by
  have hq := hx.2.2
  have u0 := qpos hx.1
  have u1 : q x ≤ 1/2 := hq.trans (by norm_num [width,small])
  have hp : 0 < 1-q x := by linarith
  rw [ratio_inv hx.1]
  have h1 := (one_le_inv₀ hp).mpr (by linarith)
  refine ⟨h1,(inv_le_iff_one_le_mul₀ hp).mpr (by linarith),abs_le.mpr ⟨?_,?_⟩⟩
  · have h2 : (1-q x)⁻¹ ≤ 1 + small/2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      norm_num [width,small] at hq ⊢
      linarith
    linarith
  · linarith [sp]

theorem bound (hx : x ∈ tube) : z x * ratio x^2 ≤ small := by
  obtain ⟨h₁,h₂,_⟩ := ratio_bounds hx
  have h : ratio x^2 ≤ 4 := by nlinarith
  exact (mul_le_mul_of_nonneg_left h (zpos hx.1).le).trans
    ((mul_le_mul_of_nonneg_right (zbound hx) (by norm_num : (0:ℝ) ≤ 4)).trans
      (by norm_num [width,small]))

theorem cut_data (hx : x ∈ tube) : CutData A width small x := by
  obtain ⟨h₁,h₂,h₃⟩ := ratio_bounds hx
  refine ⟨?_,h₃, sq_nonneg _,?_,?_⟩
  · change width^2 * ((2*ratio x)^2/2) ≤ small^2
    exact (mul_le_mul_of_nonneg_left (by nlinarith : (2*ratio x)^2/2 ≤ 8)
      (sq_nonneg width)).trans (by norm_num [width,small])
  · exact abs_zero.le.trans sp.le
  · exact abs_zero.le.trans (by positivity)

def pt (n : V) (b c : ℝ) : V := (-b) • (T-n) + (-c) • (T+n)

/-- Positive scaled time, affine depth and spatial direction. -/
structure Polar (x n : V) (b c : ℝ) : Prop where
  mem : x ∈ tube
  rn : r x = b
  depth : -w x = c
  direction : outward x = n
  qval : q x = c/b

theorem unroll (hx : x ∈ side) : pt (outward x) (r x) (-w x) = x := by
  have he : time x • T + radius x • outward x = x := by
    rw [spatial hx,radial]
    module
  refine Eq.trans ?_ he
  rw [pt,r,rho,← plus]
  module

theorem polar {n : V} {b c : ℝ} (tn : time n = 0) (nn : η n n = 1)
    (bp : 0 < b) (bb : b ≤ 1/32) (cp : 0 < c) (cb : c ≤ width^4*b) :
    Polar (pt n b c) n b c := by
  have h := cb.trans_lt (mul_lt_of_lt_one_left bp wq)
  have e : time (pt n b c) = -b-c := by
    simp [pt,tn]
    ring
  have r₀ : radial (pt n b c) = (b-c) • n := by rw [radial,e,pt];module
  have h₂ : sqR (pt n b c) = (b-c)^2 := by
    rw [← radial_self,r₀,map_smul η,smul_apply,map_smul,nn,smul_eq_mul,smul_eq_mul]
    ring
  have r₁ : radius (pt n b c) = b-c := by
    rw [radius,h₂,Real.sqrt_sq (sub_nonneg.mpr h.le)]
  have u₁ : u (pt n b c) = -b := by
    change (2:ℝ)⁻¹ * (time (pt n b c) + -1 * radius (pt n b c)) = _
    rw [e,r₁]
    ring
  have w₁ : w (pt n b c) = -c := by linarith [plus (pt n b c)]
  have r₂ : r (pt n b c) = b := by rw [r,u₁,neg_neg]
  have hq : q (pt n b c) = c/b := by rw [q,r₂,w₁,neg_neg]
  refine ⟨⟨⟨⟨by linarith,by linarith,?_⟩,?_⟩,r₂.le.trans bb,
    hq.le.trans ((div_le_iff₀ bp).mpr cb)⟩,r₂,by rw [w₁,neg_neg],?_,hq⟩
  · rw [product,u₁,w₁,neg_mul_neg]
    exact mul_pos bp cp
  · rw [h₂]
    exact sq_pos_of_pos (sub_pos.mpr h)
  · rw [outward,r₁,r₀,inv_smul_smul₀ (sub_pos.mpr h).ne']

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
