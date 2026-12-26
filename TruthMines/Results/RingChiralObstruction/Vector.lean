module

public import TruthMines.Results.RingChiralObstruction.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

/-- Orthonormal frame coefficients. The position chart E uses a different norm. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

open WithLp Matrix

def cross (a b : V) : V := toLp 2 (a.ofLp ⨯₃ b.ofLp)

lemma cross_add (a b c : V) : cross a (b+c) = cross a b + cross a c := by
  simp [cross,map_add]

lemma cross_sub (a b c : V) : cross a (b-c) = cross a b - cross a c := by
  simp [cross,map_sub]

lemma cross_scale (t : ℝ) (a b : V) : cross a (t • b) = t • cross a b := by
  simp [cross,map_smul]

lemma scale_cross (t : ℝ) (a b : V) : cross (t • a) b = t • cross a b := by
  simp [cross,map_smul]

@[simp] lemma cross_same (a : V) : cross a a = 0 := by simp [cross]

lemma vdot (a b : V) : ⟪a,b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp

@[simp] lemma cross_orth_left (a b : V) : ⟪a,cross a b⟫ = 0 := by simp [vdot,cross]
@[simp] lemma cross_orth_right (a b : V) : ⟪b,cross a b⟫ = 0 := by simp [vdot,cross]

lemma cross_rotate {a b : V} (ha : ‖a‖ = 1) (hb : ⟪a,b⟫ = 0) :
    cross a (cross a b) = -b := by
  simp [cross,cross_cross_eq_smul_sub_smul', ← vdot, hb, ha]

lemma cross_unit {a b : V} (ha : ‖a‖ = 1) (hb : ⟪a,b⟫ = 0) :
    ‖cross a b‖ ^ 2 = ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,vdot]
  simp [cross,cross_dot_cross,← vdot,ha,hb]

lemma pyth {a b : V} (h : ⟪a,b⟫ = 0) : ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  rw [norm_add_sq_real,h]
  ring

lemma scal_sq (t : ℝ) (a : V) : ‖t • a‖^2 = t^2 * ‖a‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

lemma perp_split {n : V} (hn : ‖n‖ = 1) (b : V) :
    ∃ a : ℝ, ∃ d : V, ⟪n,d⟫ = 0 ∧ b = a • n + d := by
  refine ⟨⟪n,b⟫, b - ⟪n,b⟫ • n, ?_, by abel⟩
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

def basisV (i : Fin 3) : V := EuclideanSpace.single i 1

lemma basisV_unit (i : Fin 3) : ‖basisV i‖ = 1 := by simp [basisV]

lemma normalized_v {v : V} (h : 0 < ‖v‖) : ∃ n : V, ‖n‖ = 1 ∧ v = ‖v‖ • n := by
  exact ⟨‖v‖⁻¹ • v, by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne'],
    (smul_inv_smul₀ h.ne' v).symm⟩

lemma pi_upper : π < 16/5 := by linarith [pi_lt_d2]

/-- Radius of either of the two flow charts. -/
def radius : ℝ := 2*π/3

lemma radius_pos : 0 < radius := by unfold radius; positivity

lemma radius_lt : radius < π := by unfold radius; linarith [pi_pos]

lemma radius_room : π/3 + 1 < radius := by unfold radius; linarith [pi_gt_three]

end TruthMines.Results.RingChiralObstruction
