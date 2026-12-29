module
public import TruthMines.Results.MyersPerryRigidity.ConnectionDifferential
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Curvature on a vector and its vacuum trace in arbitrary directions. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace LC
variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {V : VecField5}

def curvature (m : Sym2Field5) (V : VecField5) (x u v : Vec5) : Vec5 :=
  fderiv ℝ (nabla m V) x u v - fderiv ℝ (nabla m V) x v u +
    Rigid.connection m x u (nabla m V x v) - Rigid.connection m x v (nabla m V x u)

def curvatureMap (m : Sym2Field5) (V : VecField5) (x : Vec5) : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] Vec5 :=
  LinearMap.mk₂ ℝ (curvature m V x)
    (by intros; simp only [curvature,map_add,_root_.add_apply]; abel)
    (by intros; simp only [curvature,map_smul,_root_.smul_apply,smul_sub,smul_add])
    (by intros; simp only [curvature,map_add,_root_.add_apply]; abel)
    (by intros; simp only [curvature,map_smul,_root_.smul_apply,smul_sub,smul_add])

theorem curvature_entry (h : Patch m U) (hx : x ∈ U)
    (hv : ContDiffOn ℝ ∞ V U) (i a b : I) :
    curvatureMap m V x (basisVec5 a) (basisVec5 b) i =
      ∑ j, riemann5 m x i j a b * V x j := by
  have hd := (hv.contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)
  have he (j : I) (u : Vec5) :
      Rigid.connection m x (basisVec5 j) u i = ∑ k, christoffel5 m x i j k * u k := by
    simp [Rigid.apply,basisVec5]
  change curvature m V x _ _ i = _
  simp only [curvature,PiLp.sub_apply,PiLp.add_apply,second_entry h hx hv,he,entry m hd]
  exact Optics.commutator h hx (Y := coords ∘ V) (smoothComponent5 hv) i a b

theorem trace_zero (h : Patch m U) (hx : x ∈ U) (hv : ContDiffOn ℝ ∞ V U)
    (hr : ∀ i j, ricci5 m x i j = 0) (u : Vec5) :
    (∑ i, curvatureMap m V x (basisVec5 i) u i) = 0 := by
  have hb (b : I) : (∑ i, (proj5CLM i) (curvatureMap m V x (basisVec5 i) (basisVec5 b))) = 0 := by
    change (∑ i, curvatureMap m V x (basisVec5 i) (basisVec5 b) i) = 0
    simp only [curvature_entry h hx hv]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul]; exact mul_eq_zero_of_left (hr j b) _
  change (∑ i, (proj5CLM i) (curvatureMap m V x (basisVec5 i) u)) = 0
  rw [vec5_eq_sum_proj_basis u]
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => by rw [← Finset.mul_sum,hb,mul_zero]

theorem lower_curvature (h : Patch m U) (hx : x ∈ U)
    (hv : ContDiffOn ℝ ∞ V U) (a b : I) :
    bilinForm5 (m x) (V x) (curvatureMap m V x (basisVec5 a) (basisVec5 b)) =
      ∑ i, ∑ j, riemannLow5 m x i j a b * V x i * V x j := by
  unfold bilinForm5 riemannLow5
  simp only [curvature_entry h hx hv,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem perpendicular (h : Patch m U) (hx : x ∈ U) (hv : ContDiffOn ℝ ∞ V U) (u v : Vec5) :
    bilinForm5 (m x) (V x) (curvatureMap m V x u v) = 0 := by
  let L : Vec5 →ₗ[ℝ] ℝ := {
    toFun := bilinForm5 (m x) (V x)
    map_add' := fun y z => bilinForm5_add_right _ _ _ _
    map_smul' := fun a y => bilinForm5_smul_right _ _ _ _ }
  have hs := (riemann5_algebraic_symmetries h.ho h.hg h.hs h.hd hx).2.2.1
  have hb (a b : I) : L (curvatureMap m V x (basisVec5 a) (basisVec5 b)) = 0 := by
    change bilinForm5 (m x) (V x) _ = 0
    rw [lower_curvature h hx hv]
    have he : (∑ i, ∑ j, riemannLow5 m x i j a b * V x i * V x j) =
        -(∑ i, ∑ j, riemannLow5 m x i j a b * V x i * V x j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs i j a b]
      ring
    linarith only [he]
  change L _ = 0
  rw [vec5_eq_sum_proj_basis u,vec5_eq_sum_proj_basis v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hb,smul_zero,
    Finset.sum_const_zero]

end LC

end TruthMines.Results.MyersPerryRigidity
