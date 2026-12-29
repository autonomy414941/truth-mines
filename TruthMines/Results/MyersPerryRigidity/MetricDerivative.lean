module
public import TruthMines.Results.MyersPerryRigidity.DirectionalConnection
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Connection, metric derivative and deformation in arbitrary directions. -/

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
variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {Y Z : VecField5}

theorem at_right (M : Matrix I I ℝ) (u : Vec5) (j : I) :
    bilinForm5 M u (basisVec5 j) = ∑ i, M i j * u i := by
  simp [bilinForm5,basisVec5]

theorem at_left (M : Matrix I I ℝ) (i : I) (v : Vec5) :
    bilinForm5 M (basisVec5 i) v = ∑ j, M i j * v j := by
  simp [bilinForm5,basisVec5]

theorem frame_compat (h : Patch m U) (hx : x ∈ U) (w : Vec5) (i j : I) :
    fderiv ℝ (fun y => m y i j) x w =
      bilinForm5 (m x) (Rigid.connection m x w (basisVec5 i)) (basisVec5 j) +
      bilinForm5 (m x) (basisVec5 i) (Rigid.connection m x w (basisVec5 j)) := by
  rw [at_right,at_left,evaluate]
  have he (a k : I) : Rigid.connection m x w (basisVec5 a) k =
      ∑ l, christoffel5 m x k l a * w l := by
    simp [Rigid.apply,basisVec5]
  have hg (l) : pderiv5 l (fun y => m y i j) x =
      (∑ k, m x j k * christoffel5 m x k l i) + ∑ k, m x i k * christoffel5 m x k l j :=
    Coordinate.metric_compatible basisVec5 h.ho h.hs hx (h.hd _ hx) l i j
  simp only [he,hg,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show m x j k = m x k j from congrFun (congrFun (h.hs x hx) k) j]
    ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

def christoffelForm (m : Sym2Field5) (x w : Vec5) : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v =>
    bilinForm5 (m x) (Rigid.connection m x w u) v +
      bilinForm5 (m x) u (Rigid.connection m x w v))
    (by intros; simp only [map_add,bilinForm5_add_left]; ring)
    (by intros; simp only [map_smul,bilinForm5_smul_left,smul_eq_mul]; ring)
    (by intros; simp only [map_add,bilinForm5_add_right]; ring)
    (by intros; simp only [map_smul,bilinForm5_smul_right,smul_eq_mul]; ring)

theorem compat (h : Patch m U) (hx : x ∈ U) (w u v : Vec5) :
    (∑ i, ∑ j, fderiv ℝ (fun y => m y i j) x w * u i * v j) =
      bilinForm5 (m x) (Rigid.connection m x w u) v +
      bilinForm5 (m x) u (Rigid.connection m x w v) := by
  simp only [frame_compat h hx]
  exact Form.represent (christoffelForm m x w) u v

theorem deformation (h : Patch m U) (hx : x ∈ U) (hz : DifferentiableAt ℝ Z x) (u v : Vec5) :
    (∑ i, ∑ j, u i * v j * lieDerivMetric5 Z m x i j) =
      bilinForm5 (m x) (nabla m Z x u) v + bilinForm5 (m x) (nabla m Z x v) u := by
  rw [Flow.contract m hz]
  simp only [add_mul,Finset.sum_add_distrib]
  rw [compat h hx,value,value,bilinForm5_add_left,bilinForm5_add_left,
    symmetry h hx u (Z x),symmetry h hx v (Z x),
    bilinForm5_symm (h.hs x hx) (fderiv ℝ Z x v) u,
    bilinForm5_symm (h.hs x hx) (Rigid.connection m x (Z x) v) u]
  unfold bilinForm5
  ring

end LC

end TruthMines.Results.MyersPerryRigidity
