module
public import TruthMines.Results.MyersPerryRigidity.ConnectionMap
public import TruthMines.Core.Geometry.Lorentzian.AffineGermRigidity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Specialize the shared pullback law to an isometry on an open coordinate domain. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Rigid

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {F : VecField5}

structure Preserves (m : Sym2Field5) (U : Set Vec5) (F : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ F U
  maps : MapsTo F U U
  metric : ∀ x ∈ U, ∀ u v,
    bilinForm5 (m (F x)) (fderiv ℝ F x u) (fderiv ℝ F x v) = bilinForm5 (m x) u v

theorem Preserves.pullback (d : Preserves m U F) (ho : IsOpen U) (x : Vec5) (hx : x ∈ U) :
    m x = (jac F x).transpose * m (F x) * jac F x := by
  have hf := (d.smooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  ext i j
  have he := d.metric x hx (basisVec5 i) (basisVec5 j)
  rw [Coordinate.pullback_entry]
  simp only [jac_eq hf]
  rw [← show bilinForm5 (m x) (basisVec5 i) (basisVec5 j) = m x i j by
    simp [bilinForm5,basisVec5]]
  exact he.symm

theorem image_frame (m : Sym2Field5) (hx : DifferentiableAt ℝ F x) (a b k : I) :
    fderiv ℝ F x (connection m x (basisVec5 a) (basisVec5 b)) k =
      ∑ r, jac F x k r * christoffel5 m x r a b := by
  rw [Flow.component hx]
  simp only [frame]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Preserves.equation_basis (d : Preserves m U F) (h : Patch m U) (hx : x ∈ U)
    (a b : I) :
    fderiv ℝ (fderiv ℝ F) x (basisVec5 a) (basisVec5 b) =
      fderiv ℝ F x (connection m x (basisVec5 a) (basisVec5 b)) -
      connection m (F x) (fderiv ℝ F x (basisVec5 a)) (fderiv ℝ F x (basisVec5 b)) := by
  have hf := (d.smooth.contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)
  ext k
  have he := Coordinate.christoffel_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis
    h.ho h.ho d.smooth d.maps h.hg h.hs (d.pullback h.ho) hx (h.hd _ hx)
    (h.hd _ (d.maps hx)) k a b
  rw [← jac_deriv h.ho hx d.smooth]
  change _ = fderiv ℝ F x (connection m x (basisVec5 a) (basisVec5 b)) k -
    connection m (F x) (fderiv ℝ F x (basisVec5 a)) (fderiv ℝ F x (basisVec5 b)) k
  rw [image_frame m hf,apply]
  simp only [← jac_eq hf]
  exact he

theorem Preserves.equation (d : Preserves m U F) (h : Patch m U) (hx : x ∈ U) (v w : Vec5) :
    fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ F x (connection m x v w) -
      connection m (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  rw [vec5_eq_sum_proj_basis v,vec5_eq_sum_proj_basis w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,d.equation_basis h hx,
    smul_sub,Finset.sum_sub_distrib]

end Rigid

end TruthMines.Results.MyersPerryRigidity
