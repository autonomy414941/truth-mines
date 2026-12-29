module
public import TruthMines.Results.MyersPerryRigidity.PalatiniEquation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate directional contractions of a symmetric tensor and its covariant derivative. -/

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
namespace Palatini
variable {m H : Sym2Field5} {Z : VecField5} {s : Scalar} {U : Set Vec5} {x : Vec5}

def slot (H : Sym2Field5) (Z : VecField5) (x : Vec5) (i : I) := ∑ a, H x i a * Z x a

def drift (m H : Sym2Field5) (Z : VecField5) (x : Vec5) (i j : I) :=
  ∑ a, Z x a * covDerivSym2_5 m H x a i j

def mixed (m H : Sym2Field5) (Z : VecField5) (x : Vec5) (i j : I) :=
  ∑ a, Z x a * covDerivSym2_5 m H x i j a

def motion (m H : Sym2Field5) (Z : VecField5) (x : Vec5) (i j : I) :=
  ∑ a, H x j a * covDerivVec10_5 m Z x i a

theorem along_slot (M : Patch m U) (hx : x ∈ U) (h : Smooth2 U H) (hz : ContDiffOn ℝ ∞ Z U)
    (i j : I) :
    mixed m H Z x i j + motion m H Z x i j =
    pderiv5 i (fun y => slot H Z y j) x - ∑ a, christoffel5 m x a i j * slot H Z x a := by
  have hp (a : I) := diff M hx (h j a)
  have hq (a : I) := diff M hx (smoothComponent5 hz a)
  have ha : (∑ a, ∑ b, Z x a * (christoffel5 m x b i j * H x b a)) =
      ∑ a, ∑ b, christoffel5 m x a i j * (H x a b * Z x b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hb : (∑ a, ∑ b, Z x a * (christoffel5 m x b i a * H x j b)) =
      ∑ a, ∑ b, H x j a * (christoffel5 m x a i b * Z x b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold slot
  rw [pd_sum (fun a y => H y j a * Z y a) (fun a => (hp a).fun_mul (hq a))]
  simp only [pd_prod (hp _) (hq _),mixed,motion,covDerivSym2_5,covDerivVec10_5,
    Coordinate.covariant,mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,ha,hb,mul_comm (Z x _) (pderiv5 _ _ x)]
  ring

theorem lie_drift (M : Patch m U) (hx : x ∈ U) (hs : (H x).IsSymm) (Z : VecField5) (i j : I) :
    drift m H Z x i j + motion m H Z x i j + motion m H Z x j i = lieDerivMetric5 Z H x i j := by
  have ha : (∑ a, ∑ b, Z x a * (christoffel5 m x b a i * H x b j)) =
      ∑ a, ∑ b, H x j a * (christoffel5 m x a i b * Z x b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [christoffel5_symm M.ho M.hs hx a b i,show H x a j = H x j a from congrFun (congrFun hs j) a]
    ring
  have hb : (∑ a, ∑ b, Z x a * (christoffel5 m x b a j * H x i b)) =
      ∑ a, ∑ b, H x i a * (christoffel5 m x a j b * Z x b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [christoffel5_symm M.ho M.hs hx a b j]
    ring
  have hc : (∑ a, H x j a * pderiv5 i (fun y => Z y a) x) =
      ∑ a, H x a j * pderiv5 i (fun y => Z y a) x :=
    Finset.sum_congr rfl fun a _ => by
      rw [show H x j a = H x a j from congrFun (congrFun hs a) j]
  simp only [drift,motion,covDerivSym2_5,covDerivVec10_5,Coordinate.covariant,lieDerivMetric5,
    mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,ha,hb,hc]
  ring

end Palatini

end TruthMines.Results.MyersPerryRigidity
