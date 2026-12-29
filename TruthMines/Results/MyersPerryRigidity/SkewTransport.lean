module
public import TruthMines.Results.MyersPerryRigidity.AuxiliaryEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness propagates antisymmetry of the auxiliary transport solution. -/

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
open Optics
open Radial
open Congruence
namespace Crossing

variable {m : Sym2Field5} {Z L : VecField5} {U : Set Vec5} {A : Vec5 → Array2}

def flip (A : Vec5 → Array2) : Vec5 → Array2 := fun x i j => -A x j i

theorem smooth_ij (ha : Data A U) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => A x i j) U :=
  contDiffOn_pi.mp (contDiffOn_pi.mp ha.smooth i) j

theorem data_flip (ha : Data A U) : Data (flip A) U := by
  refine ⟨contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr fun j =>
    (smooth_ij ha j i).neg),fun x hx t => ?_⟩
  funext i j
  simp only [flip,ha.stable x hx t]

theorem deriv_ij (ho : IsOpen U) (ha : Data A U) {x : Vec5} (hx : x ∈ U) (v : Vec5) (i j : I) :
    fderiv ℝ A x v i j = fderiv ℝ (fun y => A y i j) x v := by
  have h₁ := (ha.smooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have h₂ := ((contDiffOn_pi.mp ha.smooth i).contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp)
  rw [slot h₁,slot h₂]

theorem solves_flip (ho : IsOpen U) (ha : Data A U)
    (hs : solves L (theta m L Z) A U) : solves L (theta m L Z) (flip A) U := by
  intro x hx
  funext i j
  have hd : fderiv ℝ (fun y => flip A y i j) x = -fderiv ℝ (fun y => A y j i) x :=
    fderiv_neg (f := fun y => A y j i)
  rw [deriv_ij ho (data_flip ha) hx,hd,_root_.neg_apply,← deriv_ij ho ha hx,
    hs _ hx]
  simp only [theta,flip,mul_neg,Finset.sum_neg_distrib]
  ring

theorem theta_zero (hk : IsKillingField5 Z m U) (L : VecField5) :
    solves L (theta m L Z) (fun _ => (0:Array2)) U := by
  intro x hx
  funext i j
  simp [theta,source,hk _ hx]

def form (A : Vec5 → Array2) : Sym2Field5 := fun x => Matrix.of (A x)

theorem covariant_theta (ho : IsOpen U) (ha : Data A U) (hs : solves L (theta m L Z) A U)
    (x : Vec5) (hx : x ∈ U) (i j : I) :
    ∑ k, L x k * covDerivSym2_5 m (form A) x k i j =
      source m L Z x i j - source m L Z x j i := by
  have hd := congrFun (congrFun (hs x hx) i) j
  rw [deriv_ij ho ha hx,evaluate,theta] at hd
  simp only [covDerivSym2_5,form,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib]
  linarith only [hd]

end Crossing

end TruthMines.Results.MyersPerryRigidity
