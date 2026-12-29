module
public import TruthMines.Results.MyersPerryRigidity.CovectorEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The defect in the prescribed contraction is constant along the geodesics. -/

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

variable {m : Sym2Field5} {Z L : VecField5} {U : Set Vec5}
  {B : Current} {c : Scalar} {x : Vec5}

theorem d_value (h : Patch m U) (hx : x ∈ U) (hl : ContDiffOn ℝ ∞ L U)
    (hb : ContDiffOn ℝ ∞ B U) :
    fderiv ℝ (value L B) x (L x) =
    ∑ j, L x j * ((∑ i, pderiv5 j (fun y => L y i) x * B x i) + fderiv ℝ B x (L x) j) := by
  have hd := (hb.contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)
  simp only [slot hd,evaluate,pd_value h hx hl hb,Finset.sum_add_distrib,mul_add]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rhs_pair (h : Patch m U) (hx : x ∈ U) (L : VecField5) (c : Scalar)
    (b : E) (j : I) :
    (∑ i, pderiv5 j (fun y => L y i) x * b i) + rhs m L c (x,b) j + pderiv5 j c x =
    2 * ∑ i, covDerivVec10_5 m L x j i * b i := by
  unfold rhs
  simp only [covDerivVec10_5,Coordinate.covariant,add_mul,Finset.sum_add_distrib]
  have he : (∑ i, L x i * (2 * ∑ k, christoffel5 m x k i j * b k)) =
      2 * ∑ k, (∑ i, christoffel5 m x k j i * L x i) * b k := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have hc : christoffel5 m x k i j = christoffel5 m x k j i :=
      Coordinate.christoffel_symm basisVec5 h.ho h.hs hx k i j
    rw [hc]
    ring
  rw [he]
  ring

theorem conservation (h : Patch m U) (hx : x ∈ U) (hl : ContDiffOn ℝ ∞ L U)
    (hb : ContDiffOn ℝ ∞ B U) (ha : covDerivVec5 m L L x = 0)
    (hs : solves L (rhs m L c) B U) :
    fderiv ℝ (value L B) x (L x) + fderiv ℝ c x (L x) = 0 := by
  rw [d_value h hx hl hb,hs _ hx,evaluate c,← Finset.sum_add_distrib]
  simp only [← mul_add,rhs_pair h hx]
  have ha' (i : I) : ∑ j, L x j * covDerivVec10_5 m L x j i = 0 :=
    congrArg (fun v : Vec5 => v i) ha
  calc
    _ = 2 * ∑ i, (∑ j, L x j * covDerivVec10_5 m L x j i) * B x i := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [ha']

theorem solves_down (h : Patch m U) (hl : ContDiffOn ℝ ∞ L U)
    (hz : ContDiffOn ℝ ∞ Z U) (hk : IsKillingField5 Z m U)
    (hb : ContDiffOn ℝ ∞ (down m Z) U) :
    solves L (rhs m L (value L (down m Z))) (down m Z) U := by
  intro x hx
  funext j
  apply sub_eq_zero.mp
  rw [← contraction h hx hl hz hb (fun _ _ => rfl)]
  simp [hk x hx]

theorem transverse (h : Patch m U) (hl : ContDiffOn ℝ ∞ L U)
    (hz : ContDiffOn ℝ ∞ (up m B) U) (hb : ContDiffOn ℝ ∞ B U)
    (hs : solves L (rhs m L c) B U) (he : EqOn c (value L B) U) :
    ∀ x ∈ U, ∀ j, ∑ i, L x i * lieDerivMetric5 (up m B) m x i j = 0 := by
  intro x hx j
  rw [contraction h hx hl hz hb (down_up h B),hs _ hx,replace_value h he L hx,sub_self]

end Crossing

end TruthMines.Results.MyersPerryRigidity
