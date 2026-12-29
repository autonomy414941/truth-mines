module
public import TruthMines.Results.MyersPerryRigidity.TransverseField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary affine equation for the two-form in the transverse gauge. -/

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

abbrev Array2 := I → E

def source (m : Sym2Field5) (L Z : VecField5) (x : Vec5) (i j : I) :=
  ∑ k, covDerivVec10_5 m L x j k * lieDerivMetric5 Z m x i k

def theta (m : Sym2Field5) (L Z : VecField5) (p : Vec5 × Array2) : Array2 :=
  fun i j => source m L Z p.1 i j - source m L Z p.1 j i +
    (∑ k, L p.1 k * ∑ l, christoffel5 m p.1 l k i * p.2 l j) +
    (∑ k, L p.1 k * ∑ l, christoffel5 m p.1 l k j * p.2 i l)

variable {m : Sym2Field5} {Z L : VecField5} {U : Set Vec5}

private theorem linear_connection (m : Sym2Field5) (L : VecField5) (x : Vec5)
    (v : E) (i : I) (c : ℝ) :
    (∑ k, L x k * ∑ l, christoffel5 m x l k i * (c * v l)) =
      c * (∑ k, L x k * ∑ l, christoffel5 m x l k i * v l) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem affine_theta (m : Sym2Field5) (L Z : VecField5) (U : Set Vec5) :
    affineRhs (theta m L Z) U := by
  intro x _ c b
  funext i j
  simp only [theta,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero]
  rw [linear_connection m L x (fun l => b l j) i c,linear_connection m L x (b i) j c]
  ring

theorem smooth_source (h : Patch m U) (hl : Data L U) (hz : Data Z U) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => source m L Z x i j) U := by
  have dl := smoothComponent5 hl.smooth
  have dz := smoothComponent5 hz.smooth
  have D (k : I) : ContDiffOn ℝ ∞ (fun x => covDerivVec10_5 m L x j k) U :=
    (cd_deriv h (dl k) j).add (ContDiffOn.sum fun l _ =>
      (contDiffOn_christoffel5 h.ho h.hg h.hd k j l).mul (dl l))
  have T (k : I) : ContDiffOn ℝ ∞ (fun x => lieDerivMetric5 Z m x i k) U :=
    ((ContDiffOn.sum fun l _ => (dz l).mul (cd_deriv h (h.hg i k) l)).add
      (ContDiffOn.sum fun l _ => (h.hg l k).mul (cd_deriv h (dz l) i))).add
      (ContDiffOn.sum fun l _ => (h.hg i l).mul (cd_deriv h (dz l) k))
  exact ContDiffOn.sum fun k _ => (D k).mul (T k)

theorem coeff_theta (h : Patch m U) (ht : TimeInvariant U m) (hl : Data L U) (hz : Data Z U) :
    Coeff (theta m L Z) U := by
  refine ⟨contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_,fun x hx t b => ?_⟩
  · have hp {f : Scalar} (hf : ContDiffOn ℝ ∞ f U) :
        ContDiffOn ℝ ∞ (fun p : Vec5 × Array2 => f p.1) (U ×ˢ univ) :=
      hf.comp contDiffOn_fst (fun _ hq => hq.1)
    have hb (i j : I) : ContDiffOn ℝ ∞ (fun p : Vec5 × Array2 => p.2 i j) (U ×ˢ univ) :=
      contDiffOn_pi.mp (contDiffOn_pi.mp contDiffOn_snd i) j
    have dl (k) := hp (smoothComponent5 hl.smooth k)
    have dg (a b c) := hp (contDiffOn_christoffel5 h.ho h.hg h.hd a b c)
    have hs (a b) := hp (smooth_source h hl hz a b)
    unfold theta
    exact (((hs i j).sub (hs j i)).add
      (ContDiffOn.sum fun k _ => (dl k).mul
        (ContDiffOn.sum fun l _ => (dg l k i).mul (hb l j)))).add
      (ContDiffOn.sum fun k _ => (dl k).mul
        (ContDiffOn.sum fun l _ => (dg l k j).mul (hb i l)))
  · have hp (i j : I) := (hl.stable.component (fun v => v i)).pd h.ho j x hx t
    funext i j
    simp only [theta,source,covDerivVec10_5,Coordinate.covariant,hp,hl.stable x hx t,
      ht.gamma h.ho x hx t,ht.deformation hz.stable h.ho x hx t]

end Crossing

end TruthMines.Results.MyersPerryRigidity
