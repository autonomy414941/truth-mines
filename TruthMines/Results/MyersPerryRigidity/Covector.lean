module
public import TruthMines.Results.MyersPerryRigidity.GeodesicTransport
public import TruthMines.Results.MyersPerryRigidity.RegularBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lowering the field and rewriting its metric deformation in covector components. -/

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

variable {m : Sym2Field5} {Z L : VecField5} {U : Set Vec5} {B : Current} {x : Vec5}

theorem slot {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Vec5 → I → Y} (hf : DifferentiableAt ℝ f x) (X : Vec5) (i : I) :
    fderiv ℝ f x X i = fderiv ℝ (fun y => f y i) x X := by
  let P : (I → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
  change _ = fderiv ℝ (P ∘ f) x X
  rw [fderiv_comp x P.differentiableAt hf,ContinuousLinearMap.fderiv]
  rfl

def down (m : Sym2Field5) (Z : VecField5) : Current :=
  fun x => m x *ᵥ coords (Z x)

def up (m : Sym2Field5) (B : Current) : VecField5 :=
  fun x => coords.symm ((m x)⁻¹ *ᵥ B x)

def value (L : VecField5) (B : Current) : Scalar := fun x => ∑ i, L x i * B x i

theorem down_up (h : Patch m U) (B : Current) : EqOn (down m (up m B)) B U := by
  intro x hx
  simp only [down,up,ContinuousLinearEquiv.apply_symm_apply,mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.hd _ hx)),one_mulVec]

theorem up_down (h : Patch m U) (Z : VecField5) : EqOn (up m (down m Z)) Z U := by
  intro x hx
  simp only [down,up,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.hd _ hx)),
    one_mulVec,ContinuousLinearEquiv.symm_apply_apply]

theorem data_down (h : Patch m U) (ht : TimeInvariant U m) (hz : Data Z U) :
    Data (down m Z) U := by
  refine ⟨contDiffOn_pi.mpr fun i => ?_,fun x hx t => ?_⟩
  · change ContDiffOn ℝ ∞ (fun x => ∑ k, m x i k * Z x k) U
    exact ContDiffOn.sum fun k _ => (h.hg i k).mul (smoothComponent5 hz.smooth k)
  · simp only [down,ht x hx t,hz.stable x hx t]

theorem data_up (h : Patch m U) (ht : TimeInvariant U m) (hb : Data B U) :
    Data (up m B) U := by
  refine ⟨coords.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_),fun x hx t => ?_⟩
  · change ContDiffOn ℝ ∞ (fun x => ∑ k, (m x)⁻¹ i k * B x k) U
    exact ContDiffOn.sum fun k _ =>
      (Coordinate.smooth_inv h.hg h.hd i k).mul (contDiffOn_pi.mp hb.smooth k)
  · simp only [up,ht x hx t,hb.stable x hx t]

theorem data_value (hl : Data L U) (hb : Data B U) : Data (value L B) U := by
  refine ⟨ContDiffOn.sum (fun i _ =>
    (smoothComponent5 hl.smooth i).mul (contDiffOn_pi.mp hb.smooth i)),fun x hx t => ?_⟩
  simp only [value,hl.stable x hx t,hb.stable x hx t]

theorem pd_down (h : Patch m U) (hx : x ∈ U) (hz : ContDiffOn ℝ ∞ Z U) (i j : I) :
    pderiv5 i (fun y => down m Z y j) x =
    ∑ k, (pderiv5 i (fun y => m y j k) x * Z x k + m x j k * pderiv5 i (fun y => Z y k) x) := by
  have ha (k) := diff h hx (h.hg j k)
  have hb (k) := diff h hx (smoothComponent5 hz k)
  rw [show (fun y => down m Z y j) = (fun y => ∑ k, m y j k * Z y k) from rfl,
    pd_sum (fun k y => m y j k * Z y k) (fun k => (ha k).mul (hb k))]
  exact Finset.sum_congr rfl fun k _ => pd_prod (ha k) (hb k) i

theorem conn_down (h : Patch m U) (hx : x ∈ U) (Z : VecField5) (i j : I) :
    ∑ k, christoffel5 m x k i j * down m Z x k =
    ∑ k, 1/2 * (pderiv5 i (fun y => m y j k) x + pderiv5 j (fun y => m y i k) x -
      pderiv5 k (fun y => m y i j) x) * Z x k := by
  have he (k) := Coordinate.lower_christoffel pderiv5 (g := m) (h.hd _ hx) k i j
  simp only [down,mulVec,dotProduct,Finset.mul_sum,← he,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show m x l k = m x k l from congrFun (congrFun (h.hs _ hx) k) l]
  change christoffel5 m x l i j * (m x k l * Z x k) = m x k l * christoffel5 m x l i j * Z x k
  ring

theorem deformation (h : Patch m U) (hx : x ∈ U) (hz : ContDiffOn ℝ ∞ Z U)
    (he : EqOn (down m Z) B U) (i j : I) :
    lieDerivMetric5 Z m x i j = pderiv5 i (fun y => B y j) x + pderiv5 j (fun y => B y i) x -
      2 * ∑ k, christoffel5 m x k i j * B x k := by
  have hd (j) : EqOn (fun y => down m Z y j) (fun y => B y j) U :=
    fun _ hy => congrFun (he hy) j
  rw [← pd_congr h.ho hx (hd j),← pd_congr h.ho hx (hd i),pd_down h hx hz,pd_down h hx hz,
    ← he hx,conn_down h hx]
  simp only [lieDerivMetric5,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show m x k j = m x j k from congrFun (congrFun (h.hs _ hx) j) k]
  ring

end Crossing

end TruthMines.Results.MyersPerryRigidity
