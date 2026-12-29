module
public import TruthMines.Results.MyersPerryRigidity.Covector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The covector equation with the contraction prescribed separately. -/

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

/-- The scalar input eventually equals the contraction of the evolving covector with L. -/
def rhs (m : Sym2Field5) (L : VecField5) (c : Scalar) (q : Vec5 × E) : E :=
  fun j => (∑ i, (pderiv5 j (fun y => L y i) q.1 * q.2 i +
    L q.1 i * (2 * ∑ k, christoffel5 m q.1 k i j * q.2 k))) - pderiv5 j c q.1

theorem affine_rhs (m : Sym2Field5) (L : VecField5) (c : Scalar) (U : Set Vec5) :
    affineRhs (rhs m L c) U := by
  intro x _ t y
  funext j
  have he (i : I) : ∑ k, christoffel5 m x k i j * (t * y k) =
      t * ∑ k, christoffel5 m x k i j * y k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [rhs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,zero_add,zero_sub,he]
  rw [show (∑ i, (pderiv5 j (fun z => L z i) x * (t * y i) +
        L x i * (2 * (t * ∑ k, christoffel5 m x k i j * y k)))) =
      t * (∑ i, (pderiv5 j (fun z => L z i) x * y i +
        L x i * (2 * ∑ k, christoffel5 m x k i j * y k))) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

theorem coeff_rhs (h : Patch m U) (ht : TimeInvariant U m) (hl : Data L U) (hc : Data c U) :
    Coeff (rhs m L c) U := by
  refine ⟨contDiffOn_pi.mpr fun j => ?_,fun x hx t b => ?_⟩
  · have hb (i : I) : ContDiffOn ℝ ∞ (fun p : Vec5 × E => p.2 i) (U ×ˢ univ) :=
      contDiffOn_pi.mp contDiffOn_snd i
    have hp {f : Scalar} (hf : ContDiffOn ℝ ∞ f U) :
        ContDiffOn ℝ ∞ (fun p : Vec5 × E => f p.1) (U ×ˢ univ) :=
      hf.comp contDiffOn_fst (fun _ hq => hq.1)
    unfold rhs
    exact (ContDiffOn.sum fun i _ =>
      ((hp (cd_deriv h (smoothComponent5 hl.smooth i) j)).mul (hb i)).add
      ((hp (smoothComponent5 hl.smooth i)).mul (contDiffOn_const.mul
        (ContDiffOn.sum fun k _ =>
          (hp (contDiffOn_christoffel5 h.ho h.hg h.hd k i j)).mul (hb k))))).sub
      (hp (cd_deriv h hc.smooth j))
  · have hp (i j : I) := TimeInvariant.pd (u := fun y => L y i)
      (fun y hy a => by simp only [hl.stable y hy a]) h.ho j x hx t
    funext j
    simp only [rhs,hp,ht.gamma h.ho x hx t,hl.stable x hx t,hc.stable.pd h.ho j x hx t]

theorem pd_value (h : Patch m U) (hx : x ∈ U) (hl : ContDiffOn ℝ ∞ L U)
    (hb : ContDiffOn ℝ ∞ B U) (j : I) :
    pderiv5 j (value L B) x =
    ∑ i, (pderiv5 j (fun y => L y i) x * B x i + L x i * pderiv5 j (fun y => B y i) x) := by
  have ha (k) := diff h hx (smoothComponent5 hl k)
  have hf (k) := diff h hx (contDiffOn_pi.mp hb k)
  unfold value
  rw [pd_sum (fun k y => L y k * B y k) (fun k => (ha k).mul (hf k))]
  exact Finset.sum_congr rfl fun i _ => pd_prod (ha i) (hf i) j

theorem contraction (h : Patch m U) (hx : x ∈ U) (hl : ContDiffOn ℝ ∞ L U)
    (hz : ContDiffOn ℝ ∞ Z U) (hb : ContDiffOn ℝ ∞ B U)
    (he : EqOn (down m Z) B U) (j : I) :
    ∑ i, L x i * lieDerivMetric5 Z m x i j =
    fderiv ℝ B x (L x) j - rhs m L (value L B) (x,B x) j := by
  have hd := (hb.contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)
  simp only [deformation h hx hz he,slot hd,evaluate,rhs,pd_value h hx hl hb,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem replace_value (h : Patch m U) {v : Scalar} (he : EqOn c v U) (L : VecField5)
    (hx : x ∈ U) (b : E) : rhs m L c (x,b) = rhs m L v (x,b) := by
  funext j
  simp only [rhs,pd_congr h.ho hx he]

end Crossing

end TruthMines.Results.MyersPerryRigidity
