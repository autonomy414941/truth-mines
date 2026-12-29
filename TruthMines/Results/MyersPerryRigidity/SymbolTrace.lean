module
public import TruthMines.Results.MyersPerryRigidity.SymbolDerivative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Taking the divergence and the derivative of the full trace. -/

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
variable {m H : Sym2Field5} {s : Scalar} {U : Set Vec5} {x : Vec5} {D : Tensor}

theorem trace_deriv (ho : IsOpen U) (hx : x ∈ U) (m : Sym2Field5) (h : Smooth3 U D) (i j : I) :
    (∑ a, covDeriv12_5 m D x i a a j) =
      pderiv5 i (fun y => ∑ a, D y a a j) x - ∑ b, christoffel5 m x b i j * ∑ a, D x a a b := by
  have he : (∑ a, ∑ b, christoffel5 m x a i b * D x b a j) =
      ∑ a, ∑ b, christoffel5 m x b i a * D x a b j := Finset.sum_comm
  rw [pd_sum (fun a y => D y a a j) (fun a => LC.regular ho hx (h a a j))]
  simp only [covDeriv12_5,Finset.sum_sub_distrib,Finset.sum_add_distrib,he,add_sub_cancel_right,
    Finset.mul_sum]
  exact congrArg (_ - ·) Finset.sum_comm

theorem trace_slot (M : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (h : Smooth2 U H) (hsym : ∀ y ∈ U, (H y).IsSymm) (i j : I) :
    (∑ a, covDeriv12_5 m (symbol m s H) x i a a j) =
    Hess m s x i j * tr m H x + pderiv5 j s x * pderiv5 i (tr m H) x := by
  have hp : EqOn (fun y => ∑ a, symbol m s H y a a j) (fun y => pderiv5 j s y * tr m H y) U :=
    fun y hy => trace_symbol M hy (hsym _ hy) s j
  rw [trace_deriv M.ho hx m (smooth_symbol M hs h),partial_eq M.ho hx hp,
    pd_prod (diff M hx (cd_deriv M hs j)) (diff M hx (smooth_tr M h))]
  simp only [trace_symbol M hx (hsym _ hx),Hess,← mul_assoc (christoffel5 m x _ _ _),
    ← Finset.sum_mul]
  ring

def raisedDiv (m H : Sym2Field5) (x : Vec5) (j : I) := ∑ a, raisedDiff m H x a a j

def corner (m : Sym2Field5) (s : Scalar) (H : Sym2Field5) (x : Vec5) (i j : I) :=
  ∑ a, Hess m s x a i * raised m H x a j

def expansion (m : Sym2Field5) (s : Scalar) (x : Vec5) :=
  ∑ a, covDerivVec10_5 m (vector m s) x a a

theorem div_symbol (M : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U) (h : Smooth2 U H)
    (i j : I) :
    (∑ a, covDeriv12_5 m (symbol m s H) x a a i j) =
      corner m s H x i j + pderiv5 i s x * raisedDiv m H x j +
      (corner m s H x j i + pderiv5 j s x * raisedDiv m H x i) -
      (expansion m s x * H x i j + drift m H (vector m s) x i j) := by
  simp only [cov_symbol M hx hs h,corner,raisedDiv,expansion,drift,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rfl

end Palatini

end TruthMines.Results.MyersPerryRigidity
