module
public import TruthMines.Results.MyersPerryRigidity.FieldCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two first-order operators in the Ricci variation and their symbols. -/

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
abbrev Tensor := Vec5 → I → I → I → ℝ

def Smooth2 (U : Set Vec5) (H : Sym2Field5) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun y => H y i j) U

def Smooth3 (U : Set Vec5) (B : Tensor) : Prop :=
  ∀ a i j, ContDiffOn ℝ ∞ (fun y => B y a i j) U

/-- Twice the connection variation. -/
def changeConn (m H : Sym2Field5) : Tensor :=
  fun x a i j => ∑ b, (m x)⁻¹ a b * (covDerivSym2_5 m H x i j b +
    covDerivSym2_5 m H x j i b - covDerivSym2_5 m H x b i j)

/-- Ricci contraction of the alternating covariant derivative. -/
def ric (m : Sym2Field5) (B : Tensor) : Sym2Field5 :=
  fun x => of fun i j => ∑ a, (covDeriv12_5 m B x a a i j - covDeriv12_5 m B x i a a j)

def raised (m H : Sym2Field5) (x : Vec5) (a i : I) : ℝ :=
  ∑ b, (m x)⁻¹ a b * H x i b

/-- Coefficient of the differentiated scalar in the product rule for the connection. -/
def symbol (m : Sym2Field5) (s : Scalar) (H : Sym2Field5) : Tensor :=
  fun x a i j => pderiv5 i s x * raised m H x a j + pderiv5 j s x * raised m H x a i -
    grad m s x a * H x i j

/-- Coefficient of the differentiated scalar for the Ricci contraction. -/
def contract (s : Scalar) (B : Tensor) : Sym2Field5 :=
  fun x => of fun i j => ∑ a, (pderiv5 a s x * B x a i j - pderiv5 i s x * B x a a j)

variable {m H K : Sym2Field5} {s : Scalar} {U : Set Vec5} {x : Vec5} {B : Tensor}

theorem smooth_cov (M : Patch m U) (h : Smooth2 U H) (a i j : I) :
    ContDiffOn ℝ ∞ (fun y => covDerivSym2_5 m H y a i j) U := by
  have hc := contDiffOn_christoffel5 M.ho M.hg M.hd
  exact ((cd_deriv M (h i j) a).sub (ContDiffOn.sum fun b _ => (hc b a i).mul (h b j))).sub
    (ContDiffOn.sum fun b _ => (hc b a j).mul (h i b))

theorem smooth_conn (M : Patch m U) (h : Smooth2 U H) : Smooth3 U (changeConn m H) :=
  fun a i j => ContDiffOn.sum fun b _ => (Coordinate.smooth_inv M.hg M.hd a b).mul
    (((smooth_cov M h i j b).add (smooth_cov M h j i b)).sub (smooth_cov M h b i j))

theorem smooth_raised (M : Patch m U) (h : Smooth2 U H) (a i : I) :
    ContDiffOn ℝ ∞ (fun y => raised m H y a i) U :=
  ContDiffOn.sum fun b _ => (Coordinate.smooth_inv M.hg M.hd a b).mul (h i b)

theorem smooth_symbol (M : Patch m U) (hs : ContDiffOn ℝ ∞ s U) (h : Smooth2 U H) :
    Smooth3 U (symbol m s H) :=
  fun a i j => (((cd_deriv M hs i).mul (smooth_raised M h a j)).add
    ((cd_deriv M hs j).mul (smooth_raised M h a i))).sub ((cd_grad M hs a).mul (h i j))

theorem smooth_ric (M : Patch m U) (h : Smooth3 U B) : Smooth2 U (ric m B) := by
  have hc := contDiffOn_christoffel5 M.ho M.hg M.hd
  have hd (p a i j : I) : ContDiffOn ℝ ∞ (fun y => covDeriv12_5 m B y p a i j) U :=
    (((cd_deriv M (h a i j) p).add (ContDiffOn.sum fun b _ =>
      (hc a p b).mul (h b i j))).sub (ContDiffOn.sum fun b _ =>
        (hc b p i).mul (h a b j))).sub (ContDiffOn.sum fun b _ => (hc b p j).mul (h a i b))
  exact fun i j => ContDiffOn.sum (s := Finset.univ) fun a _ => (hd a a i j).sub (hd i a a j)

theorem smooth_contract (M : Patch m U) (hs : ContDiffOn ℝ ∞ s U) (h : Smooth3 U B) :
    Smooth2 U (contract s B) :=
  fun i j => ContDiffOn.sum (s := Finset.univ) fun a _ =>
    ((cd_deriv M hs a).mul (h a i j)).sub ((cd_deriv M hs i).mul (h a a j))

end Palatini

end TruthMines.Results.MyersPerryRigidity
