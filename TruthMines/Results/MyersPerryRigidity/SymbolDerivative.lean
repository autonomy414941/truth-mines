module
public import TruthMines.Results.MyersPerryRigidity.TangentialSlots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Covariant product rule for the symbol, keeping the differentiated raised tensor explicit. -/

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
variable {m H : Sym2Field5} {s : Scalar} {U : Set Vec5} {x : Vec5}

def raisedDiff (m H : Sym2Field5) (x : Vec5) (p a j : I) :=
  pderiv5 p (fun y => raised m H y a j) x +
  (∑ b, christoffel5 m x a p b * raised m H x b j) -
  ∑ b, christoffel5 m x b p j * raised m H x a b

theorem partial_symbol (M : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (h : Smooth2 U H) (p a i j : I) :
    pderiv5 p (fun y => symbol m s H y a i j) x =
      pderiv5 p (pderiv5 i s) x * raised m H x a j +
      pderiv5 i s x * pderiv5 p (fun y => raised m H y a j) x +
      (pderiv5 p (pderiv5 j s) x * raised m H x a i +
      pderiv5 j s x * pderiv5 p (fun y => raised m H y a i) x) -
      (pderiv5 p (fun y => grad m s y a) x * H x i j +
      grad m s x a * pderiv5 p (fun y => H y i j) x) := by
  have hd (l : I) := diff M hx (cd_deriv M hs l)
  have hr (l : I) := diff M hx (smooth_raised M h a l)
  have h₁ := (hd i).fun_mul (hr j)
  have h₂ := (hd j).fun_mul (hr i)
  have hg := diff M hx (cd_grad M hs a)
  have hm := diff M hx (h i j)
  unfold symbol
  rw [pderiv5_sub (h₁.fun_add h₂) (hg.fun_mul hm),pderiv5_add h₁ h₂,
    pd_prod (hd i) (hr j),pd_prod (hd j) (hr i),pd_prod hg hm]

theorem cov_symbol (M : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (h : Smooth2 U H) (p a i j : I) :
    covDeriv12_5 m (symbol m s H) x p a i j =
      Hess m s x p i * raised m H x a j + pderiv5 i s x * raisedDiff m H x p a j +
      (Hess m s x p j * raised m H x a i + pderiv5 j s x * raisedDiff m H x p a i) -
      (covDerivVec10_5 m (vector m s) x p a * H x i j +
        grad m s x a * covDerivSym2_5 m H x p i j) := by
  have hn : covDerivVec10_5 m (vector m s) x p a =
      pderiv5 p (fun y => grad m s y a) x + ∑ b, christoffel5 m x a p b * grad m s x b := rfl
  rw [covDeriv12_5,partial_symbol M hx hs h,hn]
  simp only [symbol,mul_sub,mul_add,mul_left_comm _ (pderiv5 i s x),
    mul_left_comm _ (pderiv5 j s x),mul_left_comm _ (grad m s x a),
    ← mul_assoc (christoffel5 m x _ _ _) _ _,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  unfold Hess raisedDiff covDerivSym2_5
  ring

end Palatini

end TruthMines.Results.MyersPerryRigidity
