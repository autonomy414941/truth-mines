module
public import TruthMines.Results.MyersPerryRigidity.PalatiniOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mixed and tangential entries of the second order symbol. -/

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
variable {m H K : Sym2Field5} {s : Scalar} {U : Set Vec5} {x : Vec5} {B : Tensor}

def tr (m H : Sym2Field5) (x : Vec5) : ℝ := ∑ a, raised m H x a a

theorem smooth_tr (M : Patch m U) (h : Smooth2 U H) :
    ContDiffOn ℝ ∞ (tr m H) U :=
  ContDiffOn.sum (s := Finset.univ) fun a _ => smooth_raised M h a a

theorem raise_pair (M : Patch m U) (hx : x ∈ U) (s : Scalar) (H : Sym2Field5) (j : I) :
    (∑ a, pderiv5 a s x * raised m H x a j) = ∑ a, H x j a * grad m s x a := by
  simp only [raised,grad,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [inv_symm M hx b a]
  ring

theorem trace_symbol (M : Patch m U) (hx : x ∈ U) (h : (H x).IsSymm) (s : Scalar) (j : I) :
    (∑ a, symbol m s H x a a j) = pderiv5 j s x * tr m H x := by
  simp only [symbol,Finset.sum_sub_distrib,Finset.sum_add_distrib,raise_pair M hx,
    ← Finset.mul_sum,tr]
  have he : (∑ a, H x j a * grad m s x a) = ∑ a, grad m s x a * H x a j := by
    exact Finset.sum_congr rfl fun a _ => by
      rw [show H x j a = H x a j from congrFun (congrFun h a) j,mul_comm]
  rw [he,add_sub_cancel_left]

theorem top_entry (M : Patch m U) (hx : x ∈ U) (h : (H x).IsSymm) (s : Scalar) (i j : I) :
    contract s (symbol m s H) x i j =
      pderiv5 i s x * (∑ a, H x j a * grad m s x a) +
      pderiv5 j s x * (∑ a, H x i a * grad m s x a) -
      pair m s s x * H x i j - pderiv5 i s x * (pderiv5 j s x * tr m H x) := by
  rw [contract,of_apply,Finset.sum_sub_distrib,← Finset.mul_sum,trace_symbol M hx h,
    ← raise_pair M hx,← raise_pair M hx]
  simp only [symbol,pair,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact congrArg (· - pderiv5 i s x * (pderiv5 j s x * tr m H x))
    (Finset.sum_congr rfl fun _ _ => by ring)

theorem row_pair (G : Matrix I I ℝ) (u v : Vec5) :
    (∑ i, (∑ a, G i a * v a) * u i) = bilinForm5 G u v := by
  simp only [Finset.sum_mul,bilinForm5]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem top_pair (M : Patch m U) (hx : x ∈ U) (h : (H x).IsSymm) (s : Scalar) (u v : Vec5) :
    bilinForm5 (contract s (symbol m s H) x) u v =
      fderiv ℝ s x u * bilinForm5 (H x) v (vector m s x) +
      fderiv ℝ s x v * bilinForm5 (H x) u (vector m s x) -
      pair m s s x * bilinForm5 (H x) u v - fderiv ℝ s x u * (fderiv ℝ s x v * tr m H x) := by
  rw [← row_pair (H x) v,← row_pair (H x) u (vector m s x),evaluate,evaluate]
  simp only [bilinForm5,top_entry M hx h,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  congr 2
  · congr 2
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        change pderiv5 i s x * (∑ a, H x j a * grad m s x a) * u i * v j =
          u i * pderiv5 i s x * ((∑ a, H x j a * grad m s x a) * v j)
        ring
    · rw [mul_comm,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        change pderiv5 j s x * (∑ a, H x i a * grad m s x a) * u i * v j =
          (∑ a, H x i a * grad m s x a) * u i * (v j * pderiv5 j s x)
        ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    conv_rhs => rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Palatini

end TruthMines.Results.MyersPerryRigidity
