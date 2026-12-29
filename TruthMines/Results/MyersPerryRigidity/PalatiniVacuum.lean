module
public import TruthMines.Results.MyersPerryRigidity.PalatiniOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trace the merged five-dimensional Yano identities in vacuum. -/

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
variable {m : Sym2Field5} {Z : VecField5} {U : Set Vec5} {x : Vec5}

theorem trace_vacuum (M : Patch m U) (hv : ∀ y ∈ U, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ U) (Z : VecField5) (i j : I) :
    ∑ a, lieDerivRiemann5 Z m x a j a i = 0 := by
  have ht (p q : I) : ∑ a, riemann5 m x a p a q = 0 := hv x hx p q
  have hd (b : I) : ∑ a, pderiv5 b (fun y => riemann5 m y a j a i) x = 0 := by
    have hc := contDiffOn_christoffel5 M.ho M.hg M.hd
    have hs (a : I) : ContDiffOn ℝ ∞ (fun y => riemann5 m y a j a i) U :=
      ((cd_deriv M (hc a i j) a).sub (cd_deriv M (hc a a j) i)).add
        (ContDiffOn.sum fun c _ => ((hc a a c).mul (hc c i j)).sub ((hc a i c).mul (hc c a j)))
    have he : (fun y => ∑ a, riemann5 m y a j a i) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [M.ho.mem_nhds hx] with y hy
      exact hv y hy j i
    rw [← pd_sum (fun a y => riemann5 m y a j a i) (fun a => diff M hx (hs a))]
    unfold pderiv5 Coordinate.partialAlong
    rw [he.fderiv_eq,fderiv_const_apply,_root_.zero_apply]
  have h₁ : (∑ a, ∑ b, Z x b * pderiv5 b (fun y => riemann5 m y a j a i) x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hd,mul_zero,Finset.sum_const_zero]
  have h₂ : (∑ a, ∑ b, riemann5 m x a b a i * pderiv5 j (fun y => Z y b) x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,ht,zero_mul,Finset.sum_const_zero]
  have h₃ : (∑ a, ∑ b, riemann5 m x a j a b * pderiv5 i (fun y => Z y b) x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,ht,zero_mul,Finset.sum_const_zero]
  simp only [lieDerivRiemann5,Finset.sum_add_distrib,Finset.sum_sub_distrib,h₁,h₂,h₃,
    add_zero,zero_sub,neg_add_eq_zero]
  exact Finset.sum_comm

theorem vacuum (M : Patch m U) (hv : ∀ y ∈ U, ∀ i j, ricci5 m y i j = 0)
    (hz : ContDiffOn ℝ ∞ Z U) (hx : x ∈ U) (i j : I) :
    ric m (changeConn m (LC.lie m Z)) x i j = 0 := by
  let D := changeConn m (LC.lie m Z)
  have h (y : Vec5) (hy : y ∈ U) (a i j : I) :
      D y a i j = 2 * lieDerivChristoffel5 Z m y a i j := by
    rw [lieDerivChristoffel5_eq_palatini M.ho M.hg hz M.hs M.hd hy,
      ← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
    rfl
  have e (k a i j : I) : covDeriv12_5 m D x k a i j =
      2 * covDeriv12_5 m (lieDerivChristoffel5 Z m) x k a i j := by
    have he : (fun y => D y a i j) =ᶠ[𝓝 x] fun y => 2 * lieDerivChristoffel5 Z m y a i j := by
      filter_upwards [M.ho.mem_nhds hx] with y hy
      exact h y hy a i j
    have hp : pderiv5 k (fun y => D y a i j) x =
        2 * pderiv5 k (fun y => lieDerivChristoffel5 Z m y a i j) x := by
      unfold pderiv5 Coordinate.partialAlong
      rw [he.fderiv_eq]
      change fderiv ℝ ((2:ℝ) • fun y => lieDerivChristoffel5 Z m y a i j) x (basisVec5 k) = _
      rw [fderiv_const_smul_field]
      rfl
    simp only [covDeriv12_5,hp,h x hx,mul_left_comm _ (2 : ℝ),← Finset.mul_sum]
    ring
  change (∑ a, (covDeriv12_5 m D x a a i j - covDeriv12_5 m D x i a a j)) = 0
  simp only [e,← mul_sub,← lieDerivRiemann5_eq_covDeriv_lieDerivChristoffel5 M.ho M.hg hz
    M.hs M.hd hx,← Finset.mul_sum,trace_vacuum M hv hx Z i j,mul_zero]

end Palatini

end TruthMines.Results.MyersPerryRigidity
