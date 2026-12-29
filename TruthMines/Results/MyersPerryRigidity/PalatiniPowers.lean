module
public import TruthMines.Results.MyersPerryRigidity.PalatiniProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostFlatQuotients5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extract both orders of normal differentiation before taking the null limit. -/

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
variable {m : Sym2Field5} {p q s : Scalar} {U : Set Vec5} {x : Vec5} {A B D : Tensor}

theorem ric_linear (M : Patch m U) (hx : x ∈ U) (hp : ContDiffOn ℝ ∞ p U)
    (hq : ContDiffOn ℝ ∞ q U) (ha : Smooth3 U A) (hb : Smooth3 U B)
    (he : ∀ y ∈ U, ∀ a i j, D y a i j = p y * A y a i j + q y * B y a i j)
    {c : ℝ} (h₁ : ∀ i, pderiv5 i p x = q x * pderiv5 i s x)
    (h₂ : ∀ i, s x * pderiv5 i q x = c * q x * pderiv5 i s x) (i j : I) :
    s x * ric m D x i j =
      s x * p x * ric m A x i j +
      s x * q x * (contract s A x i j + ric m B x i j) +
      c * q x * contract s B x i j := by
  simp only [ric,contract,of_apply,cov_linear M hx hp hq ha hb he,h₁,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  linear_combination (B x a i j) * h₂ a - (B x a a j) * h₂ i

def slope (s : Scalar) (n : ℕ) (x : Vec5) : ℝ := ((n : ℝ) + 1) * s x ^ n

theorem slope_deriv (ho : IsOpen U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U) (n : ℕ) (i : I) :
    s x * pderiv5 i (slope s n) x = n * slope s n x * pderiv5 i s x := by
  unfold slope
  rw [pd_prod (differentiableAt_const _) (LC.regular ho hx (hs.pow n))]
  have he : pderiv5 i (fun _ : Vec5 => (n:ℝ)+1) x = 0 := by
    unfold pderiv5 Coordinate.partialAlong
    rw [fderiv_const_apply,_root_.zero_apply]
  rw [he,zero_mul,zero_add]
  cases n with
  | zero =>
    have h : pderiv5 i (fun y => s y ^ 0) x = 0 := by
      simp only [pow_zero,pderiv5,Coordinate.partialAlong,fderiv_const_apply,_root_.zero_apply]
    rw [h]
    simp
  | succ n =>
    rw [pderiv5_pow_native5 ho hs n i hx,pow_succ,Nat.cast_succ]
    ring

variable {H K : Sym2Field5}

theorem equation (M : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (h : Smooth2 U H) (n : ℕ)
    (he : ∀ y ∈ U, ∀ i j, K y i j = s y ^ (n+1) * H y i j)
    (hv : ∀ i j, ric m (changeConn m K) x i j = 0)
    (hne : s x ≠ 0) (i j : I) :
    s x ^ 2 * ric m (changeConn m H) x i j +
      (n+1:ℝ) * s x * (contract s (changeConn m H) x i j + ric m (symbol m s H) x i j) +
      (n:ℝ) * (n+1) * contract s (symbol m s H) x i j = 0 := by
  have hp := hs.pow (n+1)
  have hq : ContDiffOn ℝ ∞ (slope s n) U := contDiffOn_const.mul (hs.pow n)
  have hd (y : Vec5) (hy : y ∈ U) (a : I) :
      pderiv5 a (fun z => s z^(n+1)) y = slope s n y * pderiv5 a s y :=
    pderiv5_pow_native5 M.ho hs n a hy
  have ha := ric_linear M hx hp hq (smooth_conn M h) (smooth_symbol M hs h)
    (fun y hy => conn_product M hy hp h he (hd y hy)) (hd _ hx)
    (slope_deriv M.ho hx hs n) i j
  rw [hv,mul_zero] at ha
  apply mul_left_cancel₀ (pow_ne_zero n hne)
  rw [mul_zero,ha]
  unfold slope
  rw [pow_succ (s x) n]
  ring

end Palatini

end TruthMines.Results.MyersPerryRigidity
