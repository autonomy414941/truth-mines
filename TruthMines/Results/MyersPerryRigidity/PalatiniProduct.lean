module
public import TruthMines.Results.MyersPerryRigidity.PalatiniVacuum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Product rules for the connection and Ricci variations. -/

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
variable {m H K : Sym2Field5} {p q s : Scalar} {U : Set Vec5} {x : Vec5}

theorem partial_eq {f g : Scalar} (ho : IsOpen U) (hx : x ∈ U) (he : EqOn f g U) (i : I) :
    pderiv5 i f x = pderiv5 i g x := by
  have ha : f =ᶠ[𝓝 x] g := by filter_upwards [ho.mem_nhds hx] with y hy using he hy
  unfold pderiv5 Coordinate.partialAlong
  rw [ha.fderiv_eq]

theorem cov_product (M : Patch m U) (hx : x ∈ U) (hp : ContDiffOn ℝ ∞ p U) (h : Smooth2 U H)
    (he : ∀ y ∈ U, ∀ i j, K y i j = p y * H y i j) (a i j : I) :
    covDerivSym2_5 m K x a i j =
      p x * covDerivSym2_5 m H x a i j + pderiv5 a p x * H x i j := by
  have ep := partial_eq (f := fun y => K y i j) (g := fun y => p y * H y i j)
    M.ho hx (fun _ hy => he _ hy i j) a
  rw [pd_prod (diff M hx hp) (diff M hx (h i j))] at ep
  simp only [covDerivSym2_5,ep,he x hx,mul_left_comm _ (p x),← Finset.mul_sum]
  ring

theorem conn_product (M : Patch m U) (hx : x ∈ U) (hp : ContDiffOn ℝ ∞ p U) (h : Smooth2 U H)
    (he : ∀ y ∈ U, ∀ i j, K y i j = p y * H y i j)
    (hd : ∀ i, pderiv5 i p x = q x * pderiv5 i s x) (a i j : I) :
    changeConn m K x a i j = p x * changeConn m H x a i j + q x * symbol m s H x a i j := by
  simp only [changeConn,cov_product M hx hp h he,hd,symbol,raised,grad,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {A B D : Tensor}

theorem cov_linear (M : Patch m U) (hx : x ∈ U) (hp : ContDiffOn ℝ ∞ p U)
    (hq : ContDiffOn ℝ ∞ q U) (ha : Smooth3 U A) (hb : Smooth3 U B)
    (he : ∀ y ∈ U, ∀ a i j, D y a i j = p y * A y a i j + q y * B y a i j)
    (k a i j : I) :
    covDeriv12_5 m D x k a i j =
      p x * covDeriv12_5 m A x k a i j + pderiv5 k p x * A x a i j +
      (q x * covDeriv12_5 m B x k a i j + pderiv5 k q x * B x a i j) := by
  have ep := partial_eq (f := fun y => D y a i j)
    (g := fun y => p y * A y a i j + q y * B y a i j)
    M.ho hx (fun _ hy => he _ hy a i j) k
  have h₁ := diff M hx hp
  have h₂ := diff M hx hq
  have h₃ := diff M hx (ha a i j)
  have h₄ := diff M hx (hb a i j)
  simp only [pderiv5] at ep
  rw [Coordinate.partialAlong_add basisVec5 (h₁.fun_mul h₃) (h₂.fun_mul h₄)] at ep
  simp only [covDeriv12_5,pderiv5,ep,Coordinate.partialAlong_mul basisVec5 h₁ h₃,
    Coordinate.partialAlong_mul basisVec5 h₂ h₄,he x hx,mul_add,mul_left_comm _ (p x),
    mul_left_comm _ (q x),Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end Palatini

end TruthMines.Results.MyersPerryRigidity
