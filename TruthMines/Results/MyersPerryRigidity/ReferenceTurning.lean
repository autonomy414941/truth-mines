module
public import TruthMines.Results.MyersPerryRigidity.ReferenceRates
public import TruthMines.Results.MyersPerryRigidity.RegularPrincipal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict stationary null convexity of every subextremal reference level.
The proof is Cartesian and includes both rotation axes. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
namespace Ref

variable {x X : E} (a b : ℝ)

theorem square_metric (x X : E) :
    form (reference a b x) X X =
      -(dv x ⬝ᵥ X)^2 + 2*(n x ⬝ᵥ X)*(dv x ⬝ᵥ X - spin a b x ⬝ᵥ X) +
      (r x ^ 2 + a^2)*((dn x 1 ⬝ᵥ X)^2+(dn x 2 ⬝ᵥ X)^2) +
      (r x ^ 2 + b^2)*((dn x 3 ⬝ᵥ X)^2+(dn x 4 ⬝ᵥ X)^2) +
      mass a b * ((dv x ⬝ᵥ X - spin a b x ⬝ᵥ X)^2 / omega a b x) := by
  rw [evaluate]
  ring

theorem metric_rate (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    HasDerivAt (fun t =>
      form (reference a b (moving a b x t)) (lifted a b x X t) (lifted a b x X t))
      (2*r x*Delta a b x * (angular x X -
        mass a b * (X 0 - spin a b x ⬝ᵥ X)^2 / (omega a b x)^2)) 0 := by
  have hR := (moving_r a b hx).pow 2
  have hd := moving_dv a b hx ht
  have hq := hd.fun_sub (moving_spin a b hx ht)
  have h₁ := (hd.pow 2).neg
  have h₂ := ((moving_dr a b hx ht).const_mul 2).fun_mul hq
  obtain ⟨ha,hb⟩ := screen_turn a b hx ht
  have h₃ := (hR.add_const (a^2)).fun_mul ha.norm
  have h₄ := (hR.add_const (b^2)).fun_mul hb.norm
  have h₅ := ((hq.pow 2).fun_div (moving_omega a b hx)
    (by rw [moving_zero]; exact (omega_pos hx a b).ne')).const_mul (mass a b)
  have h := (((h₁.add h₂).add h₃).add h₄).add h₅
  simp only [moving_zero,lifted_zero,screen,dv_apply,ht,sub_zero,add_zero,zero_add,mul_zero,
    zero_mul,neg_zero] at h
  simp only [square_metric,dv_apply]
  convert h using 1
  unfold angular
  norm_num [ht]
  ring

theorem hessian_formula (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0)
    (he : form (reference a b x) X (e 0) = 0) :
    (∑ i, ∑ j, X i * X j * radialSecond a b x i j) =
      Delta a b x / (r x * omega a b x) * (angular x X - (X 0)^2 / mass a b) := by
  have hω := omega_pos hx a b
  have hμ : 0 < mass a b := by unfold mass; positivity
  have hm : mass a b * (X 0 - spin a b x ⬝ᵥ X)^2 / (omega a b x)^2 =
      (X 0)^2 / mass a b := by
    calc
      _ = (mass a b / omega a b x * (X 0 - spin a b x ⬝ᵥ X))^2 / mass a b := by field_simp
      _ = _ := by rw [energy ht he]
  have h := (variation a b hx ht).unique (metric_rate a b hx ht)
  rw [hm] at h
  apply mul_left_cancel₀ (show 2*scale a b x ≠ 0 by unfold scale; positivity)
  rw [h]
  unfold scale
  field_simp

theorem hessian_neg (hab : a^2*b^2 < 1) (hr : 1 < r x) (hx : X ≠ 0)
    (ht : n x ⬝ᵥ X = 0) (hn : form (reference a b x) X X = 0)
    (he : form (reference a b x) X (e 0) = 0) :
    (∑ i, ∑ j, X i * X j * radialSecond a b x i j) < 0 := by
  have hr' : 0 < r x := by linarith
  rw [hessian_formula a b hr' ht he]
  exact mul_neg_of_pos_of_neg (div_pos (Delta_pos a b hr hab) (mul_pos hr' (omega_pos hr' a b)))
    (sub_neg.mpr (angular_sign hr hx ht hn he))

theorem radial_D (y : Vec5) (i : I) :
    pderiv5 i radius y = D i r (coords y) := partial_coords i r y

theorem radial_DD (y : Vec5) (i j : I) :
    pderiv5 i (pderiv5 j radius) y = D i (D j r) (coords y) := by
  rw [show pderiv5 j radius = D j r ∘ coords by ext z; exact radial_D z j]
  exact partial_coords _ _ _

theorem radial_form {y : Vec5} (hy : 0 < radius y) :
    quadForm5 (reference a b (coords y)) (normal (reference a b ∘ coords) y) =
      Delta a b (coords y) / scale a b (coords y) := by
  have hd : 0 < r (coords y) := hy
  have hpatch : Multiplier.Patch (reference a b ∘ coords) domain :=
    ⟨open_ref,fun i j => (smooth a b i j).comp coords.contDiff.contDiffOn (fun _ h => h),
      fun _ _ => symmetric a b _, fun _ h => (det_neg a b h).ne⟩
  change quadForm5 ((reference a b ∘ coords) y) _ = _
  rw [Multiplier.normal_square hpatch hy]
  change Multiplier.pair _ _ _ _ =
    delta a b (mass a b) (r (coords y)) / (r (coords y)^2 * omega a b (coords y))
  rw [← radial a b hd]
  simp only [Multiplier.pair,Multiplier.grad,radial_D,D_r hd, Function.comp_apply,form,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The reference conditional Hessian condition on every exterior sphere.
It remains valid through the axes, with just one spin, and at zero spin. -/
theorem strict_reference (hab : a^2*b^2 < 1) {y : Vec5} (hy : 1 < radius y) :
    strictLevel (reference a b ∘ coords) y := by
  have hd : 0 < r (coords y) := lt_trans zero_lt_one hy
  constructor
  · rw [Function.comp_apply,radial_form a b hd]
    exact div_pos (Delta_pos a b hy hab) (mul_pos (pow_pos hd _) (omega_pos hd a b))
  intro v hv hn he ht
  have hne : coords v ≠ 0 := by simpa using hv
  have hn' : form (reference a b (coords y)) (coords v) (coords v) = 0 := hn
  have he' : form (reference a b (coords y)) (coords v) (e 0) = 0 := by
    rw [← coords_basis]
    exact he
  have ht' : n (coords y) ⬝ᵥ coords v = 0 := by
    rw [Multiplier.evaluate] at ht
    simp only [radial_D,D_r hd] at ht
    rw [dotProduct_comm]
    exact ht
  simp only [radial_DD,radial_D,christoffel_coords]
  exact hessian_neg a b hab hy hne ht' hn' he'

end Ref

end TruthMines.Results.MyersPerryRigidity
