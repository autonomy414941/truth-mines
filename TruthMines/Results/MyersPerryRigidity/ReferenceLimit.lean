module
public import TruthMines.Results.MyersPerryRigidity.ReferenceTurning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reference Hessian divided by r−1 on tangent vectors has a smooth
formula through r=1. Its sign stays strict even on the limiting null line. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
namespace Ref

variable {x X : E} (a b : ℝ)

/-- This expression applies to every tangent vector, before imposing
either metric constraint, so it can be compared on nearby null cones. -/
def divided (a b : ℝ) (x X : E) : ℝ :=
  (r x+1)*(r x^2-a^2*b^2) / (r x * omega a b x) * (angular x X -
    mass a b * (X 0 - spin a b x ⬝ᵥ X)^2 / (omega a b x)^2)

theorem factor_hessian (hx : 0 < r x) (ht : n x ⬝ᵥ X = 0) :
    (∑ i, ∑ j, X i * X j * radialSecond a b x i j) = (r x-1)*divided a b x X := by
  have hω := omega_pos hx a b
  have h := (variation a b hx ht).unique (metric_rate a b hx ht)
  apply mul_left_cancel₀ (show 2*scale a b x ≠ 0 by unfold scale; positivity)
  rw [h, show Delta a b x = (r x-1)*(r x+1)*(r x^2-a^2*b^2) by
    unfold Delta delta mass; ring]
  unfold scale divided
  field_simp

theorem form_sub (G : Matrix I I ℝ) (hs : G.IsSymm) (X Y : E) (t : ℝ) :
    form G (X - t • Y) (X - t • Y) = form G X X - 2*t*form G X Y + t^2*form G Y Y := by
  have h : form G Y X = form G X Y := by
    unfold form
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show G j i = G i j from congrFun (congrFun hs i) j]
    ring
  have he : form G (X - t • Y) (X - t • Y) =
      form G X X - t*form G X Y - t*form G Y X + t^2*form G Y Y := by
    simp only [form,Pi.sub_apply,Pi.smul_apply,smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he,h]
  ring

theorem null_line (hr : r x = 1) (ht : n x ⬝ᵥ X = 0)
    (hn : form (reference a b x) X X = 0) : X = (X 0 / mass a b) • W a b x := by
  have hx : 0 < r x := hr.symm ▸ zero_lt_one
  have hμ : 0 < mass a b := by unfold mass; positivity
  apply sub_eq_zero.mp
  by_contra he
  have h₀ : (X - (X 0 / mass a b) • W a b x) 0 = 0 := by
    simp [W,hr,div_mul_cancel₀ _ hμ.ne']
  have hp := spatial a b hx _ h₀ he
  have hh : form (reference a b x) (W a b x) (W a b x) = 0 := by
    rw [dual_W a b hx,dr_W a b hx]
    simp [Delta,delta,hr,mass]
  rw [form_sub _ (symmetric a b x),hn,dual_W a b hx,ht,hh] at hp
  simp at hp

theorem angular_W (hr : r x = 1) :
    mass a b - angular x (W a b x) = (1-a^2*b^2) * omega a b x := by
  have hx : 0 < r x := by rw [hr]; norm_num
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dn_W a b hx
  rw [angular,h₁,h₂,h₃,h₄]
  unfold speed omega mass
  rw [hr]
  linear_combination -(a^2+b^2+2*a^2*b^2)*(unit hx)

theorem divided_limit (hr : r x = 1) (ht : n x ⬝ᵥ X = 0)
    (hn : form (reference a b x) X X = 0) :
    divided a b x X = -2*(1-a^2*b^2)^2*(X 0 / mass a b)^2 := by
  have hx : 0 < r x := by rw [hr]; norm_num
  have hω := omega_pos hx a b
  have hμ : 0 < mass a b := by unfold mass; positivity
  have he : form (reference a b x) X (e 0) = 0 := by
    have h : form (reference a b x) X (e 0) = form (reference a b x) (e 0) X := by
      unfold form
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show reference a b x j i = reference a b x i j from
        congrFun (congrFun (symmetric a b x) i) j]
      ring
    rw [h,null_line a b hr ht hn,form_dot,mulVec_smul,dotProduct_smul,← form_dot,dual_W a b hx]
    simp [e]
  have hm : mass a b * (X 0 - spin a b x ⬝ᵥ X)^2 / (omega a b x)^2 =
      (X 0 / mass a b)^2 * mass a b := by
    calc
      _ = (mass a b / omega a b x * (X 0 - spin a b x ⬝ᵥ X))^2 / mass a b := by field_simp
      _ = _ := by rw [energy ht he]; field_simp
  have ha : angular x X = (X 0 / mass a b)^2 * angular x (W a b x) := by
    conv_lhs => rw [null_line a b hr ht hn]
    simp only [angular,dotProduct_smul,smul_eq_mul]
    ring
  have hd : angular x (W a b x) = mass a b - (1-a^2*b^2)*omega a b x :=
    by linarith only [angular_W a b hr]
  rw [divided,hm,ha,hd,hr]
  field_simp
  ring

/-- Strict at the closed endpoint as well. No normalization or choice
of a basis for the conditional test planes is required. -/
theorem divided_neg (hab : a^2*b^2 < 1) (hr : 1 ≤ r x) (hx : X ≠ 0)
    (ht : n x ⬝ᵥ X = 0) (hn : form (reference a b x) X X = 0)
    (he : form (reference a b x) X (e 0) = 0) :
    divided a b x X < 0 := by
  have hp : 0 < r x := zero_lt_one.trans_le hr
  rcases hr.eq_or_lt with h | h
  · rw [divided_limit a b h.symm ht hn]
    have ht' : X 0 ≠ 0 := fun h₀ => (spatial a b hp X h₀ hx).ne' hn
    have hμ : 0 < mass a b := by unfold mass; positivity
    have hd := sub_pos.mpr hab
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
      (sq_pos_of_ne_zero (div_ne_zero ht' hμ.ne'))
  · have hh := hessian_neg a b hab h hx ht hn he
    rw [factor_hessian a b hp ht] at hh
    exact neg_of_mul_neg_right hh (sub_nonneg.mpr hr)

end Ref

end TruthMines.Results.MyersPerryRigidity
