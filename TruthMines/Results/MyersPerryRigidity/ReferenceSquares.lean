module
public import TruthMines.Results.MyersPerryRigidity.ReferenceRadial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangent, zero-energy null vectors. Completing the angular squares
at radius one yields a strict inequality in the exterior, including
both axes and vanishing individual spins. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
namespace Ref

def angular (x X : E) : ℝ :=
  (dn x 1 ⬝ᵥ X)^2 + (dn x 2 ⬝ᵥ X)^2 + ((dn x 3 ⬝ᵥ X)^2 + (dn x 4 ⬝ᵥ X)^2)

private def sqPlane (a p q d f t : ℝ) : ℝ :=
  (1+a^2)*((d+a*q*t/(1+a^2))^2 + (f-a*p*t/(1+a^2))^2)

private def C (a p q : ℝ) : ℝ := a^2*(p^2+q^2)/(1+a^2)

private theorem complete (a p q d f t : ℝ) :
    sqPlane a p q d f t = (1+a^2)*(d^2+f^2) - 2*t*(a*(p*f-q*d)) + C a p q*t^2 := by
  unfold sqPlane C
  field_simp
  ring

private theorem zero_plane {a p q d f t : ℝ} (h : sqPlane a p q d f t = 0) :
    a*(p*f-q*d) = C a p q*t := by
  have he := (mul_eq_zero.mp h).resolve_left (by positivity)
  have hd : d+a*q*t/(1+a^2) = 0 := by nlinarith [sq_nonneg (f-a*p*t/(1+a^2))]
  have hf : f-a*p*t/(1+a^2) = 0 := by nlinarith [sq_nonneg (d+a*q*t/(1+a^2))]
  unfold C
  linear_combination (a*p)*hf - (a*q)*hd

private theorem coefficient (a b R p q k l : ℝ) (hu : p^2+q^2 + (k^2+l^2) = 1) :
    mass a b * (C a p q + C b k l) =
      mass a b - (R^2 + a^2*(k^2+l^2) + b^2*(p^2+q^2)) + (R^2-1) := by
  unfold mass C
  rw [mul_add,show (1+a^2)*(1+b^2)*(a^2*(p^2+q^2)/(1+a^2)) =
    (1+b^2)*(a^2*(p^2+q^2)) by field_simp,show
    (1+a^2)*(1+b^2)*(b^2*(k^2+l^2)/(1+b^2)) = (1+a^2)*(b^2*(k^2+l^2)) by field_simp]
  linear_combination (a^2+b^2+a^2*b^2)*hu

theorem energy {a b : ℝ} {x X : E} (ht : n x ⬝ᵥ X = 0)
    (he : form (reference a b x) X (e 0) = 0) :
    mass a b / omega a b x * (X 0 - spin a b x ⬝ᵥ X) = X 0 := by
  rw [evaluate,dv_apply,dv_apply,ht] at he
  have h₀ : n x ⬝ᵥ e 0 = 0 := by simp [e]
  have h₁ (i : I) (hi : i ≠ 0) : dn x i ⬝ᵥ e 0 = 0 := by
    rw [dn_apply,h₀]
    simp [e,hi]
  have h₂ : spin a b x ⬝ᵥ e 0 = 0 := by
    rw [spin_apply,h₁ 2 (by decide),h₁ 1 (by decide),h₁ 4 (by decide),h₁ 3 (by decide)]
    ring
  rw [h₀,h₂,h₁ 1 (by decide),h₁ 2 (by decide),h₁ 3 (by decide),h₁ 4 (by decide),
    show e 0 0 = 1 by simp [e]] at he
  linarith

theorem angular_sign {a b : ℝ} {x X : E} (hr : 1 < r x) (hx : X ≠ 0)
    (ht : n x ⬝ᵥ X = 0) (hn : form (reference a b x) X X = 0)
    (he : form (reference a b x) X (e 0) = 0) :
    angular x X < (X 0)^2 / mass a b := by
  have hr' : 0 < r x := by linarith
  have hμ : 0 < mass a b := by unfold mass; positivity
  have hω := omega_pos hr' a b
  have ht' : X 0 ≠ 0 := fun h => (spatial a b hr' X h hx).ne' hn
  have hz := energy ht he
  let t := X 0
  let S := spin a b x ⬝ᵥ X
  let U := C a (n x 1) (n x 2) + C b (n x 3) (n x 4)
  let P (i) := dn x i ⬝ᵥ X
  let A := sqPlane a (n x 1) (n x 2) (P 1) (P 2) t
  let B := sqPlane b (n x 3) (n x 4) (P 3) (P 4) t
  have hC : mass a b * U = mass a b - omega a b x + (r x^2-1) :=
    coefficient a b (r x) _ _ _ _ (by linarith [unit hr'])
  have hg : U*t - S = (r x^2-1)*t / mass a b := by
    have heq : mass a b*(t-S) = t*omega a b x := by
      rw [div_mul_eq_mul_div] at hz
      exact (div_eq_iff hω.ne').mp hz
    apply (eq_div_iff hμ.ne').mpr
    linear_combination t*hC + heq
  have hu : 0 < r x^2 - 1 := by nlinarith
  have hpos : 0 < A + B := by
    have ha : 0 ≤ A := by unfold A sqPlane; positivity
    have hb : 0 ≤ B := by unfold B sqPlane; positivity
    by_contra! hbad
    have ha' := zero_plane (show A = 0 by linarith)
    have hb' := zero_plane (show B = 0 by linarith)
    have hs : S = U*t := by
      unfold U S
      rw [spin_apply,add_mul]
      exact congrArg₂ (· + ·) ha' hb'
    rw [hs,sub_self] at hg
    exact (div_ne_zero (mul_ne_zero hu.ne' ht') hμ.ne') hg.symm
  have hD : (r x^2+a^2)*((P 1)^2+(P 2)^2) + (r x^2+b^2)*((P 3)^2+(P 4)^2) =
      t*S := by
    rw [evaluate,dv_apply,ht,add_zero,← mul_assoc (mass a b / omega a b x),hz] at hn
    unfold P t S
    linarith
  have heq : A+B = (r x^2-1)*(t^2 / mass a b - angular x X) := by
    have hs : S = a*(n x 1 * P 2 - n x 2 * P 1) + b*(n x 3 * P 4 - n x 4 * P 3) :=
      spin_apply a b x X
    rw [show angular x X = (P 1)^2+(P 2)^2+((P 3)^2+(P 4)^2) by rfl]
    unfold A B
    rw [complete,complete]
    unfold U at hg
    linear_combination hD + t*hg + 2*t*hs
  exact sub_pos.mp (pos_of_mul_pos_right (heq ▸ hpos) hu.le)

end Ref

end TruthMines.Results.MyersPerryRigidity
