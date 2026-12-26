module

public import TruthMines.Results.SubWeyl.Absolute

/-!
# Multiplication by a real quadratic unit

We use the inverse unit on the lattice, so that the first real
coordinate is divided by u. The second coordinate may change sign.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set

structure UnitAction (d u : ℝ) where
  perm : Points ≃ Points
  fst : ∀ z, line d (perm z) = line d z/u
  snd : ∀ z, |line (-d) (perm z)| = |u*line (-d) z|

open Ray DiscEight

def act (v : Rˣ) (z : Points) : Points := point ((v:R)*point.symm z)

theorem act_cancel (v w : Rˣ) (h : v*w = 1) (z : Points) : act v (act w z) = z := by
  simp only [act,point.symm_apply_apply,← mul_assoc,← Units.val_mul,h,Units.val_one,one_mul,
    point.apply_symm_apply]

def moveUnit : UnitAction fieldAngle.d u₀ where
  perm := {
    toFun := act fundamental⁻¹
    invFun := act fundamental
    left_inv := act_cancel _ _ (mul_inv_cancel _)
    right_inv := act_cancel _ _ (inv_mul_cancel _)
  }
  fst z := by
    change line _ (point _) = _
    have he : x₁ (↑(fundamental⁻¹) : R) = u₀⁻¹ := by
      simpa using fundamental_zpow (-1)
    rw [point_left,x₁_mul,he,← point_left,point.apply_symm_apply,div_eq_inv_mul]
  snd z := by
    change |line (-fieldAngle.d) (point _)| = _
    have he : |x₂ (↑(fundamental⁻¹) : R)| = |u₀| := by
      have hf : x₂ (↑(fundamental⁻¹) : R) = -u₀ := by
        change ((↑(-1:ℤ):ℝ) - √2 * (↑(1:ℤ):ℝ)) = -(1+√2)
        push_cast
        ring
      rw [hf,abs_neg]
    rw [point_right,x₂_mul,abs_mul,he,← point_right,point.apply_symm_apply,abs_mul u₀]

theorem unit_fixed {c : Ray.Coeff} (h : Invariant c.modl c.a)
    (v : Rˣ) (z : Points) : c.val (act v z) = c.val z := by
  rw [act,Ray.Coeff.val,Ray.residual,h]
  rfl

theorem sign_fixed {c : Ray.Coeff} (h : Invariant c.modl c.a)
    (z : Points) : c.val (-z) = c.val z := by
  have he : act (-1) z = -z := by simp [act]
  rw [← he]
  exact unit_fixed h _ _

variable (A : Angle) {u : ℝ} (hu : 1 < u) (e : UnitAction A.d u)

include hu in
theorem weight_invariant (j : ℤ) (s : ℂ) (z : Points) :
    unitWeight A.d u j s (e.perm z) = unitWeight A.d u j s z := by
  have hp := zero_lt_one.trans hu
  rw [unitWeight,unitWeight,e.fst,absPower_congr _ (e.snd z)]
  by_cases hz : z = 0
  · simp [hz]
  have hx : line A.d z ≠ 0 := by
    intro h
    have := A.sep z hz
    norm_num [h] at this
  have hy : line (-A.d) z ≠ 0 := by
    intro h
    have := A.sep z hz
    norm_num [h] at this
  rw [absPower_div _ hx hp.ne',absPower_mul _ hp.ne' hy,same_ratio hu]
  have h := absPower_ne (second u j s) u
  field_simp


end TruthMines.Results.SubWeyl
