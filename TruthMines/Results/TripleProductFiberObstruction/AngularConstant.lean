/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.UnitsCoordinates

/-!
# Orthogonality on the compact units

Normalization on the uniformizer gives the actual unit dual,
including injectivity of restriction.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open TruthMines.Results.SelfDualConverseSharpness
open scoped Classical

private lemma angular_ext {χ ξ : Angular} (h : ∀ u : Units₀,
    (χ.char.toHom u.val : ℂ) = (ξ.char.toHom u.val : ℂ)) : χ = ξ := by
  have he : χ.char = ξ.char := by
    apply SmoothChar.ext
    apply MonoidHom.ext
    intro t
    rw [← point_unit t]
    unfold point
    rw [map_mul,map_mul,map_zpow,map_zpow,χ.normalized,ξ.normalized,one_zpow,one_mul,one_mul]
    exact Units.ext (h _)
  cases χ
  cases ξ
  congr

public lemma angular_inv_one (χ : Angular) : χ⁻¹ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    apply angular_ext
    intro u
    have h' := congrArg (fun ξ : Angular => ξ.char.toHom u.val) h
    change (χ.char.toHom u.val)⁻¹ = 1 at h'
    exact congrArg Units.val (inv_eq_one.mp h')
  · rintro rfl
    apply angular_ext
    intro u
    exact congrArg Units.val (inv_one (G := ℂˣ))

public lemma angular_constant (χ : Angular) :
    (∫ u : Units₀, (χ.char.toHom u.val : ℂ) ∂unitMass) = if χ = 1 then 1 else 0 := by
  split
  next h =>
    subst χ
    change (∫ _ : Units₀, (1 : ℂ) ∂unitMass) = 1
    simp
  next h =>
    let f (u : Units₀) := (χ.char.toHom u.val : ℂ)
    obtain ⟨v,hv⟩ : ∃ v, f v ≠ 1 := by
      by_contra! hn
      exact h (angular_ext hn)
    have he (u : Units₀) : f (v*u) = f v * f u := congrArg Units.val (map_mul χ.char.toHom _ _)
    have hi := integral_mul_left_eq_self (μ := unitMass) f v
    simp only [he,integral_const_mul] at hi
    by_contra hn
    exact hv (mul_right_cancel₀ hn (hi.trans (one_mul _).symm))

public lemma point_norm (m : ℤ) (x : Units₀) : ‖(point m x : K)‖ = 1 ↔ m = 0 := by
  unfold point
  rw [Units.val_mul,norm_mul,show ‖(x.val : K)‖ = 1 from x.property,mul_one,
    Units.val_zpow_eq_zpow_val,norm_zpow,norm_eq_unifNorm_zpow,prime_order,zpow_one]
  exact ⟨fun h => zpow_unifNorm_inj ground (h.trans (zpow_zero _).symm),by rintro rfl; simp⟩

end TruthMines.Results.TripleProductFiberObstruction.Chart
