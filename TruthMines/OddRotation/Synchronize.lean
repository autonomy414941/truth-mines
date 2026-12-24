module

public import TruthMines.OddRotation.Extend

/-!
# Simultaneous rotations at a positive eigenvalue of the adjoint square
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B]
variable (g : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (h : B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
variable (u : V →ₗ[ℝ] A) (F : A →ₗ[ℝ] B) (G : B →ₗ[ℝ] A) (d : ℝ)
variable (hu : ∀ v w, g (u v) (u w) = 1 * lorentz v w)
variable (adj : ∀ x y, h (F x) y = g x (G y))
variable (sq : ∀ v, G (F (u v)) = d • u v)
variable (hd : d ≠ 0)

include hu adj sq in
theorem similarity (v w : V) : h ((F.comp u) v) ((F.comp u) w) = d * lorentz v w := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, adj, sq, map_smul,
    smul_eq_mul, hu, one_mul]

include adj hd in
theorem coord_adjoint (y : B) :
    coordinates g u 1 (G y) = d • coordinates h (F.comp u) d y := by
  apply lorentz_ext
  intro v
  rw [map_smul, smul_eq_mul, ← pairing h (F.comp u) d hd, LinearMap.comp_apply, adj,
    pairing g u 1 one_ne_zero, one_mul]

include adj sq hd in
theorem coord_map (hg : ∀ x y, g x y = g y x) (hh : ∀ x y, h x y = h y x)
    (x : A) : coordinates h (F.comp u) d (F x) = coordinates g u 1 x := by
  apply lorentz_ext
  intro v
  apply mul_left_cancel₀ hd
  rw [← pairing h (F.comp u) d hd, LinearMap.comp_apply, hh (F (u v)), adj, sq,
    map_smul, smul_eq_mul, hg x, pairing g u 1 one_ne_zero, one_mul]

include adj sq hd in
theorem commute_adjoint (R : V →ₗ[ℝ] V) (y : B) :
    G (extend h (F.comp u) d R y) = extend g u 1 R (G y) := by
  rw [extend_apply, extend_apply, map_add, LinearMap.comp_apply, sq,
    coord_adjoint g h u F G d adj hd, map_smul R, ← smul_sub, map_smul u]

include adj sq hd in
theorem commute_map (hg : ∀ x y, g x y = g y x) (hh : ∀ x y, h x y = h y x)
    (R : V →ₗ[ℝ] V) (x : A) :
    F (extend g u 1 R x) = extend h (F.comp u) d R (F x) := by
  rw [extend_apply, extend_apply, map_add, LinearMap.comp_apply,
    coord_map g h u F G d adj sq hd hg hh]

end

end TruthMines.OddRotation
