module

public import TruthMines.OddRamifiedKugaSatake.Rotation

/-!
# Changing the oriented orthonormal basis

A rotation of the basis leaves the Kuga–Satake volume unchanged.
The Hodge index condition is also invariant under transport by an
isometry, including when the two real vector spaces differ.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {q : QuadraticForm ℝ U} {r : QuadraticForm ℝ Z}

namespace Frame


def turn (P : Frame q) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Frame q where
  x := a • P.x + b • P.y
  y := (-b) • P.x + a • P.y
  first := (P.plane_value (a, b)).trans h
  second := (P.plane_value (-b, a)).trans (by change (-b)^2 + a^2 = 1; rw [neg_sq, add_comm, h])
  perp := by
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      smul_eq_mul, P.x_sq, P.perp, P.swap, P.y_sq]
    ring

theorem turn_volume (P : Frame q) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (P.turn a b h).volume = P.volume := by
  change (even.ι q).bilin (a • P.x + b • P.y) ((-b) • P.x + a • P.y) = P.volume
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    EvenHom.contract, P.first, P.second, map_one, P.anticommuting]
  rw [show (even.ι q).bilin P.x P.y = P.volume from rfl]
  calc
    _ = (a ^ 2 + b ^ 2) • P.volume := by module
    _ = P.volume := by rw [h, one_smul]

theorem turn_perp (P : Frame q) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (z : U)
    (hx : QuadraticMap.polar q P.x z = 0) (hy : QuadraticMap.polar q P.y z = 0) :
    QuadraticMap.polar q (P.turn a b h).x z = 0 ∧
    QuadraticMap.polar q (P.turn a b h).y z = 0 := by
  simp [turn, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hx, hy]

theorem push_polar (g : q.IsometryEquiv r) (x : U) (z : Z) :
    QuadraticMap.polar r (g x) z = QuadraticMap.polar q x (g.symm z) := by
  rw [QuadraticMap.polar, QuadraticMap.polar, ← g.map_app (x + g.symm z), map_add g,
    g.apply_symm_apply, g.map_app, ← g.map_app (g.symm z), g.apply_symm_apply]

theorem push_index {P : Frame q} (h : P.NegativeComplement)
    (g : q.IsometryEquiv r) : (P.push g).NegativeComplement := by
  intro z hz hx hy
  have hn : g.symm z ≠ 0 := by
    intro he
    apply hz
    rw [← g.apply_symm_apply z, he, map_zero]
  rw [← g.apply_symm_apply z, g.map_app]
  exact h _ hn ((push_polar g P.x z).symm.trans hx) ((push_polar g P.y z).symm.trans hy)

theorem turn_index {P : Frame q} (hp : P.NegativeComplement)
    {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : (P.turn a b h).NegativeComplement := by
  intro z hz hx hy
  simp only [turn, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, smul_eq_mul] at hx hy
  apply hp z hz
  · linear_combination a * hx - b * hy - QuadraticMap.polar q P.x z * h
  · linear_combination b * hx + a * hy - QuadraticMap.polar q P.y z * h
end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
