module

public import TruthMines.KugaSatakeContractions.Metric

/-!
# Weight-two morphisms and rotation of the period frame

We express complex linearity on the period plane and preservation of its
orthogonal complement by the infinitesimal rotations. Changing the
oriented orthonormal basis preserves the Clifford volume.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {q : QuadraticForm ℝ U} {r : QuadraticForm ℝ Z}

namespace Frame

/-- Complex linearity on the oriented period plane, together with
preservation of the real subspace of type (1,1). -/
def Morphism (P : Frame q) (T : Frame r) (f : U →ₗ[ℝ] Z) : Prop :=
  (∃ a b : ℝ, f P.x = a • T.x + b • T.y ∧ f P.y = (-b) • T.x + a • T.y) ∧
    ∀ z, QuadraticMap.polar q P.x z = 0 → QuadraticMap.polar q P.y z = 0 →
      QuadraticMap.polar r T.x (f z) = 0 ∧ QuadraticMap.polar r T.y (f z) = 0

/-- The infinitesimal action of the Hodge circle on weight two. -/
def rotation (P : Frame q) : Module.End ℝ U :=
  (q.polarBilin P.y).smulRight P.x - (q.polarBilin P.x).smulRight P.y

theorem rotation_apply (P : Frame q) (z : U) :
    P.rotation z = QuadraticMap.polar q P.y z • P.x -
      QuadraticMap.polar q P.x z • P.y := rfl

theorem rotation_x (P : Frame q) : P.rotation P.x = (-2 : ℝ) • P.y := by
  rw [rotation_apply, P.swap, P.x_sq, zero_smul, zero_sub, neg_smul]

theorem rotation_y (P : Frame q) : P.rotation P.y = (2 : ℝ) • P.x := by
  rw [rotation_apply, P.y_sq, P.perp, zero_smul, sub_zero]

theorem rotation_skew (P : Frame q) (z w : U) :
    QuadraticMap.polar q (P.rotation z) w = -QuadraticMap.polar q z (P.rotation w) := by
  rw [QuadraticMap.polar_comm _ z, rotation_apply, rotation_apply,
    QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_left]
  simp only [QuadraticMap.polar_smul_left, smul_eq_mul]
  ring

theorem rotation_zero (P : Frame q) (z : U) :
    P.rotation z = 0 ↔ QuadraticMap.polar q P.x z = 0 ∧ QuadraticMap.polar q P.y z = 0 := by
  constructor
  · intro h
    have hx := P.rotation_skew P.y z
    have hy := P.rotation_skew P.x z
    rw [rotation_y, h, QuadraticMap.polar_smul_left, smul_eq_mul,
      QuadraticMap.polar_zero_right] at hx
    rw [rotation_x, h, QuadraticMap.polar_smul_left, smul_eq_mul,
      QuadraticMap.polar_zero_right] at hy
    constructor <;> linarith only [hx, hy]
  · rintro ⟨hx, hy⟩
    rw [rotation_apply, hx, hy, zero_smul, zero_smul, sub_self]

variable {P : Frame q} {T : Frame r} {f : U →ₗ[ℝ] Z}

theorem Morphism.coordinates (h : P.Morphism T f) {a b : ℝ}
    (hx : f P.x = a • T.x + b • T.y) (hy : f P.y = (-b) • T.x + a • T.y) (z : U) :
    QuadraticMap.polar r T.x (f z) =
        a * QuadraticMap.polar q P.x z - b * QuadraticMap.polar q P.y z ∧
    QuadraticMap.polar r T.y (f z) =
        b * QuadraticMap.polar q P.x z + a * QuadraticMap.polar q P.y z := by
  have he := h.2 _ (P.x_residual z) (P.y_residual z)
  simp only [residual, map_sub, map_smul, hx, hy, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, T.x_sq, T.y_sq,
    T.perp, T.swap, smul_eq_mul] at he
  exact ⟨by linear_combination he.1, by linear_combination he.2⟩

theorem Morphism.rotate (h : P.Morphism T f) (z : U) :
    f (P.rotation z) = T.rotation (f z) := by
  obtain ⟨a, b, hx, hy⟩ := h.1
  obtain ⟨ex, ey⟩ := h.coordinates hx hy z
  rw [rotation_apply, rotation_apply, ex, ey, map_sub, map_smul, map_smul, hx, hy]
  module

theorem morphism_of_rotation (h : ∀ z, f (P.rotation z) = T.rotation (f z)) :
    P.Morphism T f := by
  constructor
  · have hx := h P.x
    have hy := h P.y
    rw [rotation_x, map_smul, rotation_apply] at hx
    rw [rotation_y, map_smul] at hy
    let a := QuadraticMap.polar r T.x (f P.x) / 2
    let b := QuadraticMap.polar r T.y (f P.x) / 2
    have he : f P.y = (-b) • T.x + a • T.y := by
      rw [show f P.y = (-1 / 2 : ℝ) • ((-2 : ℝ) • f P.y) by module, hx]
      unfold a b
      module
    refine ⟨a, b, ?_, he⟩
    rw [show f P.x = (1 / 2 : ℝ) • ((2 : ℝ) • f P.x) by module, hy,
      he, map_add, map_smul, map_smul, rotation_x, rotation_y]
    module
  · intro z hx hy
    rw [← T.rotation_zero, ← h, (P.rotation_zero _).mpr ⟨hx, hy⟩, map_zero]

end Frame

end KS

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

end TruthMines.KugaSatakeContractions
