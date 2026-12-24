module

public import TruthMines.QuinticMass.Slots
public import TruthMines.QuinticMass.Recurrence

/-!
# Independent invariance under the two even rotation characters
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- Invariance on the real part of an alternating four-form. -/
def Fixed (w : Cov V) (T : V →ₗ[ℝ] V) : Prop :=
  ∀ x y z t, val4 w (T x) (T y) (T z) (T t) = val4 w x y z t

variable {w : Cov V} {T : V →ₗ[ℝ] V} {a b : ℝ} {x y z t : V}

/-- On the two-by-two summand the two recurrences have only their
constant part in common. No fifth roots of unity need to be chosen. -/
theorem Fixed.pair (hw : Fixed w T) (d : a ^ 2 ≠ b ^ 2)
    (hx : Rotation T a x) (hy : Rotation T a y)
    (hz : Rotation T b z) (ht : Rotation T b t) :
    val4 w (T x) (T y) z t = val4 w x y z t := by
  have p := two_slots (slots w (T z) (T t)) hx hy
  have q := two_slots (slots w (T (T (T x))) (T (T (T y)))) hz.step ht.step
  simp only [slots_apply, hw _ _ _ _] at p
  simp only [slots_apply] at q
  rw [val4_pairs w (T (T (T x))) (T (T (T y))) _ _,
    val4_pairs w (T (T (T x))) (T (T (T y))) _ _,
    val4_pairs w (T (T (T x))) (T (T (T y))) _ _,
    val4_pairs w (T (T (T x))) (T (T (T y))) _ _] at q
  simp only [hw _ _ _ _] at q
  exact separate d p q

theorem Fixed.other (hw : Fixed w T) (d : a ^ 2 ≠ b ^ 2)
    (hx : Rotation T a x) (hy : Rotation T a y)
    (hz : Rotation T b z) (ht : Rotation T b t) :
    val4 w x y (T z) (T t) = val4 w x y z t := by
  rw [← hw.pair d hx hy hz.step ht.step, hw _ _ _ _]

/-- Distinct real characters cannot pair when the other two inputs
already form an invariant alternating pair. -/
theorem orthogonal (f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ u v, f (T u) (T v) = f u v)
    (d : a ≠ b) (hx : Rotation T a x) (hy : Rotation T b y) :
    f x y = 0 := by
  have p := h (T x) y
  have q := h x (T y)
  rw [show T (T x) = a • T x - x from hx] at p
  rw [show T (T y) = b • T y - y from hy] at q
  simp only [map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    h _ _] at p q
  have r : (a-b) * f x y = 0 := by linear_combination p - q
  exact (mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr d)

end

end TruthMines.QuinticMass
