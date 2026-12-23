module

public import TruthMines.OddTrace.Cover
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Relative two-forms on the common cover

Work in the exterior algebra of actual Kähler differentials. Rotation
of the cover is over the constants. The coefficients of its pullback
therefore involve the rotation through just the two characters of
exponents two and three.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover KaehlerDifferential

variable {k : Type*} [Field k] [CharZero k] {g σ r : k}

abbrev Forms (k : Type*) [Field k] [CharZero k] :=
  ExteriorAlgebra k Ω[k⁄ℚ]

def wedge (x s : k) : Forms k :=
  ExteriorAlgebra.ι k (D ℚ k x) * ExteriorAlgebra.ι k (D ℚ k s)

/-- The double-plane form evaluated at a field point over the parameter s. -/
def twoForm (s : k) (a : Surface g σ) : Forms k :=
  a.y⁻¹ • wedge a.x s

theorem twoForm_reverse (s : k) (x : Surface g σ) :
    twoForm s x.reverse = -twoForm s x := by
  simp [twoForm,Surface.reverse]

theorem wedge_coord (z s : k) :
    wedge (coord z) s = (1 - z⁻¹ ^ 2) • wedge z s := by
  have he : D ℚ k (coord z) = (1 - z⁻¹ ^ 2) • D ℚ k z := by
    rw [coord,map_add,Derivation.leibniz_inv,sub_smul,one_smul,neg_smul,sub_eq_add_neg]
  rw [wedge,wedge,he,map_smul,smul_mul_assoc]

theorem projection_form (hs : σ^2 = 1) (s : k) (a : Cover g) :
    twoForm s (project hs a) = (a.z*(a.z-σ)/a.w) • wedge a.z s := by
  change (ordinate σ a.z a.w)⁻¹ • wedge (coord a.z) s = _
  rw [wedge_coord,smul_smul]
  congr 1
  unfold ordinate
  field_simp [a.nz,a.nonzero,plus_ne a.unramified hs]
  grind

theorem root_constant (hr : r^5 = 1) : D ℚ k r = 0 := by
  have he := congrArg (D ℚ k) hr
  rw [Derivation.leibniz_pow,Derivation.map_one_eq_zero] at he
  have h' : (5 : k) • (r^(5-1 : ℕ) • D ℚ k r) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k] at he
    push_cast at he
    exact he
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h').resolve_left (by norm_num))).resolve_left
    (pow_ne_zero _ (fifth_ne hr))

theorem turn_form (hs : σ^2 = 1) (hr : r^5 = 1) (s : k) (a : Cover g) :
    twoForm s (project hs (turn hr a)) =
      ((r^3*a.z^2 - σ*r^2*a.z)/a.w) • wedge a.z s := by
  have he : D ℚ k (r*a.z) = r • D ℚ k a.z := by
    rw [Derivation.leibniz,root_constant hr,smul_zero,add_zero]
  rw [projection_form]
  change (r*a.z*(r*a.z-σ)/a.w) • wedge (r*a.z) s = _
  rw [wedge,wedge,he,map_smul,smul_mul_assoc,smul_smul]
  congr 1
  ring

end Twist

end

end TruthMines.OddTrace
