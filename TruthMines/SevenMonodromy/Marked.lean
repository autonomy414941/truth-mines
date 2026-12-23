module

public import TruthMines.SevenMonodromy.Lift
public import TruthMines.SevenMonodromy.Cones
public import TruthMines.SevenMonodromy.Span

/-!
# Periods on the marked lattice

Extending an integral marking to the complex numbers preserves both
period pairings. A root which stays algebraic along the period curve
is orthogonal to the whole moving summand.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Marked

open scoped ComplexConjugate

variable {m n k : ℕ}

def cast (B : Rect m n) : Matrix (Fin m) (Fin n) ℂ := B.map (Int.castRingHom ℂ)

theorem cast_apply (B : Rect m n) (i : Fin m) (j : Fin n) : cast B i j = (B i j : ℂ) := rfl

theorem cast_mul (A : Rect m n) (B : Rect n k) : cast (A * B) = cast A * cast B :=
  Matrix.map_mul

theorem cast_transpose (B : Rect m n) : cast Bᵀ = (cast B)ᵀ := rfl

theorem conj_mul (B : Rect m n) (x : Fin n → ℂ) :
    (fun i => conj ((cast B *ᵥ x) i)) = cast B *ᵥ (fun i => conj (x i)) := by
  funext i
  simp [mulVec, dotProduct, cast_apply]

theorem apply_gram (B : Rect m n) (G : Sq m) (x y : Fin n → ℂ) :
    (cast B *ᵥ x) ⬝ᵥ cast G *ᵥ (cast B *ᵥ y) = x ⬝ᵥ cast (Bᵀ * G * B) *ᵥ y := by
  rw [dotProduct_mulVec, vecMul_mulVec, cast_mul, cast_mul, cast_transpose, ← mulVec_mulVec]
  exact (dotProduct_mulVec _ _ _).symm

def period (B : Rect 20 6) (z : ℂ) := cast B *ᵥ Period.line z

theorem positive {B : Rect 20 6} {q : Sq 6} (hg : Bᵀ * k3 * B = q)
    (z : ℂ) (h : Period.PositiveIsotropic q (Period.line z)) :
    period B z ⬝ᵥ cast k3 *ᵥ period B z = 0 ∧
      ∃ b : ℝ, 0 < b ∧ (fun i => conj (period B z i)) ⬝ᵥ cast k3 *ᵥ period B z = (b : ℂ) := by
  unfold period
  rw [conj_mul, apply_gram, apply_gram, hg]
  exact h

theorem equivariance {B : Rect 20 6} {a : Sq 20} {g : Sq 6}
    (h : LiftAt B g a) (z : ℂ) :
    cast a *ᵥ period B z = cast B *ᵥ (scalar ℂ g *ᵥ Period.line z) := by
  have he := congrArg cast h.agrees
  rw [cast_mul, cast_mul] at he
  unfold period
  rw [mulVec_mulVec, he, ← mulVec_mulVec]
  rfl

/-- For a flat integral vector, perpendicularity to infinitely many
periods implies perpendicularity to the rational marking. -/
theorem fixed_perpendicular (B : Rect 20 6) (v : Fin 20 → ℤ) {A : Set ℂ}
    (ha : A.Infinite)
    (h : ∀ z ∈ A, (fun i => (v i : ℂ)) ⬝ᵥ cast k3 *ᵥ period B z = 0) :
    v ᵥ* k3 ᵥ* B = 0 := by
  let w : Six := fun i => ((v ᵥ* k3 ᵥ* B) i : ℚ)
  have he : Period.complexify w = (fun i => (v i : ℂ)) ᵥ* cast k3 ᵥ* cast B := by
    funext i
    simp [w, Period.complexify, vecMul, dotProduct, cast_apply]
  have hw : w = 0 := by
    apply Period.rational_span ha
    intro z hz
    rw [he, ← dotProduct_mulVec, ← dotProduct_mulVec]
    exact h z hz
  funext i
  exact_mod_cast (show ((v ᵥ* k3 ᵥ* B) i : ℚ) = 0 from congrFun hw i)

end Marked

end

end TruthMines.SevenMonodromy
