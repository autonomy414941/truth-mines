import TruthMines.CubicSurfaces.Plane
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases

/-! # Projective coordinates and homogeneous evaluation -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

abbrev Vec (R : Type) := Fin 4 → R
abbrev Point := Vec ℤ
abbrev Form := MvPolynomial (Fin 4) ℤ

def frame (x : Point) (R : Type) [Field R] : Vec R := fun i => x i / (x 3 : R)

def proj (x : Point) : Plane := ![frame x ℚ 0,frame x ℚ 1]

def Small (B : ℕ) (x : Point) := ∀ i, (x i).natAbs ≤ B

def part (F : Form) (i : Fin 4) (x : Point) : ℤ := eval x (pderiv i F)

lemma scale_eval {R σ : Type} [CommRing R] {F : MvPolynomial σ R} {n : ℕ}
    (h : F.IsHomogeneous n) (x : σ → R) (t : R) :
    eval (fun i => t * x i) F = t^n * eval x F := by
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [eval_monomial,eval_monomial,h.degree_eq_sum_deg_support hm,
    Finsupp.prod,Finsupp.prod,← prod_pow_eq_pow_sum]
  simp only [mul_pow, prod_mul_distrib]
  ring

lemma cast_scale {F : Form} {n : ℕ} (h : F.IsHomogeneous n) (x : Point)
    (R : Type) [Field R] :
    eval (frame x R) (MvPolynomial.map (Int.castRingHom R) F) =
      (x 3 : R)⁻¹^n * (eval x F : R) := by
  rw [show frame x R = fun i => (x 3 : R)⁻¹ * (x i : R)
    from funext fun _ => by rw [frame,div_eq_mul_inv,mul_comm]]
  rw [scale_eval (h.map _)]
  exact congrArg ((x 3 : R)⁻¹^n * ·) (map_eval (Int.castRingHom R) x F).symm

lemma eval_scale {F : Form} {n : ℕ} (h : F.IsHomogeneous n) (x : Point)
    (R : Type) [Field R] (hx : (x 3 : R) ≠ 0) :
    (eval x F : R) = (x 3 : R)^n * eval (frame x R) (MvPolynomial.map (Int.castRingHom R) F) := by
  rw [cast_scale h, inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero n hx),one_mul]

lemma frame_last (x : Point) (R : Type) [Field R] (hx : (x 3 : R) ≠ 0) :
    frame x R 3 = 1 := div_self hx

lemma euler (F : Form) (h : F.IsHomogeneous 3) (x : Point) (hx : eval x F = 0) :
    ∑ i, x i * part F i x = 0 := by
  simpa [part,hx] using congrArg (eval x) h.sum_X_mul_pderiv

end CubicSurfaces
