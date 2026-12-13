import TruthMines.CubicSurfaces.Forms

/-! # Specialization to the affine projection -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

def ax (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩

def planeImage (x : Point) (R : Type) [Field R] : Fin 2 → R :=
  fun i => frame x R (ax i)

lemma planeImage_rat (x : Point) : planeImage x ℚ = proj x := by
  ext i
  fin_cases i <;> rfl

variable {R : Type} [Field R]

def slice (z : R) : Form →+* MvPolynomial (Fin 2) R :=
  eval₂Hom (C.comp (Int.castRingHom R)) ![X 0,X 1,C z,1]

@[simp] lemma slice_X (z : R) (i : Fin 4) :
    slice z (X i) = ![X 0,X 1,C z,1] i := by
  simp [slice]

@[simp] lemma slice_C (z : R) (r : ℤ) :
    slice z (C r) = C (r : R) := by
  simp [slice]

lemma deriv_slice (z : R) (i : Fin 2) (F : Form) :
    pderiv i (slice z F) = slice z (pderiv (ax i) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    have he : pderiv i (slice z (X j)) = slice z (pderiv (ax i) (X j)) := by
      fin_cases i <;> fin_cases j <;> simp [ax, pderiv_X]
    rw [map_mul,pderiv_mul,hp,he,pderiv_mul]
    simp only [map_add,map_mul]

lemma slice_value (x : Point) (F : Form) (hw : (x 3 : R) ≠ 0) :
    eval (planeImage x R) (slice (frame x R 2) F) =
      eval (frame x R) (MvPolynomial.map (Int.castRingHom R) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    fin_cases j <;> simp [planeImage,ax,frame_last x R hw]

lemma derivative_value (x : Point) (F : Form) {n : ℕ} (h : F.IsHomogeneous n)
    (hw : (x 3 : R) ≠ 0) (i : Fin 2) :
    (part F (ax i) x : R) = (x 3 : R)^(n-1) *
      eval (planeImage x R) (pderiv i (slice (frame x R 2) F)) := by
  rw [deriv_slice, slice_value _ _ hw]
  exact eval_scale h.pderiv x R hw

lemma degree_two (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ k => k) = m 0 + m 1 := by
  change Finsupp.degree m = _
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]

lemma monomial_two (m : Fin 2 →₀ ℕ) (r : R) :
    monomial m r = C r * (X 0 ^ m 0 * X 1 ^ m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]

end CubicSurfaces
