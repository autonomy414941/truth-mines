module

public import TruthMines.Results.OptimalMatrixOrbitDimension.HermitianDirections
public import Mathlib.Analysis.Matrix.Hermitian

/-! # Isometric real coordinates on self-adjoint matrices over either field -/

@[expose] public section

open WithLp
open scoped Matrix Matrix.Norms.Frobenius BigOperators InnerProductSpace
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {J : Type*} [Fintype J]

def orientedEntry (n : ℕ) : (Fin n ⊕ (Upper n ⊕ Upper n)) ≃ (Fin n × Fin n) where
  toFun := Sum.elim (fun i => (i,i)) (Sum.elim Subtype.val (fun p => (p.val.2,p.val.1)))
  invFun := fun p =>
    if h : p.1 < p.2 then Sum.inr (Sum.inl ⟨p,h⟩)
    else if hh : p.2 < p.1 then Sum.inr (Sum.inr ⟨p.swap,hh⟩)
    else Sum.inl p.1
  left_inv := by
    rintro (i|(p|p))
    · simp
    · simp [p.property]
    · simp [p.property,p.property.not_gt]
  right_inv := by
    rintro ⟨i,j⟩; dsimp; split_ifs with h h' <;> simp_all
    omega

abbrev HermitianIndex (n : ℕ) (J : Type*) := Fin n ⊕ (Upper n × J)

noncomputable def hermitianCoordinates (b : OrthonormalBasis J ℝ 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    EuclideanSpace ℝ (HermitianIndex n J) :=
  toLp 2 (Sum.elim (fun i => RCLike.re (A i i))
    (fun ⟨p,k⟩ => Real.sqrt 2*(b.repr (A p.val.1 p.val.2)) k))

theorem hermitianCoordinates_sub (b : OrthonormalBasis J ℝ 𝕜)
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianCoordinates b A-hermitianCoordinates b B=hermitianCoordinates b (A-B) := by
  ext i; cases i with
  | inl i => simp [hermitianCoordinates]
  | inr j => obtain ⟨p,k⟩ := j; simp [hermitianCoordinates,mul_sub]

theorem hermitianCoordinates_norm (b : OrthonormalBasis J ℝ 𝕜)
    (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsHermitian) :
    ‖hermitianCoordinates b A‖=‖A‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hdiag (i : Fin n) : RCLike.re (A i i)^2=‖A i i‖^2 := by
    have h := hA.apply i i
    have h' : ((RCLike.re (A i i):ℝ):𝕜)=A i i :=
      RCLike.conj_eq_iff_re.mp h
    calc
      _ = ‖((RCLike.re (A i i):ℝ):𝕜)‖^2 := by rw [RCLike.norm_ofReal,sq_abs]
      _ = _ := by rw [h']
  have hoff (p : Upper n) : ‖A p.val.2 p.val.1‖=‖A p.val.1 p.val.2‖ := by
    simpa using congrArg norm (hA.apply p.val.1 p.val.2)
  have hcoord (a : 𝕜) : ∑ j, ‖Real.sqrt 2*b.repr a j‖^2=2*‖a‖^2 := by
    have hsq : ‖Real.sqrt 2‖^2=2 := by rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
    simp only [norm_mul,mul_pow,hsq,←Finset.mul_sum]
    rw [←PiLp.norm_sq_eq_of_L2, b.repr.norm_map]
  have h1 := (orientedEntry n).sum_comp (fun q => ‖A q.1 q.2‖^2)
  simp only [Fintype.sum_sum_type,orientedEntry,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,hoff] at h1
  rw [rowFrobenius_sq]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  simp only [hermitianCoordinates,PiLp.toLp_apply,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Real.norm_eq_abs,sq_abs,hdiag,Fintype.sum_prod_type]
  have h2 (p : Upper n) :
      ∑ j, (Real.sqrt 2*b.repr (A p.val.1 p.val.2) j)^2 = 2*‖A p.val.1 p.val.2‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using hcoord (A p.val.1 p.val.2)
  simp only [h2,←Finset.mul_sum]
  rw [Fintype.sum_prod_type] at h1
  simpa [two_mul,add_assoc] using h1

end TruthMines.Results.OptimalMatrixOrbitDimension
