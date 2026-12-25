/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.ReducedNorm
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous polynomial form of the reduced norm

The determinant of the generic linear combination of the genuine
splitting matrices is homogeneous of the matrix degree. Its
coefficients descend by uniform Galois inner conjugacy, separately
from the evaluation map (also over finite base fields).
-/

@[expose] public noncomputable section
open scoped TensorProduct
open TensorProduct MvPolynomial

namespace TruthMines.Core.Algebra.CentralSimple

universe u v w
variable {K E : Type u} [Field K] [Field E] [Algebra K E]
variable {A : Type v} [Ring A] [Algebra K A] {n : ℕ}
variable {ι : Type w} [Fintype ι]

/-- The generic splitting matrix of a linear combination of the
specified actual algebra elements with polynomial coordinates. -/
def splitNormMatrix (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (b : ι → A) :
    Matrix (Fin n) (Fin n) (MvPolynomial ι E) :=
  ∑ i, (X (R:=E) i) • (splitMatrixHom e (b i)).map (C (σ:=ι) (R:=E))

/-- The actual matrix entries are homogeneous linear forms. -/
theorem splitNormMatrix_entry_homogeneous
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (b : ι → A) (i j : Fin n) :
    ((splitNormMatrix e b) i j).IsHomogeneous 1 := by
  rw [splitNormMatrix,Matrix.sum_apply]
  apply IsHomogeneous.sum
  intro t _
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  simpa only [mul_comm] using
    (isHomogeneous_C_mul_X (splitMatrixHom e (b t) i j) t)

/-- The generic determinant is homogeneous of the genuine matrix
degree. -/
theorem splitNormMatrix_det_homogeneous
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (b : ι → A) :
    (splitNormMatrix e b).det.IsHomogeneous n := by
  classical
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro s _
  have h : (∏ i : Fin n, splitNormMatrix e b (s i) i).IsHomogeneous n := by
    simpa using IsHomogeneous.prod Finset.univ
      (fun i : Fin n => splitNormMatrix e b (s i) i) (fun _ => 1)
      (fun i _ => splitNormMatrix_entry_homogeneous e b (s i) i)
  have hs : (↑(↑(Equiv.Perm.sign s) : ℤ) : MvPolynomial ι E).IsHomogeneous 0 := by
    simpa only [map_intCast] using
      (isHomogeneous_C (σ:=ι) ((↑(Equiv.Perm.sign s) : ℤ) : E))
  simpa only [zero_add] using hs.mul h

/-- Galois descends the generic determinant coefficientwise,
using a single genuine conjugator for all coordinates. -/
theorem splitNormMatrix_det_map [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (b : ι → A) (g : E ≃ₐ[K] E) :
    MvPolynomial.map g.toRingHom (splitNormMatrix e b).det = (splitNormMatrix e b).det := by
  obtain ⟨U,hU⟩ := splitMatrixHom_exists_galois_conjugator e g
  let Cmat : Matrix (Fin n) (Fin n) E →+* Matrix (Fin n) (Fin n) (MvPolynomial ι E) :=
    (MvPolynomial.C (σ:=ι) (R:=E)).mapMatrix
  let V := Units.map Cmat.toMonoidHom U
  have hterm (i : ι) :
      (MvPolynomial.map g.toRingHom).mapMatrix
          ((X (R:=E) i) • (splitMatrixHom e (b i)).map (C (σ:=ι) (R:=E))) =
      (X (R:=E) i) • Cmat ((splitMatrixHom e (b i)).map g) := by
    ext j k
    simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Cmat]
  rw [RingHom.map_det]
  change ((MvPolynomial.map g.toRingHom).mapMatrix (splitNormMatrix e b)).det = _
  have h : (MvPolynomial.map g.toRingHom).mapMatrix (splitNormMatrix e b) =
      (V : Matrix (Fin n) (Fin n) (MvPolynomial ι E)) * splitNormMatrix e b *
        (↑V⁻¹ : Matrix (Fin n) (Fin n) (MvPolynomial ι E)) := by
    unfold splitNormMatrix
    rw [map_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hterm,hU,map_mul,map_mul,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [h]
  exact Matrix.det_units_conj V _

/-- Evaluation of the generic matrix gives the actual splitting
matrix of the corresponding linear combination. -/
theorem splitNormMatrix_eval (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (b : ι → A) (c : ι → K) :
    (MvPolynomial.eval (algebraMap K E ∘ c)).mapMatrix (splitNormMatrix e b) =
      splitMatrixHom e (∑ i, c i • b i) := by
  rw [splitNormMatrix,map_sum,map_sum]
  ext j k
  simp only [Matrix.sum_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,Function.comp_apply,map_smul]
  simp [Algebra.smul_def]

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- The reduced norm is represented, in the coordinates of any
finite family (in particular every basis), by a genuine homogeneous
polynomial of the degree of the central simple algebra.

This is coefficientwise descent of the determinant itself and does
not identify polynomials by evaluation over the ground field. -/
theorem exists_homogeneous_reducedNormForm (b : ι → A) :
    ∃ p : MvPolynomial ι K, p.IsHomogeneous (centralSimpleDegree K A) ∧
      ∀ c : ι → K, p.eval c = reducedNorm (∑ i, c i • b i) := by
  classical
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : FiniteDimensional K E := hE
  let : IsGalois K E := hG
  let : NeZero n := ⟨hn⟩
  have hex : (splitNormMatrix e b).det ∈ Set.range (MvPolynomial.map (algebraMap K E)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨m,hm,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hz
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).2
    intro g
    have hh := congrArg (fun p : MvPolynomial ι E => p.coeff m) (splitNormMatrix_det_map e b g)
    change (MvPolynomial.map g.toRingHom (splitNormMatrix e b).det).coeff m = _ at hh
    rw [MvPolynomial.coeff_map] at hh
    exact hh
  obtain ⟨p,hp⟩ := hex
  refine ⟨p,?_,?_⟩
  · rw [centralSimpleDegree_eq_of_split e]
    intro m hm
    have h := splitNormMatrix_det_homogeneous e b
    rw [← hp] at h
    apply h
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).2 hm
  · intro c
    apply (algebraMap K E).injective
    rw [MvPolynomial.map_eval,hp,RingHom.map_det, reducedNorm_map e]
    change ((MvPolynomial.eval (algebraMap K E ∘ c)).mapMatrix (splitNormMatrix e b)).det = _
    rw [splitNormMatrix_eval]

end TruthMines.Core.Algebra.CentralSimple
