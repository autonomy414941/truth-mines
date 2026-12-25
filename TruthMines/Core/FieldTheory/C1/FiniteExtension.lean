/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.Basic
public import TruthMines.Core.Algebra.Polynomial.HomogeneousDeterminant
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite extensions of C1 fields

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
Lemma 6.2.4. Replace variables over a finite extension by the
coordinates of a basis and take the determinant of multiplication
by their homogeneous form. Its determinant is homogeneous of
degree the original degree times the extension degree. A nonzero
zero of this form over the base field gives a nonzero zero over
the extension.
-/

@[expose] public noncomputable section
open MvPolynomial
open TruthMines.Core.Algebra.Polynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v w z
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {κ : Type w} [Fintype κ] [DecidableEq κ] {ι : Type z}

/-- The actual left regular multiplication matrix of a field
element in a specified basis of the field extension. -/
private def multiplicationMatrix (b : Module.Basis κ K L) :
    L →ₐ[K] Matrix κ κ K :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K L)

/-- The polynomial matrix of the left regular representation,
with the genuine multiplication matrices of the coefficients. -/
private def polynomialMultiplicationMatrix (b : Module.Basis κ K L) (q : MvPolynomial ι L) :
    Matrix κ κ (MvPolynomial ι K) :=
  fun i j => ∑ m ∈ q.support, monomial m (multiplicationMatrix b (q.coeff m) i j)

private theorem polynomialMultiplicationMatrix_homogeneous
    (b : Module.Basis κ K L) {q : MvPolynomial ι L} {d : ℕ} (hq : q.IsHomogeneous d) :
    ∀ i j, ((polynomialMultiplicationMatrix b q) i j).IsHomogeneous d := by
  intro i j
  apply IsHomogeneous.sum
  intro m hm
  have hh := hq (mem_support_iff.mp hm)
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]
  exact hh

private theorem polynomialMultiplicationMatrix_eval (b : Module.Basis κ K L)
    (q : MvPolynomial ι L) (x : ι → K) :
    (MvPolynomial.eval x).mapMatrix (polynomialMultiplicationMatrix b q) =
      multiplicationMatrix b (MvPolynomial.eval (algebraMap K L ∘ x) q) := by
  have he : MvPolynomial.eval (algebraMap K L ∘ x) q =
      ∑ m ∈ q.support,(∏ i ∈ m.support,x i^m i) • q.coeff m := by
    rw [← MvPolynomial.eval₂_id,MvPolynomial.eval₂_eq]
    apply Finset.sum_congr rfl
    intro m _
    simp [Algebra.smul_def,map_prod,map_pow,mul_comm]
  rw [he,map_sum]
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,polynomialMultiplicationMatrix,
    map_sum,MvPolynomial.eval_monomial,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul]
  simp only [Finsupp.prod,mul_comm]

/-- The determinant polynomial of the multiplication matrix has
the expected degree and its zero locus is exactly the vanishing
of the evaluated field-extension form. -/
private theorem finiteExtensionNormForm (b : Module.Basis κ K L) {q : MvPolynomial ι L}
    {d : ℕ} (hq : q.IsHomogeneous d) :
    ∃ p : MvPolynomial ι K, p.IsHomogeneous (Fintype.card κ * d) ∧
      ∀ x : ι → K, MvPolynomial.eval x p = 0 →
        MvPolynomial.eval (algebraMap K L ∘ x) q = 0 := by
  refine ⟨(polynomialMultiplicationMatrix b q).det,
    determinant_isHomogeneous _ (polynomialMultiplicationMatrix_homogeneous b hq),?_⟩
  intro x hx
  rw [RingHom.map_det] at hx
  change ((MvPolynomial.eval x).mapMatrix (polynomialMultiplicationMatrix b q)).det = 0 at hx
  rw [polynomialMultiplicationMatrix_eval] at hx
  by_contra hne
  have hu : IsUnit (multiplicationMatrix b (MvPolynomial.eval (algebraMap K L ∘ x) q)) :=
    (isUnit_iff_ne_zero.mpr hne).map (multiplicationMatrix b).toMonoidHom
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hx

/-- C1 is preserved under every finite field extension, including
inseparable extensions. -/
theorem IsC1Field.finiteExtension (h : IsC1Field K) [FiniteDimensional K L] : IsC1Field L := by
  classical
  intro n d hd hlt f hf
  let m := Module.finrank K L
  let b : Module.Basis (Fin m) K L := Module.finBasis K L
  let V := Fin n × Fin m
  let y (i : Fin n) : MvPolynomial V L := ∑ j : Fin m, C (b j) * X (i,j)
  let q := MvPolynomial.bind₁ y f
  have hym (i : Fin n) : (y i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    exact isHomogeneous_C_mul_X _ _
  have hq : q.IsHomogeneous d := by
    simpa only [one_mul,MvPolynomial.aeval_eq_bind₁] using hf.aeval y hym
  obtain ⟨p,hp,hpzero⟩ := finiteExtensionNormForm b hq
  have hm : 0 < m := Module.finrank_pos
  have hlt' : Fintype.card (Fin m)*d < Fintype.card V := by
    simp only [V,Fintype.card_fin,Fintype.card_prod]
    rw [mul_comm n m]
    exact Nat.mul_lt_mul_of_pos_left hlt hm
  obtain ⟨x,hx,hxp⟩ := h.exists_zero (Nat.mul_pos (by simpa using hm) hd) hlt' p hp
  have hqzero := hpzero x hxp
  let z (i : Fin n) : L := b.equivFun.symm (fun j => x (i,j))
  have hy (i : Fin n) : MvPolynomial.eval (algebraMap K L ∘ x) (y i) = z i := by
    simp [y,z,Module.Basis.equivFun_symm_apply,Algebra.smul_def,mul_comm]
  refine ⟨z,?_ ,?_⟩
  · intro hz
    apply hx
    funext p
    have he := congrArg b.equivFun (congrFun hz p.1)
    change b.equivFun (b.equivFun.symm (fun j => x (p.1,j))) = b.equivFun 0 at he
    rw [LinearEquiv.apply_symm_apply,map_zero] at he
    exact congrFun he p.2
  · change MvPolynomial.eval (algebraMap K L ∘ x) (MvPolynomial.bind₁ y f) = 0 at hqzero
    rw [← MvPolynomial.eval₂_id] at hqzero
    change MvPolynomial.eval₂Hom (RingHom.id L) (algebraMap K L ∘ x)
      (MvPolynomial.bind₁ y f) = 0 at hqzero
    rw [MvPolynomial.eval₂Hom_bind₁] at hqzero
    change MvPolynomial.eval (fun i => MvPolynomial.eval (algebraMap K L ∘ x) (y i)) f = 0 at hqzero
    simpa only [hy] using hqzero

end TruthMines.Core.FieldTheory.C1
