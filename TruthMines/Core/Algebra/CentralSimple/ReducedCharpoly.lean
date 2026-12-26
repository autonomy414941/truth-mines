/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SplitMatrixBaseChange
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Data.Nat.Sqrt

/-!
# Reduced characteristic polynomials

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
§2.6. The genuine characteristic polynomial in a finite Galois
splitting matrix model descends coefficientwise. Comparison over
the algebraic closure of any other splitting field proves complete
independence of the field and of the splitting isomorphism.
-/

@[expose] public noncomputable section

open scoped TensorProduct Polynomial
open TensorProduct IntermediateField

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
variable [FiniteDimensional K A]

/-- The degree is the square root of the actual dimension. -/
def centralSimpleDegree (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] : ℕ :=
  Nat.sqrt (Module.finrank K A)

/-- The degree equals the actual size of any split matrix model. -/
theorem centralSimpleDegree_eq_of_split {E : Type u} [Field E] [Algebra K E]
    {n : ℕ} (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    centralSimpleDegree K A = n := by
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at h
  rw [centralSimpleDegree,h, Nat.sqrt_eq]

omit [FiniteDimensional K A] in
/-- The splitting polynomial over a genuine finite Galois
splitting field comes from the original field. -/
theorem exists_splitCharpoly_preimage {E : Type u} [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] {n : ℕ} [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    ∃ p : K[X], p.map (algebraMap K E) = (splitMatrixHom e a).charpoly := by
  have h : (splitMatrixHom e a).charpoly ∈ Polynomial.lifts (algebraMap K E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).2
    intro g
    have he := congrArg (fun p : E[X] => p.coeff i) (splitMatrixHom_charpoly_map e g a)
    change (((splitMatrixHom e a).charpoly).map g.toRingHom).coeff i = _ at he
    rw [Polynomial.coeff_map] at he
    exact he
  exact h

variable [Algebra.IsCentral K A] [IsSimpleRing A]

/-- The actual splitting degree is positive. -/
theorem centralSimpleDegree_pos : 0 < centralSimpleDegree K A := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  rw [centralSimpleDegree_eq_of_split e]
  exact Nat.pos_of_ne_zero hn

/-- A polynomial is the reduced characteristic polynomial if it
becomes the characteristic polynomial in every actual splitting
matrix model. No split-specific choice is part of the predicate. -/
def IsReducedCharpoly (a : A) (p : K[X]) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] (n : ℕ) (_ : NeZero n)
    (e : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F),
    p.map (algebraMap K F) = (splitMatrixHom e a).charpoly

/-- The complete existence and uniqueness of the descended
polynomial, with equality over arbitrary (even transcendental)
splitting fields. -/
theorem existsUnique_reducedCharpoly (a : A) : ∃! p : K[X], IsReducedCharpoly a p := by
  classical
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : FiniteDimensional K E := hE
  let : IsGalois K E := hG
  let : NeZero n := ⟨hn⟩
  obtain ⟨p,hp⟩ := exists_splitCharpoly_preimage e a
  refine ⟨p,?_,?_⟩
  · intro F hF hAlg m hm f
    let : Field F := hF
    let : Algebra K F := hAlg
    let : NeZero m := hm
    have heq : n = m := (centralSimpleDegree_eq_of_split e).symm.trans
      (centralSimpleDegree_eq_of_split f)
    subst m
    let Ω := AlgebraicClosure F
    let emb : E →ₐ[K] Ω := IsAlgClosed.lift
    let : Algebra E Ω := emb.toRingHom.toAlgebra
    let : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq fun k => (emb.commutes k).symm
    apply Polynomial.map_injective (algebraMap F Ω) (FaithfulSMul.algebraMap_injective F Ω)
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq K F Ω]
    calc
      p.map (algebraMap K Ω) = (p.map (algebraMap K E)).map (algebraMap E Ω) := by
        rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq K E Ω]
      _ = ((splitMatrixHom e a).charpoly).map (algebraMap E Ω) := by rw [hp]
      _ = (splitMatrixHom (extendSplitting (N:=Ω) e) a).charpoly :=
        (extendSplitting_charpoly e a).symm
      _ = (splitMatrixHom (extendSplitting (N:=Ω) f) a).charpoly :=
        splitMatrixHom_charpoly_eq _ _ a
      _ = _ := extendSplitting_charpoly f a
  · intro q hq
    apply Polynomial.map_injective (algebraMap K E) (FaithfulSMul.algebraMap_injective K E)
    rw [hq E n inferInstance e,hp]

/-- The canonical reduced characteristic polynomial of an actual
central simple algebra element. -/
def reducedCharpoly (a : A) : K[X] :=
  Classical.choose (existsUnique_reducedCharpoly a)

theorem reducedCharpoly_spec (a : A) : IsReducedCharpoly (K:=K) a (reducedCharpoly (K:=K) a) :=
  (Classical.choose_spec (existsUnique_reducedCharpoly a)).1

theorem reducedCharpoly_map {E : Type u} [Field E] [Algebra K E] {n : ℕ} [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    (reducedCharpoly a).map (algebraMap K E) = (splitMatrixHom e a).charpoly :=
  reducedCharpoly_spec a E n inferInstance e

theorem reducedCharpoly_monic (a : A) : (reducedCharpoly (K:=K) a).Monic := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  apply Polynomial.monic_map_iff (f := algebraMap K E).mp
  rw [reducedCharpoly_map e]
  exact Matrix.charpoly_monic _

theorem reducedCharpoly_natDegree (a : A) :
    (reducedCharpoly (K:=K) a).natDegree = centralSimpleDegree K A := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  rw [← Polynomial.natDegree_map (f := algebraMap K E),reducedCharpoly_map e,
    Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,centralSimpleDegree_eq_of_split e]

end TruthMines.Core.Algebra.CentralSimple
