-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RationalQuarticClasses4
public import TruthMines.Core.LinearAlgebra.Matrix.CyclicMatrixForm
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A genuine cyclic vector for every separable quartic matrix

Over an algebraic closure, distinct characteristic roots give four
linearly independent eigenvectors.  The existing scalar-extension
reflection of actual matrix conjugacy descends the result to the original
field, including finite residue fields. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.LinearAlgebra.CyclicModules
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem diagonal_conj_of_roots4 {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 4) F) (r : Fin 4 → F) (hr : Function.Injective r)
    (hroots : ∀ i, A.charpoly.IsRoot (r i)) :
    IsConj (Matrix.diagonal r) A := by
  let T : Module.End F (Fin 4 → F) := A.toLin'
  have hval (i : Fin 4) : Module.End.HasEigenvalue T (r i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly T _).mpr
    rw [show T.charpoly = A.charpoly from Matrix.charpoly_toLin' A]
    exact hroots i
  choose v hv using fun i => (hval i).exists_hasEigenvector
  have hli := T.eigenvectors_linearIndependent' r hr v hv
  let P : Matrix (Fin 4) (Fin 4) F := fun i j => v j i
  have hP : IsUnit P := Matrix.linearIndependent_col_iff_isUnit.mp hli
  obtain ⟨g,hg⟩ := hP
  refine ⟨g,?_⟩
  change g.val*Matrix.diagonal r = A*g.val
  rw [hg]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  have hh := congrFun (hv j).apply_eq_smul i
  change (A *ᵥ v j) i = r j*v j i at hh
  rw [Matrix.mulVec, dotProduct] at hh
  change v j i*r j = ∑ k, A i k*v j k
  rw [hh,mul_comm]

private theorem exists_distinctRootTuple4 {F : Type*} [Field F] [IsAlgClosed F]
    (A : Matrix (Fin 4) (Fin 4) F) (hA : A.charpoly.Separable) :
    ∃ r : Fin 4 → F, Function.Injective r ∧ ∀ i, A.charpoly.IsRoot (r i) := by
  let p := A.charpoly
  have hs : p.Splits := IsAlgClosed.splits p
  let S := p.roots.toFinset
  have hS : S.card = 4 := by
    rw [show S.card = p.roots.toFinset.card from rfl,Multiset.toFinset_card_of_nodup (nodup_roots hA),
      ← hs.natDegree_eq_card_roots]
    change A.charpoly.natDegree = 4
    simp [Matrix.charpoly_natDegree_eq_dim]
  let e : {x : F // x ∈ S} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hS)
  let r : Fin 4 → F := fun i => (e.symm i).val
  refine ⟨r,fun i j h => e.symm.injective (Subtype.ext h),?_⟩
  intro i
  apply (Polynomial.mem_roots (show p ≠ 0 from A.charpoly_monic.ne_zero)).mp
  exact Multiset.mem_toFinset.mp (e.symm i).property

/-- Equal separable characteristic polynomials give true matrix conjugacy
over the actual coefficient field (no infinitude assumption). -/
theorem isConj_of_charpoly_eq_separable4 {F : Type*} [Field F]
    (A B : Matrix (Fin 4) (Fin 4) F) (hA : A.charpoly.Separable) (hAB : A.charpoly = B.charpoly) :
    IsConj A B := by
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  let A' := A.map φ
  let B' := B.map φ
  let p := A'.charpoly
  have hp : p.Separable := by rw [show p = A.charpoly.map φ from Matrix.charpoly_map A φ]; exact hA.map
  have hpp : B'.charpoly = p := by
    rw [show B'.charpoly = B.charpoly.map φ from Matrix.charpoly_map B φ,
      show p = A.charpoly.map φ from Matrix.charpoly_map A φ,hAB]
  obtain ⟨r,hr,hroots⟩ := exists_distinctRootTuple4 A' hp
  exact (isConj_map_iff φ A B).mp
    ((diagonal_conj_of_roots4 A' r hr hroots).symm.trans
      (diagonal_conj_of_roots4 B' r hr (fun i => by rw [hpp]; exact hroots i)))

/-- The actual centralizer of a separable quartic has no nonzero nilpotent.
This holds over finite residue fields, by diagonalization after scalar
extension and faithfulness of matrix entry extension. -/
theorem commuting_nilpotent_eq_zero4 {F : Type*} [Field F]
    (A B : Matrix (Fin 4) (Fin 4) F) (hA : A.charpoly.Separable)
    (hAB : Commute A B) (hB : B^4 = 0) : B = 0 := by
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  let A' := A.map φ
  let B' := B.map φ
  have ha : A'.charpoly.Separable := by rw [show A'.charpoly = A.charpoly.map φ from Matrix.charpoly_map A φ]; exact hA.map
  have hab : Commute A' B' := hAB.map φ.mapMatrix
  have hb : B'^4 = 0 := by change (φ.mapMatrix B)^4 = 0; rw [← map_pow,hB,map_zero]
  obtain ⟨r,hr,hrp⟩ := exists_distinctRootTuple4 A' ha
  obtain ⟨g,hg⟩ := diagonal_conj_of_roots4 A' r hr hrp
  have h : g.val*Matrix.diagonal r = A'*g.val := hg
  let C := g.inv*B'*g.val
  have hdiag : Matrix.diagonal r = g.inv*A'*g.val := by
    calc
      _ = (g.inv*g.val)*Matrix.diagonal r := by rw [g.inv_val,Matrix.one_mul]
      _ = g.inv*(g.val*Matrix.diagonal r) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [h,← Matrix.mul_assoc]
  have hmul (X Y : Matrix (Fin 4) (Fin 4) E) :
      (g.inv*X*g.val)*(g.inv*Y*g.val) = g.inv*(X*Y)*g.val := by
    calc
      _ = g.inv*X*(g.val*g.inv)*Y*g.val := by noncomm_ring
      _ = _ := by rw [g.val_inv,Matrix.mul_one,Matrix.mul_assoc g.inv X Y]
  have hc : Commute (Matrix.diagonal r) C := by
    rw [hdiag]
    change (g.inv*A'*g.val)*(g.inv*B'*g.val) = (g.inv*B'*g.val)*(g.inv*A'*g.val)
    rw [hmul,hmul,hab.eq]
  have hC (i j : Fin 4) (hij : i ≠ j) : C i j = 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) E => M i j) hc.eq
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at h
    apply (mul_eq_zero.mp (show (r i-r j)*C i j = 0 by
      linear_combination h)).resolve_left
    exact sub_ne_zero.mpr (fun h => hij (hr h))
  have hdiagC : C = Matrix.diagonal (fun i => C i i) := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ h,hC i j h]
  have hpow (n : ℕ) : C^n = g.inv*B'^n*g.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih]
      change (g.inv*B'^n*g.val)*(g.inv*B'*g.val) = _
      rw [hmul,pow_succ]
  have hzero : C^4 = 0 := by rw [hpow,hb,Matrix.mul_zero,Matrix.zero_mul]
  have hz (i : Fin 4) : C i i = 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) E => M i i) hzero
    rw [hdiagC,Matrix.diagonal_pow,Matrix.diagonal_apply_eq] at h
    by_contra hn
    exact pow_ne_zero 4 hn (by simpa using h)
  have hc0 : C = 0 := by rw [hdiagC]; simp [hz]
  have hb0 : B' = 0 := by
    calc
      _ = (g.val*g.inv)*B'*(g.val*g.inv) := by simp
      _ = g.val*C*g.inv := by dsimp only [C]; noncomm_ring
      _ = _ := by rw [hc0,Matrix.mul_zero,Matrix.zero_mul]
  ext i j
  apply φ.injective
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) E => M i j) hb0
  simpa only [B',Matrix.map_apply,Matrix.zero_apply,map_zero] using hh

/-- Ordinary cyclic frame starting at an arbitrary vector. -/
def vectorKrylovFrame4 {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (v : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => ((A ^ j.val) *ᵥ v) i

theorem vectorKrylovFrame4_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin 4) (Fin 4) R) (v : Fin 4 → R) :
    (vectorKrylovFrame4 A v).map f =
      vectorKrylovFrame4 (A.map f) (fun i => f (v i)) := by
  ext i j
  change f (((A ^ j.val) *ᵥ v) i) = (((A.map f)^j.val) *ᵥ (fun i => f (v i))) i
  rw [← Matrix.map_pow]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]

theorem vectorKrylovFrame4_single_zero {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    vectorKrylovFrame4 A (Pi.single 0 1) = krylovFrame4 A := by
  ext i j
  change ((A^j.val) *ᵥ (Pi.single 0 1)) i = (A^j.val) i 0
  simp

/-- Separability of the actual characteristic polynomial yields a
genuine cyclic vector even over a finite field. -/
theorem exists_vectorKrylovFrame4_det_ne_zero {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 4) F) (hA : A.charpoly.Separable) :
    ∃ v : Fin 4 → F, (vectorKrylovFrame4 A v).det ≠ 0 := by
  let C := companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 A) A.det)
  have hC : A.charpoly = C.charpoly := by
    rw [matrix_charpoly_eq_steinberg4,show C.charpoly =
      steinbergCharPoly 4 (matrixQuarticCoeff4 A) A.det from quarticCompanion_charpoly4 _ _]
  obtain ⟨g,hg⟩ := (isConj_of_charpoly_eq_separable4 A C hA hC).symm
  have h : g.val*C = A*g.val := hg
  let v := g.val *ᵥ (Pi.single 0 1)
  refine ⟨v,?_⟩
  have hpow (j : ℕ) : A^j*g.val = g.val*C^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A,Matrix.mul_assoc,ih,← Matrix.mul_assoc,← h,Matrix.mul_assoc,pow_succ']
  have hV : vectorKrylovFrame4 A v = g.val*vectorKrylovFrame4 C (Pi.single 0 1) := by
    ext i j
    change ((A^j.val) *ᵥ (g.val *ᵥ (Pi.single 0 1))) i =
      (g.val *ᵥ ((C^j.val) *ᵥ (Pi.single 0 1))) i
    rw [Matrix.mulVec_mulVec,hpow,← Matrix.mulVec_mulVec]
  rw [hV,vectorKrylovFrame4_single_zero,krylovFrame4_companion,Matrix.mul_one]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

/-- The actual Cayley--Hamilton recurrence on the arbitrary cyclic frame. -/
theorem mul_vectorKrylovFrame4_companion {F : Type*} [CommRing F] [Nontrivial F]
    (A : Matrix (Fin 4) (Fin 4) F) (v : Fin 4 → F) :
    A * vectorKrylovFrame4 A v = vectorKrylovFrame4 A v *
      companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 A) A.det) := by
  let b := matrixQuarticCoeff4 A
  let c := A.det
  have hCH := Matrix.aeval_self_charpoly A
  rw [matrix_charpoly_eq_steinberg4,steinbergCharPoly4_eq] at hCH
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,Matrix.one_mul] at hCH
  have hleft (i j : Fin 4) : (A * vectorKrylovFrame4 A v) i j =
      ((A^(j.val+1))*ᵥ v) i := by
    rw [pow_succ',← Matrix.mulVec_mulVec]
    rfl
  ext i j
  rw [hleft]
  fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four,vectorKrylovFrame4,
    companionMatrix4,quarticCompanionCoeff4]
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) F => (M *ᵥ v) i) hCH
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.one_mulVec,Matrix.zero_mulVec,Pi.zero_apply] at hh
  linear_combination hh

end TruthMines.Results.GL4BeyondEndoscopy
