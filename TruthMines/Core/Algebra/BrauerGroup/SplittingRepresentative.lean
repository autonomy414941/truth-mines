/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.SplittingClass
public import TruthMines.Core.Algebra.BrauerGroup.SplitRepresentation
public import TruthMines.Core.Algebra.BrauerGroup.SplittingDegree
public import TruthMines.Core.Algebra.CentralSimple.CentralizerConsequences
public import Mathlib.Algebra.Central.Matrix

/-!
# Full-degree representatives of relative Brauer classes

A finite extension splits a central simple algebra if and only if
there exists a representative of its genuine Brauer class containing
that extension, of degree the extension degree. The forward
construction takes the opposite of the centralizer of the original
algebra acting on the underlying ground-field vector space of its
split representation. The reverse implication uses the actual
full-degree embedded field and stability of splitting.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open CategoryTheory Module MulOpposite
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Every finite splitting field occurs as a full-degree embedded
field in an actual representative of the same native Brauer class.
The extension need not be separable. -/
theorem exists_embedded_full_degree_representative (A : CSA.{u,u} K) {n : ℕ} (hn : n ≠ 0)
    (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    ∃ B : CSA.{u,u} K, IsBrauerEquivalent A B ∧
      Module.finrank K B = Module.finrank K L ^ 2 ∧ Nonempty (L →ₐ[K] B) := by
  classical
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let V := Fin n → L
  let E := Module.End K V
  let m := Module.finrank K V
  have hm : m ≠ 0 := ne_of_gt (Module.finrank_pos (R := K) (M := V))
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  let eM : E ≃ₐ[K] Matrix (Fin m) (Fin m) K := LinearMap.toMatrixAlgEquiv (Module.finBasis K V)
  let : Algebra.IsCentral K E := Algebra.IsCentral.of_algEquiv K _ _ eM.symm
  let : IsSimpleRing E := IsSimpleRing.of_ringEquiv eM.symm.toRingEquiv inferInstance
  let f : A →ₐ[K] E := splitRepresentation e
  let B := f.range
  let eB : A ≃ₐ[K] B := AlgEquiv.ofInjective f f.toRingHom.injective
  let : IsSimpleRing B := IsSimpleRing.of_ringEquiv eB.toRingEquiv inferInstance
  let : Algebra.IsCentral K B := Algebra.IsCentral.of_algEquiv K _ _ eB
  let C := Subalgebra.centralizer K (B : Set E)
  let : IsSimpleRing C := (centralizer_simple_finrank B).1
  let : Algebra.IsCentral K C := centralizer_isCentral B
  let j : L →ₐ[K] C := (splitScalars K L n).codRestrict C (fun l => by
    apply (Subalgebra.mem_centralizer_iff K).mpr
    rintro _ ⟨a,rfl⟩
    exact (splitScalars_commute e l a).symm)
  let CB : CSA.{u,u} K := {
    toAlgCat := AlgCat.of K C
    isCentral := inferInstance
    isSimple := inferInstance
    fin_dim := inferInstance }
  have hA := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hA
  have hV : Module.finrank K V = n * Module.finrank K L := by simp [V,Module.finrank_pi_fintype]
  have hdimC : Module.finrank K C = Module.finrank K L ^ 2 := by
    have hdim := (centralizer_simple_finrank B).2
    rw [← eB.toLinearEquiv.finrank_eq,hA] at hdim
    change (n*n) * Module.finrank K C = Module.finrank K E at hdim
    change (n*n) * Module.finrank K C = Module.finrank K (Module.End K V) at hdim
    rw [Module.finrank_linearMap,hV] at hdim
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn))
    exact hdim.trans (by ring)
  let eprod : tensorCSA A CB ≃ₐ[K] Matrix (Fin m) (Fin m) K :=
    (Algebra.TensorProduct.congr eB (AlgEquiv.refl : C ≃ₐ[K] C)).trans
      ((centralizerTensorEquiv B).trans eM)
  have hprod : (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) * Quotient.mk _ CB = 1 := by
    rw [← brauerClass_tensor,← brauerClass_field]
    exact Quotient.sound (brauerEquivalent_field_of_matrixAlgEquiv hm eprod)
  have heq : (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) = Quotient.mk _ (oppositeCSA CB) := by
    rw [brauerClass_opposite]
    exact eq_inv_of_mul_eq_one_left hprod
  refine ⟨oppositeCSA CB,Quotient.exact heq,?_,⟨j.toOpposite (fun x y => (Commute.all x y).map j)⟩⟩
  change Module.finrank K Cᵐᵒᵖ = Module.finrank K L ^ 2
  exact ((MulOpposite.opLinearEquiv K (M := C)).finrank_eq).symm.trans hdimC

/-- Stacks Theorem 11.8.2: a finite extension splits A if and only if
it embeds in a Brauer-equivalent representative of full degree. -/
theorem finite_splitting_iff_embedded_representative (A : CSA.{u,u} K) :
    (∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)) ↔
    ∃ B : CSA.{u,u} K, IsBrauerEquivalent A B ∧
      Module.finrank K B = Module.finrank K L ^ 2 ∧ Nonempty (L →ₐ[K] B) := by
  constructor
  · rintro ⟨n,hn,⟨e⟩⟩
    exact exists_embedded_full_degree_representative A hn e
  · rintro ⟨B,hB,hD,⟨j⟩⟩
    exact split_of_brauerEquivalent_embedded_full_degree A B hB j hD

/-- The same theorem on the actual native relative Brauer class, with
neutrality after scalar extension rather than a separate split
predicate. -/
theorem relative_brauerClass_iff_embedded_representative (A : CSA.{u,u} K) :
    brauerBaseChange (K := K) (L := L) (Quotient.mk _ A) = 1 ↔
    ∃ B : CSA.{u,u} K, IsBrauerEquivalent A B ∧
      Module.finrank K B = Module.finrank K L ^ 2 ∧ Nonempty (L →ₐ[K] B) :=
  (brauerBaseChange_eq_one_iff_split A).trans (finite_splitting_iff_embedded_representative A)

end TruthMines.Core.Algebra.BrauerGroup
