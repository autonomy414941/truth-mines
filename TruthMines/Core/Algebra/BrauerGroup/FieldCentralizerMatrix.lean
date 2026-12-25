/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.FieldCentralizer
public import TruthMines.Core.Algebra.CentralSimple.SimpleArtinianModules

/-!
# The matrix theorem for embedded-field centralizers

For an embedded finite field E in a finite central simple K-algebra
A, the actual base change E ⊗ A is a matrix algebra of size [E:K]
over the actual centralizer of E, with E acting by its given embedding.
No separability of the embedded field is needed.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open MulOpposite Module
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K E A : Type u} [Field K] [Field E] [Algebra K E] [Ring A] [Algebra K A]
  [FiniteDimensional K E] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
variable (j : E →ₐ[K] A)

/-- Actual matrix stabilization over the native centralizer. -/
def fieldCentralizerMatrixEquiv :
    E ⊗[K] A ≃ₐ[E] Matrix (Fin (Module.finrank K E)) (Fin (Module.finrank K E))
      (fieldCentralizer j) := by
  classical
  let C := fieldCentralizer j
  let R := Cᵐᵒᵖ
  let m := Module.finrank K E
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let V := Fin m → C
  let : Algebra E C := fieldCentralizerAlgebra j
  let : IsScalarTower K E C := fieldCentralizerTower j
  let : IsSimpleRing C := fieldCentralizerSimple j
  let : IsSimpleRing R := inferInstance
  let : Module R A := Module.compHom A ((fieldCentralizer j).val.op.toRingHom)
  have hR (c : R) (a : A) : c • a = a * (unop c : C).val := rfl
  let : Module E A := Module.compHom A (algebraMap E R)
  have hE (e : E) (a : A) : e • a = a*j e := rfl
  let : IsScalarTower E R A := IsScalarTower.of_compHom E R A
  let : IsScalarTower K R A := IsScalarTower.of_algebraMap_smul (fun k a => by
    change a*algebraMap K A k = k • a
    rw [Algebra.smul_def]
    exact (Algebra.commutes k a).symm)
  let : IsScalarTower K E A := by
    constructor
    intro k e a
    rw [hE,hE,Algebra.smul_def,map_mul,j.commutes,Algebra.smul_def]
    rw [← mul_assoc,← (Algebra.commutes k a),mul_assoc]
  let : SMulCommClass E R A := ⟨fun e r a => by
    rw [hE,hR,hR,hE,mul_assoc,mul_assoc]
    congr 1
    exact ((Subalgebra.mem_centralizer_iff K).mp (unop r).prop (j e) ⟨e,rfl⟩).symm⟩
  let : SMulCommClass K R A := ⟨fun k r a => by
    rw [hR,hR,smul_mul_assoc]⟩
  have hd : Module.finrank K A = Module.finrank K V := by
    simpa [V,m,Module.finrank_pi_fintype] using (fieldCentralizer_finrank_over_base j).symm
  let e : A ≃ₗ[R] V :=
    (simpleArtinian_exists_linearEquiv_of_finrank_eq K R A V hd).some
  let q : Module.End R A ≃ₐ[E] Matrix (Fin m) (Fin m) C :=
    (e.conjAlgEquiv E).trans ((endVecAlgEquivMatrixEnd (Fin m) E R C).trans
      (AlgEquiv.moduleEndSelfOp E (A := C)).symm.mapMatrix)
  let g : A →ₐ[K] Module.End R A := {
    toFun a := {
      toFun x := a*x
      map_add' := mul_add a
      map_smul' := fun r x => by simp only [RingHom.id_apply,hR,mul_assoc] }
    map_one' := by ext x; exact one_mul x
    map_mul' := by intro a b; ext x; exact mul_assoc a b x
    map_zero' := by ext x; exact zero_mul x
    map_add' := by intro a b; ext x; exact add_mul a b x
    commutes' k := by ext x; exact (Algebra.smul_def k x).symm }
  let f : E ⊗[K] A →ₐ[E] Matrix (Fin m) (Fin m) C :=
    q.toAlgHom.comp (Algebra.TensorProduct.lift (Algebra.ofId E _) g
      (fun e a => Algebra.commutes e (g a)))
  let : IsSimpleRing (E ⊗[K] A) := (centralSimple_baseChange K E A).2.1
  have hf : Module.finrank E (E ⊗[K] A) =
      Module.finrank E (Matrix (Fin m) (Fin m) C) := by
    rw [Module.finrank_baseChange,Module.finrank_matrix,Fintype.card_fin]
    calc
      _ = m * Module.finrank K C := (fieldCentralizer_finrank_over_base j).symm
      _ = _ := by rw [← Module.finrank_mul_finrank K E C,mul_assoc]
  exact AlgEquiv.ofBijective f ⟨f.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hf).1 f.toRingHom.injective⟩

/-- The matrix theorem gives equality in the actual Brauer quotient. -/
theorem fieldCentralizer_brauerClass (B : CSA.{u,u} K) (j : E →ₐ[K] B) :
    (Quotient.mk _ (baseChangeCSA (L := E) B) : _root_.BrauerGroup.{u,u} E) =
      Quotient.mk _ ({
        toAlgCat := AlgCat.of E (fieldCentralizer j)
        isCentral := fieldCentralizerCentral j
        isSimple := fieldCentralizerSimple j
        fin_dim := fieldCentralizerFinite j } : CSA.{u,u} E) := by
  apply Quotient.sound
  let C : CSA.{u,u} E := {
    toAlgCat := AlgCat.of E (fieldCentralizer j)
    isCentral := fieldCentralizerCentral j
    isSimple := fieldCentralizerSimple j
    fin_dim := fieldCentralizerFinite j }
  let e : Matrix (Fin 1) (Fin 1) (baseChangeCSA (L := E) B) ≃ₐ[E] E ⊗[K] B := by
    convert (Matrix.uniqueAlgEquiv (m := Fin 1) (R := E) (A := E ⊗[K] B)) using 1 <;>
      congr <;> apply Subsingleton.elim
  exact ⟨1,Module.finrank K E,one_ne_zero,ne_of_gt Module.finrank_pos,
    ⟨e.trans (fieldCentralizerMatrixEquiv j)⟩⟩

end TruthMines.Core.Algebra.BrauerGroup
