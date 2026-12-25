/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SepClosedSplit
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Flat.Basic

/-!
# Descending a matrix splitting to a finite intermediate field

The finitely many coefficients of the inverse images of the standard
matrix units generate a finite intermediate field. The algebra map
over this field is defined on the standard matrix basis, and its
multiplicativity and unit follow from injectivity of the map into
the original split algebra. Its dimensions prove bijectivity.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module TensorProduct

namespace TruthMines.Core.Algebra.CentralSimple

variable (K A L : Type*) [Field K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- A splitting over an algebraic field extension descends to a
finite intermediate field of the same extension. -/
theorem exists_finite_split_intermediateField (n : ℕ)
    (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      Nonempty (E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) := by
  classical
  let ι := Fin (Module.finrank K A)
  let b : Basis ι K A := Module.finBasis K A
  let u (p : Fin n × Fin n) : L ⊗[K] A := e.symm (Matrix.single p.1 p.2 1)
  let c (p : Fin n × Fin n) (i : ι) : L := (b.baseChange L).repr (u p) i
  let S : Set L := Set.range (fun t : (Fin n × Fin n) × ι => c t.1 t.2)
  let : Finite S := Set.finite_range _
  let E := IntermediateField.adjoin K S
  let : FiniteDimensional K E := inferInstance
  let cE (p : Fin n × Fin n) (i : ι) : E :=
    ⟨c p i, IntermediateField.subset_adjoin K S ⟨(p,i),rfl⟩⟩
  let w (p : Fin n × Fin n) : E ⊗[K] A := ∑ i, cE p i ⊗ₜ[K] b i
  let F : E ⊗[K] A →ₐ[E] L ⊗[K] A :=
    Algebra.TensorProduct.map (Algebra.ofId E L) (AlgHom.id K A)
  have hF : Function.Injective F := by
    change Function.Injective (TensorProduct.map E.val.toLinearMap (LinearMap.id : A →ₗ[K] A))
    exact TensorProduct.map_injective_of_flat_flat _ _ E.val.injective Function.injective_id
  have hw (p : Fin n × Fin n) : F (w p) = u p := by
    change F (∑ i, cE p i ⊗ₜ[K] b i) = u p
    rw [map_sum]
    have he (i : ι) : F (cE p i ⊗ₜ[K] b i) = c p i ⊗ₜ[K] b i := rfl
    simp_rw [he]
    have hs := (b.baseChange L).sum_repr (u p)
    simpa only [Module.Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one,c,cE]
      using hs
  let mb := Matrix.stdBasis E (Fin n) (Fin n)
  let fL : Matrix (Fin n) (Fin n) E →ₗ[E] E ⊗[K] A := mb.constr E w
  let g : Matrix (Fin n) (Fin n) E →ₐ[E] L ⊗[K] A :=
    (e.symm.restrictScalars E).toAlgHom.comp ((Algebra.ofId E L).mapMatrix)
  have hcomp : F.toLinearMap.comp fL = g.toLinearMap := by
    apply mb.ext
    intro p
    change F (fL (mb p)) = g (mb p)
    rw [show fL (mb p) = w p by exact mb.constr_basis E w p,hw]
    rcases p with ⟨i,j⟩
    simp [g,u,mb,Matrix.stdBasis_eq_single]
  have hcomm (M : Matrix (Fin n) (Fin n) E) : F (fL M) = g M :=
    DFunLike.congr_fun hcomp M
  let f : Matrix (Fin n) (Fin n) E →ₐ[E] E ⊗[K] A := {
    toFun := fL
    map_one' := by
      apply hF
      change F (fL 1) = F 1
      rw [hcomm]
      exact (show g 1 = 1 from g.map_one).trans (show F 1 = 1 from F.map_one).symm
    map_mul' M N := by
      apply hF
      change F (fL (M*N)) = F (fL M * fL N)
      rw [hcomm]
      calc
        g (M*N) = g M * g N := g.map_mul M N
        _ = F (fL M) * F (fL N) := by simp only [hcomm]
        _ = F (fL M * fL N) := (F.map_mul _ _).symm
    map_zero' := fL.map_zero
    map_add' := fL.map_add
    commutes' r := by
      apply hF
      rw [hcomm,g.commutes,F.commutes] }
  have hfi : Function.Injective f := by
    intro M N heq
    have heq' : g M = g N := by rw [← hcomm M,← hcomm N]; exact congrArg F heq
    have heq'' := e.symm.injective heq'
    apply Matrix.ext
    intro i j
    apply (algebraMap E L).injective
    exact congrArg (fun Z : Matrix (Fin n) (Fin n) L => Z i j) heq''
  have hd : Module.finrank K A = n * n := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange,Module.finrank_matrix] at h
    simpa using h
  have hdim : Module.finrank E (Matrix (Fin n) (Fin n) E) =
      Module.finrank E (E ⊗[K] A) := by
    rw [Module.finrank_matrix,Module.finrank_baseChange,hd]
    simp
  have hfs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := f.toLinearMap)).1 hfi
  exact ⟨E,inferInstance,⟨(AlgEquiv.ofBijective f ⟨hfi,hfs⟩).symm⟩⟩

end TruthMines.Core.Algebra.CentralSimple
