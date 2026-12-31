module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The homogeneous exterior base change used by diagonal Koszul complexes

Restrict the pinned Mathlib exterior-algebra base change to its genuine
homogeneous submodules. Membership and surjectivity use the native
spanning families of wedges. Injectivity uses the homogeneous projection,
so no flatness or choice of bases is needed.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u v w

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  (M : Type w) [AddCommGroup M] [Module A M]

/-- The map of ambient exterior algebras that takes a vector to its tensor by one. -/
abbrev ambientExteriorExtension : ExteriorAlgebra A M →ₐ[A] ExteriorAlgebra B (B ⊗[A] M) :=
  ((ExteriorAlgebra.baseChangeEquiv A M B).toAlgHom.restrictScalars A).comp
    Algebra.TensorProduct.includeRight

@[simp] theorem ambientExteriorExtension_ι (m : M) :
    ambientExteriorExtension A B M (ExteriorAlgebra.ι A m) =
      ExteriorAlgebra.ι B ((1 : B) ⊗ₜ[A] m) :=
  ExteriorAlgebra.baseChangeEquiv_apply A M B _ _

@[simp] theorem ambientExteriorExtension_ιMulti (n : ℕ) (v : Fin n → M) :
    ambientExteriorExtension A B M (ExteriorAlgebra.ιMulti A n v) =
      ExteriorAlgebra.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] v i) := by
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply, map_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ambientExteriorExtension_ι, ih,
      ExteriorAlgebra.ιMulti_succ_apply]
    rfl

private theorem ambientExteriorExtension_mem (n : ℕ) (x : ⋀[A]^n M) :
    ambientExteriorExtension A B M x ∈ (⋀[B]^n (B ⊗[A] M)) := by
  obtain ⟨z, hx⟩ := x
  change ambientExteriorExtension A B M z ∈ _
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A n] at hx
  refine Submodule.span_induction
    (p := fun x _ => ambientExteriorExtension A B M x ∈ (⋀[B]^n (B ⊗[A] M)))
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    rw [ambientExteriorExtension_ιMulti]
    exact (exteriorPower.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] v i)).2
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul, Algebra.smul_def (R := A), IsScalarTower.algebraMap_apply A B,
      ← Algebra.smul_def (R := B)]
    exact Submodule.smul_mem _ _ hx

/-- Scalar extension of a fixed exterior degree followed by the ambient isomorphism. -/
def exteriorBaseChangeAmbient (n : ℕ) :
    B ⊗[A] (⋀[A]^n M) →ₗ[B] ExteriorAlgebra B (B ⊗[A] M) :=
  (ExteriorAlgebra.baseChangeEquiv A M B).toLinearEquiv.toLinearMap.comp
    (AlgebraTensorModule.lTensor B B (⋀[A]^n M).subtype)

private theorem exteriorBaseChangeAmbient_tmul (n : ℕ) (b : B) (x : ⋀[A]^n M) :
    exteriorBaseChangeAmbient A B M n (b ⊗ₜ[A] x) = b • ambientExteriorExtension A B M x := by
  rw [show b ⊗ₜ[A] x = b • (1 ⊗ₜ[A] x) by simp [TensorProduct.smul_tmul'], map_smul]
  rfl

/-- The ambient comparison with the codomain restricted to the homogeneous component. -/
def exteriorBaseChangeHom (n : ℕ) : B ⊗[A] (⋀[A]^n M) →ₗ[B] (⋀[B]^n (B ⊗[A] M)) :=
  (exteriorBaseChangeAmbient A B M n).codRestrict _ (fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul b w =>
      rw [exteriorBaseChangeAmbient_tmul]
      exact Submodule.smul_mem _ _ (ambientExteriorExtension_mem A B M n w)
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq)

private theorem exteriorBaseChangeHom_injective (n : ℕ) :
    Function.Injective (exteriorBaseChangeHom A B M n) := by
  let p := (DirectSum.component A ℕ (fun i => ⋀[A]^i M) n).comp
    (DirectSum.decomposeLinearEquiv (fun i => ⋀[A]^i M)).toLinearMap
  have hp : p.comp (⋀[A]^n M).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (DirectSum.component A ℕ (fun i => ⋀[A]^i M) n)
      (DirectSum.decomposeLinearEquiv (fun i => ⋀[A]^i M)
        (x : ExteriorAlgebra A M)) = x
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.component.lof_self]
  have hl : Function.LeftInverse (AlgebraTensorModule.lTensor B B p)
      (AlgebraTensorModule.lTensor B B (⋀[A]^n M).subtype) := by
    intro x
    change ((AlgebraTensorModule.lTensor B B p).comp
      (AlgebraTensorModule.lTensor B B (⋀[A]^n M).subtype)) x = x
    rw [← AlgebraTensorModule.lTensor_comp, hp, AlgebraTensorModule.lTensor_id]
    rfl
  intro x y hxy
  exact hl.injective ((ExteriorAlgebra.baseChangeEquiv A M B).injective
    (congrArg Subtype.val hxy))

private theorem span_tensorByOne :
    Submodule.span B (Set.range (fun x : M => (1 : B) ⊗ₜ[A] x)) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [show b ⊗ₜ[A] v = b • (1 ⊗ₜ[A] v) by simp [TensorProduct.smul_tmul']]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  | add p q hp hq => exact Submodule.add_mem _ hp hq

private theorem exteriorBaseChangeHom_surjective (n : ℕ) :
    Function.Surjective (exteriorBaseChangeHom A B M n) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← exteriorPower.ιMulti_span_of_span B n (B ⊗[A] M) (span_tensorByOne A B M), Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  have h (i : Fin n) := hv (Set.mem_range_self i)
  choose w hw using h
  refine ⟨(1 : B) ⊗ₜ[A] exteriorPower.ιMulti A n w, Subtype.ext ?_⟩
  change exteriorBaseChangeAmbient A B M n
      (1 ⊗ₜ[A] exteriorPower.ιMulti A n w) = ExteriorAlgebra.ιMulti B n v
  rw [exteriorBaseChangeAmbient_tmul, one_smul, exteriorPower.ιMulti_apply_coe,
    ambientExteriorExtension_ιMulti]
  exact congrArg (ExteriorAlgebra.ιMulti B n) (funext hw)

/-- Base change on true exterior powers, without a flatness assumption. -/
def exteriorBaseChange (n : ℕ) :
    B ⊗[A] (⋀[A]^n M) ≃ₗ[B] (⋀[B]^n (B ⊗[A] M)) :=
  LinearEquiv.ofBijective (exteriorBaseChangeHom A B M n)
    (by exact ⟨exteriorBaseChangeHom_injective A B M n, exteriorBaseChangeHom_surjective A B M n⟩)

theorem exteriorBaseChange_tmul_coe (n : ℕ) (b : B) (x : ⋀[A]^n M) :
    (exteriorBaseChange A B M n (b ⊗ₜ[A] x) : ExteriorAlgebra B (B ⊗[A] M)) =
      b • ambientExteriorExtension A B M x :=
  exteriorBaseChangeAmbient_tmul A B M n b x

@[simp] theorem exteriorBaseChange_tmul_ιMulti (n : ℕ) (b : B) (x : Fin n → M) :
    exteriorBaseChange A B M n (b ⊗ₜ[A] exteriorPower.ιMulti A n x) =
      b • exteriorPower.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] x i) := by
  apply Subtype.ext
  simp only [exteriorBaseChange_tmul_coe, exteriorPower.ιMulti_apply_coe,
    ambientExteriorExtension_ιMulti, SetLike.val_smul]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
