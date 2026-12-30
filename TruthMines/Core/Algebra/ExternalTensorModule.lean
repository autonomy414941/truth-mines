module

public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.TransferInstance

/-!
# The external tensor product as a module over the tensor algebra

Transport the right-factor action across the usual tensor symmetry.
Together with the native left-factor action it gives the standard
Mathlib module for two commuting actions on their tensor algebra.
The resulting module is explicit, not a global instance, to avoid
ambiguity with other scalar actions on tensor products.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Algebra.ExternalTensorModule

open scoped TensorProduct

variable (K A B M N : Type*) [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
  [AddCommGroup N] [Module K N] [Module B N] [IsScalarTower K B N]

/-- The right-factor module action, transported by tensor symmetry. -/
abbrev rightModule : Module B (M ⊗[K] N) :=
  (TensorProduct.comm K M N).toAddEquiv.module B

theorem right_tmul (b : B) (x : M) (y : N) :
    letI := rightModule K B M N
    b • (x ⊗ₜ[K] y : M ⊗[K] N) = x ⊗ₜ[K] (b • y) := by
  let := rightModule K B M N
  change (TensorProduct.comm K M N).symm
    (b • (TensorProduct.comm K M N (x ⊗ₜ[K] y))) = _
  rw [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]

/-- The transported right action respects the base scalar action. -/
theorem rightTower :
    letI := rightModule K B M N
    IsScalarTower K B (M ⊗[K] N) :=
  (TensorProduct.comm K M N).isScalarTower B

/-- The genuine left and right factor actions commute. -/
theorem commute :
    letI := rightModule K B M N
    SMulCommClass A B (M ⊗[K] N) := by
  let := rightModule K B M N
  constructor
  intro a b z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [right_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', right_tmul]
  | add x y hx hy => simp only [smul_add, hx, hy]

/-- The external tensor module over the tensor product of the two algebras. -/
abbrev externalModule : Module (A ⊗[K] B) (M ⊗[K] N) :=
  letI := rightModule K B M N
  letI := rightTower K B M N
  letI := commute K A B M N
  TensorProduct.Algebra.module

theorem tmul_smul (a : A) (b : B) (x : M) (y : N) :
    letI := externalModule K A B M N
    (a ⊗ₜ[K] b) • (x ⊗ₜ[K] y : M ⊗[K] N) = (a • x) ⊗ₜ[K] (b • y) := by
  let := rightModule K B M N
  let := rightTower K B M N
  let := commute K A B M N
  let := externalModule K A B M N
  change (a ⊗ₜ[K] b) • (x ⊗ₜ[K] y : M ⊗[K] N) = _
  rw [TensorProduct.Algebra.smul_def, right_tmul, TensorProduct.smul_tmul']

theorem base_smul (q : K) (z : M ⊗[K] N) :
    letI := externalModule K A B M N
    (algebraMap K (A ⊗[K] B) q) • z = q • z := by
  let := externalModule K A B M N
  rw [show algebraMap K (A ⊗[K] B) q = (algebraMap K A q) ⊗ₜ[K] (1 : B) from rfl]
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tmul_smul, one_smul, IsScalarTower.algebraMap_smul, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, hx, hy]

section Maps

variable {M' N' : Type*}
  [AddCommGroup M'] [Module K M'] [Module A M'] [IsScalarTower K A M']
  [AddCommGroup N'] [Module K N'] [Module B N'] [IsScalarTower K B N']

/-- The usual tensor of linear maps respects the actual tensor-algebra action. -/
def map (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    letI := externalModule K A B M N
    letI := externalModule K A B M' N'
    (M ⊗[K] N) →ₗ[A ⊗[K] B] (M' ⊗[K] N') := by
  letI := externalModule K A B M N
  letI := externalModule K A B M' N'
  refine { (TensorProduct.map (f.restrictScalars K) (g.restrictScalars K)) with map_smul' := ?_ }
  intro c z
  induction c using TensorProduct.inductionOn with
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [LinearMap.toFun_eq_coe, tmul_smul, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, LinearMap.map_smul, RingHom.id_apply]
    | add x y hx hy =>
      simp only [RingHom.id_apply, LinearMap.toFun_eq_coe] at hx hy
      simp only [RingHom.id_apply, LinearMap.toFun_eq_coe, smul_add, map_add, hx, hy]
  | add a b ha hb =>
    simp only [RingHom.id_apply, LinearMap.toFun_eq_coe] at ha hb
    simp only [RingHom.id_apply, LinearMap.toFun_eq_coe, add_smul, map_add, ha, hb]

@[simp] theorem map_tmul (f : M →ₗ[A] M') (g : N →ₗ[B] N') (x : M) (y : N) :
    letI := externalModule K A B M N
    letI := externalModule K A B M' N'
    map K A B M N f g (x ⊗ₜ[K] y) = f x ⊗ₜ[K] g y :=
  TensorProduct.map_tmul _ _ _ _

end Maps

end TruthMines.Core.Algebra.ExternalTensorModule
