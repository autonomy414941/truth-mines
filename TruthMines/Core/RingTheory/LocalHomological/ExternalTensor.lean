module

public import TruthMines.Core.RingTheory.LocalHomological.RationalRestriction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open _root_.CategoryTheory ModuleCat
open scoped TensorProduct

variable (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

variable (M : ModuleCat R) (N : ModuleCat S)

abbrev extType : Type := (rationalRestriction R).obj M ⊗[ℚ] (rationalRestriction S).obj N

/-- The right factor acts by transport of the native left tensor-module
structure across the usual tensor symmetry. -/
private abbrev extRightModule : Module S (extType R S M N) :=
  (TensorProduct.comm ℚ ((rationalRestriction R).obj M)
    ((rationalRestriction S).obj N)).toAddEquiv.module S

private theorem extRight_tmul (b : S) (x : (rationalRestriction R).obj M)
    (y : (rationalRestriction S).obj N) :
    letI := extRightModule R S M N
    b • (x ⊗ₜ[ℚ] y : extType R S M N) = x ⊗ₜ[ℚ] (b • y) := by
  letI := extRightModule R S M N
  change (TensorProduct.comm ℚ _ _).symm
    (b • (TensorProduct.comm ℚ _ _ (x ⊗ₜ[ℚ] y))) = _
  rw [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]

private theorem extRightTower :
    letI := extRightModule R S M N
    IsScalarTower ℚ S (extType R S M N) :=
  (TensorProduct.comm ℚ ((rationalRestriction R).obj M)
    ((rationalRestriction S).obj N)).isScalarTower S

private theorem extComm :
    letI := extRightModule R S M N
    SMulCommClass R S (extType R S M N) := by
  letI := extRightModule R S M N
  constructor
  intro a b z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extRight_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', extRight_tmul]
  | add x y hx hy => simp only [smul_add, hx, hy]

/-- The standard Mathlib tensor-algebra module of two commuting actions,
applied to the genuine external tensor product. -/
private abbrev extModule : Module (R ⊗[ℚ] S) (extType R S M N) :=
  letI := extRightModule R S M N
  letI := extRightTower R S M N
  letI := extComm R S M N
  TensorProduct.Algebra.module

/-- The external tensor product as an actual module over the product algebra. -/
def extObj : ModuleCat (R ⊗[ℚ] S) :=
  letI := extModule R S M N
  ModuleCat.of _ (extType R S M N)

@[simp] theorem extS_mul (a : R) (b : S) (x : (rationalRestriction R).obj M)
    (y : (rationalRestriction S).obj N) :
    (a ⊗ₜ[ℚ] b) • (show extObj R S M N from x ⊗ₜ[ℚ] y) =
      (show extObj R S M N from (a • x) ⊗ₜ[ℚ] (b • y)) := by
  letI := extRightModule R S M N
  letI := extRightTower R S M N
  letI := extComm R S M N
  letI := extModule R S M N
  change (a ⊗ₜ[ℚ] b) • (x ⊗ₜ[ℚ] y : extType R S M N) = _
  rw [TensorProduct.Algebra.smul_def, extRight_tmul, TensorProduct.smul_tmul']

@[simp] theorem extScalar (q : ℚ) (x : extType R S M N) :
    (algebraMap ℚ (R ⊗[ℚ] S) q) • (show extObj R S M N from x) =
      (show extObj R S M N from q • x) := by
  rw [show algebraMap ℚ (R ⊗[ℚ] S) q = (algebraMap ℚ R q) ⊗ₜ[ℚ] (1 : S) from rfl]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extS_mul, one_smul, IsScalarTower.algebraMap_smul, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, hx, hy]

/-- Under rational restriction the external tensor is the ordinary tensor. -/
def extRestrictIso : (rationalRestriction (R ⊗[ℚ] S)).obj (extObj R S M N) ≅
    ModuleCat.of ℚ (extType R S M N) :=
  let e : ((rationalRestriction (R ⊗[ℚ] S)).obj (extObj R S M N)) ≃ₗ[ℚ] extType R S M N :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := by intros; rfl
      map_smul' := fun q x => extScalar R S M N q x
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  LinearEquiv.toModuleIso e

variable {R S M N}

/-- Tensor both maps, respecting the full product-algebra action. -/
def extMap {M' : ModuleCat R} {N' : ModuleCat S} (f : M ⟶ M') (g : N ⟶ N') :
    extObj R S M N ⟶ extObj R S M' N' :=
  ModuleCat.ofHom (X:=extObj R S M N) (Y:=extObj R S M' N')
    { (TensorProduct.map ((rationalRestriction R).map f).hom ((rationalRestriction S).map g).hom) with
      map_smul' := fun c z => by
        induction c using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp [extS_mul,TensorProduct.map_tmul,LinearMap.map_smul]
          | add x y hx hy =>
            simp only [RingHom.id_apply,LinearMap.toFun_eq_coe] at hx hy
            simp only [RingHom.id_apply,LinearMap.toFun_eq_coe,smul_add,map_add,hx,hy]
        | add a b ha hb =>
          simp only [RingHom.id_apply,LinearMap.toFun_eq_coe] at ha hb
          simp only [RingHom.id_apply,LinearMap.toFun_eq_coe,add_smul,map_add,ha,hb] }

@[simp] theorem extMap_tmul {M' : ModuleCat R} {N' : ModuleCat S} (f : M ⟶ M') (g : N ⟶ N')
    (x : (rationalRestriction R).obj M) (y : (rationalRestriction S).obj N) :
    extMap f g (show extObj R S M N from x ⊗ₜ[ℚ] y) =
      (show extObj R S M' N' from (f x) ⊗ₜ[ℚ] (g y)) := by
  exact TensorProduct.map_tmul _ _ _ _

theorem extMap_id : extMap (𝟙 M) (𝟙 N) = 𝟙 (extObj R S M N) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [map_add,hx,hy]

theorem extMap_comp {M' M'' : ModuleCat R} {N' N'' : ModuleCat S}
    (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    extMap (f≫f') (g≫g') = extMap f g ≫ extMap f' g' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [map_add,hx,hy]

theorem extMap_add_left {M' : ModuleCat R} {N' : ModuleCat S}
    (f f' : M ⟶ M') (g : N ⟶ N') : extMap (f+f') g = extMap f g + extMap f' g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.add_tmul]
  | add x y hx hy => simp [map_add,hx,hy]

theorem extMap_add_right {M' : ModuleCat R} {N' : ModuleCat S}
    (f : M ⟶ M') (g g' : N ⟶ N') : extMap f (g+g') = extMap f g + extMap f g' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.tmul_add]
  | add x y hx hy => simp [map_add,hx,hy]

variable (R S)

/-- Native external tensor bifunctor used to form the total resolution. -/
def extFunctor : ModuleCat R ⥤ ModuleCat S ⥤ ModuleCat (R ⊗[ℚ] S) where
  obj M :=
    { obj := extObj R S M
      map := fun f => extMap (𝟙 M) f
      map_id := fun _ => extMap_id
      map_comp := fun f g => by rw [← extMap_comp,Category.id_comp] }
  map f :=
    { app N := extMap f (𝟙 N)
      naturality := fun N N' g => by
        rw [← extMap_comp,← extMap_comp,Category.id_comp,Category.comp_id,
          Category.id_comp,Category.comp_id] }
  map_id M := by
    apply NatTrans.ext
    funext N
    change extMap (𝟙 M) (𝟙 N) = 𝟙 _
    exact extMap_id
  map_comp f g := by
    apply NatTrans.ext
    funext N
    change extMap (f≫g) (𝟙 N) = extMap f (𝟙 N) ≫ extMap g (𝟙 N)
    rw [← extMap_comp,Category.id_comp]

instance : (extFunctor R S).Additive where
  map_add := by intros; ext N : 2; exact extMap_add_left _ _ _

instance (M : ModuleCat R) : ((extFunctor R S).obj M).Additive where
  map_add := extMap_add_right (𝟙 M) _ _

instance : (extFunctor R S).flip.Additive where
  map_add := by intros; ext N : 2; exact extMap_add_right _ _ _

end TruthMines.Core.RingTheory.LocalHomological
