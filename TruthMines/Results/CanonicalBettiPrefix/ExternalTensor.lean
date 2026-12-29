module

public import TruthMines.Results.CanonicalBettiPrefix.RationalModule
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory ModuleCat
open scoped TensorProduct

variable (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

variable (M : ModuleCat R) (N : ModuleCat S)

abbrev extType : Type := (rationalRestriction R).obj M ⊗[ℚ] (rationalRestriction S).obj N

/-- The left factor's action on the genuine rational tensor product. -/
def extLeft : R →ₐ[ℚ] Module.End ℚ (extType R S M N) where
  toFun r := TensorProduct.map (Algebra.lsmul ℚ ℚ ((rationalRestriction R).obj M) r) LinearMap.id
  map_one' := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply]
  map_zero' := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply]
  map_mul' r s := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply,Module.End.mul_apply,mul_smul]
  map_add' r s := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply,add_smul,TensorProduct.add_tmul]
  commutes' q := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply,TensorProduct.smul_tmul']

/-- The right factor's commuting action on the same rational tensor. -/
def extRight : S →ₐ[ℚ] Module.End ℚ (extType R S M N) where
  toFun s := TensorProduct.map LinearMap.id (Algebra.lsmul ℚ ℚ ((rationalRestriction S).obj N) s)
  map_one' := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply]
  map_zero' := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply]
  map_mul' r s := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply,Module.End.mul_apply,mul_smul]
  map_add' r s := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply,add_smul,TensorProduct.tmul_add]
  commutes' q := by
    apply TensorProduct.ext'; intro x y
    simp [Algebra.lsmul_apply,← ModuleCat.restrictScalars.smul_def,TensorProduct.tmul_smul]

@[simp] theorem extLeft_tmul (r : R) (x : (rationalRestriction R).obj M)
    (y : (rationalRestriction S).obj N) : extLeft R S M N r (x ⊗ₜ[ℚ] y) = (r • x) ⊗ₜ[ℚ] y := by
  simp [extLeft,Algebra.lsmul_apply]

@[simp] theorem extRight_tmul (s : S) (x : (rationalRestriction R).obj M)
    (y : (rationalRestriction S).obj N) : extRight R S M N s (x ⊗ₜ[ℚ] y) = x ⊗ₜ[ℚ] (s • y) := by
  simp [extRight,Algebra.lsmul_apply]

def extAction : (R ⊗[ℚ] S) →ₐ[ℚ] Module.End ℚ (extType R S M N) :=
  Algebra.TensorProduct.lift (extLeft R S M N) (extRight R S M N) (fun r s => by
    apply TensorProduct.ext'; intro x y
    simp [Module.End.mul_apply])

/-- The external tensor product as an actual module over the product algebra. -/
def extObj : ModuleCat (R ⊗[ℚ] S) :=
  letI : Module (R ⊗[ℚ] S) (extType R S M N) := Module.compHom _ (extAction R S M N).toRingHom
  ModuleCat.of _ (extType R S M N)

@[simp] theorem extS_mul (a : R) (b : S) (x : (rationalRestriction R).obj M)
    (y : (rationalRestriction S).obj N) :
    (a ⊗ₜ[ℚ] b) • (show extObj R S M N from x ⊗ₜ[ℚ] y) =
      (show extObj R S M N from (a • x) ⊗ₜ[ℚ] (b • y)) := by
  change extAction R S M N (a ⊗ₜ[ℚ] b) (x ⊗ₜ[ℚ] y) = _
  simp [extAction,Module.End.mul_apply]

@[simp] theorem extScalar (q : ℚ) (x : extType R S M N) :
    (algebraMap ℚ (R ⊗[ℚ] S) q) • (show extObj R S M N from x) =
      (show extObj R S M N from q • x) := by
  change extAction R S M N (algebraMap ℚ (R ⊗[ℚ] S) q) x = _
  rw [AlgHom.commutes]
  rfl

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

end TruthMines.Results.CanonicalBettiPrefix
