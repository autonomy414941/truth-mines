/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PullbackLocalLinearForm
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorPullbackFrames
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! # Faithful base change of a finite frame of actual sections

The pulled sections are a basis over every open inside the inverse
image. Dual coordinate forms provide a left inverse; the two matrices
are square over the commutative structure ring, including in rank zero.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X Y : Scheme.{u}} {E : Y.Modules} {U : Y.Opens} {W : X.Opens} {d : ℕ}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite frame can be replaced by any family with a coordinate
left inverse of the same size, over any commutative ring. -/
def basisFromDual {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] (Fin d → R)) (v : Fin d → M) (l : Fin d → M →ₗ[R] R)
    (hv : ∀ i j, l j (v i) = (Pi.single i (1:R) : Fin d → R) j) : Module.Basis (Fin d) R M := by
  classical
  let b := Pi.basisFun R (Fin d)
  let F : Module.End R (Fin d → R) := e.toLinearMap.comp (b.constr R v)
  let G : Module.End R (Fin d → R) := (LinearMap.pi l).comp e.symm.toLinearMap
  have h : G * F = 1 := by
    apply b.ext
    intro i
    change (LinearMap.pi l) (e.symm (e ((b.constr R v) (b i)))) = b i
    rw [e.symm_apply_apply,b.constr_basis]
    ext j
    simpa only [LinearMap.pi_apply,b,Pi.basisFun_apply] using hv i j
  let z : (Fin d → R) ≃ₗ[R] (Fin d → R) :=
    LinearEquiv.ofLinearMap F G (show F*G=1 from mul_eq_one_comm.mp h) h
  exact b.map (z.trans e.symm)

@[simp] theorem basisFromDual_apply {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] (Fin d → R)) (v : Fin d → M) (l : Fin d → M →ₗ[R] R)
    (hv : ∀ i j, l j (v i) = (Pi.single i (1:R) : Fin d → R) j) (j : Fin d) :
    basisFromDual e v l hv j = v j := by
  change e.symm (e ((((Pi.basisFun R (Fin d)).constr R v)) (Pi.basisFun R (Fin d) j))) = v j
  rw [e.symm_apply_apply,Module.Basis.constr_basis]

def pullSections (f : X ⟶ Y) (U : Y.Opens) (W : X.Opens) (hw : W ≤ f ⁻¹ᵁ U) :
    Γ(E,U) →ₛₗ[(f.appLE U W hw).hom] Γ((Scheme.Modules.pullback f).obj E,W) where
  toFun m := ((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE hw).op (pullModuleSection f E U m)
  map_add' m n := by
    let F := ((Scheme.Modules.pullback f).obj E).presheaf.map (homOfLE hw).op
    let G := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).app U
    exact map_add (F.hom.comp G.hom) m n
  map_smul' r m := by rw [pullModuleSection_smul,Scheme.Modules.map_smul]; rfl

/-- A pulled linear form evaluated over a smaller open, with scalar
values in the true structure ring of that open. -/
def pulledCoord (f : X ⟶ Y) (b : LocalLinearForm.Form E U) (hw : W ≤ f ⁻¹ᵁ U) :
    Γ((Scheme.Modules.pullback f).obj E,W) →ₗ[Γ(X,W)] Γ(X,W) := by
  let j := (f ⁻¹ᵁ U).ι
  letI : IsIso (j.app W) := j.isIso_app W (by simpa [j] using hw)
  let t := (asIso (j.app W)).commRingCatIsoToRingEquiv
  let R := LocalLinearForm.pulled f b
  refine { toFun := fun m ↦ t.symm (R.app W m)
           map_add' := ?_, map_smul' := ?_ }
  · intro a b; exact map_add (t.symm.toAddMonoidHom.comp (R.app W).hom) a b
  · intro a m
    change t.symm (R.app W (a • m)) = a * t.symm (R.app W m)
    let v : Γ((f ⁻¹ᵁ U).toScheme,j ⁻¹ᵁ W) := R.app W m
    have eq : R.app W (a • m) = (j.app W a) * v := R.app_smul a m
    rw [eq]
    change t.symm (t a * v) = _
    rw [map_mul,t.symm_apply_apply]

theorem pulledCoord_sections (f : X ⟶ Y) (b : LocalLinearForm.Form E U) {S : Y.Opens} (hs : S ≤ U)
    (hw : W ≤ f ⁻¹ᵁ S) (m : Γ(E,S)) :
    pulledCoord f b (hw.trans ((Opens.map f.base).monotone hs)) (pullSections f S W hw m) =
      f.appLE S W hw (LocalLinearForm.coord b hs m) := by
  let j := (f ⁻¹ᵁ U).ι
  let : IsIso (j.app W) := j.isIso_app W (by simpa [j] using hw.trans ((Opens.map f.base).monotone hs))
  let t := (asIso (j.app W)).commRingCatIsoToRingEquiv
  let R := LocalLinearForm.pulled f b
  apply t.injective
  change t (t.symm _) = _
  rw [t.apply_symm_apply]
  let z := pullModuleSection f E S m
  have hr := congrArg (fun q : Γ((Scheme.Modules.pullback f).obj E,f ⁻¹ᵁ S) ⟶ _ ↦ q z)
    (R.mapPresheaf.naturality (homOfLE hw).op)
  change R.app W (pullSections f S W hw m) =
    (f ⁻¹ᵁ U).toScheme.presheaf.map _ (R.app (f ⁻¹ᵁ S) z) at hr
  rw [hr,show R.app (f ⁻¹ᵁ S) z = (j ≫ f).app S (LocalLinearForm.coord b hs m) from
    LocalLinearForm.pulled_app f b hs m]
  exact congrArg (fun q : Γ(X,f ⁻¹ᵁ S) ⟶ Γ((f ⁻¹ᵁ U).toScheme,j ⁻¹ᵁ W) ↦ q (f.app S (LocalLinearForm.coord b hs m)))
    (j.naturality (homOfLE hw).op).symm

def frameDual (e : OpenVectorFrame E U d) (j : Fin d) : LocalLinearForm.Form E U :=
  e.inv ≫ biproduct.π _ j

theorem frameDual_generator (e : OpenVectorFrame E U d) {S : Y.Opens} (h : S ≤ U) (i j : Fin d) :
    LocalLinearForm.coord (frameDual e j) h (sectionBasis e h i) = (Pi.single i (1 : Γ(Y,S)) : Fin d → Γ(Y,S)) j := by
  change (e.inv ≫ biproduct.π _ j).val.app (op (Over.mk (homOfLE h))) (sectionBasis e h i) = _
  rw [← coordinates_apply]
  simp only [sectionBasis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]

/-- The actual section pullback takes a local basis to a basis over an
arbitrary subordinate open. Neither the morphism nor its open restriction
is assumed flat. -/
def pulledSectionBasis (f : X ⟶ Y) (e : OpenVectorFrame E U d) {S : Y.Opens}
    (hs : S ≤ U) (hw : W ≤ f ⁻¹ᵁ S) :
    Module.Basis (Fin d) Γ(X,W) Γ((Scheme.Modules.pullback f).obj E,W) := by
  let h := hw.trans ((Opens.map f.base).monotone hs)
  let v := fun i ↦ pullSections f S W hw (sectionBasis e hs i)
  let l := fun i ↦ pulledCoord f (frameDual e i) h
  apply basisFromDual (frameCoordinates (pullbackFrame f e) h) v l
  intro i j
  change pulledCoord _ _ _ (pullSections _ _ _ _ _) = _
  rw [pulledCoord_sections f (frameDual e j) hs hw,frameDual_generator e hs]
  by_cases hij : i=j <;> simp [hij]

@[simp] theorem pulledSectionBasis_apply (f : X ⟶ Y) (e : OpenVectorFrame E U d) {S : Y.Opens}
    (hs : S ≤ U) (hw : W ≤ f ⁻¹ᵁ S) (i : Fin d) :
    pulledSectionBasis f e hs hw i = pullSections f S W hw (sectionBasis e hs i) := by
  unfold pulledSectionBasis
  apply basisFromDual_apply

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
