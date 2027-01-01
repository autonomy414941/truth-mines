module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisNativeResolution
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# The coinduced Galois sheaf is the native point skyscraper

Evaluation at the identity and its inverse identify equivariant
functions into the actual continuous coinduced module with arbitrary
functions on the finite geometric fibre. The adjunction for the
geometric point transports this skyscraper comparison to the actual
small étale site.
-/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep ContRepresentation
open TruthMines.Core.NumberTheory.PadicHodge

universe v

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

open scoped FintypeCatDiscrete

variable (K Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "Gₐ" => Ω ≃ₐ[K] Ω
local notation "DMod" => DiscreteGaloisModule K Ω
local notation "FGA" => FiniteGaloisAction K Ω
local notation "Φ" => finiteGaloisPoint K Ω
local notation "Ψ" => fieldEtalePoint K Ω
local notation "E" => fieldEtaleAbSheafGaloisSiteEquiv K Ω

variable (A : TopRep.{v} ℤ (Ω ≃ₐ[K] Ω)) [DiscreteTopology (A : Type v)]
variable (hA : Continuous (fun z : (Ω ≃ₐ[K] Ω) × A ↦ A.ρ z.1 z.2))

local instance coindDiscrete : DiscreteTopology (A.coind₁ : Type v) :=
  resolution_discrete A 1

/-- The genuine coinduced module in the discrete Galois category. -/
def coindDiscreteGalois : DMod :=
  fieldGaloisOfTop K Ω A.coind₁
    (resolutionJointAction_continuous A hA 1)

/-- Sections of a coinduced object are functions on the underlying finite Galois set. -/
def coindSectionEquiv (X : FGA) :
    galoisEquivariantSections K Ω (coindDiscreteGalois K Ω A hA) X ≃+
      (X.obj.V → A) where
  toFun s x := (show C(Gₐ, A) from s.val x) 1
  invFun a := ⟨fun x ↦
    (⟨fun t ↦ A.ρ t (a (t⁻¹ • x)), by
      exact hA.comp (continuous_id.prodMk
        ((continuous_of_discreteTopology (f := a)).comp
          (continuous_inv.smul continuous_const)))⟩ : C(Gₐ, A)), by
    intro g x
    apply ContinuousMap.ext
    intro t
    change A.ρ t (a (t⁻¹ • (g • x))) =
      A.ρ g (A.ρ (g⁻¹*t) (a ((g⁻¹*t)⁻¹ • x)))
    have he : A.ρ t = A.ρ g * A.ρ (g⁻¹*t) := by
      rw [← map_mul]; simp
    rw [he]
    change A.ρ g (A.ρ (g⁻¹*t) (a (t⁻¹ • (g • x)))) = _
    simp only [mul_inv_rev, inv_inv, mul_smul]⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    apply ContinuousMap.ext
    intro t
    have h := congrArg (fun f : C(Gₐ, A) ↦ f t) (s.property t (t⁻¹ • x))
    change (show C(Gₐ, A) from s.val (t • (t⁻¹ • x))) t =
      A.ρ t ((show C(Gₐ, A) from s.val (t⁻¹ • x)) (t⁻¹*t)) at h
    change A.ρ t ((show C(Gₐ, A) from s.val (t⁻¹ • x)) 1) =
      (show C(Gₐ, A) from s.val x) t
    simpa only [smul_smul, mul_inv_cancel, inv_mul_cancel, one_smul] using h.symm
  right_inv a := by
    funext x
    change A.ρ 1 (a ((1 : Gₐ)⁻¹ • x)) = _
    simp
  map_add' _ _ := rfl

/-- The concrete product coordinates in the abelian group category. -/
def addProductEquiv (I : Type v) (B : AddCommGrpCat.{v}) :
    (∏ᶜ fun _ : I ↦ B : AddCommGrpCat.{v}) ≃+ (I → B) where
  toEquiv := Limits.Concrete.productEquiv (fun _ : I ↦ B)
  map_add' x y := by
    funext i
    change Limits.Concrete.productEquiv (fun _ : I ↦ B) (x+y) i =
      Limits.Concrete.productEquiv (fun _ : I ↦ B) x i +
        Limits.Concrete.productEquiv (fun _ : I ↦ B) y i
    simp only [Limits.Concrete.productEquiv_apply_apply, map_add]

@[simp]
private theorem addProductEquiv_symm_π (I : Type v) (B : AddCommGrpCat.{v}) (a : I → B) (i : I) :
    Limits.Pi.π (fun _ : I ↦ B) i ((addProductEquiv I B).symm a) = a i :=
  Limits.Concrete.productEquiv_symm_apply_π _ _ _

/-- The component of the skyscraper comparison on a finite geometric fibre. -/
def coindSkyscraperComponent (X : FGAᵒᵖ) :
    (galoisModulePresheaf K Ω (coindDiscreteGalois K Ω A hA)).obj X ≅
      ∏ᶜ fun _ : X.unop.obj.V ↦ AddCommGrpCat.of A :=
  ((coindSectionEquiv K Ω A hA X.unop).trans
    (addProductEquiv X.unop.obj.V (AddCommGrpCat.of A)).symm).toAddCommGrpIso

set_option backward.isDefEq.respectTransparency false in
/-- Coinduction is the actual point skyscraper on the finite Galois site. -/
def coindFiniteSkyscraperIso :
    galoisModuleSheaf K Ω (coindDiscreteGalois K Ω A hA) ≅
      (Φ).skyscraperSheaf (AddCommGrpCat.of A) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (coindSkyscraperComponent K Ω A hA) (by
    intro X Y f
    change (galoisModulePresheaf K Ω (coindDiscreteGalois K Ω A hA)).map f ≫
        (coindSkyscraperComponent K Ω A hA Y).hom =
      (coindSkyscraperComponent K Ω A hA X).hom ≫
        Limits.Pi.map' (f := fun _ : X.unop.obj.V ↦ AddCommGrpCat.of A)
          (g := fun _ : Y.unop.obj.V ↦ AddCommGrpCat.of A)
          (fun y ↦ f.unop.hom.hom y) (fun _ ↦ 𝟙 (AddCommGrpCat.of A))
    apply Limits.Pi.hom_ext
    intro y
    rw [Category.assoc, Category.assoc, Limits.Pi.map'_comp_π, Category.comp_id]
    ext x
    change (Limits.Pi.π (fun _ : Y.unop.obj.V ↦ AddCommGrpCat.of A) y)
        ((addProductEquiv Y.unop.obj.V (AddCommGrpCat.of A)).symm
          (coindSectionEquiv K Ω A hA Y.unop
            ((galoisModulePresheaf K Ω (coindDiscreteGalois K Ω A hA)).map f x))) =
      (Limits.Pi.π (fun _ : X.unop.obj.V ↦ AddCommGrpCat.of A) (f.unop.hom.hom y))
        ((addProductEquiv X.unop.obj.V (AddCommGrpCat.of A)).symm
          (coindSectionEquiv K Ω A hA X.unop x))
    rw [addProductEquiv_symm_π, addProductEquiv_symm_π]
    rfl))

/-- The finite-site skyscraper transported by the equivalence is the
actual native étale skyscraper. -/
def fieldSkyscraperNatIso :
    (Φ).skyscraperSheafFunctor (A := AddCommGrpCat.{v}) ⋙ (E).inverse ≅
      (Ψ).skyscraperSheafFunctor (A := AddCommGrpCat.{v}) :=
  Adjunction.rightAdjointUniq
    (((E).toAdjunction.comp (Φ).skyscraperSheafAdjunction).ofNatIsoLeft
      (fieldEtaleStalkNatIso K Ω)) (Ψ).skyscraperSheafAdjunction

def coindFieldSkyscraperIso :
    (fieldEtaleAbelianGaloisEquivalence K Ω).inverse.obj (coindDiscreteGalois K Ω A hA) ≅
      (Ψ).skyscraperSheaf (AddCommGrpCat.of A) :=
  (E).inverse.mapIso (coindFiniteSkyscraperIso K Ω A hA) ≪≫
    (fieldSkyscraperNatIso K Ω).app (AddCommGrpCat.of A)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
