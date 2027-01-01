module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisGlobalSections
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeDiscreteResolution
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousResolution
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

/-!
# The native continuous homogeneous resolution for the field étale comparison

The algebraic Galois representation with locally constant orbits is
equipped with its discrete coefficient topology. Compactness preserves
discreteness of every genuine coinduced term. Evaluation at the
identity proves exactness of the augmented native resolution.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep ContRepresentation ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.PadicHodge

universe u v w

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option autoImplicit false

section Field

variable (K Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "D" => DiscreteGaloisModule K Ω

/-- The existing field API is the generic zero-object property of
discrete continuous representations. -/
abbrev fieldGaloisModuleContainsZero :
    ObjectProperty.ContainsZero (fun A : Rep.{v} ℤ G ↦ ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a)) :=
  discreteContinuousContainsZero G

/-- Native topological representation of a discrete Galois module. -/
abbrev fieldGaloisTopRep (M : D) : TopRep.{v} ℤ G :=
  discreteTopRep M.obj

omit [IsSepClosure K Ω] in
theorem fieldGaloisTopRep_action_continuous (M : D) :
    Continuous (fun z : G × fieldGaloisTopRep K Ω M ↦ (fieldGaloisTopRep K Ω M).ρ z.1 z.2) :=
  discreteTopRep_action_continuous M.obj M.property

/-- Native topological representation map for any morphism of discrete Galois modules. -/
abbrev fieldGaloisTopRepMap {M N : D} (f : M ⟶ N) :
    fieldGaloisTopRep K Ω M ⟶ fieldGaloisTopRep K Ω N :=
  discreteTopHom (f := MonoidHom.id G) f.hom

/-- A discrete topological representation with jointly continuous action
is an object of the native discrete Galois category. -/
def fieldGaloisOfTop (A : TopRep.{v} ℤ G) [DiscreteTopology (A : Type v)]
    (hA : Continuous (fun z : G × A ↦ A.ρ z.1 z.2)) : D :=
  discreteContinuousOfTop G A hA

/-- Forget only the topology of an equivariant map. -/
def fieldGaloisOfTopMap {A B : TopRep.{v} ℤ G}
    [DiscreteTopology (A : Type v)] [DiscreteTopology (B : Type v)]
    {hA : Continuous (fun z : G × A ↦ A.ρ z.1 z.2)}
    {hB : Continuous (fun z : G × B ↦ B.ρ z.1 z.2)} (f : A ⟶ B) :
    fieldGaloisOfTop K Ω A hA ⟶ fieldGaloisOfTop K Ω B hB :=
  discreteContinuousOfTopMap G (hT := hA) (hU := hB) f

/-- The actual nth homogeneous term is a discrete Galois module. -/
def fieldGaloisResolutionTerm (M : D) (n : ℕ) : D :=
  discreteContinuousResolutionTerm G M n

/-- The degree-zero term retains exactly the initial discrete representation. -/
def fieldGaloisResolutionTermZeroIso (M : D) :
    fieldGaloisResolutionTerm K Ω M 0 ≅ M :=
  Iso.refl M

/-- Native differential, regarded as a morphism of discrete Galois modules. -/
def fieldGaloisResolutionD (M : D) (n : ℕ) :
    fieldGaloisResolutionTerm K Ω M n ⟶ fieldGaloisResolutionTerm K Ω M (n+1) :=
  discreteContinuousResolutionD G M n

theorem fieldGaloisResolutionD_comp (M : D) (n : ℕ) :
    fieldGaloisResolutionD K Ω M n ≫ fieldGaloisResolutionD K Ω M (n+1) = 0 :=
  discreteContinuousResolutionD_comp G M n

/-- The degreewise map induced by any coefficient morphism. -/
def fieldGaloisResolutionMap {M N : D} (f : M ⟶ N) (n : ℕ) :
    fieldGaloisResolutionTerm K Ω M n ⟶ fieldGaloisResolutionTerm K Ω N n :=
  discreteContinuousResolutionMap G f n

theorem fieldGaloisResolutionMap_comm {M N : D} (f : M ⟶ N) (n : ℕ) :
    fieldGaloisResolutionMap K Ω f n ≫ fieldGaloisResolutionD K Ω N n =
      fieldGaloisResolutionD K Ω M n ≫ fieldGaloisResolutionMap K Ω f (n+1) :=
  discreteContinuousResolutionMap_comm G f n

/-- Forgetting the discrete action retains the original abelian group. -/
abbrev fieldGaloisForgetAb :
    D ⥤ AddCommGrpCat.{v} :=
  ObjectProperty.ι _ ⋙ (forget₂ (Rep.{v} ℤ G) (ModuleCat.{v} ℤ)) ⋙
    (forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v})

/-- The actual geometric point fibre is faithful and agrees with
forgetting the discrete Galois action. -/
def fieldGaloisStalkForgetIso :
    (fieldEtaleAbelianGaloisEquivalence K Ω).functor ⋙ fieldGaloisForgetAb K Ω ≅
      (fieldEtalePoint K Ω).sheafFiber (A := AddCommGrpCat.{v}) :=
  fieldEtaleStalkNatIso K Ω

end Field

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
