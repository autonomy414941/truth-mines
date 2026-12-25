module

public import TruthMines.Core.Geometry.EtaleMotives.FieldGaloisGlobalSections
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainSurjectivity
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

open CategoryTheory Limits Opposite AlgebraicGeometry TopRep ContRepresentation ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge

universe u v w

namespace TruthMines.Core.Geometry.EtaleMotives

set_option autoImplicit false

section General

variable {T : Type u} {V : Type v} [TopologicalSpace T] [CompactSpace T]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]

/-- A compact source and discrete target make the compact-open additive
function space discrete. -/
theorem continuousMap_discrete_of_compact :
    DiscreteTopology C(T, V) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := T) (isOpen_discrete ({(0 : V)} : Set V))
  convert h using 1
  ext f
  constructor
  · intro hf
    have hf' : f = 0 := Set.mem_singleton_iff.mp hf
    subst f
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    rfl
  · intro hf
    apply Set.mem_singleton_iff.mpr
    ext x
    exact hf (Set.mem_range_self x)

variable {k : Type u} {G : Type v} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Each term of the actual homogeneous resolution retains discreteness. -/
theorem resolution_discrete [CompactSpace G] (A : TopRep.{max v w} k G)
    [DiscreteTopology (A : Type (max v w))] (n : ℕ) :
    DiscreteTopology (resolutionX A n : Type (max v w)) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    change DiscreteTopology C(G, resolutionX A n)
    let := ih
    exact continuousMap_discrete_of_compact

/-- Evaluation at the identity contracts the augmented native
homogeneous resolution after forgetting the action. -/
theorem native_resolution_eval_d (A : TopRep k G) (n : ℕ)
    (f : resolutionX A (n+1)) :
    (d A (n+1)).hom f 1 = f - (d A n).hom (f 1) := by
  rw [hom_d_succ]
  rfl

theorem native_resolution_exact (A : TopRep k G) (n : ℕ)
    (f : resolutionX A (n+1)) :
    (d A (n+1)).hom f = 0 ↔ ∃ x : resolutionX A n, (d A n).hom x = f := by
  constructor
  · intro h
    have h' := congrArg (fun f : resolutionX A (n+2) ↦ f 1) h
    rw [native_resolution_eval_d] at h'
    change f - (d A n).hom (f 1) = 0 at h'
    exact ⟨f 1, (sub_eq_zero.mp h').symm⟩
  · rintro ⟨x, rfl⟩
    have h := congrArg (fun f : resolutionX A n ⟶ resolutionX A (n+2) ↦ f.hom x)
      (d_comp_d A n)
    exact h

theorem native_resolution_augmentation_injective (A : TopRep k G) :
    Function.Injective (d A 0).hom := by
  intro a b h
  have h' := congrArg (fun f : resolutionX A 1 ↦ f 1) h
  exact h'



end General

section Field

variable (K Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "D" => DiscreteGaloisModule K Ω

instance fieldGaloisModuleContainsZero :
    ObjectProperty.ContainsZero (fun A : Rep.{v} ℤ G ↦ ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a)) where
  exists_zero := by
    let Z : Rep.{v} ℤ G := Rep.of (Representation.trivial ℤ G (PUnit.{v+1}))
    have hz : IsZero Z := (Rep.isZero_iff Z).2 inferInstance
    let : Subsingleton Z.V := (Rep.isZero_iff Z).1 hz
    refine ⟨Z,hz,fun a ↦ ?_⟩
    have he : (fun g : G ↦ Z.ρ g a) = fun _ ↦ a :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [he]
    exact IsLocallyConstant.const _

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
  ⟨underlyingRep A, fun a ↦
    (IsLocallyConstant.iff_continuous _).mpr (hA.comp (continuous_id.prodMk (continuous_const (y := a))))⟩

/-- Forget only the topology of an equivariant map. -/
def fieldGaloisOfTopMap {A B : TopRep.{v} ℤ G}
    [DiscreteTopology (A : Type v)] [DiscreteTopology (B : Type v)]
    {hA : Continuous (fun z : G × A ↦ A.ρ z.1 z.2)}
    {hB : Continuous (fun z : G × B ↦ B.ρ z.1 z.2)} (f : A ⟶ B) :
    fieldGaloisOfTop K Ω A hA ⟶ fieldGaloisOfTop K Ω B hB := by
  letI : Module ℤ (A : Type v) := A.hV2
  letI : Module ℤ (B : Type v) := B.hV2
  exact ObjectProperty.homMk (Rep.ofHom f.hom.toIntertwiningMap)

/-- The actual nth homogeneous term is a discrete Galois module. -/
def fieldGaloisResolutionTerm (M : D) (n : ℕ) : D := by
  let A := fieldGaloisTopRep K Ω M
  letI := resolution_discrete A n
  exact fieldGaloisOfTop K Ω (resolutionX A n)
    (resolutionJointAction_continuous A (fieldGaloisTopRep_action_continuous K Ω M) n)

/-- The degree-zero term retains exactly the initial discrete representation. -/
def fieldGaloisResolutionTermZeroIso (M : D) :
    fieldGaloisResolutionTerm K Ω M 0 ≅ M :=
  Iso.refl M

/-- Native differential, regarded as a morphism of discrete Galois modules. -/
def fieldGaloisResolutionD (M : D) (n : ℕ) :
    fieldGaloisResolutionTerm K Ω M n ⟶ fieldGaloisResolutionTerm K Ω M (n+1) := by
  let A := fieldGaloisTopRep K Ω M
  letI := resolution_discrete A n
  letI := resolution_discrete A (n+1)
  exact fieldGaloisOfTopMap K Ω
    (hA := resolutionJointAction_continuous A (fieldGaloisTopRep_action_continuous K Ω M) n)
    (hB := resolutionJointAction_continuous A (fieldGaloisTopRep_action_continuous K Ω M) (n+1))
    (TopRep.d A n)

theorem fieldGaloisResolutionD_comp (M : D) (n : ℕ) :
    fieldGaloisResolutionD K Ω M n ≫ fieldGaloisResolutionD K Ω M (n+1) = 0 := by
  apply ObjectProperty.hom_ext
  ext x
  exact congrArg (fun f : resolutionX (fieldGaloisTopRep K Ω M) n ⟶
    resolutionX (fieldGaloisTopRep K Ω M) (n+2) ↦ f.hom x)
    (d_comp_d (fieldGaloisTopRep K Ω M) n)

/-- The degreewise map induced by any coefficient morphism. -/
def fieldGaloisResolutionMap {M N : D} (f : M ⟶ N) (n : ℕ) :
    fieldGaloisResolutionTerm K Ω M n ⟶ fieldGaloisResolutionTerm K Ω N n := by
  letI := resolution_discrete (fieldGaloisTopRep K Ω M) n
  letI := resolution_discrete (fieldGaloisTopRep K Ω N) n
  exact fieldGaloisOfTopMap K Ω
    (hA := resolutionJointAction_continuous (fieldGaloisTopRep K Ω M)
      (fieldGaloisTopRep_action_continuous K Ω M) n)
    (hB := resolutionJointAction_continuous (fieldGaloisTopRep K Ω N)
      (fieldGaloisTopRep_action_continuous K Ω N) n)
    (resolutionMap (ContinuousMonoidHom.id G)
    (fieldGaloisTopRepMap K Ω f) n)

theorem fieldGaloisResolutionMap_comm {M N : D} (f : M ⟶ N) (n : ℕ) :
    fieldGaloisResolutionMap K Ω f n ≫ fieldGaloisResolutionD K Ω N n =
      fieldGaloisResolutionD K Ω M n ≫ fieldGaloisResolutionMap K Ω f (n+1) := by
  apply ObjectProperty.hom_ext
  ext x
  exact congrArg (fun g : resolutionX (fieldGaloisTopRep K Ω M) n ⟶
    resolutionX (fieldGaloisTopRep K Ω N) (n+1) ↦ g.hom x)
    (resolutionMap_comp_d (ContinuousMonoidHom.id G) (fieldGaloisTopRepMap K Ω f) n)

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

end TruthMines.Core.Geometry.EtaleMotives
