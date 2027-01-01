/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousRep
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeCoinducedAcyclic
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! The canonical continuous coinduction of a discrete module,
using the actual first homogeneous resolution term of the trivial
representation. It is right adjoint to forgetting the action,
exact, and gives enough injectives in the full continuous category. -/

@[expose] public noncomputable section

open CategoryTheory Limits TopRep ContRepresentation _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false

/-- The genuine homogeneous continuous-function module on a trivial
coefficient module, with its discrete continuous action. -/
abbrev discreteContinuousCoinduced (V : ModuleCat.{0} ℤ) : DiscreteContinuousRep G :=
  ⟨nativeCoinducedRep (Rep.trivial ℤ G V),
    nativeCoinducedOrbit_locallyConstant _ (fun a => IsLocallyConstant.const a)⟩

/-- The coinduced coefficient map is the actual native continuous
resolution map, forgetting just its topology. -/
def discreteContinuousCoinducedMap {V W : ModuleCat.{0} ℤ} (f : V ⟶ W) :
    discreteContinuousCoinduced G V ⟶ discreteContinuousCoinduced G W := by
  letI : Module ℤ ((discreteContinuousCoinduced G V).obj : Type) := (discreteContinuousCoinduced G V).obj.hV2
  letI : Module ℤ ((discreteContinuousCoinduced G W).obj : Type) := (discreteContinuousCoinduced G W).obj.hV2
  exact ObjectProperty.homMk (Rep.ofHom
    (resolutionMap (ContinuousMonoidHom.id G)
      (discreteTopHom (f := MonoidHom.id G) ((Rep.trivialFunctor ℤ G).map f)) 1).hom.toIntertwiningMap)

@[simp]
theorem discreteContinuousCoinducedMap_apply {V W : ModuleCat.{0} ℤ} (f : V ⟶ W)
    (a : (discreteContinuousCoinduced G V).obj) (t : G) :
    (discreteContinuousCoinducedMap G f).hom.hom a t = f (a t) := rfl

abbrev discreteContinuousCoinduction : ModuleCat.{0} ℤ ⥤ DiscreteContinuousRep G where
  obj := discreteContinuousCoinduced G
  map := discreteContinuousCoinducedMap G
  map_id V := by apply ObjectProperty.hom_ext; ext a t; rfl
  map_comp f g := by apply ObjectProperty.hom_ext; ext a t; rfl

instance discreteContinuousCoinductionAdditive :
    (discreteContinuousCoinduction G).Additive where
  map_add := by intros; apply ObjectProperty.hom_ext; ext a t; rfl

/-- The unit of coinduction: the orbit map with inverse argument, in
the native left-translation convention for homogeneous functions. -/
def discreteContinuousCoinductionUnit (A : DiscreteContinuousRep G) :
    A ⟶ (discreteContinuousCoinduction G).obj ((discreteContinuousForget G).obj A) := by
  letI : Module ℤ (A.obj : Type) := A.obj.hV2
  letI : TopologicalSpace (A.obj : Type) := ⊥
  letI : Module ℤ (((discreteContinuousCoinduction G).obj ((discreteContinuousForget G).obj A)).obj : Type) :=
    ((discreteContinuousCoinduction G).obj ((discreteContinuousForget G).obj A)).obj.hV2
  exact ObjectProperty.homMk (Rep.ofHom ⟨{
    toFun := fun a => ⟨fun t => A.obj.ρ t⁻¹ a, (A.property a).continuous.comp continuous_inv⟩
    map_add' := by intro a b; ext t; simp
    map_smul' := by intro c a; ext t; simp },
    fun g => by
      apply LinearMap.ext
      intro a
      apply ContinuousMap.ext
      intro t
      change A.obj.ρ t⁻¹ (A.obj.ρ g a) = A.obj.ρ (g⁻¹*t)⁻¹ a
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]⟩)

@[simp]
theorem discreteContinuousCoinductionUnit_apply (A : DiscreteContinuousRep G)
    (a : A.obj) (t : G) :
    (discreteContinuousCoinductionUnit G A).hom.hom a t = A.obj.ρ t⁻¹ a := rfl

/-- The counit is evaluation at the identity, as an actual integral
linear morphism. -/
def discreteContinuousCoinductionCounit (V : ModuleCat.{0} ℤ) :
    (discreteContinuousForget G).obj ((discreteContinuousCoinduction G).obj V) ⟶ V := by
  letI : Module ℤ ((discreteContinuousForget G).obj ((discreteContinuousCoinduction G).obj V) : Type) :=
    ((discreteContinuousForget G).obj ((discreteContinuousCoinduction G).obj V)).isModule
  exact ModuleCat.ofHom {
    toFun := fun a => (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from a) 1
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- Continuous coinduction is right adjoint to the exact underlying
module functor. -/
def discreteContinuousCoinductionAdjunction :
    discreteContinuousForget G ⊣ discreteContinuousCoinduction G where
  unit :=
    { app := discreteContinuousCoinductionUnit G
      naturality := by
        intro A B f
        apply ObjectProperty.hom_ext
        ext a
        apply ContinuousMap.ext
        intro t
        change B.obj.ρ t⁻¹ (f.hom.hom a) = f.hom.hom (A.obj.ρ t⁻¹ a)
        exact (Rep.hom_comm_apply f.hom t⁻¹ a).symm }
  counit :=
    { app := discreteContinuousCoinductionCounit G
      naturality := by intro V W f; ext a; rfl }
  left_triangle_components := by
    intro A
    ext a
    change A.obj.ρ (1 : G)⁻¹ a = a
    simp
  right_triangle_components := by
    intro V
    let B := discreteContinuousCoinduced G V
    letI : Module ℤ (B.obj : Type) := B.obj.hV2
    change discreteContinuousCoinductionUnit G B ≫
      discreteContinuousCoinducedMap G (discreteContinuousCoinductionCounit G V) = 𝟙 B
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply ContinuousMap.ext
    intro t
    change a ((t⁻¹)⁻¹*1) = a t
    simp

instance discreteContinuousCoinductionRightAdjoint :
    (discreteContinuousCoinduction G).IsRightAdjoint :=
  (discreteContinuousCoinductionAdjunction G).isRightAdjoint

instance discreteContinuousEnoughInjectives : EnoughInjectives (DiscreteContinuousRep G) :=
  EnoughInjectives.of_adjunction (discreteContinuousCoinductionAdjunction G)

instance discreteContinuousCoinductionPreservesInjectives :
    (discreteContinuousCoinduction G).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (discreteContinuousCoinductionAdjunction G)

/-- A surjection of discrete coefficient modules is still a surjection
on continuous functions: compose with any set-theoretic section,
which is continuous for the discrete source. -/
instance discreteContinuousCoinductionPreservesEpis :
    (discreteContinuousCoinduction G).PreservesEpimorphisms where
  preserves {V W} f hf := (discreteContinuous_epi_iff G _).2 (by
    intro b
    have hs := (ModuleCat.epi_iff_surjective f).1 hf
    let s : discreteTopRep (Rep.trivial ℤ G W) → discreteTopRep (Rep.trivial ℤ G V) :=
      Function.surjInv hs
    have hc : Continuous s := continuous_of_discreteTopology
    refine ⟨(show C(G, discreteTopRep (Rep.trivial ℤ G V)) from ⟨s ∘ b, hc.comp b.continuous⟩), ?_⟩
    apply ContinuousMap.ext
    intro t
    exact Function.rightInverse_surjInv hs (b t))

instance discreteContinuousCoinductionPreservesHomology :
    (discreteContinuousCoinduction G).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance discreteContinuousCoinductionPreservesFiniteColimits :
    PreservesFiniteColimits (discreteContinuousCoinduction G) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The actual invariants functor on the full continuous category. -/
abbrev discreteContinuousInvariants : DiscreteContinuousRep G ⥤ ModuleCat.{0} ℤ :=
  discreteContinuousInclusion G ⋙ Rep.invariantsFunctor ℤ G

/-- Invariants of a coinduced function are exactly constant functions;
evaluation at the identity recovers the genuine coefficient module. -/
def discreteContinuousCoinductionInvariantsIso :
    discreteContinuousCoinduction G ⋙ discreteContinuousInvariants G ≅ 𝟭 (ModuleCat.{0} ℤ) :=
  NatIso.ofComponents (fun V => by
    let B := (discreteContinuousCoinduced G V).obj
    letI : Module ℤ (B : Type) := B.hV2
    let I := B.ρ.invariants
    letI : Module ℤ (I : Type) := I.module
    let h : I →ₗ[ℤ] V :=
      { toFun := fun a => (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from a.val) 1
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let k : V →ₗ[ℤ] I :=
      { toFun := fun v => ⟨(show C(G, discreteTopRep (Rep.trivial ℤ G V)) from
          ⟨fun _ => v, continuous_const⟩), fun g => by
            apply ContinuousMap.ext
            intro t
            rfl⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine {
      hom := @ModuleCat.ofHom ℤ _ (I : Type) (V : Type) _ I.module _ V.isModule h
      inv := @ModuleCat.ofHom ℤ _ (V : Type) (I : Type) _ V.isModule _ I.module k
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      have he := congrArg (fun b : B => (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from b) t)
        (a.property t)
      change (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from a.val) (t⁻¹*t) =
        (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from a.val) t at he
      change (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from a.val) 1 =
        (show C(G, discreteTopRep (Rep.trivial ℤ G V)) from a.val) t
      simpa using he
    · ext a
      rfl) (by intro V W f; ext a; rfl)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
