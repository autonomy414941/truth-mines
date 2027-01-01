module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldEtaleCovers
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldCohomology
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# The Galois site of a field

Transport the native affine étale topology along the finite Galois
equivalence and identify its covers by joint surjectivity. This gives
an equivalence of sites and of their abelian sheaf categories, and
identifies the geometric fibres with the point used for the existing
field étale cohomology theory.

The comparison with arbitrary discrete continuous Galois modules is
constructed in FieldGaloisModuleEquivalence using this site equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u v

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The Grothendieck topology on finite continuous Galois sets transported
from the native affine étale site. The following characterization identifies
it as the topology of jointly surjective covering families. -/
def finiteGaloisTopology : GrothendieckTopology (FiniteGaloisAction K Ω) :=
  (affineEtaleGaloisEquiv K Ω).inverse.inducedTopology
    (Scheme.AffineEtale.topology (Spec (CommRingCat.of K)))

omit [IsSepClosure K Ω] in
private theorem jointlySurjective_via_equivalence {C : Type*} [Category* C]
    (E : C ≌ FiniteGaloisAction K Ω) {I : Type v} {X : FiniteGaloisAction K Ω}
    {Y : I → FiniteGaloisAction K Ω} (f : ∀ i, Y i ⟶ X) :
    (∀ b : ((E.inverse ⋙ E.functor).obj X).obj.V,
      ∃ i, ∃ a : ((E.inverse ⋙ E.functor).obj (Y i)).obj.V,
        ((E.inverse ⋙ E.functor).map (f i)).hom.hom a = b) ↔
      ∀ b : X.obj.V, ∃ i, ∃ a : (Y i).obj.V, (f i).hom.hom a = b := by
  classical
  let e (Z : FiniteGaloisAction K Ω) : (E.inverse ⋙ E.functor).obj Z ≅ Z := E.counitIso.app Z
  constructor
  · intro h b
    obtain ⟨i, a, ha⟩ := h ((e X).inv.hom.hom b)
    refine ⟨i, (e (Y i)).hom.hom a, ?_⟩
    have hn := congrArg (fun m ↦ m.hom.hom a) (E.counitIso.hom.naturality (f i))
    change (e X).hom.hom (((E.inverse ⋙ E.functor).map (f i)).hom.hom a) =
      (f i).hom.hom ((e (Y i)).hom.hom a) at hn
    rw [← hn, ha]
    exact congrArg (fun m ↦ m.hom.hom b) (e X).inv_hom_id
  · intro h b
    obtain ⟨i, a, ha⟩ := h ((e X).hom.hom b)
    refine ⟨i, (e (Y i)).inv.hom.hom a, ?_⟩
    have hn := congrArg (fun m ↦ m.hom.hom a) (E.counitIso.inv.naturality (f i))
    change (e X).inv.hom.hom ((f i).hom.hom a) =
      ((E.inverse ⋙ E.functor).map (f i)).hom.hom ((e (Y i)).inv.hom.hom a) at hn
    rw [← hn, ha]
    exact congrArg (fun m ↦ m.hom.hom b) (e X).hom_inv_id

/-- The transported topology on finite Galois sets has precisely the
jointly surjective covering families. -/
theorem finiteGaloisTopology_cover_iff {I : Type v} {X : FiniteGaloisAction K Ω}
    {Y : I → FiniteGaloisAction K Ω} (f : ∀ i, Y i ⟶ X) :
    Sieve.ofArrows Y f ∈ finiteGaloisTopology K Ω X ↔
      ∀ b : X.obj.V, ∃ i, ∃ a : (Y i).obj.V, (f i).hom.hom a = b := by
  rw [finiteGaloisTopology, Functor.mem_inducedTopology_iff_of_isCoverDense,
    Sieve.functorPushforward_ofArrows, affineEtale_cover_iff_galois K Ω]
  exact jointlySurjective_via_equivalence K Ω (affineEtaleGaloisEquiv K Ω) f

/-- Both directions of the equivalence of underlying categories identify
the corresponding sites. -/
instance : (affineEtaleGaloisEquiv K Ω).functor.IsDenseSubsite
    (Scheme.AffineEtale.topology (Spec (CommRingCat.of K))) (finiteGaloisTopology K Ω) := by
  unfold finiteGaloisTopology
  infer_instance

instance : (affineEtaleGaloisEquiv K Ω).inverse.IsDenseSubsite
    (finiteGaloisTopology K Ω) (Scheme.AffineEtale.topology (Spec (CommRingCat.of K))) := by
  unfold finiteGaloisTopology
  infer_instance

/-- Actual étale abelian sheaves over the field are equivalent to abelian
sheaves on the finite Galois site. -/
def fieldEtaleAbSheafGaloisSiteEquiv :
    Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u} ≌
      Sheaf (finiteGaloisTopology K Ω) AddCommGrpCat.{u} :=
  (Scheme.AffineEtale.sheafEquiv (Spec (CommRingCat.of K)) AddCommGrpCat.{u}).symm.trans
    (CategoryTheory.Equivalence.sheafCongr _ _ (affineEtaleGaloisEquiv K Ω) _)

/-- The native point of the small étale site determined by the separable
closure. -/
def fieldEtalePoint : (Spec (CommRingCat.of K)).smallEtaleTopology.Point :=
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

/-- On native affine étale objects the geometric fibre of the Galois
equivalence is identified with the fibre of the native étale point. -/
def affineGaloisPointEquiv (X : (Spec (CommRingCat.of K)).AffineEtale) :
    ((affineEtaleGaloisEquiv K Ω).functor.obj X).obj.V ≃
      (fieldEtalePoint K Ω).fiber.obj ((Scheme.AffineEtale.Spec _).obj X) :=
  schemePointsEquiv K Ω ((affineEtaleToFiniteScheme K).obj X)

/-- The fibre comparison with the native étale point is natural in all
affine étale morphisms. -/
theorem affineGaloisPointEquiv_natural {X Y : (Spec (CommRingCat.of K)).AffineEtale}
    (f : X ⟶ Y) (b : ((affineEtaleGaloisEquiv K Ω).functor.obj X).obj.V) :
    affineGaloisPointEquiv K Ω Y (((affineEtaleGaloisEquiv K Ω).functor.map f).hom.hom b) =
      (fieldEtalePoint K Ω).fiber.map ((Scheme.AffineEtale.Spec _).map f)
        (affineGaloisPointEquiv K Ω X b) :=
  schemePointsEquiv_natural K Ω ((affineEtaleToFiniteScheme K).map f) b

/-- The fibre comparison with the native étale point is Galois equivariant
for precomposition by the spectrum of the automorphism. -/
theorem affineGaloisPointEquiv_smul (X : (Spec (CommRingCat.of K)).AffineEtale)
    (g : Ω ≃ₐ[K] Ω) (b : ((affineEtaleGaloisEquiv K Ω).functor.obj X).obj.V) :
    affineGaloisPointEquiv K Ω X (g • b) =
      geometricPointMap K Ω g ≫ affineGaloisPointEquiv K Ω X b :=
  schemePointsEquiv_smul K Ω ((affineEtaleToFiniteScheme K).obj X) g b

/-- The geometric fibre comparison agrees with the Galois objects of the
existing étale field cohomology package. -/
def galoisSpecFiberEquiv (L : Type u) [Field L] [Algebra K L] [Module.Finite K L]
    [IsGalois K L] :
    (L →ₐ[K] Ω) ≃ (fieldEtalePoint K Ω).fiber.obj (galoisSpecObj K L) := by
  let : Algebra.Etale K L := algebraEtale_of_finite_isSeparable K L
  exact algebraSchemePointsEquiv K Ω (CommAlgCat.FiniteEtale.of K L)

/-- The automorphisms used in finite Galois descent act on its genuine
geometric fibre by precomposition of the corresponding algebra maps. -/
theorem galoisSpecFiberEquiv_map (L : Type u) [Field L] [Algebra K L]
    [Module.Finite K L] [IsGalois K L] (σ : L ≃ₐ[K] L) (b : L →ₐ[K] Ω) :
    (fieldEtalePoint K Ω).fiber.map (galoisAutMor K L σ)
      (galoisSpecFiberEquiv K Ω L b) =
        galoisSpecFiberEquiv K Ω L (b.comp σ.toAlgHom) :=
  ((algSpec (CommRingCat.of K)).map_comp (CommAlgCat.ofHom b).op
    (CommAlgCat.ofHom σ.toAlgHom).op).symm

/-- Finite Galois refinements of the terminal object's covering sieves
carry points of the actual étale fibre, as required for the field stalk
comparison. -/
theorem fieldCover_galoisRefinement_hasPoint
    (R : Sieve (terminalEtale (Spec (CommRingCat.of K))))
    (hR : R ∈ (Spec (CommRingCat.of K)).smallEtaleTopology _) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L) (_ : IsGalois K L),
      R (galoisStructMor K L) ∧ Nonempty ((fieldEtalePoint K Ω).fiber.obj (galoisSpecObj K L)) := by
  obtain ⟨L, _, _, _, _, hL⟩ := etaleCover_exists_galois_mem K R hR
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hL,
    ⟨galoisSpecFiberEquiv K Ω L (IsSepClosed.lift : L →ₐ[K] Ω)⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
