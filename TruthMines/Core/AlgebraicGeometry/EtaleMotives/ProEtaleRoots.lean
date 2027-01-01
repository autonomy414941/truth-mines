module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicConstantComparison
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricRootSections

/-!
# Actual roots-of-unity sheaves on the small pro-étale site

Reuse the native multiplicative group presheaf and its representability
from the étale Kummer construction, now on the small pro-étale site.
The roots of unity are the actual kernel of the power map of this
multiplicative group sheaf.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
universe u

noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The existing representable multiplicative group is a sheaf on the
big pro-étale topology. -/
theorem isSheaf_gmTypePresheaf_proetale :
    Presieve.IsSheaf Scheme.proetaleTopology.{u} gmTypePresheaf.{u} := by
  rw [← isSheaf_iff_isSheaf_of_type]
  rw [Presheaf.isSheaf_of_iso_iff gmTypePresheafIsoYoneda]
  rw [isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

variable (X : Scheme.{u})

/-- The actual multiplicative group sheaf on the small pro-étale site. -/
def gmProEtaleLower : Sheaf (Scheme.ProEt.topology X) Ab.{u} where
  obj := (proForget X).op ⋙ gmCommGrpPresheaf.{u} ⋙ CommGrpCat.toAddCommGrp.{u}
  property := by
    apply Presheaf.isSheaf_of_isSheaf_comp (Scheme.ProEt.topology X) _
      (forget Ab.{u})
    have hcomp : Presieve.IsSheaf (Scheme.ProEt.topology X)
        ((proForget X).op ⋙ gmTypePresheaf.{u}) :=
      (proForget X).op_comp_isSheaf_of_isSheaf_type _
        isSheaf_gmTypePresheaf_proetale
    have hiso : ((proForget X).op ⋙ gmTypePresheaf.{u}) ≅
        (((proForget X).op ⋙ gmCommGrpPresheaf.{u} ⋙ CommGrpCat.toAddCommGrp.{u}) ⋙
          forget Ab.{u}) :=
      NatIso.ofComponents
        (fun U => Equiv.toIso (Additive.ofMul : Γ(U.unop.left, ⊤)ˣ ≃ _))
        (by intro U V f; rfl)
    exact (Presheaf.isSheaf_of_iso_iff hiso).mp
      ((isSheaf_iff_isSheaf_of_type (Scheme.ProEt.topology X) _).mpr hcomp)

/-- The same actual multiplicative group, in the coefficient universe of
the native adic cohomology. -/
abbrev gmProEtaleSheaf : proAb X :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u+1}).obj (gmProEtaleLower X)

def gmProEtalePower (n : ℕ) : gmProEtaleSheaf X ⟶ gmProEtaleSheaf X :=
  n • 𝟙 _

@[simp] lemma gmProEtalePower_app (n : ℕ) (U : X.ProEtᵒᵖ)
    (a : ULift.{u+1} (Additive (Γ(U.unop.left, ⊤)ˣ))) :
    (gmProEtalePower X n).hom.app U a =
      ULift.up (Additive.ofMul (Additive.toMul a.down ^ n)) := by
  change n • a = ULift.up _
  apply ULift.ext
  change n • a.down = _
  simp [ofMul_pow]

/-- The actual roots-of-unity sheaf, as the categorical kernel of the
power map of the existing multiplicative group object. -/
abbrev muProEtaleSheaf (n : ℕ) : proAb X := kernel (gmProEtalePower X n)

abbrev muProEtaleInclusion (n : ℕ) : muProEtaleSheaf X n ⟶ gmProEtaleSheaf X :=
  kernel.ι _

/-- The image in actual global units of a section of the roots-of-unity
sheaf is an actual n-th root of unity. -/
def muProEtaleRoot (n : ℕ) (U : X.ProEtᵒᵖ) (a : (muProEtaleSheaf X n).obj.obj U) :
    rootsOfUnity n Γ(U.unop.left, ⊤) := by
  let z : ULift.{u+1} (Additive (Γ(U.unop.left, ⊤)ˣ)) :=
    (muProEtaleInclusion X n).hom.app U a
  refine ⟨Additive.toMul z.down, (mem_rootsOfUnity n _).mpr ?_⟩
  have e := congrArg (fun f : muProEtaleSheaf X n ⟶ gmProEtaleSheaf X =>
    f.hom.app U a) (kernel.condition (gmProEtalePower X n))
  change (gmProEtalePower X n).hom.app U z = 0 at e
  rw [gmProEtalePower_app] at e
  exact congrArg (fun q : ULift.{u+1} (Additive (Γ(U.unop.left, ⊤)ˣ)) =>
    Additive.toMul q.down) e

/-- The section-to-unit identification is faithful, because the kernel
inclusion is monic even after taking sections over each object. -/
theorem muProEtaleRoot_injective (n : ℕ) (U : X.ProEtᵒᵖ) :
    Function.Injective (muProEtaleRoot X n U) := by
  have _ : Mono (muProEtaleInclusion X n).hom :=
    inferInstanceAs (Mono ((sheafToPresheaf _ _).map (muProEtaleInclusion X n)))
  have hm : Mono ((muProEtaleInclusion X n).hom.app U) :=
    inferInstanceAs (Mono (((evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U).map
      (muProEtaleInclusion X n).hom))
  intro a b h
  apply ((AddCommGrpCat.mono_iff_injective ((muProEtaleInclusion X n).hom.app U)).mp hm)
  apply ULift.ext
  apply Additive.toMul.injective
  exact congrArg Subtype.val h

/-- The root identification uses actual restriction of the ring of
global sections. -/
theorem muProEtaleRoot_restrict (n : ℕ) {U V : X.ProEtᵒᵖ} (f : U ⟶ V)
    (a : (muProEtaleSheaf X n).obj.obj U) :
    muProEtaleRoot X n V ((muProEtaleSheaf X n).obj.map f a) =
      restrictRootsOfUnity f.unop.left.appTop.hom n (muProEtaleRoot X n U a) := by
  apply Subtype.ext
  apply Units.ext
  have e := congrArg
    (fun k : (muProEtaleSheaf X n).obj.obj U ⟶ (gmProEtaleSheaf X).obj.obj V =>
      k a) ((muProEtaleInclusion X n).hom.naturality f)
  exact congrArg (fun q : ULift.{u+1} (Additive (Γ(V.unop.left, ⊤)ˣ)) =>
    ((Additive.toMul q.down : Γ(V.unop.left, ⊤)ˣ) : Γ(V.unop.left, ⊤))) e

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
