module
public import TruthMines.Core.NumberTheory.Transcendence.Geo.An.SmoothLift
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
/-!
# The strictly henselian local case of small étale cohomology

[Stacks Lemma 59.55.1 (03QO)](https://stacks.math.columbia.edu/tag/03QO).
Global sections on the spectrum of an arbitrary henselian local ring
with separably closed residue field identify naturally with the
actual geometric stalk at the closed point, for all presheaves and
hence for sheaves. In abelian coefficients the functor is exact and
the actual small étale cohomology vanishes in every positive degree.

We reuse the existing universe-general smooth scheme lifting
theorem; the pointed section is unique by the open diagonal and
the closed-point property of a local spectrum. The colimit maps
defining the native stalk give the comparison with the terminal
object, and the established Ext/right-derived comparison then
gives vanishing of the native sheaf cohomology.
-/

@[expose] public section
open IsLocalRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal
universe u
variable {R : Type u} [CommRing R] [HenselianLocalRing R]
abbrev closedResidueMap (R : Type u) [CommRing R] [IsLocalRing R] :
    Spec (.of (ResidueField R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (residue R))

/-- The existing smooth lifting theorem, specialized to an actual pointed étale neighborhood. -/
theorem etaleResidualPointSection {V : Scheme.{u}} (v : V ⟶ Spec (.of R)) [Etale v]
    (y : Spec (.of (ResidueField R)) ⟶ V) (hy : y ≫ v = closedResidueMap R) :
    ∃ σ : Spec (.of R) ⟶ V, σ ≫ v = 𝟙 _ ∧ closedResidueMap R ≫ σ = y := by
  let p : V.pt (ResidueField R) := ⟨y⟩
  let q : (Spec (.of R)).pt R := ⟨𝟙 _⟩
  have he : v.pt p = q.map (residue R) := by
    apply Scheme.pt.ext
    change y ≫ v = closedResidueMap R ≫ 𝟙 _
    rw [Category.comp_id, hy]
  obtain ⟨z,hz,hv⟩ := (v.smoothAt p.support).exists_lift_henselian
    (p := residue R) residue_surjective he
  exact ⟨z.hom, congrArg Scheme.pt.hom hv, congrArg Scheme.pt.hom hz⟩

/-- Two sections over a local spectrum agreeing on the residue point are equal: their equalizer is open and contains the closed point. -/
theorem etaleSection_unique {V : Scheme.{u}} (v : V ⟶ Spec (.of R)) [Etale v]
    (y : Spec (.of (ResidueField R)) ⟶ V) {σ τ : Spec (.of R) ⟶ V}
    (hs : σ ≫ v = 𝟙 _) (ht : τ ≫ v = 𝟙 _)
    (hs' : closedResidueMap R ≫ σ = y) (ht' : closedResidueMap R ≫ τ = y) : σ = τ := by
  let d := pullback.lift σ τ (hs.trans ht.symm)
  let δ := pullback.diagonal v
  have hdiag : closedResidueMap R ≫ d = y ≫ δ := by
    apply pullback.hom_ext <;> simp [d,δ,hs',ht']
  have hclosed : d (closedPoint R) ∈ δ.opensRange := by
    have h₀ := congrArg (fun f : Spec (.of (ResidueField R)) ⟶ pullback v v => f default) hdiag
    change d (closedResidueMap R default) = δ (y default) at h₀
    have hρ : closedResidueMap R default = closedPoint R := by
      rw [closedResidueMap, Spec.map_apply]
      exact PrimeSpectrum.comap_residue R _
    rw [hρ] at h₀
    exact ⟨y default,h₀.symm⟩
  have hU : d ⁻¹ᵁ δ.opensRange = ⊤ := (closedPoint_mem_iff _).mp hclosed
  have hr : Set.range d ⊆ Set.range δ := by
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ d ⁻¹ᵁ δ.opensRange := by rw [hU]; trivial
    exact hx
  let q := IsOpenImmersion.lift δ d hr
  have hq := IsOpenImmersion.lift_fac δ d hr
  calc σ = d ≫ pullback.fst v v := by simp [d]
    _ = q := by rw [← hq, Category.assoc]; simp [δ,q]
    _ = d ≫ pullback.snd v v := by rw [← hq, Category.assoc]; simp [δ,q]
    _ = τ := by simp [d]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal

open Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal
universe u w
variable (R : Type u) [CommRing R] [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
/-- The genuine geometric point at the closed point, with its separably closed residue field. -/
abbrev closedGeometricPoint := Scheme.pointSmallEtale (closedResidueMap R)

def terminalGerm : (closedGeometricPoint R).fiber.obj (terminalEtale (Spec (.of R))) :=
  Over.homMk (closedResidueMap R) (by simp)

def sectionMap (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U) :
    Spec (.of R) ⟶ U.left :=
  (etaleResidualPointSection U.hom x.left x.w).choose

theorem sectionMap_over (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U) :
    sectionMap R U x ≫ U.hom = 𝟙 _ :=
  (etaleResidualPointSection U.hom x.left x.w).choose_spec.1

theorem sectionMap_residue (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U) :
    closedResidueMap R ≫ sectionMap R U x = x.left :=
  (etaleResidualPointSection U.hom x.left x.w).choose_spec.2

/-- The distinguished pointed morphism from the terminal étale neighborhood to any pointed neighborhood. -/
def pointedSection (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U) : (terminalEtale (Spec (.of R))) ⟶ U :=
  MorphismProperty.Over.homMk (sectionMap R U x) (sectionMap_over R U x) (by trivial)

theorem fiberMap_pointedSection (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U) :
    (closedGeometricPoint R).fiber.map (pointedSection R U x) (terminalGerm R) = x := by
  apply Over.OverMorphism.ext
  exact sectionMap_residue R U x

theorem pointedSection_comp {U V : (Spec (.of R)).Etale} (f : U ⟶ V) (x : (closedGeometricPoint R).fiber.obj U) :
    pointedSection R U x ≫ f = pointedSection R V ((closedGeometricPoint R).fiber.map f x) := by
  apply MorphismProperty.Over.Hom.ext
  change sectionMap R U x ≫ f.left = sectionMap R V ((closedGeometricPoint R).fiber.map f x)
  apply etaleSection_unique V.hom ((closedGeometricPoint R).fiber.map f x).left
  · have hf : f.left ≫ V.hom = U.hom := f.w
    rw [Category.assoc, hf, sectionMap_over]
  · exact sectionMap_over R V _
  · rw [← Category.assoc, sectionMap_residue]
    rfl
  · exact sectionMap_residue R V _

theorem pointedSection_terminal :
    pointedSection R (terminalEtale (Spec (.of R))) (terminalGerm R) = 𝟙 _ :=
  (isTerminalEtale (Spec (.of R))).hom_ext _ _

variable (A : Type w) [Category.{u} A] [HasColimits A]
/-- The canonical terminal-object germ is an isomorphism to the actual stalk colimit. -/
def presheafStalkIso (P : (Spec (.of R)).Etaleᵒᵖ ⥤ A) :
    P.obj (op (terminalEtale (Spec (.of R)))) ≅ (closedGeometricPoint R).presheafFiber.obj P := by
  let φ : ∀ (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U), P.obj (op U) ⟶ P.obj (op (terminalEtale (Spec (.of R)))) :=
    fun U x => P.map (pointedSection R U x).op
  have hφ : ∀ ⦃U V : (Spec (.of R)).Etale⦄ (f : U ⟶ V) (x : (closedGeometricPoint R).fiber.obj U),
      P.map f.op ≫ φ U x = φ V ((closedGeometricPoint R).fiber.map f x) := by
    intro U V f x
    dsimp [φ]
    rw [← Functor.map_comp, ← op_comp, pointedSection_comp]
    rfl
  let g := (closedGeometricPoint R).presheafFiberDesc φ hφ
  have hf (U : (Spec (.of R)).Etale) (x : (closedGeometricPoint R).fiber.obj U) :
      (closedGeometricPoint R).toPresheafFiber U x P ≫ g = φ U x :=
    (closedGeometricPoint R).toPresheafFiber_presheafFiberDesc φ hφ U x
  refine ⟨(closedGeometricPoint R).toPresheafFiber (terminalEtale (Spec (.of R))) (terminalGerm R) P, g, ?_, ?_⟩
  · rw [hf]
    dsimp [φ]
    rw [pointedSection_terminal]
    simp
  · apply (closedGeometricPoint R).presheafFiber_hom_ext
    intro U x
    rw [← Category.assoc, hf, Category.comp_id]
    dsimp [φ]
    rw [(closedGeometricPoint R).toPresheafFiber_w, fiberMap_pointedSection]

/-- The terminal sections of every sheaf are the actual closed geometric stalk, naturally in the sheaf. -/
def sheafStalkIso :
    (sheafSections (Spec (.of R)).smallEtaleTopology A).obj (op (terminalEtale (Spec (.of R)))) ≅ (closedGeometricPoint R).sheafFiber :=
  NatIso.ofComponents (fun F => presheafStalkIso R A F.obj)
    (fun f => by
      change f.hom.app (op (terminalEtale (Spec (.of R)))) ≫ (closedGeometricPoint R).toPresheafFiber (terminalEtale (Spec (.of R))) (terminalGerm R) _ =
        (closedGeometricPoint R).toPresheafFiber (terminalEtale (Spec (.of R))) (terminalGerm R) _ ≫ (closedGeometricPoint R).presheafFiber.map f.hom
      exact ((closedGeometricPoint R).toPresheafFiber_naturality f.hom (terminalEtale (Spec (.of R))) (terminalGerm R)).symm)


open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.CategoryTheory.RepresentedRightDerived
open HomologicalComplex _root_.CategoryTheory.Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
abbrev globalAbSections : Sheaf (Spec (.of R)).smallEtaleTopology Ab.{u} ⥤ Ab.{u} :=
  globalSections (Spec (.of R))

instance henselianGlobalFiniteColimits : PreservesFiniteColimits (globalAbSections R) :=
  preservesFiniteColimits_of_natIso (sheafStalkIso R Ab.{u}).symm

instance henselianGlobalAdditive : (globalAbSections R).Additive :=
  Functor.additive_of_preserves_binary_products _


theorem higherGlobalDerivedZero (F : Sheaf (Spec (.of R)).smallEtaleTopology Ab.{u}) (n : ℕ) :
    IsZero (((globalAbSections R).rightDerived (n+1)).obj F) := by
  let I := injectiveResolution F
  let G := (globalAbSections R)
  have h : IsZero (I.cocomplex.homology (n+1)) :=
    (exactAt_iff_isZero_homology _ _).1 (I.cocomplex_exactAt_succ n)
  have h' := G.map_isZero h
  have h'' : IsZero (((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology (n+1)) :=
    h'.of_iso ((I.cocomplex.sc (n+1)).mapHomologyIso G)
  exact h''.of_iso (I.isoRightDerivedObj G (n+1))

/-- All positive-degree native small étale cohomology of a strictly henselian local spectrum vanishes. -/
theorem higherEtaleCohomologyZero (F : Sheaf (Spec (.of R)).smallEtaleTopology Ab.{u}) (n : ℕ) :
    Subsingleton (etaleH (Spec (.of R)) F (n+1)) := by
  let e := rightDerivedRepresentedIso (constantGenerator (Spec (.of R))) (globalAbSections R)
    (fun F => closedGlobalHomEquiv F) (fun f g => closedGlobalHomEquiv_natural f g) (n+1)
  have h := (higherGlobalDerivedZero R F n).of_iso (e.app F).symm
  exact AddCommGrpCat.subsingleton_of_isZero h


theorem etaleSurjectiveSplits {V : Scheme.{u}} (v : V ⟶ Spec (.of R)) [Etale v] [Surjective v] :
    ∃ σ : Spec (.of R) ⟶ V, σ ≫ v = 𝟙 _ := by
  obtain ⟨x,hx⟩ := v.surjective (closedResidueMap R default)
  obtain ⟨y,hy,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed v (closedResidueMap R) x hx
  obtain ⟨σ,hσ,_⟩ := etaleResidualPointSection v y hy
  exact ⟨σ,hσ⟩

/-- The actual global-sections functor sends every short exact sequence of abelian sheaves to a short exact sequence. -/
theorem globalSectionsShortExact (C : ShortComplex (Sheaf (Spec (.of R)).smallEtaleTopology Ab.{u}))
    (hC : C.ShortExact) : (C.map (globalAbSections R)).ShortExact :=
  hC.map_of_exact _

/-- The degree-zero native étale cohomology group identifies with the actual closed stalk. -/
def etaleHZeroStalkEquiv (F : Sheaf (Spec (.of R)).smallEtaleTopology Ab.{u}) :
    etaleH (Spec (.of R)) F 0 ≃+ ((closedGeometricPoint R).sheafFiber (A := Ab.{u})).obj F :=
  (Sheaf.H.equiv₀ F (isTerminalEtale (Spec (.of R)))).trans
    ((sheafStalkIso R Ab.{u}).app F).addCommGroupIsoToAddEquiv

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal
