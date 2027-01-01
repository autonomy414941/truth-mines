module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleCech
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtalePicardH1
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleLineBundleClass

/-!
# The actual Picard comparison and finite Chern class compatibility

The canonical morphism of the étale and pro-étale topoi induces precisely
the established comparison on the genuine geometric Picard group.
-/

@[expose] public section
open CategoryTheory Limits Opposite MorphismProperty _root_.AlgebraicGeometry Abelian
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
open TopologicalSpace
variable (X : Scheme.{u})

theorem coefficientPull_comparison (Q : X.Etale) (U : X.Opens) (h : ∀ x : Q.left, Q.hom x ∈ U)
    (r : (Zgm X).obj.obj (op U)) :
    ULift.up (coefficientPull Q U h r) =
      (gmProEtaleSheaf X).obj.map (openFactorPro ((incl X).obj Q) U h).op ((coeff (op U)).symm r) := by
  change (gmProEtaleSheaf X).obj.map ((incl X).map (openFactor Q U h)).op
      ((coeff (op U)).symm r) = _
  have E : (incl X).map (openFactor Q U h) = openFactorPro ((incl X).obj Q) U h :=
    openArrowUniquePro _ _
  rw [E]
  rfl

variable (M : X.Modules) (hM : IsRankOneSchemeModule M)
abbrev smallChoices := extendedChoices (ZCharts M)

def zChartExtend (U : X.Etaleᵒᵖ) (p : (smallChoices X M).obj U) :
    (proEtaleFrameChoices M).obj ((incl X).op.obj U) :=
  ULift.up ⟨p.2.1.val,fun x => p.2.1.prop (p.2.2 x)⟩

theorem zChartExtend_natural {U V : X.Etaleᵒᵖ} (f : U ⟶ V) (p : (smallChoices X M).obj U) :
    zChartExtend X M V ((smallChoices X M).map f p) =
      (proEtaleFrameChoices M).map ((incl X).op.map f) (zChartExtend X M U p) := by
  apply ULift.ext
  apply Subtype.ext
  rfl

abbrev etChartCocycle := extendedCocycle ((FT M hM).cocycle.refine (zChartToFrame M))

theorem zChartExtend_cocycle (U : X.Etaleᵒᵖ) (p q : (smallChoices X M).obj U) :
    (gmUnit X).hom.app U (ULift.up ((etChartCocycle X M hM).val U p q)) =
      (proEtaleFrameCocycle M).val ((incl X).op.obj U)
        (zChartExtend X M U p) (zChartExtend X M U q) := by
  let W := p.1 ⊓ q.1
  have hp : W ≤ p.2.1.val.1 := inf_le_left.trans p.2.1.prop
  have hq : W ≤ q.2.1.val.1 := inf_le_right.trans q.2.1.prop
  have hW : ∀ x : U.unop.left, U.unop.hom x ∈ W := fun x => ⟨p.2.2 x,q.2.2 x⟩
  change ULift.up (coefficientPull U.unop W hW
    ((FT M hM).delta (op W) (openFrameSection M p.2.1.val.2 hp)
      (openFrameSection M q.2.1.val.2 hq))) =
    ULift.up (Additive.ofMul (proEtaleFrameRatio (zChartExtend X M U p) (zChartExtend X M U q)))
  rw [delta_openFrameSection,coefficientPull_comparison]
  have h' : ∀ x : ((incl X).obj U.unop).left, ((incl X).obj U.unop).hom x ∈ W := hW
  have e := coeff_pull_eq ((incl X).obj U.unop) W h'
    (openFrameTransition p.2.1.val.2 q.2.1.val.2 hp hq)
  have h : (⊤ : ((incl X).obj U.unop).left.Opens) ≤ ((incl X).obj U.unop).hom ⁻¹ᵁ W :=
    fun x _ => hW x
  exact e.trans (congrArg (fun z => ULift.up (Additive.ofMul z))
    (proEtaleFrameRatio_smaller (zChartExtend X M U p) (zChartExtend X M U q) W hp hq h))

theorem gmCohomComparison_lineBundle (L : SiteLineBundle X.sheaf) :
    gmCohomComparison X 1 (lineBundleEtaleClass L) =
      lineBundleProEtaleClass L.1 ((locallyInhabited_frame_iff_scheme L.1).1 L.2) := by
  let hL := (locallyInhabited_frame_iff_scheme L.1).1 L.2
  let P := smallChoices X L.1
  let Q := proEtaleFrameChoices L.1
  have hP := extendedChoices_locallyInhabited (ZCharts L.1) (zCharts_locallyInhabited L.1 hL)
  have hQ := proEtaleFrameChoices_locallyInhabited L.1 hL
  have he := crossCocycleClass X P Q (zChartExtend X L.1) (zChartExtend_natural X L.1)
    (gmUnit X) (etChartCocycle X L.1 hL) (proEtaleFrameCocycle L.1)
      (zChartExtend_cocycle X L.1 hL) hP hQ
  have hclass : cocycleClass P X.smallEtaleTopology (gmSheaf X) hP (etChartCocycle X L.1 hL) =
      lineBundleEtaleClass L := by
    exact extendedClass_refine ((FT L.1 hL).cocycle) (zChartToFrame L.1)
      L.2 (zCharts_locallyInhabited L.1 hL)
  rw [hclass] at he
  exact he

theorem gmCohomComparison_picard (x : (gmSheaf X).H 1) :
    gmCohomComparison X 1 x = etaleProEtalePicardComparison X x := by
  obtain ⟨a,rfl⟩ := (picardAddEquivEtaleH1 X).surjective x
  obtain ⟨L,rfl⟩ := sitePicardMk_surjective X.sheaf a
  change gmCohomComparison X 1 (lineBundleEtaleClass L) =
    etaleProEtalePicardComparison X (lineBundleEtaleClass L)
  rw [etaleProEtalePicardComparison_lineBundle]
  exact gmCohomComparison_lineBundle X L

/-- The ordinary étale finite first Chern class, i.e. the native connecting
map for the actual Kummer sequence applied to the actual Picard class. -/
def etaleLineBundleChern (L : SiteLineBundle X.sheaf) (m : ℕ)
    (hm : IsUnit (m : Γ(X, ⊤))) : (muSheaf X m).H 2 :=
  Sheaf.H.δ (kummerShortComplex_shortExact X m hm) 1 2 rfl (lineBundleEtaleClass L)

/-- The genuine site comparison sends the classical finite étale Chern
class to the previously defined native finite pro-étale Chern class,
with exactly the same frame and Kummer boundary orientation. -/
theorem etaleLineBundleChern_compare (L : SiteLineBundle X.sheaf)
    (l n : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X,⊤))) :
    muCohomComparison X (l^n) 2
      (etaleLineBundleChern X L (l^n) (by simpa only [Nat.cast_pow] using hu.pow n)) =
      finiteLineBundleChern L.1 ((locallyInhabited_frame_iff_scheme L.1).1 L.2) l hl hu n := by
  rw [etaleLineBundleChern,kummerCompare_natural,gmCohomComparison_lineBundle,finiteLineBundleChern]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
