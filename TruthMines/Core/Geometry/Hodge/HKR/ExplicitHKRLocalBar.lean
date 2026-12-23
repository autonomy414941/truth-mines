module

public import TruthMines.Core.Geometry.Hodge.HKR.ExplicitHKRSmallBar
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Localized comparison with the smooth diagonal resolution

The two-sided signed bar localizes to a projective resolution. It
computes the existing derived multiplication extension, not a new
model of Hochschild homology. The small Koszul complex compares to both
resolutions; equal degree-zero augmentations give a chain homotopy
because its terms are projective and it is bounded below.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ExplicitHKRDetail

namespace BoundedComparison

open CategoryTheory HomologicalComplex

universe u v

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- A degreewise projective chain complex need not resolve its augmentation
for uniqueness of maps into a resolution up to homotopy. -/
def homotopyOfEqualAfterQuasiIso {K L M : ChainComplex D ℕ}
    [∀ i, Projective (K.X i)] (f g : K ⟶ L)
    (q : L ⟶ M) [QuasiIso q] (h : f ≫ q = g ≫ q) : Homotopy f g := by
  letI := HasDerivedCategory.standard D
  let e := ComplexShape.embeddingDownNat
  let K' : CochainComplex D ℤ := K.extend e
  let L' := L.extend e
  let M' := M.extend e
  let f' : K' ⟶ L' := extendMap f e
  let g' : K' ⟶ L' := extendMap g e
  let q' : L' ⟶ M' := extendMap q e
  letI : CochainComplex.IsStrictlyLE K' 0 := inferInstanceAs
    (CochainComplex.IsStrictlyLE (K.extend ComplexShape.embeddingDownNat) 0)
  letI : ∀ i, Projective (K'.X i) := fun i => inferInstanceAs (Projective ((K.extend e).X i))
  letI : K'.IsKProjective := CochainComplex.isKProjective_of_projective K' 0
  letI : QuasiIso q' := (quasiIso_extendMap_iff q e).mpr inferInstance
  letI : IsIso (DerivedCategory.Q.map q') := (DerivedCategory.isIso_Q_map_iff_quasiIso D q').mpr inferInstance
  have h' : f' ≫ q' = g' ≫ q' := by
    change extendMap f e ≫ extendMap q e = extendMap g e ≫ extendMap q e
    rw [← extendMap_comp, ← extendMap_comp, h]
  have hQ : DerivedCategory.Q.map f' = DerivedCategory.Q.map g' := by
    apply (cancel_mono (DerivedCategory.Q.map q')).mp
    rw [← Functor.map_comp, ← Functor.map_comp, h']
  let Q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  have hcomp : DerivedCategory.Qh.map (Q.map f') = DerivedCategory.Qh.map (Q.map g') := by
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso D).hom.app L')).mp
    rw [DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality, hQ]
  have hQh : Q.map f' = Q.map g' :=
    (CochainComplex.IsKProjective.Qh_map_bijective K' (Q.obj L')).injective hcomp
  exact (HomotopyCategory.homotopyOfEq f' g' hQh).ofExtend

end BoundedComparison

namespace LocalSmall

universe u
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open FreeKoszul SmallBarComparison
open TruthMines.Core.Geometry.Hodge.Hochschild
open TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
open TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul
open scoped TensorProduct ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild

section CovectorMaps

variable {S T M N : Type u} [CommRing S] [CommRing T] [Algebra S T]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

def covectorComplexMap (f : M →ₗ[S] S) (g : N →ₗ[S] S) (a : M →ₗ[S] N)
    (h : g.comp a = f) : covectorComplex f ⟶ covectorComplex g := by
  refine ChainComplex.ofHom (fun n => ModuleCat.ofHom (exteriorPower.map n a)) (fun n => ?_)
  rw [covectorComplex_d, covectorComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (h ▸ contract_map a g n x).symm

set_option backward.isDefEq.respectTransparency false in
theorem extendCovectorComplex_unit_wedge (f : M →ₗ[S] S) (n : ℕ) (v : Fin n → M) :
    (extendCovectorComplex (B := T) f).hom.f n
      ((1 : T) ⊗ₜ[S,algebraMap S T]
        (show (covectorComplex f).X n from exteriorPower.ιMulti S n v)) =
        exteriorPower.ιMulti T n (fun j => (1 : T) ⊗ₜ[S] v j) := by
  change exteriorBaseChange S T M n
    ((extendScalarsTensorIso (B := T) ((covectorComplex f).X n)).hom
      ((1 : T) ⊗ₜ[S,algebraMap S T] (exteriorPower.ιMulti S n v))) = _
  rw [extendScalarsTensorIso_tmul, exteriorBaseChange_tmul_ιMulti, one_smul]

end CovectorMaps

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K) [Algebra.Smooth K A]

local notation "S" => envelopeAlg A
local notation "U" => smoothDiagonalEnvelope K A
local notation "V" => smoothDiagonalGenerators K A
local notation "β" => smoothDiagonalMultiplication K A

local instance localizedEnvelopeAlgebra : Algebra S U :=
  inferInstanceAs (Algebra (Envelope K A) U)

abbrev DLoc := ModuleCat.extendScalars.{u,u,u} (algebraMap S U)

theorem localized_difference_in_range (a : A) :
    algebraMap S U (diagonalDifference A a) ∈ LinearMap.range (smoothDiagonalCovector K A) := by
  rw [smoothDiagonalCovector_range, RingHom.mem_ker]
  change ((smoothDiagonalMultiplication K A).comp (algebraMap S U)) (diagonalDifference A a) = 0
  have h : (smoothDiagonalMultiplication K A).comp (algebraMap S U) = multiplication K A :=
    liftedMultiplication_comp K A (smoothDiagonalDenominator K A) (smoothDiagonalDenominator_mem K A)
  rw [h]
  change Algebra.TensorProduct.lmul' K ((1 : A) ⊗ₜ[K] a - a ⊗ₜ[K] (1 : A)) = 0
  simp only [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, one_mul, mul_one, sub_self]

def localDiffGenerator (a : A) : V := (localized_difference_in_range A a).choose

theorem localDiffGenerator_covector (a : A) :
    smoothDiagonalCovector K A (localDiffGenerator A a) = algebraMap S U (diagonalDifference A a) :=
  (localized_difference_in_range A a).choose_spec

abbrev localFreeBasis (m : ℕ) :
    Module.Basis (Fin m) U (U ⊗[S] freeKoszulModule A m) :=
  (Finsupp.basisSingleOne (ι := Fin m) (R := S)).baseChange U

theorem localFreeBasis_unit (m : ℕ) (j : Fin m) :
    localFreeBasis A m j = (1 : U) ⊗ₜ[S] Finsupp.single j (1 : S) := by
  unfold localFreeBasis
  rw [Module.Basis.baseChange_apply]
  rfl

def localGeneratorMap {m : ℕ} (x : Fin m → A) :
    U ⊗[S] freeKoszulModule A m →ₗ[U] V :=
  (localFreeBasis A m).constr U (fun j => localDiffGenerator A (x j))

theorem localGeneratorMap_unit_basis {m : ℕ} (x : Fin m → A) (j : Fin m) :
    localGeneratorMap A x ((1 : U) ⊗ₜ[S] Finsupp.single j (1 : S)) =
      localDiffGenerator A (x j) := by
  rw [← localFreeBasis_unit A m j, localGeneratorMap, Module.Basis.constr_basis]

theorem localCovector_comp {m : ℕ} (x : Fin m → A) :
    (smoothDiagonalCovector K A).comp (localGeneratorMap A x) =
      extendCovector U (smallCovector A x) := by
  apply (localFreeBasis A m).ext
  intro j
  rw [LinearMap.comp_apply, localFreeBasis_unit, localGeneratorMap_unit_basis,
    localDiffGenerator_covector, extendCovector_tmul]
  rw [smallCovector, Finsupp.linearCombination_single, one_smul, mul_one]

def localSmallToSmooth {m : ℕ} (x : Fin m → A) :
    ((DLoc A).mapHomologicalComplex (ComplexShape.down ℕ)).obj (covectorComplex (smallCovector A x)) ⟶
      (smoothDiagonalResolution K A).complex :=
  (extendCovectorComplex (B := U) (smallCovector A x)).hom ≫
    covectorComplexMap (extendCovector U (smallCovector A x)) (smoothDiagonalCovector K A)
      (localGeneratorMap A x) (localCovector_comp A x)

theorem localSmallToSmooth_word {m : ℕ} (x : Fin m → A) (n : ℕ) (u : Fin n → Fin m) :
    (localSmallToSmooth A x).f n ((1 : U) ⊗ₜ[S,algebraMap S U]
      (show (covectorComplex (smallCovector A x)).X n from
        exteriorPower.ιMulti S n (fun j => Finsupp.single (u j) 1))) =
      exteriorPower.ιMulti U n (fun j => localDiffGenerator A (x (u j))) := by
  change exteriorPower.map n (localGeneratorMap A x)
    ((extendCovectorComplex (B := U) (smallCovector A x)).hom.f n
      ((1 : U) ⊗ₜ[S,algebraMap S U] (exteriorPower.ιMulti S n (fun j => Finsupp.single (u j) 1)))) = _
  rw [extendCovectorComplex_unit_wedge, exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti U n) (funext fun j => localGeneratorMap_unit_basis A x (u j))

end LocalSmall

namespace Resolutions

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TruthMines.Core.Geometry.Hodge.Hochschild
open scoped TruthMines.Core.Geometry.Hodge.Hochschild ChangeOfRings

universe u

variable {S A B : Type u} [CommRing S] [CommRing A] [CommRing B]

local notation "CH" => ComplexShape.down ℕ
abbrev extendS {R T : Type u} [CommRing R] [CommRing T] (r : R →+* T) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} T := ModuleCat.extendScalars.{u,u,u} r

local notation "ExtS" => extendS

section FlatInput

variable (f : S →+* A) (g : A →+* B)
variable {X : ModuleCat.{u} S} (P : ProjectiveResolution X)

def flatResolution (hf : f.Flat) : ProjectiveResolution ((ExtS f).obj X) := by
  let F := ExtS f
  letI : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  exact F.mapProjectiveResolution P

set_option backward.isDefEq.respectTransparency false in
theorem flatResolution_pi_zero (hf : f.Flat) :
    (flatResolution f P hf).π.f 0 = (ExtS f).map (P.π.f 0) := by
  let F := ExtS f
  change ((F.mapHomologicalComplex CH).map P.π ≫
    (singleMapHomologicalComplex F CH 0).hom.app X).f 0 = _
  rw [comp_f, Functor.mapHomologicalComplex_map_f,
    singleMapHomologicalComplex_hom_app_self]
  change F.map (P.π.f 0) ≫ F.map (𝟙 X) ≫ 𝟙 (F.obj X) = _
  simp [F]

def flatExtensionUsing (hf : f.Flat) (n : ℕ) :
    ((ExtS (g.comp f)).leftDerived n).obj X ≅
      ((ExtS g).leftDerived n).obj ((ExtS f).obj X) :=
  P.isoLeftDerivedObj (ExtS (g.comp f)) n ≪≫
    homologyMapIso (extendScalarsCompOnComplex f g P.complex) n ≪≫
      ((flatResolution f P hf).isoLeftDerivedObj (ExtS g) n).symm

set_option backward.isDefEq.respectTransparency false in
theorem flatExtensionUsing_independent (hf : f.Flat) (n : ℕ) :
    flatExtensionUsing f g P hf n = flatExtensionComposition f g hf X n := by
  let E := ExtS f
  let G := ExtS g
  let H := ExtS (g.comp f)
  let Q := ProjectiveResolution.of X
  let l := ProjectiveResolution.lift (𝟙 X) P Q
  have hl := ProjectiveResolution.lift_commutes_zero (𝟙 X) P Q
  let EP := E.mapHomologicalComplex CH
  let GP := G.mapHomologicalComplex CH
  let HP := H.mapHomologicalComplex CH
  let HH := homologyFunctor (ModuleCat.{u} B) CH n
  let P' := flatResolution f P hf
  let Q' := flatResolution f Q hf
  let l' : P'.complex ⟶ Q'.complex := EP.map l
  have hl' : l'.f 0 ≫ Q'.π.f 0 = P'.π.f 0 ≫ 𝟙 (E.obj X) := by
    change E.map (l.f 0) ≫ (flatResolution f Q hf).π.f 0 =
      (flatResolution f P hf).π.f 0 ≫ 𝟙 (E.obj X)
    rw [flatResolution_pi_zero, flatResolution_pi_zero, ← E.map_comp, hl]
    let π : P.complex.X 0 ⟶ X := P.π.f 0
    change E.map (π ≫ 𝟙 X) = E.map π ≫ 𝟙 (E.obj X)
    exact (congrArg (fun m : P.complex.X 0 ⟶ X => E.map m) (Category.comp_id π)).trans
      (Category.comp_id (E.map π)).symm
  let jp := extendScalarsCompOnComplex f g P.complex
  let jq := extendScalarsCompOnComplex f g Q.complex
  have hd : (P.isoLeftDerivedObj H n).hom ≫ HH.map (HP.map l) =
      (Q.isoLeftDerivedObj H n).hom := by
    have heq := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
      (𝟙 X) P Q l hl H n
    have hi := (H.leftDerived n).map_id X
    exact heq.symm.trans ((congrArg (fun m => m ≫ (Q.isoLeftDerivedObj H n).hom) hi).trans
      (Category.id_comp _))
  have hd' : (P'.isoLeftDerivedObj G n).hom ≫ HH.map (GP.map l') =
      (Q'.isoLeftDerivedObj G n).hom := by
    have heq := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
      (𝟙 (E.obj X)) P' Q' l' hl' G n
    have hi := (G.leftDerived n).map_id (E.obj X)
    exact heq.symm.trans ((congrArg (fun m => m ≫ (Q'.isoLeftDerivedObj G n).hom) hi).trans
      (Category.id_comp _))
  have hj : HP.map l ≫ jq.hom = jp.hom ≫ GP.map l' := by
    ext i : 1
    exact (ModuleCat.extendScalarsComp f g).hom.naturality (l.f i)
  have hj' : HH.map (HP.map l) ≫ HH.map jq.hom =
      HH.map jp.hom ≫ HH.map (GP.map l') := by
    rw [← HH.map_comp, ← HH.map_comp, hj]
  apply Iso.ext
  apply (cancel_mono (Q'.isoLeftDerivedObj G n).hom).mp
  change ((P.isoLeftDerivedObj H n).hom ≫ HH.map jp.hom ≫ (P'.isoLeftDerivedObj G n).inv) ≫
      (Q'.isoLeftDerivedObj G n).hom =
    ((Q.isoLeftDerivedObj H n).hom ≫ HH.map jq.hom ≫ (Q'.isoLeftDerivedObj G n).inv) ≫
      (Q'.isoLeftDerivedObj G n).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hd', Iso.inv_hom_id_assoc, ← hd, Category.assoc, hj']

end FlatInput

end Resolutions

namespace LocalizedBar

universe u
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Resolutions
open TruthMines.Core.Geometry.Hodge.Hochschild
open TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
open scoped ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild TensorProduct

section General

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

def extendScalarsCompComplexEq (f : S →+* T) (g : T →+* U) {p : S →+* U}
    (hp : g.comp f = p) (K : ChainComplex (ModuleCat.{u} S) ℕ) :
    ((extendS p).mapHomologicalComplex (ComplexShape.down ℕ)).obj K ≅
      ((extendS g).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((extendS f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) := by
  subst p
  exact extendScalarsCompOnComplex f g K

set_option backward.isDefEq.respectTransparency false in
theorem flatPresentation_compute (f : S →+* T) (g : T →+* U) {p : S →+* U}
    (hp : g.comp f = p) (hf : f.Flat) {X : ModuleCat.{u} S}
    (P : ProjectiveResolution X) (n : ℕ) :
    (flatExtensionCompositionOfCompEq f g hf X hp n).hom ≫
      ((flatResolution f P hf).isoLeftDerivedObj (extendS g) n).hom =
      (P.isoLeftDerivedObj (extendS p) n).hom ≫
        homologyMap (extendScalarsCompComplexEq f g hp P.complex).hom n := by
  subst p
  rw [flatExtensionCompositionOfCompEq_rfl, ← flatExtensionUsing_independent f g P hf n]
  let Q := flatResolution f P hf
  change ((P.isoLeftDerivedObj (extendS (g.comp f)) n).hom ≫
      homologyMap (extendScalarsCompOnComplex f g P.complex).hom n ≫
        (Q.isoLeftDerivedObj (extendS g) n).inv) ≫
          (Q.isoLeftDerivedObj (extendS g) n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end General

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K) [Algebra.Smooth K A]

abbrev D := Envelope K A
abbrev U := smoothDiagonalEnvelope K A
abbrev α := algebraMap (D A) (U A)
abbrev β := smoothDiagonalMultiplication K A

abbrev localizationDiagonalCompEq :
    (β A).comp (α A) = multiplication K A :=
  liftedMultiplication_comp K A (smoothDiagonalDenominator K A) (smoothDiagonalDenominator_mem K A)

def localizedBarResolution : ProjectiveResolution ((extendS (α A)).obj (diagonal K A)) :=
  flatResolution (α A) (signedBarResolution A) (smoothDiagonalLocalization_flat K A)

def localBarToSmooth :
    (localizedBarResolution A).complex ⟶ (smoothDiagonalResolution K A).complex :=
  ProjectiveResolution.lift (smoothDiagonalExtensionIso K A).hom
    (localizedBarResolution A) (smoothDiagonalResolution K A)

def reduceBarToSmooth : scalarBarComplex A ⟶ smoothReducedComplex K A :=
  (extendScalarsCompComplexEq (α A) (β A) (localizationDiagonalCompEq A) (barComplex A)).hom ≫
    ((extendS (β A)).mapHomologicalComplex (ComplexShape.down ℕ)).map (localBarToSmooth A)

set_option backward.isDefEq.respectTransparency false in
/-- Realize the existing relative comparison using the localization of the actual signed bar. -/
theorem compute_localized_bar (n : ℕ) :
    (relativeToSmoothDiagonalHomology K A n).hom =
      (signedBarHomology A n).hom ≫ homologyMap (reduceBarToSmooth A) n := by
  let P := signedBarResolution A
  let Q := smoothDiagonalResolution K A
  let X := localizedBarResolution A
  let G := extendS (β A)
  let F := G.mapHomologicalComplex (ComplexShape.down ℕ)
  let H := homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) n
  let t := smoothDiagonalExtensionIso K A
  let l := localBarToSmooth A
  have hl := ProjectiveResolution.lift_commutes_zero t.hom X Q
  have hd : (G.leftDerived n).map t.hom ≫ (Q.isoLeftDerivedObj G n).hom =
      (X.isoLeftDerivedObj G n).hom ≫ H.map (F.map l) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality t.hom X Q l hl G n
  let e := extendScalarsCompComplexEq (α A) (β A) (localizationDiagonalCompEq A) P.complex
  let αβ := flatExtensionCompositionOfCompEq (α A) (β A) (smoothDiagonalLocalization_flat K A)
    (diagonal K A) (localizationDiagonalCompEq A) n
  have hc :
      αβ.hom ≫ (X.isoLeftDerivedObj G n).hom =
        (P.isoLeftDerivedObj (extendS (multiplication K A)) n).hom ≫ H.map e.hom :=
    flatPresentation_compute (α A) (β A) (localizationDiagonalCompEq A)
      (smoothDiagonalLocalization_flat K A) P n
  change (αβ.hom ≫ (G.leftDerived n).map t.hom) ≫ (Q.isoLeftDerivedObj G n).hom =
    (P.isoLeftDerivedObj (extendS (multiplication K A)) n).hom ≫ H.map (e.hom ≫ F.map l)
  rw [Category.assoc, hd, ← Category.assoc αβ.hom, hc, Category.assoc, H.map_comp]

end LocalizedBar

namespace Augmentation

universe u
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex AlgebraicTopology
open KoszulWords FreeKoszul SmallBarComparison
open BarBoundary PermutationIdentities LocalSmall
open LocalizedBar Resolutions BoundedComparison
open TruthMines.Core.Geometry.Hodge.Hochschild
open TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
open scoped TensorProduct ChangeOfRings Simplicial TruthMines.Core.Geometry.Hodge.Hochschild

theorem castModuleEq_apply {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (e : M = N) (m : M) :
    (eqToHom e) m = cast (congrArg (fun X : ModuleCat.{u} R => (X : Type u)) e) m := by
  cases e
  rfl

section Bar

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

set_option backward.isDefEq.respectTransparency false in
theorem bar_augmentation_value (x : (barComplex A).X 0) :
    (signedBarResolution A).π.f 0 x = (augmentationApp A (op ⦋0⦌)).hom x := by
  change ((barEpsilon A).f 0 ≫
    ((ChainComplex.single₀ (ModuleCat.{u} (envelopeRing A))).map
      (eqToHom (barAugmentationTarget A))).f 0) x = _
  rw [ChainComplex.single₀_map_f_zero]
  change (eqToHom (barAugmentationTarget A) : (barBimoduleAugmented A).right ⟶ diagonal K A)
    ((AlgebraicTopology.AlternatingFaceMapComplex.ε.app (barBimoduleAugmented A)).f 0 x) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero, castModuleEq_apply]
  rfl

def barUnit : (barComplex A).X 0 := bordered A 0 1 1 Fin.elim0

theorem bar_augmentation_unit : (signedBarResolution A).π.f 0 (barUnit A) = (1 : A) := by
  rw [bar_augmentation_value]
  have hu : barUnit A = (show (barComplex A).X 0 from
      (1 : (barAlgebra A).obj (op ⦋0⦌))) := by
    change barWord A 0 (padded A 0 1 1 Fin.elim0) = _
    unfold barWord
    apply Finset.prod_eq_one
    intro j _
    have hj : padded A 0 1 1 Fin.elim0 j = 1 := by
      fin_cases j <;> rfl
    rw [hj, map_one]
  exact (congrArg (augmentationApp A (op ⦋0⦌)).hom hu).trans (map_one _)

theorem smallKoszulIntoBar_zero {m : ℕ} (x : Fin m → A) :
    (smallKoszulIntoBar A x).f 0
        (exteriorPower.ιMulti (envelopeAlg A) 0
          (fun j : Fin 0 => Finsupp.single ((Fin.elim0 j) : Fin m) 1)) = barUnit A := by
  rw [smallKoszulIntoBar_f, pow_zero, one_smul]
  change ∑ σ : Equiv.Perm (Fin 0), signInt σ • bordered A 0 1 1 (x ∘ Fin.elim0 ∘ σ) = _
  rw [Fintype.sum_unique]
  have h : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  rw [h]
  change signInt (1 : Equiv.Perm (Fin 0)) • bordered A 0 1 1 (x ∘ Fin.elim0) = _
  have he : (x ∘ (Fin.elim0 : Fin 0 → Fin m)) = (Fin.elim0 : Fin 0 → A) :=
    funext fun j => j.elim0
  simp [signInt, he, barUnit]

end Bar

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K) [Algebra.Smooth K A]

local notation "S" => envelopeAlg A
local notation "T" => smoothDiagonalEnvelope K A
local notation "V" => smoothDiagonalGenerators K A
local notation "β" => smoothDiagonalMultiplication K A

local instance : Algebra S T := inferInstanceAs (Algebra (Envelope K A) T)

abbrev localizedSmall {m : ℕ} (x : Fin m → A) :=
  ((DLoc A).mapHomologicalComplex (ComplexShape.down ℕ)).obj (covectorComplex (smallCovector A x))

def localizedSmallUnit {m : ℕ} (x : Fin m → A) : (localizedSmall A x).X 0 :=
  (1 : T) ⊗ₜ[S,algebraMap S T] (show (covectorComplex (smallCovector A x)).X 0 from
    exteriorPower.ιMulti S 0 (Fin.elim0 : Fin 0 → freeKoszulModule A m))

def localizedSmallZero {m : ℕ} (x : Fin m → A) : (localizedSmall A x).X 0 ≅ ModuleCat.of T T :=
  (HomologicalComplex.eval (ModuleCat.{u} T) (ComplexShape.down ℕ) 0).mapIso
      (extendCovectorComplex (B := T) (smallCovector A x)) ≪≫
    (exteriorPower.zeroEquiv T (T ⊗[S] freeKoszulModule A m)).toModuleIso

theorem localizedSmallZero_unit {m : ℕ} (x : Fin m → A) :
    (localizedSmallZero A x).hom (localizedSmallUnit A x) = (1 : T) := by
  change exteriorPower.zeroEquiv T (T ⊗[S] freeKoszulModule A m)
    ((extendCovectorComplex (B := T) (smallCovector A x)).hom.f 0
      ((1 : T) ⊗ₜ[S,algebraMap S T] (exteriorPower.ιMulti S 0 Fin.elim0))) = _
  rw [extendCovectorComplex_unit_wedge, exteriorPower.zeroEquiv_ιMulti]

theorem localizedSmall_hom_ext_zero {m : ℕ} (x : Fin m → A) {Y : ModuleCat.{u} T}
    {f g : (localizedSmall A x).X 0 ⟶ Y}
    (h : f (localizedSmallUnit A x) = g (localizedSmallUnit A x)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let v := localizedSmallUnit A x
  let z := localizedSmallZero A x
  have ht := (ModuleCat.mono_iff_injective z.hom).mp (inferInstance : Mono z.hom)
  have hz : z.hom a • v = a := by
    apply ht
    rw [map_smul, localizedSmallZero_unit, smul_eq_mul, mul_one]
  rw [← hz, map_smul, map_smul]
  exact congrArg (z.hom a • ·) h

theorem smoothAugmentation_unit :
    (smoothDiagonalResolution K A).π.f 0 (exteriorPower.ιMulti T 0 (Fin.elim0 : Fin 0 → V)) =
      (1 : A) := by
  simp only [smoothDiagonalResolution, covectorResolution, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  change covectorAugmentation β (smoothDiagonalCovector K A)
    (exteriorPower.ιMulti T 0 Fin.elim0) = _
  rw [covectorAugmentation_apply, exteriorPower.zeroEquiv_ιMulti, map_one]

def smallViaBar {m : ℕ} (x : Fin m → A) : localizedSmall A x ⟶ (smoothDiagonalResolution K A).complex :=
  ((DLoc A).mapHomologicalComplex (ComplexShape.down ℕ)).map (smallKoszulIntoBar A x) ≫ localBarToSmooth A

set_option backward.isDefEq.respectTransparency false in
theorem smallAugmentations_agree {m : ℕ} (x : Fin m → A) :
    smallViaBar A x ≫ (smoothDiagonalResolution K A).π =
      localSmallToSmooth A x ≫ (smoothDiagonalResolution K A).π := by
  let Q := smoothDiagonalResolution K A
  let P := localizedBarResolution A
  let l := localBarToSmooth A
  let Bmap := ((DLoc A).mapHomologicalComplex (ComplexShape.down ℕ)).map (smallKoszulIntoBar A x)
  have hbl :
      Bmap.f 0 (localizedSmallUnit A x) =
        ((1 : T) ⊗ₜ[S,algebraMap S T] (barUnit A)) := by
    change (DLoc A).map ((smallKoszulIntoBar A x).f 0)
      ((1 : T) ⊗ₜ[S,algebraMap S T] (exteriorPower.ιMulti S 0 Fin.elim0)) = _
    rw [ModuleCat.ExtendScalars.map_tmul]
    congr 1
    exact smallKoszulIntoBar_zero A x
  let z : P.complex.X 0 := (1 : T) ⊗ₜ[S,algebraMap S T] (barUnit A)
  have hp : P.π.f 0 z =
      ((1 : T) ⊗ₜ[S,algebraMap S T] (show diagonal K A from (1 : A))) := by
    change (flatResolution (α A) (signedBarResolution A)
        (smoothDiagonalLocalization_flat K A)).π.f 0 ((1 : T) ⊗ₜ[Envelope K A,α A] barUnit A) = _
    rw [flatResolution_pi_zero]
    change (ModuleCat.extendScalars (α A)).map ((signedBarResolution A).π.f 0)
      ((1 : T) ⊗ₜ[Envelope K A,α A] barUnit A) = _
    have hz := ModuleCat.ExtendScalars.map_tmul (f := α A) ((signedBarResolution A).π.f 0) (1 : T) (barUnit A)
    exact hz.trans (congrArg (fun a : diagonal K A => (1 : T) ⊗ₜ[Envelope K A,α A] a)
      (bar_augmentation_unit A))
  have hq : Q.π.f 0 (l.f 0 z) = (1 : A) := by
    let t := smoothDiagonalExtensionIso K A
    have h := congrArg (fun f : P.complex.X 0 ⟶ quotientModule β => f z)
      (ProjectiveResolution.lift_commutes_zero t.hom P Q)
    change Q.π.f 0 (l.f 0 z) = t.hom (P.π.f 0 z) at h
    exact h.trans (by rw [hp]; exact smoothDiagonalExtensionIso_unit K A _)
  apply HomologicalComplex.to_single_hom_ext
  apply localizedSmall_hom_ext_zero A x
  change Q.π.f 0 (l.f 0 (Bmap.f 0 (localizedSmallUnit A x))) =
    Q.π.f 0 ((localSmallToSmooth A x).f 0 (localizedSmallUnit A x))
  rw [hbl]
  change Q.π.f 0 (l.f 0 z) = _
  exact hq.trans (by
    change (1 : A) = Q.π.f 0 ((localSmallToSmooth A x).f 0
      ((1 : T) ⊗ₜ[S,algebraMap S T]
        exteriorPower.ιMulti S 0 (fun j => Finsupp.single ((Fin.elim0 j) : Fin m) 1)))
    rw [localSmallToSmooth_word A x 0 Fin.elim0]
    exact (smoothAugmentation_unit A).symm)

/-- The two augmenting lifts of the small localized Koszul complex are homotopic. -/
def smallComparisonHomotopy {m : ℕ} (x : Fin m → A) :
    Homotopy (smallViaBar A x) (localSmallToSmooth A x) := by
  let Q := smoothDiagonalResolution K A
  let C := covectorComplex (smallCovector A x)
  let F := DLoc A
  letI : ∀ i, Projective (C.X i) := fun i =>
    ModuleCat.projective_of_free ((Finsupp.basisSingleOne (ι := Fin m) (R := S)).exteriorPower i)
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (algebraMap S T))
  letI : ∀ i, Projective ((localizedSmall A x).X i) := fun i =>
    F.projective_obj_of_projective (inferInstance : Projective (C.X i))
  letI : QuasiIso Q.π := Q.quasiIso
  exact homotopyOfEqualAfterQuasiIso _ _ Q.π (smallAugmentations_agree A x)

end Augmentation

end TruthMines.Core.Geometry.Hodge.Hochschild.ExplicitHKRDetail
