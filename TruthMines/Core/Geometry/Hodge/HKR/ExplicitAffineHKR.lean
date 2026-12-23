module

public import TruthMines.Core.Geometry.Hodge.HKR.ExplicitHKRLocalBar
public import TruthMines.Core.Geometry.Hodge.HKR.ExplicitHKRNaturality

/-!
# Explicit affine Hochschild–Kostant–Rosenberg comparison

On the signed Hochschild chains for a smooth algebra over a field,
word differentiation induces the native diagonal-Tor isomorphism
multiplied in degree n by `(-1)^n n!`. The sign compares the bar's
left-minus-right boundary with the conormal right-minus-left
convention. Over a characteristic-zero field the factor `n!` can
be divided out, giving a quasi-isomorphism.

The classical smooth comparison is in Weibel, *An Introduction to
Homological Algebra*, Corollary 9.4.4 and Theorem 9.4.7. For classical
étale descent see Weibel–Geller, *Étale descent for Hochschild and cyclic
homology*, Theorems 0.1 and 2.1 (doi:10.1007/BF02566656). The comparison here
is specifically with the existing native smooth diagonal and the
actual signed classical bar, not a global or mixed-complex statement.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ExplicitHKRDetail

namespace NativeComparison

universe u
open CategoryTheory HomologicalComplex
open FiniteWords PermutationIdentities NormalizedWords
open BarBoundary Resolutions LocalizedBar
open LocalSmall Augmentation
open FreeKoszul SmallBarComparison
open TruthMines.Core.Geometry.Hodge.Hochschild
open TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
open TruthMines.Core.Geometry.Hodge.Hochschild.ResolvedCap
open scoped TensorProduct ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild KaehlerDifferential

local notation "CH" => (ComplexShape.down ℕ)

section General

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

theorem extendScalarsCompComplexEq_naturality (f : S →+* T) (g : T →+* U) {p : S →+* U}
    (hp : g.comp f = p) {C D : ChainComplex (ModuleCat.{u} S) ℕ} (t : C ⟶ D) :
    ((extendS p).mapHomologicalComplex CH).map t ≫ (extendScalarsCompComplexEq f g hp D).hom =
      (extendScalarsCompComplexEq f g hp C).hom ≫
        ((extendS g).mapHomologicalComplex CH).map (((extendS f).mapHomologicalComplex CH).map t) := by
  subst p
  ext j : 1
  exact (ModuleCat.extendScalarsComp f g).hom.naturality (t.f j)

theorem extendScalarsCompComplexEq_unit (f : S →+* T) (g : T →+* U) {p : S →+* U}
    (hp : g.comp f = p) (C : ChainComplex (ModuleCat.{u} S) ℕ) (n : ℕ) (x : C.X n) :
    (extendScalarsCompComplexEq f g hp C).hom.f n ((1 : U) ⊗ₜ[S,p] x) =
      (1 : U) ⊗ₜ[T,g] (show (extendS f).obj (C.X n) from (1 : T) ⊗ₜ[S,f] x) := by
  subst p
  exact underivedCompOfCompEq_one f g rfl (C.X n) x

variable {B : Type u} [CommRing B] {C D : ChainComplex (ModuleCat.{u} B) ℕ}

def elementCycle (n : ℕ) (z : C.X n) (hz : C.d n ((ComplexShape.down ℕ).next n) z = 0) :
    C.cycles n := by
  let u : ModuleCat.of B B ⟶ C.X n := ModuleCat.ofHom ((LinearMap.id : B →ₗ[B] B).smulRight z)
  refine C.liftCycles u _ rfl ?_ (1 : B)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (C.d n ((ComplexShape.down ℕ).next n)).hom (y • z) = 0
  rw [map_smul, show (C.d n ((ComplexShape.down ℕ).next n)).hom z = 0 from hz, smul_zero]

theorem elementCycle_i (n : ℕ) (z : C.X n) (hz : C.d n ((ComplexShape.down ℕ).next n) z = 0) :
    C.iCycles n (elementCycle n z hz) = z := by
  have h := C.liftCycles_i
    (ModuleCat.ofHom ((LinearMap.id : B →ₗ[B] B).smulRight z)) _ rfl
    (show ModuleCat.ofHom ((LinearMap.id : B →ₗ[B] B).smulRight z) ≫ C.d n ((ComplexShape.down ℕ).next n) = 0 from by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      change (C.d n ((ComplexShape.down ℕ).next n)).hom (y • z) = 0
      rw [map_smul, show (C.d n ((ComplexShape.down ℕ).next n)).hom z = 0 from hz, smul_zero])
  have hv := congrArg (fun f : ModuleCat.of B B ⟶ C.X n => f (1 : B)) h
  exact hv.trans (one_smul B _)

theorem homologyMap_on_cycle_to_zero (t : C ⟶ D) (n : ℕ)
    (hd : ∀ i j, D.d i j = 0) (z : C.cycles n) :
    (zeroTermIso D hd n).hom (homologyMap t n (C.homologyπ n z)) =
      t.f n (C.iCycles n z) := by
  have h : C.homologyπ n ≫ homologyMap t n ≫ (zeroTermIso D hd n).hom =
      C.iCycles n ≫ t.f n := by
    rw [homologyπ_naturality_assoc, zeroTermIso_homologyπ, cyclesMap_i]
  exact congrArg (fun f : C.cycles n ⟶ D.X n => f z) h

end General

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

local notation "S" => envelopeAlg A
abbrev smallMultiplication : S →+* A := multiplication K A
local notation "μ" => smallMultiplication A
local notation "T" => smoothDiagonalEnvelope K A
local notation "V" => smoothDiagonalGenerators K A

abbrev scalarSmall {m : ℕ} (x : Fin m → A) : ChainComplex (ModuleCat.{u} A) ℕ :=
  ((extendS μ).mapHomologicalComplex CH).obj (covectorComplex (smallCovector A x))

set_option backward.isDefEq.respectTransparency false in
theorem smallCovector_is_killed {m : ℕ} (x : Fin m → A) (v : freeKoszulModule A m) :
    μ (smallCovector A x v) = 0 := by
  let : Algebra S A := (μ).toAlgebra
  have h : (Algebra.linearMap S A).comp (smallCovector A x) = 0 := by
    apply (Finsupp.basisSingleOne (ι := Fin m) (R := S)).ext
    intro j
    change μ (Finsupp.linearCombination S (diagonalDifference A ∘ x) (Finsupp.single j 1)) = 0
    rw [Finsupp.linearCombination_single, one_smul]
    change Algebra.TensorProduct.lmul' K ((1 : A) ⊗ₜ[K] x j - x j ⊗ₜ[K] (1 : A)) = 0
    simp only [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, one_mul, mul_one, sub_self]
  have hv := DFunLike.congr_fun h v
  change μ (smallCovector A x v) = 0 at hv
  exact hv

set_option backward.isDefEq.respectTransparency false in
theorem scalarSmall_d_zero {m : ℕ} (x : Fin m → A) (i j : ℕ) :
    (scalarSmall A x).d i j = 0 := by
  let : Algebra S A := (μ).toAlgebra
  let e := extendCovectorComplex (B := A) (smallCovector A x)
  have h0 : extendCovector A (smallCovector A x) = 0 :=
    extendCovector_eq_zero (smallCovector A x) (smallCovector_is_killed A x)
  have hd : (covectorComplex (extendCovector A (smallCovector A x))).d i j = 0 := by
    rw [h0, covectorZero_d]
  have : IsIso (e.hom.f j) := inferInstanceAs (IsIso ((HomologicalComplex.eval (ModuleCat.{u} A) CH j).map e.hom))
  apply (cancel_mono (e.hom.f j)).mp
  exact (e.hom.comm i j).symm.trans (by rw [hd, Limits.comp_zero, Limits.zero_comp])

def smallTopWedge (n : ℕ) (x : Fin n → A) : (covectorComplex (smallCovector A x)).X n :=
  exteriorPower.ιMulti S n (fun j => Finsupp.single j 1)

def smallTopElement (n : ℕ) (x : Fin n → A) : (scalarSmall A x).X n :=
  (1 : A) ⊗ₜ[S,μ] (smallTopWedge A n x)

def smallTopCycle (n : ℕ) (x : Fin n → A) : (scalarSmall A x).cycles n :=
  elementCycle n (smallTopElement A n x) (by rw [scalarSmall_d_zero]; rfl)

theorem smallTopCycle_i (n : ℕ) (x : Fin n → A) :
    (scalarSmall A x).iCycles n (smallTopCycle A n x) = smallTopElement A n x :=
  elementCycle_i _ _ _

def barFromSmall {m : ℕ} (x : Fin m → A) : scalarSmall A x ⟶ scalarBarComplex A :=
  ((extendS μ).mapHomologicalComplex CH).map (smallKoszulIntoBar A x)

def smallToClassical {m : ℕ} (x : Fin m → A) : scalarSmall A x ⟶ classicalHochschildComplex A :=
  barFromSmall A x ≫ (scalarBarClassicalIso A).hom

variable [Algebra.Smooth K A]

local instance : Algebra S T := inferInstanceAs (Algebra (Envelope K A) T)

abbrev α₀ : S →+* T := algebraMap S T

theorem betaAlpha : (β A).comp (α₀ A) = μ := localizationDiagonalCompEq A

def reducedSmallToSmooth {m : ℕ} (x : Fin m → A) : scalarSmall A x ⟶ smoothReducedComplex K A :=
  (extendScalarsCompComplexEq (α₀ A) (β A) (betaAlpha A)
    (covectorComplex (smallCovector A x))).hom ≫
    ((extendS (β A)).mapHomologicalComplex CH).map (localSmallToSmooth A x)

set_option backward.isDefEq.respectTransparency false in
theorem reduceBarFromSmall_H {m : ℕ} (x : Fin m → A) (n : ℕ) :
    homologyMap (barFromSmall A x) n ≫ homologyMap (reduceBarToSmooth A) n =
      homologyMap (reducedSmallToSmooth A x) n := by
  let L := (extendS (β A)).mapHomologicalComplex CH
  let W := (extendS (α₀ A)).mapHomologicalComplex CH
  let B := (extendS μ).mapHomologicalComplex CH
  let C := covectorComplex (smallCovector A x)
  let J (D : ChainComplex (ModuleCat.{u} S) ℕ) := (extendScalarsCompComplexEq (α₀ A) (β A) (betaAlpha A) D).hom
  let k := smallKoszulIntoBar A x
  let l := localBarToSmooth A
  let H := homologyFunctor (ModuleCat.{u} A) CH n
  have hh := ((extendS (β A)).mapHomotopy (smallComparisonHomotopy A x)).compLeft (J C)
  have he : barFromSmall A x ≫ reduceBarToSmooth A = J C ≫ L.map (smallViaBar A x) := by
    change B.map k ≫ (J (barComplex A) ≫ L.map l) = J C ≫ L.map (W.map k ≫ l)
    calc
      _ = (B.map k ≫ J (barComplex A)) ≫ L.map l := (Category.assoc _ _ _).symm
      _ = (J C ≫ L.map (W.map k)) ≫ L.map l :=
        congrArg (· ≫ L.map l) (extendScalarsCompComplexEq_naturality (α₀ A) (β A) (betaAlpha A) k)
      _ = J C ≫ (L.map (W.map k) ≫ L.map l) := Category.assoc _ _ _
      _ = _ := congrArg (J C ≫ ·) (L.map_comp _ _).symm
  change H.map (barFromSmall A x) ≫ H.map (reduceBarToSmooth A) = H.map (reducedSmallToSmooth A x)
  rw [← H.map_comp, he]
  exact hh.homologyMap_eq n

set_option backward.isDefEq.respectTransparency false in
theorem classical_then_intrinsic (n : ℕ) :
    homologyMap (scalarBarClassicalIso A).hom n ≫ (classicalAffineHKR A n).hom =
      homologyMap (reduceBarToSmooth A) n ≫ (smoothDiagonalHomologyIso K A n).hom ≫
        (smoothReducedExteriorIso K A n).hom := by
  let J := signedBarHomology A n
  let H := homologyFunctor (ModuleCat.{u} A) CH n
  let I := H.mapIso (scalarBarClassicalIso A)
  let R1 := relativeToSmoothDiagonalHomology K A n
  let R2 := smoothDiagonalHomologyIso K A n
  let R3 := smoothReducedExteriorIso K A n
  let G := H.map (reduceBarToSmooth A)
  have h1 : R1.hom = J.hom ≫ G := compute_localized_bar A n
  have h2 : (classicalAffineHKR A n).hom = I.inv ≫ J.inv ≫ R1.hom ≫ R2.hom ≫ R3.hom := by
    rw [classicalAffineHKR, intrinsicSmoothAffineHKR_eq, smoothAffineHKR]
    change (I.inv ≫ J.inv) ≫ R1.hom ≫ R2.hom ≫ R3.hom = _
    exact Category.assoc _ _ _
  change I.hom ≫ (classicalAffineHKR A n).hom = G ≫ R2.hom ≫ R3.hom
  rw [h2, Iso.hom_inv_id_assoc, h1, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem reducedSmallToSmooth_word (n : ℕ) (x : Fin n → A) :
    (reducedSmallToSmooth A x).f n (smallTopElement A n x) =
      ((1 : A) ⊗ₜ[T,β A] exteriorPower.ιMulti T n (fun j => localDiffGenerator A (x j)) :
        (smoothReducedComplex K A).X n) := by
  let C := covectorComplex (smallCovector A x)
  change (extendS (β A)).map ((localSmallToSmooth A x).f n)
    ((extendScalarsCompComplexEq (α₀ A) (β A) (betaAlpha A) C).hom.f n
      ((1 : A) ⊗ₜ[S,μ] smallTopWedge A n x)) = _
  rw [extendScalarsCompComplexEq_unit, ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun t : (smoothDiagonalResolution K A).complex.X n => (1 : A) ⊗ₜ[T,β A] t)
    (localSmallToSmooth_word A x n id)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem smoothExterior_word (n : ℕ) (x : Fin n → A) :
    (smoothReducedExteriorIso K A n).hom
      ((1 : A) ⊗ₜ[T,β A] exteriorPower.ιMulti T n (fun j => localDiffGenerator A (x j))) =
        exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j)) := by
  let : Algebra T A := (β A).toAlgebra
  let t : Fin n → V := fun j => localDiffGenerator A (x j)
  change (exteriorGeneratorEquiv (smoothGeneratorReduction K A) n)
      (exteriorBaseChange T A V n
        ((extendScalarsTensorIso (B := A) (ModuleCat.of T (⋀[T]^n V))).hom
          ((1 : A) ⊗ₜ[T,β A] exteriorPower.ιMulti T n t))) = _
  have h : (extendScalarsTensorIso (B := A) (ModuleCat.of T (⋀[T]^n V))).hom
      ((1 : A) ⊗ₜ[T,β A] exteriorPower.ιMulti T n t) =
        (1 : A) ⊗ₜ[T] exteriorPower.ιMulti T n t :=
    extendScalarsTensorIso_tmul (ModuleCat.of T (⋀[T]^n V)) 1 (exteriorPower.ιMulti T n t)
  rw [h, exteriorBaseChange_tmul_ιMulti, one_smul]
  change exteriorPower.map n (smoothGeneratorReduction K A).toLinearMap
      (exteriorPower.ιMulti A n _) = _
  rw [exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti A n) (funext fun j =>
    smoothGeneratorReduction_of_covector_eq K A (t j) (x j) (localDiffGenerator_covector A (x j)))

def smallClassicalHomologyClass (n : ℕ) (x : Fin n → A) :
    (classicalHochschildComplex A).homology n :=
  homologyMap (smallToClassical A x) n ((scalarSmall A x).homologyπ n (smallTopCycle A n x))

theorem intrinsic_of_small_class (n : ℕ) (x : Fin n → A) :
    (classicalAffineHKR A n).hom (smallClassicalHomologyClass A n x) =
        exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j)) := by
  let C := scalarSmall A x
  let z := smallTopCycle A n x
  let Tm := (smoothReducedExteriorIso K A n).hom
  have h : homologyMap (smallToClassical A x) n ≫ (classicalAffineHKR A n).hom =
      homologyMap (reducedSmallToSmooth A x) n ≫ (smoothDiagonalHomologyIso K A n).hom ≫ Tm := by
    let H := homologyFunctor (ModuleCat.{u} A) CH n
    let j : H.obj (classicalHochschildComplex A) ⟶ ModuleCat.of A (⋀[A]^n Ω[A⁄K]) :=
      (classicalAffineHKR A n).hom
    let S₀ := (smoothDiagonalHomologyIso K A n).hom ≫ Tm
    let t := H.map (barFromSmall A x)
    let u := H.map (scalarBarClassicalIso A).hom
    let v := H.map (reduceBarToSmooth A)
    change H.map (barFromSmall A x ≫ (scalarBarClassicalIso A).hom) ≫ j =
      H.map (reducedSmallToSmooth A x) ≫ S₀
    calc
      _ = (t ≫ u) ≫ j := congrArg (· ≫ j) (H.map_comp _ _)
      _ = t ≫ (u ≫ j) := Category.assoc _ _ _
      _ = t ≫ v ≫ S₀ := congrArg (t ≫ ·) (classical_then_intrinsic A n)
      _ = (t ≫ v) ≫ S₀ := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ S₀) (reduceBarFromSmall_H A x n)
  have h' := congrArg (fun t => t (C.homologyπ n z)) h
  exact h'.trans (by
    change Tm ((zeroTermIso (smoothReducedComplex K A) (smoothReducedComplex_d_zero K A) n).hom
      (homologyMap (reducedSmallToSmooth A x) n (C.homologyπ n z))) = _
    rw [homologyMap_on_cycle_to_zero, smallTopCycle_i, reducedSmallToSmooth_word]
    exact smoothExterior_word A n x)

end NativeComparison

end TruthMines.Core.Geometry.Hodge.Hochschild.ExplicitHKRDetail

namespace TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar

universe u
open CategoryTheory HomologicalComplex
open TruthMines.Core.Geometry.Hodge.Hochschild.ExplicitHKRDetail
open PermutationIdentities NormalizedWords AntisymmetricWords
open BarBoundary KoszulWords SmallBarComparison
open NativeComparison Resolutions
open TruthMines.Core.Geometry.Hodge.Hochschild
open TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
open scoped TensorProduct ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild KaehlerDifferential

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

/-- The raw map on Hochschild homology after evaluating the zero-differential target. -/
def rawFormsHom (n : ℕ) : (classicalHochschildComplex A).homology n ⟶
    (affineKahlerFormsComplex A).X n :=
  homologyMap (rawFormsChainMap A) n ≫ (affineKahlerFormsHomologyIso A n).hom

private theorem collapse_padded (n : ℕ) (x : Fin n → A) :
    collapseEndpoints A n (padded A n 1 1 x) = Fin.cons 1 x := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [collapseEndpoints, Fin.cons_zero, padded, Fin.snoc_apply_zero, Fin.snoc_last, one_mul]
  · simp only [collapseEndpoints, Fin.cons_succ, padded, Fin.snoc_castSucc]

set_option backward.isDefEq.respectTransparency false in
private theorem smallToClassical_word (n : ℕ) (x : Fin n → A) :
    (smallToClassical A x).f n (smallTopElement A n x) =
      (-1 : ℤ) ^ n • signedAntisymWord A n 1 x := by
  let S := envelopeAlg A
  let μ := smallMultiplication A
  let v : (barComplex A).X n →+ (scalarBarComplex A).X n :=
    { toFun := fun t => (1 : A) ⊗ₜ[S,μ] t
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' := fun t s => TensorProduct.tmul_add _ _ _ }
  let F := (scalarBarLevelIso A n).hom.hom.toAddMonoidHom.comp v
  change (scalarBarLevelIso A n).hom
    ((extendS μ).map ((smallKoszulIntoBar A x).f n)
      ((1 : A) ⊗ₜ[S,μ] smallTopWedge A n x)) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  change F ((smallKoszulIntoBar A x).f n (smallTopWedge A n x)) = _
  rw [show (smallKoszulIntoBar A x).f n (smallTopWedge A n x) =
    (-1 : ℤ) ^ n • antisymBar A n x from smallKoszulIntoBar_f A x n id, map_zsmul]
  apply congrArg ((-1 : ℤ) ^ n • ·)
  unfold antisymBar signedAntisymWord
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul]
  apply congrArg (signInt σ • ·)
  change (scalarBarLevelIso A n).hom
    ((1 : A) ⊗ₜ[S,μ] barWord A n (padded A n 1 1 (x ∘ σ))) = _
  rw [scalarBarLevelIso_word, collapse_padded]

private theorem formsD_span (n : ℕ) :
    Submodule.span A (Set.range (fun x : Fin n → A =>
      exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j)))) = ⊤ := by
  rw [← exteriorPower.ιMulti_span_of_span A n _ (KaehlerDifferential.span_range_derivation K A)]
  congr 1
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, fun _ ⟨i, hi⟩ => ⟨a i, hi⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have h (i : Fin n) : ∃ a : A, KaehlerDifferential.D K A a = v i :=
      hv (Set.mem_range_self i)
    choose a ha using h
    exact ⟨a, congrArg (exteriorPower.ιMulti A n) (funext ha)⟩

variable [Algebra.Smooth K A]

private theorem smallClasses_determine_hom (n : ℕ)
    {Z : ModuleCat.{u} A}
    {f g : (classicalHochschildComplex A).homology n ⟶ Z}
    (h : ∀ x : Fin n → A, f (smallClassicalHomologyClass A n x) =
      g (smallClassicalHomologyClass A n x)) : f = g := by
  let J := classicalAffineHKR A n
  apply (cancel_epi J.inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext_on_range (formsD_span A n)
  intro x
  change f (J.inv (exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j)))) =
    g (J.inv (exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j))))
  have hc := intrinsic_of_small_class A n x
  change J.hom (smallClassicalHomologyClass A n x) = _ at hc
  rw [← hc, ModuleCat.inv_hom_apply]
  exact h x

omit [Algebra.Smooth K A] in
set_option backward.isDefEq.respectTransparency false in
private theorem formsHom_of_small (n : ℕ) (x : Fin n → A)
    (q : classicalHochschildComplex A ⟶ affineKahlerFormsComplex A) :
    (affineKahlerFormsHomologyIso A n).hom (homologyMap q n (smallClassicalHomologyClass A n x)) =
      q.f n ((smallToClassical A x).f n (smallTopElement A n x)) := by
  let C := scalarSmall A x
  let z := smallTopCycle A n x
  let H := homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) n
  let e := affineKahlerFormsHomologyIso A n
  have hc : e.hom (H.map q (H.map (smallToClassical A x) (C.homologyπ n z))) =
      e.hom (H.map (smallToClassical A x ≫ q) (C.homologyπ n z)) :=
    congrArg (fun f => e.hom (f (C.homologyπ n z))) (H.map_comp (smallToClassical A x) q).symm
  have hz := homologyMap_on_cycle_to_zero (smallToClassical A x ≫ q) n (affineKahlerFormsComplex_d A) z
  have ht := congrArg (fun t : C.X n => q.f n ((smallToClassical A x).f n t)) (smallTopCycle_i A n x)
  exact hc.trans (hz.trans ht)

omit [Algebra.Smooth K A] in
set_option backward.isDefEq.respectTransparency false in
private theorem rawFormsHom_of_small (n : ℕ) (x : Fin n → A) :
    rawFormsHom A n (smallClassicalHomologyClass A n x) =
      ((-1 : ℤ) ^ n * (n.factorial : ℤ)) •
        exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j)) := by
  refine (formsHom_of_small A n x (rawFormsChainMap A)).trans ?_
  change rawDifferentialWordEvaluation A n ((smallToClassical A x).f n (smallTopElement A n x)) = _
  rw [smallToClassical_word, map_zsmul, rawEvaluation_signedAntisym, one_smul, mul_smul, Nat.cast_smul_eq_nsmul]

/-- The raw map is the native comparison times the signed factorial, including in positive characteristic. -/
theorem rawFormsHom_to_native (n : ℕ) :
    rawFormsHom A n = ((-1 : ℤ) ^ n * (n.factorial : ℤ)) • (classicalAffineHKR A n).hom := by
  apply smallClasses_determine_hom A n
  intro x
  change rawFormsHom A n (smallClassicalHomologyClass A n x) =
    ((-1 : ℤ) ^ n * (n.factorial : ℤ)) •
      ((classicalAffineHKR A n).hom (smallClassicalHomologyClass A n x))
  exact (rawFormsHom_of_small A n x).trans (congrArg
    (fun w : differentialWordForms A n => ((-1 : ℤ) ^ n * (n.factorial : ℤ)) • w)
    (intrinsic_of_small_class A n x).symm)

variable [CharZero K]

/-- Homology of the normalized map with the zero-differential target evaluated. -/
def explicitFormsHom (n : ℕ) :
    (classicalHochschildComplex A).homology n ⟶ ModuleCat.of A (differentialWordForms A n) :=
  homologyMap (explicitHKRChainMap A) n ≫ (affineKahlerFormsHomologyIso A n).hom

omit [Algebra.Smooth K A] in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizedFormsHom_of_small (n : ℕ) (x : Fin n → A) :
    explicitFormsHom A n (smallClassicalHomologyClass A n x) =
      (-1 : ℤ) ^ n • exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D K A (x j)) := by
  refine (formsHom_of_small A n x (explicitHKRChainMap A)).trans ?_
  change normalizedDifferentialWordEvaluation A n ((smallToClassical A x).f n (smallTopElement A n x)) = _
  rw [smallToClassical_word, map_zsmul, normalizedEvaluation_signedAntisym, one_smul]

/-- The normalized homology morphism differs from the intrinsic comparison only by the degree sign. -/
theorem normalizedFormsHom_to_native (n : ℕ) :
    explicitFormsHom A n = ((-1 : ℤ) ^ n) • (classicalAffineHKR A n).hom := by
  apply smallClasses_determine_hom A n
  intro x
  change explicitFormsHom A n (smallClassicalHomologyClass A n x) =
    (-1 : ℤ) ^ n • ((classicalAffineHKR A n).hom (smallClassicalHomologyClass A n x))
  exact (normalizedFormsHom_of_small A n x).trans (congrArg
    (fun w : differentialWordForms A n => (-1 : ℤ) ^ n • w) (intrinsic_of_small_class A n x).symm)

/-- For a smooth algebra over a characteristic-zero field the actual normalized word map is a quasi-isomorphism. -/
theorem explicitHKRChainMap_quasiIso : QuasiIso (explicitHKRChainMap A) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let J := classicalAffineHKR A n
  let V := differentialWordForms A n
  let E := (LinearEquiv.smulOfUnit (((-1 : Aˣ) ^ n)) (M := V)).toModuleIso
  have he : explicitFormsHom A n = (J ≪≫ E).hom := by
    rw [normalizedFormsHom_to_native]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (-1 : ℤ) ^ n • J.hom x = ((↑((-1 : Aˣ) ^ n) : A)) • J.hom x
    rw [← Int.cast_smul_eq_zsmul A, Int.cast_pow, Int.cast_neg, Int.cast_one, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  have : IsIso (homologyMap (explicitHKRChainMap A) n ≫ (affineKahlerFormsHomologyIso A n).hom) :=
    show IsIso (explicitFormsHom A n) from he.symm ▸ inferInstance
  change IsIso (homologyMap (explicitHKRChainMap A) n)
  exact IsIso.of_isIso_comp_right (homologyMap (explicitHKRChainMap A) n)
    (affineKahlerFormsHomologyIso A n).hom

set_option backward.isDefEq.respectTransparency false in
/-- The normalized word map evaluated on the native diagonal Tor class. -/
theorem explicitHKRChainMap_on_native (n : ℕ) (z : relative K A n) :
    (affineKahlerFormsHomologyIso A n).hom
      (homologyMap (explicitHKRChainMap A) n ((classicalHochschildHomology A n).hom z)) =
        (-1 : A) ^ n • (intrinsicSmoothAffineHKR K A n).hom z := by
  change explicitFormsHom A n ((classicalHochschildHomology A n).hom z) = _
  rw [normalizedFormsHom_to_native]
  change (-1 : ℤ) ^ n • ((classicalHochschildHomology A n).inv ≫
    (intrinsicSmoothAffineHKR K A n).hom) ((classicalHochschildHomology A n).hom z) = _
  rw [ModuleCat.comp_apply, ModuleCat.inv_hom_apply, ← Int.cast_smul_eq_zsmul A,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

end TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
