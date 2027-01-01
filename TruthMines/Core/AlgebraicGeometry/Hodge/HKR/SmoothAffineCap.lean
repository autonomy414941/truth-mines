module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothAffineYoneda
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RelativeDiagonalCap
import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulContractionCocycle
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Derived cap and contraction in smooth affine HKR

The cap on ordinary diagonal Ext/Tor is defined in RelativeDiagonalCap
over the original enveloping algebra. For a smooth algebra, exact scalar
extension carries this action to the localized projective resolution.
The localized calculation uses neither exterior coordinates nor a new
definition of cap.

Evaluation in homological degree zero is ordinary evaluation on the
reduced Koszul resolution. The native Yoneda product and degree-zero
evaluation then imply that the action is adjoint to left exterior wedge
in every degree, for the determinant pairing. This is the classical
smooth affine contraction in the derived convention; no assertion about
a separately signed bar convention or about global Todd corrections is
made here. See Armenta, *On the cap product in Hochschild theory*,
Theorem 4.2 and Example 5.2, and Calaque–Rossi–Van den Bergh, §3.1.1.
-/

public section

noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

private abbrev localDiag := quotientModule (smoothDiagonalMultiplication R A)
private abbrev localScalarExt := ModuleCat.extendScalars (smoothDiagonalMultiplication R A)

/-- The ordinary relative Tor object, expressed by exact localization
as the genuine left-derived scalar extension over the localized diagonal. -/
private abbrev smoothLocalTorIso (n : ℕ) :
    relative R A n ≅ ((localScalarExt R A).leftDerived n).obj (localDiag R A) :=
  relativeToSmoothLocalDerived R A n

set_option backward.isDefEq.respectTransparency false in
/-- The actual derived Tor action, computed in the exact localization
of the smooth diagonal. This definition does not use exterior powers. -/
private def smoothAffineCap {i n k : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) i) (h : i + k = n) :
    relative R A n ⟶ relative R A k := by
  let := HasDerivedCategory.standard (ModuleCat (smoothDiagonalEnvelope R A))
  exact (smoothLocalTorIso R A n).hom ≫
    derivedAction (smoothDiagonalResolution R A) (localScalarExt R A) (smoothLocalExt R A i x) h ≫
      (smoothLocalTorIso R A k).inv

set_option backward.isDefEq.respectTransparency false in
/-- Native cap over the original envelope is computed by the smooth
localized resolution. Neither the chosen resolution nor this diagonal
neighborhood is an extra input to the action on the original Tor group. -/
private theorem relativeCap_eq_smoothAffineCap {i n k : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) i) (h : i + k = n) :
    relativeCap R A x h = smoothAffineCap R A x h := by
  let S := Envelope R A
  let U := smoothDiagonalEnvelope R A
  let α := algebraMap S U
  let β := smoothDiagonalMultiplication R A
  let hp := liftedMultiplication_comp R A (smoothDiagonalDenominator R A)
    (smoothDiagonalDenominator_mem R A)
  let L := ModuleCat.extendScalars α
  let F := ModuleCat.extendScalars β
  let X := diagonal R A
  let e := smoothDiagonalExtensionIso R A
  let hα := smoothDiagonalLocalization_flat R A
  let : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hα
  let : L.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj α)
  let := HasDerivedCategory.standard (ModuleCat S)
  let := HasDerivedCategory.standard (ModuleCat U)
  let P := ProjectiveResolution.of X
  let Q := L.mapProjectiveResolution P
  let T := smoothDiagonalResolution R A
  let B (m : ℕ) := flatExtensionCompositionOfCompEq α β hα X hp m
  let u := x.mapExactFunctor L
  let v := smoothLocalExt R A i x
  have h1 : relativeCap R A x h ≫ (B k).hom =
      (B n).hom ≫ derivedAction Q F u h :=
    derivedAction_flatExtension α β hα hp X x h
  let q : Q.Hom T e.hom :=
    ⟨ProjectiveResolution.lift e.hom Q T, by
      rw [ChainComplex.single₀_map_f_zero]
      exact ProjectiveResolution.lift_commutes_zero _ _ _⟩
  have h2 : derivedAction Q F u h ≫ (F.leftDerived k).map e.hom =
      (F.leftDerived n).map e.hom ≫ derivedAction T F v h :=
    derivedAction_naturality F q h u v (smoothLocalExt_intertwines R A x)
  have hB (m : ℕ) : (smoothLocalTorIso R A m).hom =
      (B m).hom ≫ (F.leftDerived m).map e.hom := rfl
  apply (cancel_mono (smoothLocalTorIso R A k).hom).mp
  simp only [smoothAffineCap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hB k, hB n, reassoc_of% h1, h2]
  exact (Category.assoc (B n).hom ((F.leftDerived n).map e.hom) (derivedAction T F v h)).symm

/-- The original diagonal cap is computed by the localized Koszul
resolution, along the actual flat change-of-rings comparison. -/
theorem relativeCap_smooth_localization {i n k : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) i) (h : i + k = n) :
    letI := HasDerivedCategory.standard (ModuleCat (smoothDiagonalEnvelope R A))
    relativeCap R A x h =
      (relativeToSmoothLocalDerived R A n).hom ≫
        derivedAction (smoothDiagonalResolution R A)
          (ModuleCat.extendScalars (smoothDiagonalMultiplication R A)) (smoothLocalExt R A i x) h ≫
        (relativeToSmoothLocalDerived R A k).inv := by
  exact relativeCap_eq_smoothAffineCap R A x h

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

private abbrev poly := Module.Dual A Ω[A⁄R]

/-- The scalar-valued smooth HKR comparison in homological degree zero. -/
@[expose] def smoothH0Iso : relative R A 0 ≅ ModuleCat.of A A :=
  smoothAffineHKR R A 0 ≪≫ (exteriorPower.zeroEquiv A Ω[A⁄R]).toModuleIso

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

open CategoryTheory CategoryTheory.Abelian CochainComplex HomComplex
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedYoneda

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

private abbrev β := smoothDiagonalMultiplication R A
private abbrev P := smoothDiagonalResolution R A
private abbrev D := ModuleCat.of A A
private abbrev addDiag := quotientModule (β R A)

private def augmentationComponent {n : ℕ}
    (f : Cocycle (P R A).cochainComplex (P R A).cochainComplex n) :
    (P R A).complex.X n ⟶ (P R A).complex.X 0 :=
  ((P R A).cochainComplexXIso (-(n : ℤ)) n rfl).inv ≫
    (f : Cochain (P R A).cochainComplex (P R A).cochainComplex (n : ℤ)).v
      (-(n : ℤ)) 0 (by omega) ≫ ((P R A).cochainComplexXIso 0 0 rfl).hom

private def augmentedForm {n : ℕ}
    (f : Cocycle (P R A).cochainComplex (P R A).cochainComplex n) :
    (⋀[A]^n Ω[A⁄R]) →ₗ[A] A :=
  ((smoothReducedExteriorIso R A n).inv ≫ ((ModuleCat.extendRestrictScalarsAdj (β R A)).homEquiv
      ((P R A).complex.X n) (D A)).symm (augmentationComponent R A f ≫ (P R A).π.f 0)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem augmentedForm_cocycle {n : ℕ}
    (f : Cocycle (P R A).cochainComplex (P R A).cochainComplex n) :
    smoothDiagonalFormCocycle R A (D A) n (augmentedForm R A f) =
      augmentationComponent R A f ≫ (P R A).π.f 0 := by
  let g := augmentationComponent R A f ≫ (P R A).π.f 0
  let e := smoothReducedExteriorIso R A n
  let E := (ModuleCat.extendRestrictScalarsAdj (β R A)).homEquiv ((P R A).complex.X n) (D A)
  change E (e.hom ≫ e.inv ≫ E.symm g) = g
  rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem nativeClass_augmentedForm {n : ℕ}
    (x : relativeCohomology R A (D A) n) (f : Cocycle (P R A).cochainComplex (P R A).cochainComplex n)
    (hx : smoothLocalExt R A n x = nativeClass (P R A) f) :
    x = smoothDiagonalCohomologyClass R A (D A) n (augmentedForm R A f) := by
  let s := augmentationComponent R A f
  let c : (P R A).complex.X n ⟶ addDiag R A := s ≫ (P R A).π.f 0
  have hs : (f : Cochain (P R A).cochainComplex (P R A).cochainComplex (n : ℤ)).v
      (-(n : ℤ)) 0 (by omega) =
        ((P R A).cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫
          s ≫ ((P R A).cochainComplexXIso 0 0 rfl).inv := by
    simp only [s, augmentationComponent, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hc : (P R A).complex.d (n + 1) n ≫ c = 0 :=
    smoothDiagonalHom_d_zero R A (D A) (n + 1) n c
  let form := smoothDiagonalFormCocycle R A (D A) n (augmentedForm R A f)
  have hform := smoothDiagonalFormCocycle_closed R A (D A) n (augmentedForm R A f)
  have hcf : c = form := (augmentedForm_cocycle R A f).symm
  apply (smoothLocalExt R A n).injective
  exact hx.trans ((nativeClass_eq_extMk (P R A) f s c hs rfl hc).trans
    ((extMk_congr (P R A) hc hform hcf).trans (smoothLocalExt_form R A n (augmentedForm R A f)).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem augmentedForm_eq_torEvaluation {n : ℕ}
    (f : Cocycle (P R A).cochainComplex (P R A).cochainComplex n) :
    (smoothReducedExteriorIso R A n).hom ≫ ModuleCat.ofHom (augmentedForm R A f) =
      (ModuleCat.extendScalars (β R A)).map (augmentationComponent R A f) ≫
        (smoothReducedExteriorIso R A 0).hom ≫
          ModuleCat.ofHom (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap := by
  let adj := ModuleCat.extendRestrictScalarsAdj (β R A)
  let s := augmentationComponent R A f
  let g := (P R A).π.f 0
  let E := adj.homEquiv ((P R A).complex.X 0) (D A)
  have hE : E.symm g = (smoothReducedExteriorIso R A 0).hom ≫
      ModuleCat.ofHom (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap := by
    change E.symm ((P R A).π.f 0) = _
    rw [augment_eq_form_zero, smoothDiagonalFormCocycle]
    exact E.symm_apply_apply _
  change ((smoothReducedExteriorIso R A n).hom ≫ (smoothReducedExteriorIso R A n).inv ≫
      (adj.homEquiv ((P R A).complex.X n) (D A)).symm (s ≫ g)) = _
  rw [Iso.hom_inv_id_assoc, adj.homEquiv_naturality_left_symm, hE]

open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

private abbrev E := ModuleCat.extendScalars (β R A)

private def relativeCoords (n : ℕ) :
    relative R A n ≅ (smoothReducedComplex R A).X n :=
  relativeToSmoothDiagonalHomology R A n ≪≫ smoothDiagonalHomologyIso R A n

set_option backward.isDefEq.respectTransparency false in
private theorem localCapToZero_component {n : ℕ}
    (x : relativeCohomology R A (D A) n)
    (f : Cocycle (P R A).cochainComplex (P R A).cochainComplex n)
    (hf : smoothLocalExt R A n x = nativeClass (P R A) f) :
    (relativeCoords R A n).inv ≫ smoothAffineCap R A x (add_zero n) ≫ (relativeCoords R A 0).hom =
      (E R A).map (augmentationComponent R A f) := by
  let := HasDerivedCategory.standard (ModuleCat (smoothDiagonalEnvelope R A))
  have hc := derivedAction_zero_component (P R A) (E R A) (smoothReducedComplex_d_zero R A)
    (add_zero n) f
  let q : ℤ := -(n : ℤ)
  let r : ℤ := -(0 : ℤ)
  let I := {b : ℤ // -(0 : ℤ) = b}
  let v (b : I) : (P R A).complex.X n ⟶ (P R A).complex.X 0 :=
    ((P R A).cochainComplexXIso q n rfl).inv ≫
      (f : Cochain (P R A).cochainComplex (P R A).cochainComplex (n : ℤ)).v
        q b.val (by have hb := b.property; dsimp [q]; omega) ≫
      ((P R A).cochainComplexXIso b.val 0 b.property).hom
  let t : I := ⟨r, rfl⟩
  let u : I := ⟨0, neg_zero⟩
  have htu : t = u := Subtype.ext neg_zero
  have hv : v t = augmentationComponent R A f :=
    (congrArg v htu).trans rfl
  have hm := mappedCocycle_component (E R A) f q r (by dsimp [q, r]; omega)
  have hc' := congrArg (fun h => ((E R A).mapIso ((P R A).cochainComplexXIso q n rfl)).inv ≫
    h ≫ ((E R A).mapIso ((P R A).cochainComplexXIso r 0 rfl)).hom) hm
  have hm' :
      ((E R A).mapIso ((P R A).cochainComplexXIso q n rfl)).inv ≫
        (ShiftedHom.map (Cocycle.equivHomShift.symm f)
          ((E R A).mapHomologicalComplex (ComplexShape.up ℤ))).f q ≫
        (CochainComplex.shiftFunctorObjXIso (mappedCochain (P R A) (E R A)) (n : ℤ) q r
          (by dsimp [q, r]; omega)).hom ≫
        ((E R A).mapIso ((P R A).cochainComplexXIso r 0 rfl)).hom = (E R A).map (v t) := by
    simpa only [mappedCochain, v, t, Functor.map_comp, Functor.mapIso_hom,
      Functor.mapIso_inv, Category.assoc] using hc'
  have he := hc.trans (hm'.trans (congrArg (E R A).map hv))
  simpa only [relativeCoords, smoothAffineCap, smoothLocalTorIso, leftDerivedZeroCoords,
    relativeToSmoothDiagonalHomology, smoothDiagonalHomologyIso, zeroTermIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hf, mappedChain, smoothReducedComplex,
    E, β, P, localScalarExt] using he

set_option backward.isDefEq.respectTransparency false in
/-- Capping into degree zero is evaluation of the corresponding ordinary form. -/
theorem smoothAffineCap_eval (n : ℕ)
    (x : relativeCohomology R A (ModuleCat.of A A) n) (w : relative R A n) :
    (smoothH0Iso R A).hom (relativeCap R A x (add_zero n) w) =
      smoothCohomologicalHKRHom R A (ModuleCat.of A A) n x ((smoothAffineHKR R A n).hom w) := by
  rw [relativeCap_eq_smoothAffineCap R A]
  let := HasDerivedCategory.standard (ModuleCat (smoothDiagonalEnvelope R A))
  obtain ⟨f, hf⟩ := exists_nativeCocycle (P R A) (smoothLocalExt R A n x)
  have hφ : smoothCohomologicalHKRHom R A (D A) n x = augmentedForm R A f := by
    rw [nativeClass_augmentedForm R A x f hf.symm, smoothCohomologicalHKRHom_on_class]
  rw [hφ]
  have hc := localCapToZero_component R A x f hf.symm
  have hc' : (relativeCoords R A 0).hom (smoothAffineCap R A x (add_zero n) w) =
      (E R A).map (augmentationComponent R A f) ((relativeCoords R A n).hom w) := by
    have he := congrArg (fun g : (smoothReducedComplex R A).X n ⟶ (smoothReducedComplex R A).X 0 =>
      g ((relativeCoords R A n).hom w)) hc
    change (relativeCoords R A 0).hom (smoothAffineCap R A x (add_zero n)
      ((relativeCoords R A n).inv ((relativeCoords R A n).hom w))) =
      (E R A).map (augmentationComponent R A f) ((relativeCoords R A n).hom w) at he
    rw [ModuleCat.inv_hom_apply] at he
    exact he
  change (ModuleCat.ofHom (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap)
      ((smoothReducedExteriorIso R A 0).hom
        ((relativeCoords R A 0).hom (smoothAffineCap R A x (add_zero n) w))) =
    augmentedForm R A f ((smoothReducedExteriorIso R A n).hom ((relativeCoords R A n).hom w))
  rw [hc']
  have he := congrArg (fun g : (smoothReducedComplex R A).X n ⟶ D A =>
    g ((relativeCoords R A n).hom w)) (augmentedForm_eq_torEvaluation R A f)
  exact he.symm

set_option backward.isDefEq.respectTransparency false in
/-- Under smooth affine HKR the native derived cap is adjoint to left
wedge for the determinant pairing, in all degrees and characteristics. -/
theorem smoothAffineHKR_cap_pairing (i k : ℕ)
    (x : relativeCohomology R A (ModuleCat.of A A) i) (w : relative R A (i + k))
    (y : ⋀[A]^k (Module.Dual A Ω[A⁄R])) :
    exteriorPower.pairingDual A Ω[A⁄R] k y
        ((smoothAffineHKR R A k).hom (relativeCap R A x (rfl : i + k = i + k) w)) =
      exteriorPower.pairingDual A Ω[A⁄R] (i + k)
        (exteriorPower.wedge A (Module.Dual A Ω[A⁄R]) i k ((smoothAffineHKRClass R A i).symm x) y)
        ((smoothAffineHKR R A (i + k)).hom w) := by
  let eval := smoothAffineCap_eval R A
  let y' := smoothAffineHKRClass R A k y
  let z := exteriorPower.wedge A (poly R A) i k ((smoothAffineHKRClass R A i).symm x) y
  have hc : x.comp y' (rfl : i + k = i + k) = smoothAffineHKRClass R A (i + k) z := by
    apply (smoothAffineHKRClass R A (i + k)).symm.injective
    apply Subtype.ext
    rw [smoothAffineHKR_yoneda]
    simp only [y', LinearEquiv.symm_apply_apply]
    rfl
  have he := eval k y' (relativeCap R A x (rfl : i + k = i + k) w)
  change _ = smoothCohomologicalHKRHom R A (ModuleCat.of A A) k (smoothAffineHKRClass R A k y)
    ((smoothAffineHKR R A k).hom (relativeCap R A x (rfl : i + k = i + k) w)) at he
  rw [smoothAffineHKRClass_pairing] at he
  have hf := eval (i + k) (x.comp y' (rfl : i + k = i + k)) w
  rw [← relativeCap_comp R A x y' (rfl : i + k = i + k) (add_zero k) (rfl : i + k = i + k),
    ModuleCat.comp_apply, hc, smoothAffineHKRClass_pairing] at hf
  change _ =
    exteriorPower.pairingDual A Ω[A⁄R] (i + k) z ((smoothAffineHKR R A (i + k)).hom w)
  exact he.symm.trans hf

section ExteriorContraction

open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

variable (S V : Type u) [CommRing S] [AddCommGroup V] [Module S V]
    [Module.Finite S V] [Module.Projective S V]

/-- Perfect determinant duality on exterior powers of a finite projective module. -/
@[expose] def exteriorDualIso (k : ℕ) :
    (⋀[S]^k (Module.Dual S V)) ≃ₗ[S] Module.Dual S (⋀[S]^k V) :=
  LinearEquiv.ofBijective (exteriorPower.pairingDual S V k)
    (bijective_pairingDual_of_projective (B := S) (M := V) k)

/-- Interior product by a polyvector of degree i, in the convention
adjoint to left exterior multiplication on the dual. It is constructed
entirely in the exterior modules, independently of Hochschild theory. -/
def exteriorContraction (i k : ℕ) (x : ⋀[S]^i (Module.Dual S V)) :
    (⋀[S]^(i + k) V) →ₗ[S] (⋀[S]^k V) :=
  letI : Module.Projective S (⋀[S]^k V) := exteriorPower_projective S V k
  let E := exteriorDualIso S V k
  (Module.evalEquiv S (⋀[S]^k V)).symm.toLinearMap.comp
    (E.symm.toLinearMap.dualMap.comp
      ((exteriorPower.pairingDual S V (i + k)).comp
        (exteriorPower.wedge S (Module.Dual S V) i k x)).flip)

/-- The defining evaluation equation for ordinary interior product. -/
theorem exteriorContraction_pairing (i k : ℕ) (x : ⋀[S]^i (Module.Dual S V))
    (w : ⋀[S]^(i + k) V) (y : ⋀[S]^k (Module.Dual S V)) :
    exteriorPower.pairingDual S V k y (exteriorContraction S V i k x w) =
      exteriorPower.pairingDual S V (i + k)
        (exteriorPower.wedge S (Module.Dual S V) i k x y) w := by
  let : Module.Projective S (⋀[S]^k V) := exteriorPower_projective S V k
  let E := exteriorDualIso S V k
  let g := ((exteriorPower.pairingDual S V (i + k)).comp
    (exteriorPower.wedge S (Module.Dual S V) i k x)).flip
  change E y ((Module.evalEquiv S (⋀[S]^k V)).symm (E.symm.toLinearMap.dualMap (g w))) = _
  rw [Module.apply_evalEquiv_symm_apply]
  change g w (E.symm (E y)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Exterior forms are determined by their values on all determinant-pairing tests. -/
theorem exteriorPairing_separates (k : ℕ) {v w : ⋀[S]^k V}
    (h : ∀ y, exteriorPower.pairingDual S V k y v = exteriorPower.pairingDual S V k y w) :
    v = w := by
  let : Module.Projective S (⋀[S]^k V) := exteriorPower_projective S V k
  apply (Module.evalEquiv S (⋀[S]^k V)).injective
  ext f
  obtain ⟨y, rfl⟩ := (exteriorDualIso S V k).surjective f
  exact h y

/-- Ordinary interior product as a bilinear operation in the polyvector
and the form, using the existing exterior contraction in each fiber. -/
@[expose] def exteriorContractionLinear (i k : ℕ) :
    (⋀[S]^i (Module.Dual S V)) →ₗ[S] (⋀[S]^(i + k) V) →ₗ[S] (⋀[S]^k V) where
  toFun := exteriorContraction S V i k
  map_add' x y := by
    apply LinearMap.ext
    intro w
    apply exteriorPairing_separates S V k
    intro z
    simp only [LinearMap.add_apply, map_add, exteriorContraction_pairing]
  map_smul' a x := by
    apply LinearMap.ext
    intro w
    apply exteriorPairing_separates S V k
    intro z
    simp only [RingHom.id_apply, LinearMap.smul_apply, map_smul, exteriorContraction_pairing]

/-- Evaluating the existing bilinear interior product gives ordinary contraction. -/
@[simp] theorem exteriorContractionLinear_apply (i k : ℕ)
    (x : ⋀[S]^i (Module.Dual S V)) (w : ⋀[S]^(i + k) V) :
    exteriorContractionLinear S V i k x w = exteriorContraction S V i k x w := rfl

end ExteriorContraction

/-- For every smooth affine commutative algebra over any commutative
base, the derived cap action on actual Hochschild Tor agrees with the
ordinary interior product under the two affine HKR comparisons. -/
theorem smoothAffineHKR_cap (i k : ℕ)
    (x : relativeCohomology R A (ModuleCat.of A A) i) (w : relative R A (i + k)) :
    (smoothAffineHKR R A k).hom (relativeCap R A x (rfl : i + k = i + k) w) =
      exteriorContraction A Ω[A⁄R] i k ((smoothAffineHKRClass R A i).symm x)
        ((smoothAffineHKR R A (i + k)).hom w) := by
  apply exteriorPairing_separates A Ω[A⁄R] k
  intro y
  exact (smoothAffineHKR_cap_pairing R A i k x w y).trans
    (exteriorContraction_pairing A Ω[A⁄R] i k ((smoothAffineHKRClass R A i).symm x)
      ((smoothAffineHKR R A (i + k)).hom w) y).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

universe u
variable (S V : Type u) [CommRing S] [AddCommGroup V] [Module S V]
    [Module.Finite S V] [Module.Projective S V]

omit [Module.Finite S V] [Module.Projective S V] in
theorem exteriorGrade_cast_value {a b : ℕ} (h : a = b) (x : ⋀[S]^a V) :
    ((h ▸ x : ⋀[S]^b V) : ExteriorAlgebra S V) = x := by
  subst b
  rfl

omit [Module.Finite S V] [Module.Projective S V] in
theorem exteriorGrade_cast_pairing {a b : ℕ} (h : a = b)
    (x : ⋀[S]^a (Module.Dual S V)) (w : ⋀[S]^a V) :
    exteriorPower.pairingDual S V b (h ▸ x) (h ▸ w) =
      exteriorPower.pairingDual S V a x w := by
  subst b
  rfl

/-- Interior product by a one-vector is the existing Koszul contraction
on the native exterior algebra, after transporting the degree index. -/
theorem exteriorContraction_one (k : ℕ) (f : Module.Dual S V) (w : ⋀[S]^(1 + k) V) :
    exteriorContraction S V 1 k (exteriorPower.ιMulti S 1 (fun _ => f)) w =
      contract f k ((Nat.add_comm 1 k) ▸ w) := by
  apply exteriorPairing_separates S V k
  intro y
  rw [exteriorContraction_pairing]
  let e := Nat.add_comm 1 k
  let z := exteriorPower.wedge S (Module.Dual S V) 1 k
    (exteriorPower.ιMulti S 1 (fun _ => f)) y
  have hz : (e ▸ z : ⋀[S]^(k + 1) (Module.Dual S V)) = wedge f k y := by
    apply Subtype.ext
    rw [exteriorGrade_cast_value, wedge_coe]
    change ((exteriorPower.wedge S (Module.Dual S V) 1 k
      (exteriorPower.ιMulti S 1 (fun _ => f)) y : ⋀[S]^(1 + k) (Module.Dual S V)) :
        ExteriorAlgebra S (Module.Dual S V)) = _
    simp only [exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]
    congr 1
    change ExteriorAlgebra.ιMulti S 1 (fun _ => f) = _
    simp [ExteriorAlgebra.ιMulti_succ_apply]
  have hc := exteriorGrade_cast_pairing S V e z w
  rw [hz] at hc
  exact hc.symm.trans (pairingDual_wedge_contract f k y (e ▸ w))

/-- Acting by a wedge of polyvectors agrees with successive contraction,
in the same ordered right-action convention as the native Yoneda action. -/
theorem exteriorContraction_wedge (i j k : ℕ)
    (x : ⋀[S]^i (Module.Dual S V)) (y : ⋀[S]^j (Module.Dual S V)) (w : ⋀[S]^(i + (j + k)) V) :
    exteriorContraction S V j k y (exteriorContraction S V i (j + k) x w) =
      exteriorContraction S V (i + j) k
        (exteriorPower.wedge S (Module.Dual S V) i j x y) ((Nat.add_assoc i j k).symm ▸ w) := by
  apply exteriorPairing_separates S V k
  intro z
  rw [exteriorContraction_pairing, exteriorContraction_pairing, exteriorContraction_pairing]
  let e := (Nat.add_assoc i j k).symm
  let v := exteriorPower.wedge S (Module.Dual S V) i (j + k) x
    (exteriorPower.wedge S (Module.Dual S V) j k y z)
  have hv : (e ▸ v : ⋀[S]^((i + j) + k) (Module.Dual S V)) =
      exteriorPower.wedge S (Module.Dual S V) (i + j) k
        (exteriorPower.wedge S (Module.Dual S V) i j x y) z := by
    apply Subtype.ext
    rw [exteriorGrade_cast_value]
    simp only [v, exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, mul_assoc]
  exact (exteriorGrade_cast_pairing S V e v w).symm.trans
    (congrArg (fun a => exteriorPower.pairingDual S V ((i + j) + k) a (e ▸ w)) hv)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
