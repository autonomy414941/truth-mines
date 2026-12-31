module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EtaleHKRCohomology
import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapPostExact
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorComplexBaseChange
public import Mathlib.LinearAlgebra.Contraction

/-!
# Étale naturality of the affine HKR cap calculus

Cap commutes with the native Tor base-change isomorphism and diagonal
self-Ext pullback, without any smoothness hypothesis. In the smooth
case, the determinant pairing and the canonical degree-zero counit
then identify native homology base change with exterior Kähler base
change. We use the ordinary diagonal Ext/Tor model throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.EtaleHKR

universe u

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.Etale A B]

private theorem flatComparison_eqThrough {S T V : Type u}
    [CommRing S] [CommRing T] [CommRing V]
    (f : S →+* T) (g : T →+* V) (hf : f.Flat)
    (X : ModuleCat.{u} S) {p : S →+* V} (h : g.comp f = p) (n : ℕ) :
    flatExtensionCompositionOfCompEq f g hf X h n =
      eqToIso (congrArg (fun φ : S →+* V => ((ModuleCat.extendScalars φ).leftDerived n).obj X) h.symm) ≪≫
        flatExtensionComposition f g hf X n := by
  subst p
  simp [flatExtensionCompositionOfCompEq_rfl]

set_option backward.isDefEq.respectTransparency false in
private theorem capMapThrough (n : ℕ) :
    (exactExtensionAfterDerived (multiplication R A) (algebraMap A B)
        (RingHom.flat_algebraMap_iff.mpr inferInstance) (diagonal R A) n).hom ≫
      (flatExtensionCompositionOfCompEq (etaleEnvelopeMap R A B) (multiplication R B)
        (envelopeMap_flat R A B) (diagonal R A) (multiplication_comp_envelopeMap R A B) n).hom ≫
      ((ModuleCat.extendScalars (multiplication R B)).leftDerived n).map
        (extendedDiagonalProjection R A B) = baseChangeMap R A B n := by
  rw [flatComparison_eqThrough, baseChangeMap, flatBaseChangeWithBalancedCoefficients,
    extendedDiagonalProjection_eq, Functor.map_comp]
  simp only [Iso.trans_hom, Category.assoc, Functor.mapIso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- For an étale change of algebra, native cap commutes with base change
on Hochschild homology and pullback on diagonal self-Ext. No smoothness
of either algebra over the common ground ring is required. -/
theorem etaleHochschildCapNaturality {i n k : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) i) (h : i + k = n) :
    (ModuleCat.extendScalars (algebraMap A B)).map (relativeCap R A x h) ≫ baseChangeMap R A B k =
      baseChangeMap R A B n ≫ relativeCap R B (etaleCohomologyPullback R A B x) h := by
  let S := Envelope R A
  let T := Envelope R B
  let F := ModuleCat.extendScalars.{u,u,u} (multiplication R A)
  let G := ModuleCat.extendScalars.{u,u,u} (algebraMap A B)
  let L := etaleEnvelopeExtension R A B
  let H := ModuleCat.extendScalars.{u,u,u} (multiplication R B)
  let I := ModuleCat.extendScalars.{u,u,u} ((algebraMap A B).comp (multiplication R A))
  let p := extendedDiagonalProjection R A B
  let a := diagonal R A
  let b := diagonal R B
  let P := ProjectiveResolution.of a
  let Q := ProjectiveResolution.of b
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let := HasDerivedCategory.standard (ModuleCat.{u} T)
  let : PreservesFiniteLimits L := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (envelopeMap_flat R A B)
  let : L.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (etaleEnvelopeMap R A B))
  let P' := L.mapProjectiveResolution P
  let z := etaleCohomologyPullback R A B x
  let e (m : ℕ) := exactExtensionAfterDerived (multiplication R A) (algebraMap A B)
        (RingHom.flat_algebraMap_iff.mpr inferInstance) a m
  let c (m : ℕ) := flatExtensionCompositionOfCompEq (etaleEnvelopeMap R A B) (multiplication R B)
        (envelopeMap_flat R A B) a (multiplication_comp_envelopeMap R A B) m
  let u (m : ℕ) := (H.leftDerived m).map p
  let q : P'.Hom Q p :=
    ⟨ProjectiveResolution.lift p P' Q, by
      rw [ChainComplex.single₀_map_f_zero]
      exact ProjectiveResolution.lift_commutes_zero _ _ _⟩
  have he : G.map (derivedAction P F x h) ≫ (e k).hom =
      (e n).hom ≫ derivedAction P I x h :=
    derivedAction_exactExtensionAfterDerived (multiplication R A) (algebraMap A B)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) a x h
  have hc : derivedAction P I x h ≫ (c k).hom =
      (c n).hom ≫ derivedAction P' H (x.mapExactFunctor L) h :=
    derivedAction_flatExtension (etaleEnvelopeMap R A B) (multiplication R B)
      (envelopeMap_flat R A B) (multiplication_comp_envelopeMap R A B) a x h
  have hu : derivedAction P' H (x.mapExactFunctor L) h ≫ u k =
      u n ≫ derivedAction Q H z h :=
    derivedAction_naturality H q h _ _ (etaleCohomologyPullback_intertwines R A B x).symm
  change G.map (derivedAction P F x h) ≫ baseChangeMap R A B k =
    baseChangeMap R A B n ≫ derivedAction Q H z h
  rw [← capMapThrough R A B k, ← capMapThrough R A B n]
  change _ ≫ (e k).hom ≫ (c k).hom ≫ u k = ((e n).hom ≫ (c n).hom ≫ u n) ≫ _
  simp only [Category.assoc, reassoc_of% he, reassoc_of% hc, hu]

section DegreeZero

open TensorProduct

set_option backward.isDefEq.respectTransparency false in
private theorem etaleIntrinsicH0_naturality :
    baseChangeMap R A B 0 ≫ (intrinsicH0Iso R B).hom =
      (ModuleCat.extendScalars (algebraMap A B)).map (intrinsicH0Iso R A).hom ≫
        (extendScalarsRegularIso (D := A) (B := B)).hom := by
  let S := Envelope R A
  let T := Envelope R B
  let α := algebraMap A B
  let μ := multiplication R A
  let ν := multiplication R B
  let f := etaleEnvelopeMap R A B
  let hp : ν.comp f = α.comp μ := multiplication_comp_envelopeMap R A B
  let a := diagonal R A
  let b := diagonal R B
  let E := ModuleCat.extendScalars.{u,u,u} μ
  let G := ModuleCat.extendScalars.{u,u,u} α
  let H := ModuleCat.extendScalars.{u,u,u} ν
  let L := etaleEnvelopeExtension R A B
  let J := ModuleCat.extendScalars.{u,u,u} (α.comp μ)
  let p := extendedDiagonalProjection R A B
  let cA := counitOfSurjectiveIso μ (multiplication_surjective R A) (ModuleCat.of A A)
  let cB := counitOfSurjectiveIso ν (multiplication_surjective R B) (ModuleCat.of B B)
  let cR := extendScalarsRegularIso (D := A) (B := B)
  let d := (underivedCompOfCompEq f ν hp).hom.app a
  let e := (ModuleCat.extendScalarsComp μ α).app a
  let η := exactExtensionAfterDerived μ α (RingHom.flat_algebraMap_iff.mpr inferInstance) a 0
  let κ := flatExtensionCompositionOfCompEq f ν (envelopeMap_flat R A B) a hp 0
  have hD : d ≫ H.map p ≫ cB.hom = e.hom ≫ G.map cA.hom ≫ cR.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change cB.hom (H.map p (d ((1 : B) ⊗ₜ[S,α.comp μ] x))) =
      cR.hom (G.map cA.hom (e.hom ((1 : B) ⊗ₜ[S,α.comp μ] x)))
    rw [show d ((1 : B) ⊗ₜ[S,α.comp μ] x) =
        (1 : B) ⊗ₜ[T,ν] ((1 : T) ⊗ₜ[S,f] x) from underivedCompOfCompEq_one f ν hp a x,
      show e.hom ((1 : B) ⊗ₜ[S,α.comp μ] x) =
        (1 : B) ⊗ₜ[A,α] ((1 : A) ⊗ₜ[S,μ] x) from ModuleCat.extendScalarsComp_hom_app_one_tmul μ α a x]
    change cB.hom ((1 : B) ⊗ₜ[T,ν] (p ((1 : T) ⊗ₜ[S,f] x))) =
      cR.hom ((1 : B) ⊗ₜ[A,α] (cA.hom ((1 : A) ⊗ₜ[S,μ] x)))
    have hx := extendedDiagonalProjection_one R A B x
    change p ((1 : T) ⊗ₜ[S,f] x) = α (show A from x) at hx
    rw [hx]
    change cB.hom ((1 : B) ⊗ₜ[T,ν] (show b from α (show A from x))) =
      cR.hom ((1 : B) ⊗ₜ[A,α] (cA.hom ((1 : A) ⊗ₜ[S,μ] x)))
    rw [counitOfSurjectiveIso_hom_one, counitOfSurjectiveIso_hom_one, extendScalarsRegularIso_one]
  have hη : η.hom ≫ J.fromLeftDerivedZero.app a = G.map (E.fromLeftDerivedZero.app a) ≫ e.inv :=
    exactExtensionAfterDerived_hom_zero μ α (RingHom.flat_algebraMap_iff.mpr inferInstance) a
  have hκ : κ.hom ≫ H.fromLeftDerivedZero.app (L.obj a) = J.fromLeftDerivedZero.app a ≫ d :=
    flatExtensionCompositionOfCompEq_hom_zero f ν (envelopeMap_flat R A B) a hp
  have hp0 : (H.leftDerived 0).map p ≫ H.fromLeftDerivedZero.app b =
      H.fromLeftDerivedZero.app (L.obj a) ≫ H.map p := H.fromLeftDerivedZero.naturality p
  rw [← capMapThrough R A B 0]
  change (η.hom ≫ κ.hom ≫ (H.leftDerived 0).map p) ≫
    (H.fromLeftDerivedZero.app b ≫ cB.hom) =
      G.map (E.fromLeftDerivedZero.app a ≫ cA.hom) ≫ cR.hom
  simp only [Category.assoc, reassoc_of% hp0, reassoc_of% hκ, reassoc_of% hη]
  rw [hD]
  simp [e, Functor.map_comp]

end DegreeZero

/-- Exterior Kähler base change in the category of modules. -/
def etaleFormsBaseChangeIso (n : ℕ) :
    (ModuleCat.extendScalars.{u,u,u} (algebraMap A B)).obj (ModuleCat.of A (⋀[A]^n Ω[A⁄R])) ≅
      ModuleCat.of B (⋀[B]^n Ω[B⁄R]) := by
  exact extendScalarsTensorIso (B := B) (ModuleCat.of A (⋀[A]^n Ω[A⁄R])) ≪≫
    (etaleFormsBaseChange R A B n).toModuleIso

section Pairing

variable [Algebra.Smooth R A]

set_option backward.isDefEq.respectTransparency false in
/-- The actual exterior base-change maps transport the determinant pairing
of differential forms with polyvectors on unit tensors. -/
theorem etalePairing_one_tmul (n : ℕ) (x : ⋀[A]^n (Module.Dual A Ω[A⁄R])) (y : ⋀[A]^n Ω[A⁄R]) :
    exteriorPower.pairingDual B Ω[B⁄R] n
      (etalePolyvectorsBaseChange R A B n ((1 : B) ⊗ₜ[A] x))
      (etaleFormsBaseChange R A B n ((1 : B) ⊗ₜ[A] y)) =
      algebraMap A B (exteriorPower.pairingDual A Ω[A⁄R] n x y) := by
  let Z := ⋀[A]^n (Module.Dual A Ω[A⁄R])
  let V := ⋀[A]^n Ω[A⁄R]
  let P := ((etalePolyvectorsBaseChange R A B n).toLinearMap.restrictScalars A).comp
    (TensorProduct.mk A B Z (1 : B))
  let Q := ((etaleFormsBaseChange R A B n).toLinearMap.restrictScalars A).comp
    (TensorProduct.mk A B V (1 : B))
  let f := ((exteriorPower.pairingDual B Ω[B⁄R] n).flip (Q y)).restrictScalars A ∘ₗ P
  let g := (Algebra.linearMap A B).comp ((exteriorPower.pairingDual A Ω[A⁄R] n).flip y)
  have h : f = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    let F := ((exteriorPower.pairingDual B Ω[B⁄R] n) (P (exteriorPower.ιMulti A n u))).restrictScalars A ∘ₗ Q
    let G := (Algebra.linearMap A B).comp (exteriorPower.pairingDual A Ω[A⁄R] n (exteriorPower.ιMulti A n u))
    have h' : F = G := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorPower.pairingDual B Ω[B⁄R] n
          (etalePolyvectorsBaseChange R A B n ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A n u))
          (etaleFormsBaseChange R A B n ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A n v)) =
        algebraMap A B (exteriorPower.pairingDual A Ω[A⁄R] n
          (exteriorPower.ιMulti A n u) (exteriorPower.ιMulti A n v))
      rw [etalePolyvectorsBaseChange_tmul_wedge, etaleFormsBaseChange_tmul_wedge,
        one_smul, one_smul, exteriorPower.pairingDual_ιMulti_ιMulti,
        exteriorPower.pairingDual_ιMulti_ιMulti, RingHom.map_det]
      apply congrArg Matrix.det
      ext i j
      exact etaleKaehlerDualPullback_on_map R A B (u j) (v i)
    exact LinearMap.congr_fun h' y
  exact LinearMap.congr_fun h x


end Pairing

set_option backward.isDefEq.respectTransparency false in
/-- On unit pure tensors, the exterior Kähler isomorphism uses the ordinary tensor comparison. -/
theorem etaleFormsBaseChangeIso_one (n : ℕ) (w : ⋀[A]^n Ω[A⁄R]) :
    (etaleFormsBaseChangeIso R A B n).hom ((1 : B) ⊗ₜ[A,algebraMap A B]
      (show ModuleCat.of A (⋀[A]^n Ω[A⁄R]) from w)) =
    etaleFormsBaseChange R A B n ((1 : B) ⊗ₜ[A] w) := by
  change etaleFormsBaseChange R A B n
    ((extendScalarsTensorIso (B := B) (ModuleCat.of A (⋀[A]^n Ω[A⁄R]))).hom _) = _
  rw [extendScalarsTensorIso_tmul]

section SmoothHomology

variable [Algebra.Smooth R A] [Algebra.Smooth R B]

set_option backward.isDefEq.respectTransparency false in
omit [Algebra.Smooth R A] [Algebra.Smooth R B] in
private theorem etaleIntrinsicH0_on_one (w : relative R A 0) :
    (intrinsicH0Iso R B).hom (baseChangeMap R A B 0 ((1 : B) ⊗ₜ[A,algebraMap A B] w)) =
      algebraMap A B ((intrinsicH0Iso R A).hom w) := by
  let E := ModuleCat.extendScalars.{u,u,u} (algebraMap A B)
  have h := congrArg (fun f : E.obj (relative R A 0) ⟶ ModuleCat.of B B =>
    f ((1 : B) ⊗ₜ[A,algebraMap A B] w)) (etaleIntrinsicH0_naturality R A B)
  change _ = _ at h
  exact h.trans (extendScalarsRegularIso_one (D := A) (B := B) _)

set_option backward.isDefEq.respectTransparency false in
private theorem smoothAffineEtaleHKR_on_one (n : ℕ) (w : relative R A n) :
    etaleFormsBaseChange R A B n
      ((1 : B) ⊗ₜ[A] (intrinsicSmoothAffineHKR R A n).hom w) =
      (intrinsicSmoothAffineHKR R B n).hom (baseChangeMap R A B n ((1 : B) ⊗ₜ[A,algebraMap A B] w)) := by
  let E := ModuleCat.extendScalars.{u,u,u} (algebraMap A B)
  let wB := baseChangeMap R A B n ((1 : B) ⊗ₜ[A,algebraMap A B] w)
  let wAForm := (intrinsicSmoothAffineHKR R A n).hom w
  let formL := etaleFormsBaseChange R A B n ((1 : B) ⊗ₜ[A] wAForm)
  let formR := (intrinsicSmoothAffineHKR R B n).hom wB
  let C := etalePolyvectorsBaseChange R A B n
  let xA := intrinsicSmoothAffineHKRClass R A n
  let xB := intrinsicSmoothAffineHKRClass R B n
  have h0 (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
      exteriorPower.pairingDual B Ω[B⁄R] n (C ((1 : B) ⊗ₜ[A] z)) formL =
        exteriorPower.pairingDual B Ω[B⁄R] n (C ((1 : B) ⊗ₜ[A] z)) formR := by
    let q := relativeCap R A (xA z) (add_zero n) w
    have hA : exteriorPower.pairingDual A Ω[A⁄R] n z wAForm = (intrinsicH0Iso R A).hom q := by
      change exteriorPower.pairingDual A Ω[A⁄R] n z ((intrinsicSmoothAffineHKR R A n).hom w) = _
      rw [intrinsicSmoothAffineHKR_eq, ← intrinsicHKRForm_eq]
      exact intrinsicHKRForm_eval R A n w z
    have hB : exteriorPower.pairingDual B Ω[B⁄R] n (C ((1 : B) ⊗ₜ[A] z)) formR =
        (intrinsicH0Iso R B).hom
          (relativeCap R B (xB (C ((1 : B) ⊗ₜ[A] z))) (add_zero n) wB) := by
      change exteriorPower.pairingDual B Ω[B⁄R] n _ ((intrinsicSmoothAffineHKR R B n).hom wB) = _
      rw [intrinsicSmoothAffineHKR_eq, ← intrinsicHKRForm_eq]
      exact intrinsicHKRForm_eval R B n wB _
    have hExt : etaleCohomologyPullback R A B (xA z) = xB (C ((1 : B) ⊗ₜ[A] z)) :=
      etaleCohomologyPullback_exterior R A B n z
    have hc := congrArg (fun f : E.obj (relative R A n) ⟶ relative R B 0 =>
      f ((1 : B) ⊗ₜ[A,algebraMap A B] w)) (etaleHochschildCapNaturality R A B (xA z) (add_zero n))
    change baseChangeMap R A B 0 ((1 : B) ⊗ₜ[A,algebraMap A B] q) =
      relativeCap R B (etaleCohomologyPullback R A B (xA z)) (add_zero n) wB at hc
    rw [hExt] at hc
    calc
      _ = algebraMap A B (exteriorPower.pairingDual A Ω[A⁄R] n z wAForm) :=
        etalePairing_one_tmul R A B n z wAForm
      _ = algebraMap A B ((intrinsicH0Iso R A).hom q) := congrArg (algebraMap A B) hA
      _ = _ := (etaleIntrinsicH0_on_one R A B q).symm.trans ((congrArg _ hc).trans hB.symm)
  change formL = formR
  apply exteriorPairing_separates B Ω[B⁄R] n
  intro zB
  let pL := ((exteriorPower.pairingDual B Ω[B⁄R] n).flip formL).comp C.toLinearMap
  let pR := ((exteriorPower.pairingDual B Ω[B⁄R] n).flip formR).comp C.toLinearMap
  have hp : pL = pR := by
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext'
    intro b z
    change pL (b ⊗ₜ[A] z) = pR (b ⊗ₜ[A] z)
    rw [show b ⊗ₜ[A] z = b • ((1 : B) ⊗ₜ[A] z) by simp [TensorProduct.smul_tmul'],
      pL.map_smul, pR.map_smul]
    exact congrArg (b • ·) (h0 z)
  obtain ⟨q, rfl⟩ := C.surjective zB
  exact LinearMap.congr_fun hp q

set_option backward.isDefEq.respectTransparency false in
/-- The existing native étale Hochschild homology isomorphism agrees
with canonical base change on differential forms under intrinsic HKR. -/
theorem smoothAffineEtaleHKR (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).map (intrinsicSmoothAffineHKR R A n).hom ≫
        (etaleFormsBaseChangeIso R A B n).hom =
      baseChangeMap R A B n ≫ (intrinsicSmoothAffineHKR R B n).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro w
  change (etaleFormsBaseChangeIso R A B n).hom ((1 : B) ⊗ₜ[A,algebraMap A B]
      ((intrinsicSmoothAffineHKR R A n).hom w)) =
    (intrinsicSmoothAffineHKR R B n).hom (baseChangeMap R A B n ((1 : B) ⊗ₜ[A,algebraMap A B] w))
  rw [etaleFormsBaseChangeIso_one]
  exact smoothAffineEtaleHKR_on_one R A B n w

end SmoothHomology

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.EtaleHKR
