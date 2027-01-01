module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExplicitAffineHKR
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRPresheaf

/-!
# The signed Hochschild bar on the affine Zariski basis

Take the genuine signed classical Hochschild chains on each affine
section algebra. A restriction is the adjoint of the existing chain
map after extension of scalars. Functoriality is checked on actual
tensor words, and the differential square follows under adjunction
from the signed affine comparison of the classical chains.

This file constructs the presheaf of chains, not merely a presheaf of
its homology objects.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite HomologicalComplex
open scoped TensorProduct ChangeOfRings TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

open SignedBar

universe u

section AlgebraRestriction

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}

/-- Restrict a signed chain along an algebra map by the actual
extension–restriction adjunction. -/
def signedBarRestriction (f : A ⟶ B) (n : ℕ) :
    (classicalHochschildComplex A).X n ⟶
      (ModuleCat.restrictScalars (rf f)).obj ((classicalHochschildComplex B).X n) :=
  ((ModuleCat.extendRestrictScalarsAdj (rf f)).homEquiv _ _) (nextClassicalLevel f n)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction applies the algebra map in every slot, including slot zero. -/
theorem signedBarRestriction_word (f : A ⟶ B) (n : ℕ) (a : Fin (n + 1) → A) :
    signedBarRestriction f n (hochschildWord A n a) = hochschildWord B n (fun j => f.hom (a j)) := by
  change nextClassicalLevel f n ((1 : B) ⊗ₜ[A,rf f] hochschildWord A n a) = _
  rw [nextClassicalLevel_word, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Signed Hochschild boundary commutes with the adjoint restriction. -/
theorem signedBarRestriction_d (f : A ⟶ B) (n : ℕ) :
    signedBarRestriction f (n + 1) ≫ (ModuleCat.restrictScalars (rf f)).map
        ((classicalHochschildComplex B).d (n + 1) n) =
      (classicalHochschildComplex A).d (n + 1) n ≫ signedBarRestriction f n := by
  let E := ModuleCat.extendRestrictScalarsAdj (rf f)
  apply (E.homEquiv _ _).symm.injective
  rw [E.homEquiv_naturality_right_symm, E.homEquiv_naturality_left_symm]
  change (E.homEquiv _ _).symm ((E.homEquiv _ _) (nextClassicalLevel f (n + 1))) ≫ _ =
    _ ≫ (E.homEquiv _ _).symm ((E.homEquiv _ _) (nextClassicalLevel f n))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact nextClassicalLevel_comm f n

end AlgebraRestriction

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The actual affine section ring viewed over the ground sections. -/
abbrev barChartAlgebra (U : X.AffineZariskiSite) : CommAlgCat (baseGlobalSections S) :=
  letI := siteGroundAlgebra f U
  CommAlgCat.of (baseGlobalSections S) (affineSectionRing U)

/-- An affine Zariski restriction regarded as a map over the ground sections. -/
def barChartHom {U V : X.AffineZariskiSite} (e : V ⟶ U) :
    barChartAlgebra f U ⟶ barChartAlgebra f V := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  exact CommAlgCat.ofHom
    { (siteRes e).hom with
      commutes' := fun a =>
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (groundMap_res f e)) a }

set_option backward.isDefEq.respectTransparency false in
/-- The identity chart restriction is the identity algebra map. -/
theorem barChartHom_id (U : X.AffineZariskiSite) :
    barChartHom f (𝟙 U) = 𝟙 (barChartAlgebra f U) := by
  let := siteGroundAlgebra f U
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change ((siteRings X).map (𝟙 (op U))).hom a = a
  rw [(siteRings X).map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Successive chart restrictions compose over the ground sections. -/
theorem barChartHom_comp {U V W : X.AffineZariskiSite} (e : V ⟶ U) (g : W ⟶ V) :
    barChartHom f (g ≫ e) = barChartHom f e ≫ barChartHom f g := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f W
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change ((siteRings X).map (e.op ≫ g.op)).hom a =
    ((siteRings X).map g.op).hom (((siteRings X).map e.op).hom a)
  rw [(siteRings X).map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each degree of the genuine signed bar gives a presheaf of modules
over the affine Zariski basis. -/
def siteSignedBarTerm (n : ℕ) : PresheafOfModulesOfCommRing (siteRings X) := by
  refine PresheafOfModulesOfCommRing.mk
    (fun U => (classicalHochschildComplex (barChartAlgebra f U.unop)).X n)
    (fun e => signedBarRestriction (barChartHom f e.unop) n) ?_ ?_
  · intro U
    apply classicalHochschild_word_ext (barChartAlgebra f U.unop) n
    intro a
    change signedBarRestriction (barChartHom f (𝟙 U.unop)) n
      (hochschildWord (barChartAlgebra f U.unop) n a) = hochschildWord (barChartAlgebra f U.unop) n a
    have h := signedBarRestriction_word (barChartHom f (𝟙 U.unop)) n a
    have h' : ∀ j, (barChartHom f (𝟙 U.unop)).hom (a j) = a j := by
      intro j
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (barChartHom_id f U.unop)) (a j)
    exact h.trans (congrArg (hochschildWord (barChartAlgebra f U.unop) n) (funext h'))
  · intro U V W e g
    apply classicalHochschild_word_ext (barChartAlgebra f U.unop) n
    intro a
    change signedBarRestriction (barChartHom f (g.unop ≫ e.unop)) n
      (hochschildWord (barChartAlgebra f U.unop) n a) =
      signedBarRestriction (barChartHom f g.unop) n
        (signedBarRestriction (barChartHom f e.unop) n (hochschildWord (barChartAlgebra f U.unop) n a))
    have h := signedBarRestriction_word (barChartHom f (g.unop ≫ e.unop)) n a
    have h' : ∀ j, (barChartHom f (g.unop ≫ e.unop)).hom (a j) =
        (barChartHom f g.unop).hom ((barChartHom f e.unop).hom (a j)) := by
      intro j
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (barChartHom_comp f e.unop g.unop)) (a j)
    calc
      _ = hochschildWord (barChartAlgebra f W.unop) n _ := h
      _ = hochschildWord (barChartAlgebra f W.unop) n _ :=
        congrArg (hochschildWord (barChartAlgebra f W.unop) n) (funext h')
      _ = _ := by
        exact (signedBarRestriction_word (barChartHom f g.unop) n
          (fun j => (barChartHom f e.unop).hom (a j))).symm.trans
          (congrArg (fun v : (classicalHochschildComplex (barChartAlgebra f V.unop)).X n =>
            signedBarRestriction (barChartHom f g.unop) n v)
              (signedBarRestriction_word (barChartHom f e.unop) n a).symm)

/-- The presheaf morphism furnished by the signed Hochschild differential. -/
def siteSignedBarBoundary (n : ℕ) : siteSignedBarTerm f (n + 1) ⟶ siteSignedBarTerm f n :=
  { app := fun U => (classicalHochschildComplex (barChartAlgebra f U.unop)).d (n + 1) n
    naturality := fun e => signedBarRestriction_d (barChartHom f e.unop) n }

/-- The actual presheaf complex of signed Hochschild chains on the affine basis. -/
def siteSignedBar : ChainComplex (PresheafOfModulesOfCommRing (siteRings X)) ℕ :=
  ChainComplex.of (siteSignedBarTerm f) (siteSignedBarBoundary f) (fun n => by
    ext U : 1
    exact (classicalHochschildComplex (barChartAlgebra f U.unop)).d_comp_d (n + 2) (n + 1) n)

/-- In neighboring degrees the differential is the signed chart boundary. -/
theorem siteSignedBar_d (n : ℕ) :
    (siteSignedBar f).d (n + 1) n = siteSignedBarBoundary f n := by
  change ChainComplex.of.d (siteSignedBarTerm f) (siteSignedBarBoundary f) (n + 1) n = _
  exact ChainComplex.of_d _ _ n

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
