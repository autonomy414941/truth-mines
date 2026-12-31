module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahBarPowerComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiSignedBar
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! # Ordered differential tensors on the affine Zariski diagram

Tensor products are formed in the category of modules over the varying ring
presheaf. Their restriction maps are genuine maps of the entire tensor, not
independent choices of identifications of local Ext classes.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Ordered, as opposed to alternating, powers of the universal differential
presheaf on the scheme's affine basis. -/
def siteOrderedForms : ℕ → PresheafOfModulesOfCommRing (siteRings X)
  | 0 => 𝟙_ _
  | n+1 => siteDifferentials f ⊗ siteOrderedForms n

set_option backward.isDefEq.respectTransparency false in
/-- On each affine chart the monoidal tensor is the actual tensor power
of its module of relative Kähler differentials. -/
def siteOrderedFormsIso (U : X.AffineZariskiSite) :
    (n : ℕ) → (siteOrderedForms f n).obj (op U) ≅
      ModuleCat.of (affineSectionRing U) (cotangentTensor (barChartAlgebra f U) n)
  | 0 => by
    letI := siteGroundAlgebra f U
    exact (PiTensorProduct.isEmptyEquiv (R := affineSectionRing U)
      (s := fun _ : Fin 0 => Ω[affineSectionRing U⁄baseGlobalSections S]) (Fin 0)).symm.toModuleIso
  | n+1 => (Iso.refl _ ⊗ᵢ siteOrderedFormsIso U n) ≪≫
      (prependTensor (barChartAlgebra f U) n).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- A pure word of ordinary relative forms in the actual presheaf tensor. -/
def siteOrderedWord (U : X.AffineZariskiSite) :
    (n : ℕ) → (Fin n → (siteDifferentials f).obj (op U)) → (siteOrderedForms f n).obj (op U)
  | 0, _ => (1 : affineSectionRing U)
  | n+1, v => v 0 ⊗ₜ[(siteRings X).obj (op U)] siteOrderedWord U n (fun i => v i.succ)

set_option backward.isDefEq.respectTransparency false in
theorem siteOrderedWord_res {U V : X.AffineZariskiSite} (g : V ⟶ U) (n : ℕ)
    (v : Fin n → (siteDifferentials f).obj (op U)) :
    (siteOrderedForms f n).map g.op (siteOrderedWord f U n v) =
      siteOrderedWord f V n (fun i => (siteDifferentials f).map g.op (v i)) := by
  induction n with
  | zero => exact ((siteRings X).map g.op).hom.map_one
  | succ n ih =>
    change ((siteDifferentials f).map g.op (v 0)) ⊗ₜ[(siteRings X).obj (op V)]
      ((siteOrderedForms f n).map g.op (siteOrderedWord f U n (fun i => v i.succ))) = _
    rw [ih]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem siteOrderedFormsIso_word (U : X.AffineZariskiSite) (n : ℕ)
    (v : Fin n → (siteDifferentials f).obj (op U)) :
    (siteOrderedFormsIso f U n).hom (siteOrderedWord f U n v) =
      PiTensorProduct.tprod (affineSectionRing U) v := by
  let := siteGroundAlgebra f U
  induction n with
  | zero =>
    apply (PiTensorProduct.isEmptyEquiv (R := affineSectionRing U) (s := fun _ : Fin 0 =>
      Ω[affineSectionRing U⁄baseGlobalSections S]) (Fin 0)).injective
    let e := PiTensorProduct.isEmptyEquiv (R := affineSectionRing U)
      (s := fun _ : Fin 0 => Ω[affineSectionRing U⁄baseGlobalSections S]) (Fin 0)
    change e (e.symm 1) = e (PiTensorProduct.tprod (affineSectionRing U) v)
    rw [LinearEquiv.apply_symm_apply]
    exact (PiTensorProduct.isEmptyEquiv_apply_tprod (R := affineSectionRing U) (Fin 0) v).symm
  | succ n ih =>
    change prependTensor (barChartAlgebra f U) n ((show Ω[affineSectionRing U⁄baseGlobalSections S] from v 0) ⊗ₜ[affineSectionRing U]
      (show cotangentTensor (barChartAlgebra f U) n from
        (siteOrderedFormsIso f U n).hom (siteOrderedWord f U n (fun i => v i.succ)))) = _
    rw [ih]
    let w : Fin (n+1) → Ω[affineSectionRing U⁄baseGlobalSections S] := v
    have hp := prependTensor_tprod (barChartAlgebra f U) (n := n) (w 0) (fun i => w i.succ)
    refine hp.trans ?_
    apply congrArg (PiTensorProduct.tprod (affineSectionRing U))
    exact funext (Fin.cases rfl (fun _ => rfl))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
