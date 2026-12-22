module

public import TruthMines.Core.Geometry.Hodge.HKR.EtaleBaseChange
public import TruthMines.Core.Geometry.Hodge.HKR.PolynomialComparison
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Hochschild comparisons on standard étale polynomial charts

Use the existing algebra-valued polynomial HKR and étale base-change
comparisons to compute the actual Hochschild Tor on a chart. The
outstanding smooth affine argument must identify the comparisons on
overlaps; local instances of an isomorphism alone do not prove it.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

section EtaleChart

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "Poly[" k "," d "]" => PolynomialHKR.Poly k d

variable (B : Type u) [CommRing B] [Algebra R B]
  [Algebra (Poly[R,m]) B] [IsScalarTower R (Poly[R,m]) B] [Algebra.Etale (Poly[R,m]) B]

/-- The exterior powers of the smooth chart's actual differential basis,
compared with the extended exterior powers of the polynomial basis. -/
def etalePolynomialForms (n : ℕ) :
    B ⊗[Poly[R,m]] (⋀[Poly[R,m]]^n Ω[Poly[R,m]⁄R]) ≃ₗ[B] (⋀[B]^n Ω[B⁄R]) := by
  classical
  let bA := KaehlerDifferential.mvPolynomialBasis R (Fin m)
  let bB := (bA.baseChange B).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (Poly[R,m]) B)
  exact ((bA.exteriorPower n).baseChange B).equiv (bB.exteriorPower n) (Equiv.refl _)

/-- The algebra-valued HKR comparison on a polynomial étale chart. -/
def etalePolynomialHKR (n : ℕ) :
    relative R B n ≅ ModuleCat.of B (⋀[B]^n Ω[B⁄R]) := by
  classical
  let f := algebraMap (Poly[R,m]) B
  let W : Type u := ⋀[Poly[R,m]]^n Ω[Poly[R,m]⁄R]
  let V := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let _ : Module B V := inferInstanceAs (Module B B)
  let _ : IsScalarTower (Poly[R,m]) B V :=
    ⟨fun a b x => by
      change (a • b) * (show B from x) = f a * (b * (show B from x))
      rw [Algebra.smul_def, mul_assoc]⟩
  let eV : V ≃ₗ[B] B := LinearEquiv.refl B B
  let e := TensorProduct.AlgebraTensorModule.congr eV (LinearEquiv.refl (Poly[R,m]) W)
  exact (etaleBaseChange R (Poly[R,m]) B n).symm ≪≫
    (ModuleCat.extendScalars f).mapIso (PolynomialHKR.algebraValuedPolynomialHKR R m n) ≪≫
    (e.trans (etalePolynomialForms R m B n)).toModuleIso

end EtaleChart

section SmoothPoint

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- Every point of a smooth affine algebra has a principal neighbourhood
with the all-degree algebra-valued HKR comparison. This is a statement
about the chosen chart, not yet the global affine comparison. -/
theorem exists_principalHKR_of_smooth (p : Ideal A) [p.IsPrime] :
    ∃ s ∉ p, ∀ n : ℕ, Nonempty
      (relative R (Localization.Away s) n ≅
        ModuleCat.of (Localization.Away s) (⋀[Localization.Away s]^n Ω[Localization.Away s⁄R])) := by
  obtain ⟨s, hs, m, H, htower, hetale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (S := A) (p := p)
  let _ := H
  let _ := htower
  let _ := hetale
  exact ⟨s, hs, fun n => ⟨etalePolynomialHKR R m (Localization.Away s) n⟩⟩

end SmoothPoint

/-- The smooth affine comparison to be established by gluing the chart
maps. This declaration records the type only, not a proof or a
compatibility assertion. -/
def SmoothAffineHKRGoal (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ) : Prop :=
  Algebra.Smooth R A → Nonempty (relative R A n ≅ ModuleCat.of A (⋀[A]^n Ω[A⁄R]))

end TruthMines.Core.Geometry.Hodge.Hochschild
