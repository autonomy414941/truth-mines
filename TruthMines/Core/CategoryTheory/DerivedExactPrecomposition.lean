/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport

/-! An exact, injective-preserving precomposition commutes with
ordinary right derived functors, by transporting actual injective
resolutions. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport

namespace TruthMines.Core.CategoryTheory.DerivedExactPrecomposition

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesInjectiveObjects]
  (G : D ⥤ E) [G.Additive]

set_option backward.isDefEq.respectTransparency false

/-- The native natural comparison for exact, injective-preserving
precomposition. -/
def rightDerivedExactPrecompIso (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n :=
  NatIso.ofComponents (fun A =>
    let I := injectiveResolution A
    I.isoRightDerivedObj (F ⋙ G) n ≪≫
      ((mapInjectiveResolution F I).isoRightDerivedObj G n).symm) (by
    intro A B f
    let I := injectiveResolution A
    let J := injectiveResolution B
    let φ := InjectiveResolution.desc f J I
    have hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι :=
      InjectiveResolution.desc_commutes f J I
    have hφ₀ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
      simpa only [CochainComplex.single₀_map_f_zero] using InjectiveResolution.desc_commutes_zero f J I
    have hψ₀ := mapInjectiveResolution_commutes_zero F I J f φ hφ
    have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ₀ (F ⋙ G) n
    have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality (F.map f)
      (mapInjectiveResolution F I) (mapInjectiveResolution F J)
      ((F.mapHomologicalComplex (.up ℕ)).map φ) hψ₀ G n
    change ((F ⋙ G).rightDerived n).map f ≫
      (J.isoRightDerivedObj (F ⋙ G) n).hom ≫
        ((mapInjectiveResolution F J).isoRightDerivedObj G n).inv =
      ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        ((mapInjectiveResolution F I).isoRightDerivedObj G n).inv) ≫
        (G.rightDerived n).map (F.map f)
    rw [reassoc_of% h1, Category.assoc, h2]
    rfl)

end TruthMines.Core.CategoryTheory.DerivedExactPrecomposition
