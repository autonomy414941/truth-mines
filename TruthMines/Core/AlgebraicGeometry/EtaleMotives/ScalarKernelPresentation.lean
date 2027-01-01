/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PresentedPrincipalCap

/-! # Scalar zero presentations under arbitrary base change -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
variable (t : Γ(X,⊤)) (i : D ⟶ X) [IsClosedImmersion i]
local notation "j₀" => sectionZeroImmersion scalarLineRankOne (scalarLineSection t)
variable (hi : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))

theorem scalarZero_kernel_eq : (j₀).ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) := by
  rw [sectionZeroImmersion,Scheme.IdealSheafData.ker_subschemeι,principalSectionZeroIdeal]

def scalarPresentationFromKernel :
    sectionZeroScheme scalarLineRankOne (scalarLineSection t) ≅ D := by
  have hh := hi.trans (scalarZero_kernel_eq t).symm
  have := IsClosedImmersion.isIso_lift i (j₀) hh
  exact asIso (IsClosedImmersion.lift i (j₀) hh.le)

@[reassoc (attr := simp)] theorem scalarPresentationFromKernel_over :
    (scalarPresentationFromKernel t i hi).hom ≫ i = j₀ := IsClosedImmersion.lift_fac ..

include hi in
theorem scalarKernel_cartesian {U E : Scheme.{u}} (f : U ⟶ X) [QuasiCompact f] (l : E ⟶ U)
    (g : E ⟶ D) (sq : IsPullback l g f i) :
    l.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop t}) := by
  calc
    l.ker = i.ker.comap f := by
      rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←sq.isoPullback_hom_fst,
        Scheme.Hom.ker_comp_of_isIso]
    _ = _ := by rw [hi,globalIdeal_comap,Ideal.map_span,Set.image_singleton]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame