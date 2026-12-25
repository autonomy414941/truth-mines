/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.SectionIntersectionIndex

/-! # Successive Cartier sections on an integral scheme
The first cut is the actual closed zero scheme. The second cut acts on its
entire fundamental cycle, including all nonreduced multiplicities. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] {M N : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) :
    AlgebraicGeometry.IsNoetherian (sectionZeroScheme hM s) := noetherian_of_immersion (sectionZeroImmersion hM s)

/-- A section does not vanish identically on any component of the scheme
cut out by the first section. This is the actual proper-intersection condition. -/
def sectionMeetsProperly (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (t : Γ(N,⊤)) : Prop :=
  ∀ η, sectionOnComponent (pullModuleSection (sectionZeroImmersion hM s) N ⊤ t) η ≠ 0

def successiveSectionIntersection (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
    (s : Γ(M,⊤)) (t : Γ(N,⊤)) (hp : sectionMeetsProperly hM s t) : AlgebraicCycle X ℤ :=
  let i := sectionZeroImmersion hM s
  cycleExtend (X := sectionZeroScheme hM s) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩
    (fundamentalSectionIntersection (isRankOneSchemeModule_pullback i hN) (pullModuleSection i N ⊤ t) hp)

theorem successiveSectionIntersection_local (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
    (s : Γ(M,⊤)) (t : Γ(N,⊤)) (hp : sectionMeetsProperly hM s t) (z : sectionZeroScheme hM s)
    (hz : coheight z = 1) (e : RationalFrame M) (f : RationalFrame N)
    (he : sectionZeroImmersion hM s z ∈ e.U) (hf : sectionZeroImmersion hM s z ∈ f.U) :
    successiveSectionIntersection hM hN s t hp (sectionZeroImmersion hM s z) =
      localEquationIndex (sectionLocalEquation t f hf) (modEqn (sectionLocalEquation s e he)) := by
  let i := sectionZeroImmersion hM s
  let hB := isRankOneSchemeModule_pullback i hN
  let b := pointFrame hB z
  let a := sectionLocalEquation s e he
  let c := sectionLocalEquation t f hf
  have hb := mem_pointFrame hB z
  refine (cycleExtend_apply_image (X := sectionZeroScheme hM s) (Y := X)
    ⟨i,i.isClosedEmbedding.injective⟩
    (fundamentalSectionIntersection hB (pullModuleSection i N ⊤ t) hp) z).trans ?_
  rw [fundamentalSectionIntersection_at_point hB _ hp b hb hz]
  obtain ⟨v,hv⟩ := pulledSectionLocalEquation i t f b hf hb
  rw [hv,localEquationIndex_mul_unit]
  let E := sectionZeroStalkEquiv hM s z e he
  change localEquationIndex (i.stalkMap z c) _ = localEquationIndex c (modEqn a)
  rw [← sectionZeroStalkEquiv_mk hM s z e he c,localEquationIndex_ringEquiv]
  exact (localEquationIndex_algebraMap_surjective (S := modEqn a) Ideal.Quotient.mk_surjective c).symm

end TruthMines.Core.Geometry.EtaleMotives
