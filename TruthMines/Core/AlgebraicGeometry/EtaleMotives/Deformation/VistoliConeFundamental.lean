/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliInterchange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.PureConeFundamental

/-! # The Vistoli rational equivalence of the two iterated normal cones

Kresch, *Canonical rational equivalence of intersections of divisors*, arXiv:
alg-geom/9710011v2, Proposition 2.3 (closed immersions of schemes).
The groups below are integral Chow groups on the product of the two cones.
The two input cycles are actual fundamental cycles, not their reductions. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "qB" => globalConeInclusion B ≫ globalToOriginal B
local notation "sB" => (qB) ≫ s
local notation "K" => A.comap (qB)
local notation "T" => globalNormalCone (K)
local notation "u" => globalConeInclusion (K) ≫ globalToOriginal (K) ≫ (sB)

/-- Computing both consecutive specializations of the ambient fundamental
cycle. In particular the middle cone is not tacitly assumed integral. -/
theorem vistoli_successive_fundamental (n : ℤ) (hx : fundamentalCycle Z ∈ degreeCycles (.ofField s) n) :
    ∃ hi : fundamentalCycle (T) ∈ degreeCycles (.ofField (u)) n,
      specializationToNormalCone (sB) (K) n
          (specializationToNormalCone s B n (QuotientAddGroup.mk (⟨fundamentalCycle Z,hx⟩ : degreeCycles (.ofField s) n))) =
        QuotientAddGroup.mk (⟨fundamentalCycle (T),hi⟩ : degreeCycles (.ofField (u)) n) := by
  obtain ⟨hb,eb⟩ := specializationToNormalCone_fundamental_pure s B n hx
  obtain ⟨hi,ei⟩ := specializationToNormalCone_fundamental_pure (sB) (K) n hb
  exact ⟨hi, (congrArg (specializationToNormalCone (sB) (K) n) eb).trans ei⟩

/-- The pushed, multiplicity-weighted fundamental class of the *scheme*
C_(A×_Z C_B)(C_B), in the product C_A ×_Z C_B. -/
def vistoliIteratedFundamental (n : ℤ) (hx : fundamentalCycle Z ∈ degreeCycles (.ofField s) n) :=
  vistoliNormalizeCorner s A B n (vistoliPushIteratedCone s A B n
    (QuotientAddGroup.mk (⟨fundamentalCycle (T),(vistoli_successive_fundamental s A B n hx).choose⟩ :
      degreeCycles (.ofField (u)) n)))

set_option maxHeartbeats 800000 in
/-- The fundamental cycles of the two genuine iterated cones are rationally
equivalent on their common cone product. No regularity, disjointness,
reducedness of the centres, or expected-dimension condition on their overlap
is imposed. The ambient fundamental cycle is homogeneous of degree n. -/
theorem vistoli_iterated_cone_fundamentals_equal (n : ℤ) (hx : fundamentalCycle Z ∈ degreeCycles (.ofField s) n) :
    vistoliSwapCornerChow s A B n (vistoliIteratedFundamental s A B n hx) =
      vistoliIteratedFundamental s B A n hx := by
  have hab := (vistoli_successive_fundamental s A B n hx).choose_spec
  have hba := (vistoli_successive_fundamental s B A n hx).choose_spec
  exact (congrArg (fun z ↦ vistoliSwapCornerChow s A B n
      (vistoliNormalizeCorner s A B n (vistoliPushIteratedCone s A B n z))) hab).symm.trans
    ((vistoli_iterated_specializations_commute s A B n _).trans
      (congrArg (fun z ↦ vistoliNormalizeCorner s B A n (vistoliPushIteratedCone s B A n z)) hba))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
