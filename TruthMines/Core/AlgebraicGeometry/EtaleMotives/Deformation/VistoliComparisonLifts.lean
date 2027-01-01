/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliFaceCuts

/-! # The closed comparison from the genuine iterated deformation
Its zero-time square is Cartesian. On Chow groups one may push a lift from
that deformation without changing the next cut, provided its punctured
restriction agrees. This does not discard components on the special fibre. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
local notation "qB" => (iB) ≫ (pB)
local notation "K" => A.comap (qB)
local notation "iK" => globalConeInclusion (K)
local notation "sK" => globalToOriginal (K) ≫ (qB) ≫ s
local notation "W" => vistoliFamily A B
local notation "F" => pullback (pA) (qB)
local notation "wA" => pullback.fst (pA) (pB)
local notation "w" => (wA) ≫ (pA) ≫ s
local notation "a" => (wA).appTop (timeSection A)
local notation "m" => fromRight (pA) (pB) (iB)
local notation "l" => fromLeft (pA) (qB) (iA)
local notation "t" => (m).appTop (a)
local notation "f" => vistoliFaceComparison A B
local notation "v" => vistoliIteratedConeInclusion A B
local notation "δ" => (CycleDimensionFunction.ofField (w)).onClosed (m)
local notation "j" => fromLeft (pA) (qB) (productInclusion A s)
local instance vistoliComparisonLiftsInst39 : _root_.AlgebraicGeometry.IsNoetherian F := noetherian_of_immersion (m)
local instance vistoliComparisonLiftsInst40 : _root_.AlgebraicGeometry.IsNoetherian (pullback (productInclusion A s ≫ (pA)) (qB)) :=
  noetherian_of_immersion (j)

theorem vistoliFace_base : (m) ≫ (w) = pullback.snd (pA) (qB) ≫ (qB) ≫ s := by
  rw [fromRight_fst_assoc,pullback.condition_assoc]

theorem vistoliFaceComparison_base : (f) ≫ (m) ≫ (w) = (sK) := by
  rw [vistoliFace_base,vistoliFaceComparison_snd_assoc]

theorem vistoliIteratedDim : (δ).onClosed (f) = CycleDimensionFunction.ofField (sK) :=
  (congrArg (fun η : CycleDimensionFunction F ↦ η.onClosed (f)) (ofField_onClosed (m) (w))).trans
    ((ofField_onClosed (f) _).trans (ofField_congr (vistoliFaceComparison_base s A B)))

theorem vistoliIteratedCornerDim : ((δ).onClosed (l)).onClosed (v) = CycleDimensionFunction.ofField ((iK) ≫ (sK)) := by
  have h : (v) ≫ (l) ≫ (m) ≫ (w) = (iK) ≫ (sK) := by
    rw [←Category.assoc,vistoliInnerComparison_over,Category.assoc,vistoliFaceComparison_base]
  rw [ofField_onClosed,ofField_onClosed,ofField_onClosed]
  exact ofField_congr h

/-- The actual closed pushforward from the true iterated deformation to the
possibly larger first face. -/
def vistoliPushIteratedLift (n : ℤ) :
    ChowGroup (.ofField (sK)) n →+ ChowGroup δ n :=
  (closedChowPush (f) δ n).comp (specializationChowRegrade (vistoliIteratedDim s A B).symm n)

/-- The closed pushforward of the true iterated normal cone into the corner
with the induced face grading. -/
def vistoliPushIteratedCone (n : ℤ) :
    ChowGroup (.ofField ((iK) ≫ (sK))) n →+ ChowGroup ((δ).onClosed (l)) n :=
  (closedChowPush (v) ((δ).onClosed (l)) n).comp (specializationChowRegrade (vistoliIteratedCornerDim s A B).symm n)

private theorem regrade_mk {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    {η ε : CycleDimensionFunction X} (e : η = ε) (n : ℤ) (b : degreeCycles η n) :
    specializationChowRegrade e n (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (⟨b.val, e ▸ b.property⟩ : degreeCycles ε n) :=
  specializationChowRegrade_mk e n b.val b.property _

theorem vistoliOuterCut_closedLift (n : ℤ) (x : ChowGroup (.ofField (sK)) (n+1)) :
    vistoliFaceToCorner s A B δ n (vistoliPushIteratedLift s A B (n+1) x) =
      vistoliPushIteratedCone s A B n (specializeAmbientClass ((qB) ≫ s) (K) n x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    obtain ⟨hz,ez⟩ := specializeAmbientClass_mk_cycle ((qB) ≫ s) (K) n z
    rw [ez]
    unfold vistoliFaceToCorner vistoliPushIteratedCone vistoliPushIteratedLift
    simp only [AddMonoidHom.comp_apply,regrade_mk]
    rw [show closedChowPush (f) δ (n+1) (QuotientAddGroup.mk _) = QuotientAddGroup.mk _ from rfl,
      presentedPrincipalCap_mk]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ((δ).onClosed (l)) n))
    apply Subtype.ext
    change cycleRestrict ⟨(l),(l).isClosedEmbedding.injective⟩ (scalarCut (t)
      (cycleExtend ⟨(f),(f).isClosedEmbedding.injective⟩ z.val)) =
      cycleExtend ⟨(v),(v).isClosedEmbedding.injective⟩ (cycleRestrict ⟨(iK),(iK).isClosedEmbedding.injective⟩
        (scalarCut (timeSection (K)) z.val))
    rw [scalarCut_closed,show (f).appTop (t) = timeSection (K) by rw [vistoliFace_oldTime,vistoliComparison_time]]
    exact cycleRestrict_extend_closed_square (vistoliInnerComparison_cartesian A B).flip _

/-- Equality on the nonzero time open suffices; the equality below holds in
the Chow group of the full corner, not only after pushing to the face. -/
theorem vistoliOuterCut_congr_open (n : ℤ) (x y : ChowGroup δ (n+1))
    (h : openChowRestrict (j) δ (n+1) x = openChowRestrict (j) δ (n+1) y) :
    vistoliFaceToCorner s A B δ n x = vistoliFaceToCorner s A B δ n y := by
  have hA := zero_range_product s A
  rw [scalarZero_range] at hA
  have hc : Set.range (sectionZeroImmersion scalarLineRankOne (scalarLineSection (t))) = (Set.range (j))ᶜ := by
    rw [scalarZero_range,vistoliFace_oldTime,range_of_pullback_square (leftSquare (pA) (qB) (productInclusion A s)),
      ←Scheme.preimage_basicOpen_top,←compl_injective hA]
    rfl
  unfold vistoliFaceToCorner presentedPrincipalCap
  simp only [AddMonoidHom.comp_apply]
  rw [←openPrincipalChowSpecialization_restrict ((m) ≫ (w)) (j) (t) hc δ n x,
      ←openPrincipalChowSpecialization_restrict ((m) ≫ (w)) (j) (t) hc δ n y,h]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
