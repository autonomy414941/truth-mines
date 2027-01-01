/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysinInterchange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GeometricDiagonalTransport

/-! # Evaluating the ordered refined intersection on its actual support -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
  (f : S ⟶ X) (I : X.IdealSheafData) (g : S ⟶ Y) (J : Y.IdealSheafData)
  (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "iK" => (I.comap ((iB)≫f)).subschemeι
local instance evalCommonNoeth : _root_.AlgebraicGeometry.IsNoetherian (pullback (iA) (iB)) :=
  noetherian_of_immersion (pullback.fst (iA) (iB))
local notation "sT" => pullback.fst (iA) (iB)≫(iA)≫s
local notation "sO" => (iK)≫(iB)≫s

/-- To evaluate an ordered intersection, one can separately identify the
direct image of the last centre and the value of the second refined pull. -/
theorem evaluateOrderedGysin (r : ℕ) (hr : LocallyRegularSequence I r)
    (d : ℕ) (hd : LocallyRegularSequence J d) (p n : ℤ) (hn : n=p+r+d) {V : Type*}
    (F : ChowGroup (.ofField (sT)) p → V) (L : ChowGroup (.ofField (sO)) p → V)
    (R : ChowGroup (.ofField ((iB)≫s)) (p+r) → V)
    (hL : ∀ x, F (properChowPushOver (orderedCenterToCommon f I g J).hom (sT) (sO)
      (orderedCenterToCommon_field f I g J s) p x) = L x)
    (hR : ∀ x, L (refinedGysin ((iB)≫f) I r hr ((iB)≫s) p x) = R x)
    (a : ChowGroup (.ofField s) n) :
    F (orderedRefinedIntersection f I g J s r hr d hd p n hn a) =
      R (gysinOnAt g J _ rfl d hd s (p+r) n hn a) :=
  (hL _).trans (hR _)
/-- Evaluate both pushes by a proper model of the common support. This is a
formula on the common support, not merely after inclusion in the ambient. -/
theorem orderedGysin_commonModel {D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian D]
    [_root_.AlgebraicGeometry.IsNoetherian X] (r : ℕ) (hr : LocallyRegularSequence I r)
    (d : ℕ) (hd : LocallyRegularSequence J d) (p n : ℤ) (hn : n=p+r+d)
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (v : D ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (ht : ((iB)≫f)≫t=(iB)≫s) [IsProper ((iB)≫f)]
    (c : pullback (iA) (iB) ⟶ D) [IsProper c] (hc : c≫v = (sT))
    (l : (I.comap ((iB)≫f)).subscheme ⟶ D) [IsProper l] (hl : l≫v=(sO))
    (z : I.subscheme ⟶ D) [IsProper z] (hz : z≫v=I.subschemeι≫t)
    (H : (orderedCenterToCommon f I g J).hom≫c=l)
    (H' : ChangeAmbient.centerMap ((iB)≫f) I ≫ z=l)
    (F : ChowGroup (.ofField t) (p+r) →+ ChowGroup (.ofField v) p)
    (hF : F = (properChowPushOver z v _ hz p).comp
      (gysinOnAt (𝟙 X) I I I.comap_id.symm r hr t p (p+r) rfl))
    (G : ChowGroup (.ofField s) n →+ ChowGroup (.ofField t) (p+r))
    (hG : G = (properChowPushOver ((iB)≫f) t ((iB)≫s) ht (p+r)).comp
      (gysinOnAt g J _ rfl d hd s (p+r) n hn))
    (a : ChowGroup (.ofField s) n) :
    properChowPushOver c v (sT) hc p (orderedRefinedIntersection f I g J s r hr d hd p n hn a) =
      F (G a) := by
  subst G
  refine evaluateOrderedGysin f I g J s r hr d hd p n hn
    (properChowPushOver c v (sT) hc p) (properChowPushOver l v (sO) hl p)
    (fun b ↦ F (properChowPushOver ((iB)≫f) t ((iB)≫s) ht (p+r) b)) ?_ ?_ a
  · intro x
    have e := DFunLike.congr_fun (properSquare (orderedCenterToCommon f I g J).hom c l (𝟙 D)
      (H.trans (Category.comp_id _).symm) (sO) (sT) v v
      (orderedCenterToCommon_field f I g J s) hc hl (Category.id_comp v) p) x
    simpa only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] using e
  · exact SmoothDiagonal.mappedCentreOver I ((iB)≫f) r hr t ((iB)≫s) ht v z hz l hl H' p F hF

local notation "sT'" => pullback.fst (iB) (iA)≫(iB)≫s
local notation "swap" => (pullbackSymmetry (iA) (iB)).hom
local instance evalOtherNoeth : _root_.AlgebraicGeometry.IsNoetherian (pullback (iB) (iA)) :=
  noetherian_of_immersion (pullback.fst (iB) (iA))

/-- The two orders give the same class after any compatible pair of proper
evaluations on their common supports. -/
theorem commonEvaluations_agree {D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian D]
    (v : D ⟶ Spec (.of k)) [LocallyOfFiniteType v] (r : ℕ) (hr : LocallyRegularSequence I r)
    (d : ℕ) (hd : LocallyRegularSequence J d) (p n : ℤ) (hn : n=p+r+d) (hn' : n=p+d+r)
    (c : pullback (iA) (iB) ⟶ D) [IsProper c] (hc : c≫v=(sT))
    (c' : pullback (iB) (iA) ⟶ D) [IsProper c'] (hc' : c'≫v=(sT'))
    (e : (swap)≫c'=c) (x : ChowGroup (.ofField s) n) {x₁ x₂ : ChowGroup (.ofField v) p}
    (h₁ : properChowPushOver c v (sT) hc p (orderedRefinedIntersection f I g J s r hr d hd p n hn x)=x₁)
    (h₂ : properChowPushOver c' v (sT') hc' p (orderedRefinedIntersection g J f I s d hd r hr p n hn' x)=x₂) :
    x₁=x₂ := by
  have s₀ := DFunLike.congr_fun (properSquare (swap) c' c (𝟙 D) (e.trans (Category.comp_id _).symm)
    (sT) (sT') v v (supportSwap_field s f I g J) hc' hc (Category.id_comp v) p)
    (orderedRefinedIntersection f I g J s r hr d hd p n hn x)
  simp only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] at s₀
  exact h₁.symm.trans (s₀.symm.trans ((congrArg (properChowPushOver c' v (sT') hc' p)
    (refinedGysin_commute s f I r hr g J d hd p n hn x)).trans h₂))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
