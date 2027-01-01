/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.DiagonalChowIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ZeroSectionBaseGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalExterior
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowNormalization

/-! # Fundamental-class normalization of the diagonal intersection
The sign and degree are checked on genuine cycles, not deduced from symmetry. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] NormalDeformation.centerNoetherian
variable {k : Type u} [Field k]

private theorem regularFundamental {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (J : A.IdealSheafData) (hj : J=I.comap f) (d : ℕ) (hI : LocallyRegularSequence I d)
    [Flat f] [IsIntegral A] [_root_.AlgebraicGeometry.IsNoetherian A] (s : A ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [IsSeparated s] [QuasiCompact s] (p q : ℤ) (e : q=p+d)
    (v : degreeCycles (.ofField s) q) (hv : v.val=fundamentalCycle A) :
    ∃ h, gysinOnAt f I J hj d hI s p q e (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (⟨fundamentalCycle J.subscheme,h⟩ : degreeCycles (.ofField (J.subschemeι ≫ s)) p) := by
  subst J
  subst q
  obtain ⟨w,hw⟩ := refinedGysin_fundamental_of_integral f I d hI s p (hv ▸ v.property)
  exact ⟨w,(congrArg (fun c : degreeCycles (.ofField s) (p+d) ↦ refinedGysin f I d hI s p (QuotientAddGroup.mk c))
    (Subtype.ext hv)).trans hw⟩

private theorem regularFundamentalPush {A B C : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (J : A.IdealSheafData) (hj : J=I.comap f) (d : ℕ) (hI : LocallyRegularSequence I d)
    [Flat f] [IsIntegral A] [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian C]
    (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s] [QuasiCompact s]
    (b : C ⟶ Spec (.of k)) [LocallyOfFiniteType b] (j : J.subscheme ⟶ C) [IsIso j]
    (w : j ≫ b = J.subschemeι ≫ s) (p q : ℤ) (e : q=p+d)
    (v : degreeCycles (.ofField s) q) (hv : v.val=fundamentalCycle A)
    (u : degreeCycles (.ofField b) p) (hu : u.val=fundamentalCycle C) :
    properChowPushOver j b _ w p (gysinOnAt f I J hj d hI s p q e (QuotientAddGroup.mk v)) =
      QuotientAddGroup.mk u := by
  obtain ⟨hZ,h⟩ := regularFundamental f I J hj d hI s p q e v hv
  have push := ZeroSection.iso_push_fundamental j b _ w p (hu ▸ u.property) hZ
  exact ((congrArg (properChowPushOver j b _ w p) h).trans push).trans
    (congrArg (QuotientAddGroup.mk' _) (Subtype.ext hu.symm))

variable {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
variable [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian (pullback s s)]
variable [IsIntegral X] [IsIntegral (pullback s s)]
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (pullback.diagonal s)
local notation "t" => pullback.fst s s ≫ s

private theorem diagonalPull_mk_fundamental (p q : ℤ) (e : q = p+d)
    (v : degreeCycles (.ofField (t)) q) (hv : v.val=fundamentalCycle (pullback s s : Scheme.{u}))
    (u : degreeCycles (.ofField s) p) (hu : u.val=fundamentalCycle X) :
    diagonalPull s d p q e (QuotientAddGroup.mk v) = QuotientAddGroup.mk u :=
  regularFundamentalPush (𝟙 _) (I) (I) (Scheme.IdealSheafData.comap_id (I)).symm d
    (locallyRegularSequence_diagonal s d) (t) s (inv (δ).toImage) (image_over s) p q e v hv u hu

private theorem pair_fundamental (c : degreeCycles (.ofField s) d) (hc : c.val=fundamentalCycle X) :
    (gradedExteriorCycle s s d d c c).val=fundamentalCycle (pullback s s : Scheme.{u}) := by
  change exteriorCycle s s c.val c.val = _
  rw [hc]
  exact exteriorCycle_fundamental_pair s s

private theorem diagonalIntersection_mk (p q r : ℤ) (e : p+q=r+d)
    (a : degreeCycles (.ofField s) p) (b : degreeCycles (.ofField s) q) :
    intersectionAt s d p q r (p+q) rfl e (QuotientAddGroup.mk a) (QuotientAddGroup.mk b) =
      diagonalPull s d r (p+q) e (QuotientAddGroup.mk (gradedExteriorCycle s s p q a b)) := rfl

/-- For an integral smooth target with integral fibre square (in particular for a
geometrically integral target), the entire fundamental class intersects itself in
the positive fundamental class in its original dimension. -/
theorem intersectionAt_fundamental (hX : fundamentalCycle X ∈ degreeCycles (.ofField s) d) :
    let c : degreeCycles (.ofField s) d := ⟨fundamentalCycle X,hX⟩
    intersectionAt s d d d d (d+d) rfl rfl (QuotientAddGroup.mk c) (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk c := by
  let c : degreeCycles (.ofField s) d := ⟨fundamentalCycle X,hX⟩
  apply (diagonalIntersection_mk s d d d d rfl c c).trans
  apply diagonalPull_mk_fundamental s d d ((d:ℤ)+d) rfl
  · exact pair_fundamental s d c rfl
  · rfl

section FieldPoint
variable (K : Type u) [Field K]
local notation "P" => Spec (CommRingCat.of K)
local notation "u₀" => 𝟙 (P)
local instance fieldPairNoetherian : _root_.AlgebraicGeometry.IsNoetherian (pullback (u₀) (u₀)) :=
  noetherianOverField (pullback.fst (u₀) (u₀) ≫ (u₀))
local instance fieldPairIntegral : IsIntegral (pullback (u₀) (u₀)) :=
  IsIntegral.of_isIso (inv (pullback.fst (u₀) (u₀)))


theorem pointFund_degree : fundamentalCycle (P) ∈ degreeCycles (.ofField (u₀)) 0 := by
  rw [point_degreeCycles_top]
  exact trivial

/-- The genuine class of the field point, represented by its fundamental cycle. -/
def pointFund : ChowGroup (.ofField (u₀)) 0 :=
  QuotientAddGroup.mk (⟨fundamentalCycle (P),pointFund_degree K⟩ : degreeCycles (.ofField (u₀)) 0)

@[simp] theorem pointFund_value : chowPointEquivInt K (pointFund K) = 1 := by
  change fundamentalCycle (P) _ = 1
  rw [fundamentalCycle_of_integral,if_pos (Subsingleton.elim _ _)]

@[simp] theorem pointFund_intersection :
    intersection (u₀) 0 0 0 (pointFund K) (pointFund K) = pointFund K :=
  (intersectionAt_default (u₀) 0 0 0 (pointFund K) (pointFund K)).symm.trans
    (intersectionAt_fundamental (u₀) 0 (pointFund_degree K))

private theorem integerPair {V : Type*} [AddCommGroup V] (e : V ≃+ ℤ) (l : V →+ V →+ V) (u : V)
    (hu : e u=1) (hl : l u u=u) (a b : V) : e (l a b)=e a * e b := by
  have ez (x : V) : x = (e x) • u := e.injective (by simp [hu])
  conv_lhs => rw [ez a,ez b]
  simp only [map_zsmul,AddMonoidHom.zsmul_apply,hl,hu,zsmul_eq_mul,mul_one]
  exact mul_comm _ _

/-- The actual ring multiplication on the field point is the usual integer
multiplication under the canonical identification of its Chow group with ℤ. -/
theorem point_intersection_value (a b : ChowGroup (.ofField (u₀)) 0) :
    chowPointEquivInt K (intersection (u₀) 0 0 0 a b) =
      chowPointEquivInt K a * chowPointEquivInt K b :=
  integerPair (chowPointEquivInt K) (intersection (u₀) 0 0 0) (pointFund K)
    (pointFund_value K) (pointFund_intersection K) a b
end FieldPoint

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
