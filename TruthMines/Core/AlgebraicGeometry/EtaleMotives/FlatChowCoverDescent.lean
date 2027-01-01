/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatChowLocalizationLadder

/-! # Surjectivity of flat Chow pullback descends a closed/open cut

The left and right vertical maps in the localization ladder suffice for
surjectivity in the middle. They do not establish injectivity there.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {Y T Z U C V : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y]
  [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian U]
  [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian V]

/-- Gluing by a closed complement, including the multiplicities in the
actual scheme-theoretic inverse-image of that complement. -/
theorem ChowGenerated.closed_open {j : T ⟶ Y} {i : Z ⟶ Y} {o : U ⟶ Y}
    {l : C ⟶ T} {s : C ⟶ Z} {u : V ⟶ T} {v : V ⟶ U}
    (hc : IsPullback l s j i) (ho : IsPullback u v j o)
    [IsClosedImmersion i] [IsClosedImmersion l] [IsOpenImmersion o] [IsOpenImmersion u]
    [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    [LocallyOfFiniteType s] [QuasiCompact s] [_root_.AlgebraicGeometry.Flat s]
    [LocallyOfFiniteType v] [QuasiCompact v] [_root_.AlgebraicGeometry.Flat v]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (hcompl : Set.range i = (Set.range o)ᶜ) {r : ℕ} (hr : FibersOfPureDimension j r)
    (hZ : ChowGenerated s (i ≫ f) r) (hU : ChowGenerated v (o ≫ f) r) : ChowGenerated j f r := by
  apply (chowGenerated_iff_surjective j f hr).mpr
  intro p a
  let t := p+(r : ℤ)
  let hP := fieldFlatChowPull j f (j ≫ f) rfl hr p t rfl
  let hC := fieldFlatChowPull s (i ≫ f) (l ≫ j ≫ f) (flatSquare_over hc f)
    (FibersOfPureDimension.of_closed_square hc hr) p t rfl
  let hV := fieldFlatChowPull v (o ≫ f) (u ≫ j ≫ f) (flatSquare_over ho f)
    (FibersOfPureDimension.of_closed_square ho hr) p t rfl
  have sv : Function.Surjective hV := (fieldFlatChowPull_surjective_iff _ _ _ _ _ _ _).mpr
    ((chowGenerated_iff_surjective v (o ≫ f) _).mp hU p)
  have sc : Function.Surjective hC := (fieldFlatChowPull_surjective_iff _ _ _ _ _ _ _).mpr
    ((chowGenerated_iff_surjective s (i ≫ f) _).mp hZ p)
  have hct : Set.range l = (Set.range u)ᶜ := by rw [range_of_pullback_square hc,range_of_pullback_square ho,hcompl]; rfl
  have co := chow_localization_compatible i o hcompl (.ofField f) p (.ofField (i ≫ f)) (.ofField (o ≫ f))
    (fun x ↦ congrArg (fun D : CycleDimensionFunction Z ↦ D.dim x) (ofField_onClosed i f))
    (fun x ↦ congrArg (fun D : CycleDimensionFunction U ↦ D.dim x) (ofField_onOpen o f))
  have ct := chow_localization_compatible l u hct (.ofField (j ≫ f)) t (.ofField (l ≫ j ≫ f)) (.ofField (u ≫ j ≫ f))
    (fun x ↦ congrArg (fun D : CycleDimensionFunction C ↦ D.dim x) (ofField_onClosed l (j ≫ f)))
    (fun x ↦ congrArg (fun D : CycleDimensionFunction V ↦ D.dim x) (ofField_onOpen u (j ≫ f)))
  obtain ⟨x,hx⟩ := sv (fieldOpenChowRestrict (j ≫ f) u t a)
  obtain ⟨b,hb⟩ := co.2 x
  have hz : fieldOpenChowRestrict (j ≫ f) u t (a-hP b) = 0 := by
    rw [map_sub,sub_eq_zero]
    have he := DFunLike.congr_fun (fieldFlatChowPull_open_square ho f hr p) b
    exact hx.symm.trans ((congrArg hV hb).symm.trans he.symm)
  obtain ⟨d,hd⟩ := (ct.1 _).mp hz
  obtain ⟨e,he⟩ := sc d
  have hh := DFunLike.congr_fun (fieldFlatChowPull_closed_square hc f hr p) e
  have hh' : hP (fieldClosedChowPush f i p e) = a - hP b :=
    hh.trans ((congrArg (fieldClosedChowPush (j ≫ f) l t) he).trans hd)
  refine ⟨fieldClosedChowPush f i p e + b,?_⟩
  change hP (_+_) = _
  rw [map_add,hh',sub_add_cancel]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
