/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowEnvelopeRelations

/-! # Integral Chow descent for an envelope
Stacks Project, Tag 0GU8, over an arbitrary ground field: the two proper
pushes from the ordinary scheme fiber square give every relation in the
proper image on Chow groups. No inverse degree, resolution of singularities,
or flatness is assumed.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
/-- No extra Noetherianity assumption on the Čech square is needed. -/
theorem envelopeSquareNoetherian : _root_.AlgebraicGeometry.IsNoetherian (pullback f f) := by
  let p := pullback.fst f f
  have : IsLocallyNoetherian (pullback f f) := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace (pullback f f : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace p
  exact ⟨⟩

attribute [local instance] envelopeSquareNoetherian

/-- The difference of the actual proper pushes under the two projections.
The second projection uses the same structure map via the Cartesian identity. -/
def envelopeBoundary (k : ℤ) :
    ChowGroup (.ofField (pullback.fst f f ≫ f ≫ s)) k →+ ChowGroup (.ofField (f ≫ s)) k :=
  properChowPush (pullback.fst f f) (f ≫ s) k -
    properChowPushOver (pullback.snd f f) (f ≫ s) _ (by rw [← Category.assoc,← pullback.condition,Category.assoc]) k

/-- The two projections induce the same composite to the base, even without the envelope hypothesis. -/
theorem cech_gradedPush_agree (k : ℤ) (a : degreeCycles (.ofField (pullback.fst f f ≫ f ≫ s)) k) :
    gradedPush f (.ofField (f ≫ s)) (.ofField s) k (gradedPush (pullback.fst f f) _ _ k a) =
      gradedPush f (.ofField (f ≫ s)) (.ofField s) k (gradedPush (pullback.snd f f) _ _ k a) := by
  apply Subtype.ext
  change nativePushHom f _ _ (nativePushHom (pullback.fst f f) _ _ a.val) =
    nativePushHom f _ _ (nativePushHom (pullback.snd f f) _ _ a.val)
  have es : pullback.fst f f ≫ f ≫ s = pullback.snd f f ≫ f ≫ s := by
    rw [← Category.assoc,pullback.condition,Category.assoc]
  rw [nativePushHom_comp_ofField]
  have e := nativePushHom_comp_ofField (pullback.snd f f) f s a.val
  simpa only [ofField_congr es,pullback.condition] using e.symm

/-- The augmented Čech square is a complex even without any point-lifting condition. -/
theorem properChowPush_envelopeBoundary_zero (k : ℤ) :
    (properChowPush f s k).comp (envelopeBoundary f s k) = 0 := by
  apply ChowGroup.hom_ext
  intro a
  let p := pullback.fst f f
  let q := pullback.snd f f
  change properChowPush f s k (QuotientAddGroup.mk' _ (gradedPush p _ _ k a) -
    QuotientAddGroup.mk' _ (gradedPush q _ _ k a)) = 0
  rw [map_sub,properChowPush_mk,properChowPush_mk,sub_eq_zero]
  apply congrArg (QuotientAddGroup.mk' _)
  exact cech_gradedPush_agree f s k a

/-- The companion exact sequence on integral cycle groups, before passing
to rational equivalence. -/
theorem cycle_envelope_exact (hf : IsCompletelyDecomposed f) (k : ℤ) :
    Function.Exact
      (gradedPush (pullback.fst f f) (.ofField (pullback.fst f f ≫ f ≫ s)) (.ofField (f ≫ s)) k -
       gradedPush (pullback.snd f f) (.ofField (pullback.fst f f ≫ f ≫ s)) (.ofField (f ≫ s)) k)
      (gradedPush f (.ofField (f ≫ s)) (.ofField s) k) ∧
    Function.Surjective (gradedPush f (.ofField (f ≫ s)) (.ofField s) k) := by
  refine ⟨?_,envelope_gradedPush_surjective f hf s k⟩
  intro a
  refine ⟨envelope_gradedPush_kernel_lift f hf s k a,?_⟩
  rintro ⟨b,rfl⟩
  rw [AddMonoidHom.sub_apply,map_sub,cech_gradedPush_agree,sub_self]

/-- **Integral Chow descent for envelopes** (Stacks, Tag 0GU8, over a field).
For every dimension, the Chow group of the target is the coequalizer
of the two proper pushforwards from the scheme-theoretic fiber square. -/
theorem chow_envelope_exact (hf : IsCompletelyDecomposed f) (k : ℤ) :
    Function.Exact (envelopeBoundary f s k) (properChowPush f s k) ∧
      Function.Surjective (properChowPush f s k) := by
  constructor
  · intro y
    constructor
    · obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      intro ha
      have hr : gradedPush f _ _ k a ∈ rationalEquivalences (.ofField s) k :=
        (QuotientAddGroup.eq_zero_iff _).mp ha
      obtain ⟨b,hb,eqb⟩ := envelope_lifts_relations f hf s k hr
      have hz : gradedPush f _ (.ofField s) k (a-b) = 0 := by rw [map_sub,eqb,sub_self]
      obtain ⟨c,ec⟩ := envelope_gradedPush_kernel_lift f hf s k (a-b) hz
      refine ⟨QuotientAddGroup.mk' _ c,?_⟩
      change QuotientAddGroup.mk' (rationalEquivalences (.ofField (f ≫ s)) k) (gradedPush (pullback.fst f f) _ _ k c) -
        QuotientAddGroup.mk' (rationalEquivalences (.ofField (f ≫ s)) k) (gradedPush (pullback.snd f f) _ _ k c) = _
      have bh : QuotientAddGroup.mk' (rationalEquivalences (.ofField (f ≫ s)) k) b = 0 :=
        (QuotientAddGroup.eq_zero_iff b).mpr hb
      rw [← map_sub,ec,map_sub,bh,sub_zero]
    · rintro ⟨z,rfl⟩
      exact DFunLike.congr_fun (properChowPush_envelopeBoundary_zero f s k) z
  · intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨b,hb⟩ := envelope_gradedPush_surjective f hf s k a
    exact ⟨QuotientAddGroup.mk' _ b,congrArg (QuotientAddGroup.mk' _) hb⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
