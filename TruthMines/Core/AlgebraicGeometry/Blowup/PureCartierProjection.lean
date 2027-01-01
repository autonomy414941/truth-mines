/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierScalarRegularity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PureScalarFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SectionZeroFlatComparison
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineIdealSheafPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarCutProper
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.PureTimeTransfer
/-! # Proper covariance on the nonreduced effective exceptional schemes -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open ChowPush SingularTame
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A global generator of an effective Cartier ideal is regular at every stalk.
Only the ideal is required to have a presentation by regular elements; the
given global generator is not required to equal one of those local equations. -/
theorem germ_regular_of_effective_principal [AlgebraicGeometry.IsNoetherian X] (t : Γ(X,⊤))
    (h : IsEffectiveCartierIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))) (x : X) :
    X.presheaf.germ ⊤ x trivial t ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  obtain ⟨V,hV⟩ := h
  let i := V.idx x
  let j := V.f i
  obtain ⟨y,he⟩ := V.covers x
  obtain ⟨a,ha,ea⟩ := hV i
  let S := Spec (V.X i)
  let v := j.appTop t
  let e := Scheme.ΓSpecIso (V.X i)
  let v' := e.hom v
  have eqn : Ideal.span ({v'} : Set (V.X i)) = Ideal.span {a} := by
    unfold centerOnSpec at ea
    rw [globalIdeal_comap] at ea
    change ((Scheme.IdealSheafData.equivOfIsAffine (Scheme.IdealSheafData.equivOfIsAffine.symm _)).map _) = _ at ea
    rw [OrderRingIso.apply_symm_apply,Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton] at ea
    exact ea
  obtain ⟨b,hb⟩ := Ideal.span_singleton_le_span_singleton.mp eqn.ge
  have hr : v' ∈ nonZeroDivisors (V.X i) :=
    (mul_mem_nonZeroDivisors.mp (hb ▸ ha)).1
  have hv : v ∈ nonZeroDivisors Γ(S,⊤) :=
    mem_nonZeroDivisors_of_injective (f := e.hom.hom) e.commRingCatIsoToRingEquiv.injective hr
  have hreg := affine_germ_regular v hv y
  have H : (j.stalkMap y) (X.presheaf.germ ⊤ (j y) trivial t) ∈ nonZeroDivisors (S.presheaf.stalk y) := by
    rw [Scheme.Hom.germ_stalkMap_apply]; exact hreg
  exact he ▸ mem_nonZeroDivisors_of_injective (f := (j.stalkMap y).hom) (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.injective H

/-- Proper covariance of regular scalar zero schemes on the native integral
cycles, with all generic lengths; dimensions of the two ambients may differ. -/
theorem proper_scalar_closed_cycle [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {k : Type u} [Field k] (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {m n : ℕ} (hp : PureFieldDimension s m) (hq : PureFieldDimension (f ≫ s) n)
    (c d : ℕ) (hd : c • overPush f s (fundamentalCycle Y) = d • fundamentalCycle X)
    (t : Γ(X,⊤)) (hX : IsEffectiveCartierIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})))
    (hY : IsEffectiveCartierIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop t}))) :
    c • overPush f s (closedSubschemeCycle (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop t}))) =
      d • closedSubschemeCycle (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) := by
  let h := germ_regular_of_effective_principal t hX
  let h' := germ_regular_of_effective_principal (f.appTop t) hY
  have H := scalarCut_fundamental_of_regular s hp t (fun z ↦ regular_component_ne t z (h z.val)) h
  have H' := scalarCut_fundamental_of_regular (f ≫ s) hq _ (fun z ↦ regular_component_ne _ z (h' z.val)) h'
  rw [principalSectionZeroIdeal] at H H'
  rw [←H,←H',scalarCut_proper,←map_nsmul,hd,map_nsmul]
theorem principal_on_spec {S : CommRingCat.{u}} (I : X.IdealSheafData) (j : Spec S ⟶ X)
    (a : S) (ha : centerOnSpec I j = Ideal.span {a}) :
    I.comap j = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso S).inv a}) := by
  let E := Scheme.IdealSheafData.equivOfIsAffine (X := Spec S)
  let e := Scheme.ΓSpecIso S
  apply E.injective
  change E (I.comap j) = E (E.symm _)
  rw [E.apply_symm_apply]
  have hh := congrArg (Ideal.map e.inv.hom) ha
  change ((E (I.comap j)).map e.hom.hom).map e.inv.hom = (Ideal.span {a}).map e.inv.hom at hh
  have he : e.inv.hom.comp e.hom.hom = RingHom.id _ := RingHom.ext fun x ↦ Iso.hom_inv_id_apply e x
  rwa [Ideal.map_map,he,Ideal.map_id,Ideal.map_span,Set.image_singleton] at hh

/-- Proper transformation of the full effective Cartier cycle, for a
pure-dimensional (possibly nonreduced) source and target. Effectivity is
required on both sides: no unmentioned Tor-independence or smoothness. -/
theorem proper_effective_pure [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {k : Type u} [Field k] (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {m n : ℕ} (hp : PureFieldDimension s m) (hq : PureFieldDimension (f ≫ s) n)
    (c d : ℕ) (hd : c • overPush f s (fundamentalCycle Y) = d • fundamentalCycle X)
    (J : X.IdealSheafData) (hJ : IsEffectiveCartierIdeal J) (hY : IsEffectiveCartierIdeal (J.comap f)) :
    c • overPush f s (closedSubschemeCycle (J.comap f)) = d • closedSubschemeCycle J := by
  obtain ⟨V,hV⟩ := hJ
  ext x
  let i := V.idx x
  let j := V.f i
  obtain ⟨y,he⟩ := V.covers x
  obtain ⟨a,ha,eq⟩ := hV i
  let t := (Scheme.ΓSpecIso (V.X i)).inv a
  let l := pullback.fst f j
  let g := pullback.snd f j
  let sq := IsPullback.of_hasPullback f j
  let := noetherian_of_immersion j
  let := noetherian_of_immersion l
  have h₀ : J.comap j = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) := principal_on_spec J j a eq
  have h₁ : (J.comap f).comap l = (J.comap j).comap g := by
    exact (Scheme.IdealSheafData.comap_comp J l f).symm.trans ((congrArg J.comap sq.w).trans (Scheme.IdealSheafData.comap_comp J g j))
  have h₂ : (J.comap f).comap l = Scheme.IdealSheafData.ofIdealTop (Ideal.span {g.appTop t}) := by
    rw [h₁,h₀,globalIdeal_comap,Ideal.map_span,Set.image_singleton]
  have hp' : PureFieldDimension (j ≫ s) m := by
    simpa only [Nat.add_zero] using pureFieldDimension_flat j s hp (pureDimension_openOverField j s)
  have hq' : PureFieldDimension (g ≫ j ≫ s) n := by
    have hl : PureFieldDimension (l ≫ f ≫ s) n := by
      simpa only [Nat.add_zero] using pureFieldDimension_flat l (f ≫ s) hq (pureDimension_openOverField l (f ≫ s))
    intro z
    exact (congrArg (fun D : CycleDimensionFunction (pullback f j) ↦ D.dim z.val) (ofField_congr (sq.w_assoc s).symm)).trans (hl z)
  have hf := properFlat_cycle_square sq.flip s (fundamentalCycle Y)
  change overPush g (j ≫ s) (fiberPullCycle l (fundamentalCycle Y)) = fiberPullCycle j (overPush f s (fundamentalCycle Y)) at hf
  rw [fiberPullCycle_fundamental] at hf
  have hf' : c • overPush g (j ≫ s) (fundamentalCycle _) = d • fundamentalCycle _ := by
    rw [hf,←map_nsmul,hd,map_nsmul,fiberPullCycle_fundamental]
  have ha' : IsEffectiveCartierIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) :=
    h₀ ▸ (show IsEffectiveCartierIdeal J from ⟨V,hV⟩).comap_flat j
  have hb' : IsEffectiveCartierIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g.appTop t})) :=
    h₂ ▸ hY.comap_flat l
  have H := proper_scalar_closed_cycle g (j ≫ s) hp' hq' c d hf' t ha' hb'
  rw [←h₂,←h₀] at H
  have hlocal := properFlat_cycle_square sq.flip s (closedSubschemeCycle (J.comap f))
  change overPush g (j ≫ s) (fiberPullCycle l (closedSubschemeCycle (J.comap f))) =
    fiberPullCycle j (overPush f s (closedSubschemeCycle (J.comap f))) at hlocal
  rw [flatPull_closedSubschemeCycle] at hlocal
  have hlocal' : fiberPullCycle j (c • overPush f s (closedSubschemeCycle (J.comap f))) =
      fiberPullCycle j (d • closedSubschemeCycle J) := by
    rw [map_nsmul,←hlocal,H,map_nsmul,flatPull_closedSubschemeCycle]
  have ey := congrArg (fun z : AlgebraicCycle (Spec (V.X i)) ℤ ↦ z y) hlocal'
  simpa only [fiberPullCycle_apply_open,show j y = x from he] using ey

end TruthMines.Core.AlgebraicGeometry.Blowup
end
