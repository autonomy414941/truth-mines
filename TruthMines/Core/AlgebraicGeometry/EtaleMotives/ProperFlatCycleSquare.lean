/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPushPullFiber

/-! # Push-pull on cycles in a Cartesian square -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {P T X Z : Scheme.{u}}
variable {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}

private theorem finsum_embedded {A B : Type*} (e : A ↪ B) (f : B → ℤ) (g : A → ℤ)
    (hin : ∀ a, f (e a) = g a) (hout : ∀ b, b ∉ Set.range e → f b = 0) :
    ∑ᶠ b, f b = ∑ᶠ a, g a := by
  classical
  calc _ = ∑ᶠ b ∈ Set.range e, f b := by
             apply finsum_congr
             intro b
             by_cases h : b ∈ Set.range e <;> simp [h,hout]
       _ = ∑ᶠ a, f (e a) := finsum_mem_range e.injective
       _ = _ := finsum_congr hin

set_option backward.isDefEq.respectTransparency.types false in
private theorem sum_on_comparison_fiber (sq : IsPullback l s j i)
    [LocallyOfFiniteType s] [QuasiCompact s] [CompactSpace P]
    (z : Z) (v : j.fiber (i z)) :
    ∑ᶠ u ∈ l ⁻¹' {j.fiberι (i z) v}, fiberPointCycle s z u * (l.residueDegree u : ℤ) =
      ∑ᶠ w : (fiberComparison sq z) ⁻¹' {v},
        (genericMultiplicity (s.fiber z) w.val : ℤ) * (l.residueDegree (s.fiberι z w.val) : ℤ) := by
  let F := fiberComparison sq z
  have hF (w : s.fiber z) : j.fiberι (i z) (F w) = l (s.fiberι z w) :=
    congrArg (fun a : s.fiber z ⟶ T ↦ a w)
      (show F ≫ j.fiberι (i z) = s.fiberι z ≫ l from pullback.lift_fst ..)
  let e : (F ⁻¹' {v}) ↪ (l ⁻¹' {j.fiberι (i z) v}) :=
    { toFun := fun w ↦ ⟨s.fiberι z w.val,
        (hF w.val).symm.trans (congrArg (j.fiberι (i z)) (show F w.val = v from w.prop))⟩
      inj' := fun a b h ↦ Subtype.ext ((s.fiberι z).isEmbedding.injective (congrArg Subtype.val h)) }
  rw [← finsum_set_coe_eq_finsum_mem]
  apply finsum_embedded e
  · intro a
    change fiberPointCycle s z (s.fiberι z a.val) * _ = _
    rw [fiberPointCycle_at]
    rfl
  · intro b hb
    have hn : s b.val ≠ z := by
      intro he
      let w := (s.fiberHomeo z).symm ⟨b.val,he⟩
      have hw : s.fiberι z w = b.val := congrArg Subtype.val ((s.fiberHomeo z).apply_symm_apply _)
      have hFv : F w = v := (j.fiberι _).isEmbedding.injective
        ((hF w).trans ((congrArg l hw).trans (show l b.val = _ from b.prop)))
      exact hb ⟨⟨w,hFv⟩,Subtype.ext hw⟩
    simp [fiberPointCycle_outside s z b.val hn]

set_option backward.isDefEq.respectTransparency.types false in
/-- A single point generator satisfies base change, including the case
where its image has smaller dimension and is discarded by pushforward. -/
theorem nativePush_fiberPoint {k : Type u} [Field k]
    [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian P]
    (sq : IsPullback l s j i) [LocallyOfFiniteType i] [LocallyOfFiniteType j]
    [LocallyOfFiniteType l] [LocallyOfFiniteType s] [QuasiCompact l] [QuasiCompact s] [QuasiCompact j]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] (z : Z) :
    nativePushHom l (CycleDimensionFunction.ofField (l ≫ j ≫ t)).dim
      (CycleDimensionFunction.ofField (j ≫ t)).dim (fiberPointCycle s z) =
      (i.residueDegree z : ℤ) • fiberPointCycle j (i z) := by
  ext y
  change (∑ᶠ u ∈ l ⁻¹' {y}, fiberPointCycle s z u * (AlgebraicCycle.mapCoeff l _ _ u : ℤ)) =
    (i.residueDegree z : ℤ) * fiberPointCycle j (i z) y
  simp only [field_mapCoeff_eq_residueDegree]
  by_cases he : j y = i z
  · let v := (j.fiberHomeo (i z)).symm ⟨y,he⟩
    have hv : j.fiberι (i z) v = y := congrArg Subtype.val ((j.fiberHomeo _).apply_symm_apply _)
    rw [← hv,sum_on_comparison_fiber sq, fiberPointCycle_at]
    have hh := fiberPush_multiplicities sq t z v
    have hcast := (Nat.castAddMonoidHom ℤ).map_finsum_of_injective
      (show Injective (Nat.castAddMonoidHom ℤ) from Nat.cast_injective) (fun w : (fiberComparison sq z) ⁻¹' {v} ↦
        genericMultiplicity (s.fiber z) w.val * l.residueDegree (s.fiberι z w.val))
    change (∑ᶠ w : (fiberComparison sq z) ⁻¹' {v}, (_ : ℤ) * _) =
      (i.residueDegree z : ℤ) * (genericMultiplicity (j.fiber (i z)) v : ℤ)
    simpa only [Nat.coe_castAddMonoidHom,Nat.cast_mul,hh] using hcast.symm
  · rw [fiberPointCycle_outside j (i z) y he,mul_zero,← finsum_set_coe_eq_finsum_mem]
    apply finsum_eq_zero_of_forall_eq_zero
    intro u
    have h : s u.val ≠ z := fun hu ↦ he (((congrArg j (show l u.val = y from u.prop)).symm.trans
      (congrArg (fun a : P ⟶ X ↦ a u.val) sq.w)).trans (congrArg i hu))
    simp [fiberPointCycle_outside s z u.val h]

/-- The push-pull identity on all native cycles for a Cartesian square of
finite-type schemes over a field. On flat pure-dimensional pullbacks it is
the underlying cycle equality of the graded Chow base-change theorem. -/
theorem properFlat_cycle_square {k : Type u} [Field k]
    [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian P]
    (sq : IsPullback l s j i) [LocallyOfFiniteType i] [LocallyOfFiniteType j]
    [LocallyOfFiniteType l] [LocallyOfFiniteType s] [QuasiCompact l] [QuasiCompact s]
    [QuasiCompact j] [QuasiCompact i] (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (a : AlgebraicCycle Z ℤ) :
    nativePushHom l (CycleDimensionFunction.ofField (l ≫ j ≫ t)).dim
      (CycleDimensionFunction.ofField (j ≫ t)).dim (fiberPullCycle s a) =
      fiberPullCycle j (nativePushHom i (CycleDimensionFunction.ofField (i ≫ t)).dim
        (CycleDimensionFunction.ofField t).dim a) := by
  induction a using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | sg x n =>
    rw [nativePushHom_single,field_mapCoeff_eq_residueDegree]
    have hs (A B : Scheme.{u}) [CompactSpace A] [CompactSpace B]
        (m : A ⟶ B) [LocallyOfFiniteType m] [QuasiCompact m] (b : B) (c : ℤ) :
        fiberPullCycle m ((cycleFiniteEquiv B).symm (Finsupp.single b c)) = c • fiberPointCycle m b := by
      simp [fiberPullCycle,extendPointCycles]
    rw [hs,hs,map_zsmul,nativePush_fiberPoint sq t,smul_smul]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
