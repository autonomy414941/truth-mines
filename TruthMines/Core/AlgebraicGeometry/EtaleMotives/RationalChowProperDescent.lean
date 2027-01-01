/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteResidueRelationTransfer
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowQuotient

/-! # Rational Chow descent for a proper surjection

For ordinary Chow groups in every degree, the augmentation from the
actual scheme-theoretic Čech square is an exact coequalizer after
extension of coefficients to the rationals. The map need not split
residue fields. Only the degree-zero descent statement for ordinary
cycles is asserted, not cohomological descent for a whole complex.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) [IsProper f] [_root_.AlgebraicGeometry.Surjective f]
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
attribute [local instance] envelopeSquareNoetherian

private abbrev coinv := (ratMap (envelopeBoundary f s k)).range

/-- The choice of lifts need not define a class upstairs, but it does
after dividing out both proper images from the Čech square. -/
private def cycleComparison :
    ℚ ⊗[ℤ] degreeCycles (.ofField s) k →ₗ[ℚ] RationalChowGroup (.ofField (f ≫ s)) k ⧸ coinv f s k :=
  (coinv f s k).mkQ.comp ((ratChowQuot (.ofField (f ≫ s)) k).comp (ratCycleSection f s k))

private theorem cycleComparison_push (y : ℚ ⊗[ℤ] degreeCycles (.ofField (f ≫ s)) k) :
    cycleComparison f s k (ratMap (gradedPush f _ (.ofField s) k) y) =
      (coinv f s k).mkQ (ratChowQuot (.ofField (f ≫ s)) k y) := by
  let p := ratChowQuot (.ofField (f ≫ s)) k
  let F := ratMap (gradedPush f (.ofField (f ≫ s)) (.ofField s) k)
  let S := ratCycleSection f s k
  obtain ⟨z,hz⟩ := ratCycle_difference_mem f s k y
  have h : p (y - S (F y)) ∈ coinv f s k := by
    refine ⟨ratChowQuot _ k z,?_⟩
    exact (DFunLike.congr_fun (ratChowQuot_boundary f s k) z).symm.trans (congrArg p hz)
  have e := (Submodule.Quotient.mk_eq_zero _).mpr h
  change (coinv f s k).mkQ (p (y - S (F y))) = 0 at e
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e.symm

private def comparisonOnCycles :
    degreeCycles (.ofField s) k →+ RationalChowGroup (.ofField (f ≫ s)) k ⧸ coinv f s k :=
  (cycleComparison f s k).toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom

private theorem kills_generator {a : degreeCycles (.ofField s) k}
    (ha : IsRationalGenerator _ k a) : comparisonOnCycles f s k a = 0 := by
  obtain ⟨d,hd,b,hb,he⟩ := proper_surjective_lifts_principal_multiple f s k ha
  have h := cycleComparison_push f s k ((1:ℚ) ⊗ₜ[ℤ] b)
  have hz : QuotientAddGroup.mk' (rationalEquivalences (.ofField (f ≫ s)) k) b = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hb)
  change comparisonOnCycles f s k (gradedPush f _ (.ofField s) k b) =
    (coinv f s k).mkQ ((1:ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk' _ b)) at h
  rw [he,map_nsmul,hz,TensorProduct.tmul_zero,map_zero] at h
  have hq : (d:ℚ) • comparisonOnCycles f s k a = 0 := (Nat.cast_smul_eq_nsmul ℚ d _).trans h
  exact (smul_eq_zero.mp hq).resolve_left (by exact_mod_cast hd.ne')

private def comparisonOnChow :
    RationalChowGroup (.ofField s) k →ₗ[ℚ] RationalChowGroup (.ofField (f ≫ s)) k ⧸ coinv f s k :=
  (ChowGroup.lift _ k (comparisonOnCycles f s k) (fun W h q hq ↦
    kills_generator f s k ⟨W,h,q,hq,rfl⟩)).toIntLinearMap.liftBaseChange ℚ

private theorem comparison_composed :
    (comparisonOnChow f s k).comp (ratMap (properChowPush f s k)) = (coinv f s k).mkQ := by
  apply ratMap_ext_one
  intro c
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  change (ChowGroup.lift _ k (comparisonOnCycles f s k) _).toIntLinearMap.liftBaseChange ℚ
    ((1:ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk' _ (gradedPush f _ _ k b))) = _
  rw [LinearMap.liftBaseChange_one_tmul]
  exact cycleComparison_push f s k (1 ⊗ₜ[ℤ] b)

/-- The degree-zero proper descent sequence with rational coefficients
(Gillet–Soulé, *Motivic weight complexes for arithmetic varieties*,
§3, Lemma 3.2 and Proposition 3.7, ordinary-Chow edge statement).
The cited source works with separated schemes; the proof here also
applies to nonseparated schemes locally of finite type over any field.
The right-hand arrow is surjective and its full kernel consists of
differences of the two proper projections. -/
theorem rationalChow_properSurjective_exact :
    Function.Exact (ratMap (envelopeBoundary f s k)) (ratMap (properChowPush f s k)) ∧
      Function.Surjective (ratMap (properChowPush f s k)) := by
  constructor
  · intro y
    constructor
    · intro hy
      change y ∈ coinv f s k
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (coinv f s k).mkQ y = 0
      rw [← comparison_composed f s k,LinearMap.comp_apply,hy,map_zero]
    · rintro ⟨z,rfl⟩
      exact DFunLike.congr_fun (ratChowPush_boundary_zero f s k) z
  · intro c
    obtain ⟨a,rfl⟩ := ratChowQuot_surjective (.ofField s) k c
    refine ⟨ratChowQuot _ k (ratCycleSection f s k a),?_⟩
    exact (DFunLike.congr_fun (ratChowQuot_push f s k) (ratCycleSection f s k a)).symm.trans
      (congrArg (ratChowQuot _ k) (DFunLike.congr_fun (ratCycleSection_rightInverse f s k) a))

/-- Concrete coequalizer presentation; its forward map is the original
proper push, not a choice of finite lifts. -/
def rationalChowCechEquiv :
    (RationalChowGroup (.ofField (f ≫ s)) k ⧸ (ratMap (envelopeBoundary f s k)).range) ≃ₗ[ℚ]
      RationalChowGroup (.ofField s) k :=
  let exactness := rationalChow_properSurjective_exact f s k
  (Submodule.quotEquivOfEq _ _ exactness.1.linearMap_ker_eq.symm).trans
    ((ratMap (properChowPush f s k)).quotKerEquivOfSurjective exactness.2)

/-- Evaluation on an upstairs representative, with no denominator or choice
in the interface seen by a consumer of descent. -/
@[simp] theorem rationalChowCechEquiv_mk (z : RationalChowGroup (.ofField (f ≫ s)) k) :
    rationalChowCechEquiv f s k (Submodule.Quotient.mk z) = ratMap (properChowPush f s k) z := by
  unfold rationalChowCechEquiv
  simp only [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
