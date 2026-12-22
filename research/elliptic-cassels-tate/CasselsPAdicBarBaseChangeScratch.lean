import CasselsPAdicBarInvariantValueScratch
import CasselsBarH2RestrictionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicBarBaseChangeScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedFrobeniusRestrictionScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsUnramifiedRelativeInvariantScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsRelativeLocalCharacterScratch
open CasselsNativeCyclicBaseChangeScratch CasselsPAdicLiftBarOrderScratch
open CasselsPAdicBarInvariantValueScratch CasselsBarH2RestrictionScratch
open CasselsUnramifiedBaseClassNormZeroScratch CasselsUnramifiedStageDegreesScratch

variable (p : ℕ) [Fact p.Prime]
variable (F L : QStage p) [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
variable [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
variable (R : RStage p) [Finite R]
variable (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ)

private abbrev f :=
  restrictRelativeLiftBaseChange p F L hFL R

private abbrev coeff :=
  coefficientUnitMap (f p F L hFL R) (liftCoefficientInclusion p F L hFL R).toRingHom
    (restrictRelativeLiftBaseChange_commutes p F L hFL R)

/-- Normalized valuation of the actual coefficient inclusion scales by
the ramification exponent. The comparison is made in the common
algebraic closure with its existing norm. -/
theorem liftBarOrder_baseChange (ram : ℕ)
    (hNorm : ‖((π : F) : Qpbar p)‖ = ‖((τ : L) : Qpbar p)‖ ^ (ram : ℤ))
    (x : liftUnitRep p F R) :
    liftBarOrder p L R τ hτ ((coeff p F L hFL R).hom x) =
      (ram : ℤ) * liftBarOrder p F R π hπ x := by
  let x₀ : Additive (relativeResidueLiftStage p F R)ˣ := x
  let y₀ : Additive (relativeResidueLiftStage p L R)ˣ := (coeff p F L hFL R).hom x
  have hv : (y₀.toMul.val : Qpbar p) = (x₀.toMul.val : Qpbar p) := rfl
  have hF := liftBarOrder_spec p F R π hπ x₀
  have hL := liftBarOrder_spec p L R τ hτ y₀
  rw [hNorm,← zpow_mul] at hF
  rw [hv] at hL
  have hp : 0 < ‖((τ : L) : Qpbar p)‖ := norm_pos_iff.2
    (fun h => hτ.ne_zero (Subtype.ext (Subtype.ext h)))
  have h₁ : ‖((τ : L) : Qpbar p)‖ ≠ 1 :=
    fun h => hτ.not_isUnit (isUnit_iff_norm.2 h)
  exact (zpow_right_inj₀ hp h₁).1 (hL.symm.trans hF)

/-- The finite bar invariant scales by ramification exponent times
the residue-degree ratio. The hypotheses describe a common unramified
residue stage whose two actual degrees differ by that ratio. -/
theorem liftBarInvariant_baseChange (ram r n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hn : letI := inclusionAlgebra hFL; r * Module.finrank (res F) (res L) = n)
    (hNorm : ‖((π : F) : Qpbar p)‖ = ‖((τ : L) : Qpbar p)‖ ^ (ram : ℤ))
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L))
    (x : relativeH2 F (relativeResidueLiftStage p F R)) :
    letI := inclusionAlgebra hFL
    liftBarInvariant p L R τ hτ gL (liftRelativeH2Restriction p F L hFL R x) =
      (ram * Module.finrank (res F) (res L)) • liftBarInvariant p F R π hπ gF x := by
  let := inclusionAlgebra hFL
  let fL : ℕ := Module.finrank (res F) (res L)
  let n₀ := liftDegree p F R
  let r₀ := liftDegree p L R
  have hdegF : n₀ = n := lift_degree_from_residue_rank p F R n hr
  have hdegL : r₀ = r := lift_baseChange_degree_from_residue_rank p F L hFL R n r hr hn
  letI : NeZero n₀ := ⟨(liftDegree_pos p F R).ne'⟩
  letI : NeZero r₀ := ⟨(liftDegree_pos p L R).ne'⟩
  have hn₀ : n₀ = fL*r₀ := by rw [hdegF,hdegL,mul_comm]; exact hn.symm
  letI : NeZero fL := ⟨fun h => NeZero.ne n₀ (by rw [hn₀,h,zero_mul])⟩
  have hCard : Nat.card Gal(relativeResidueLiftStage p L R/L) * fL =
      Nat.card Gal(relativeResidueLiftStage p F R/F) := by
    rw [liftGroup_card,liftGroup_card]
    exact (mul_comm _ _).trans hn₀.symm
  let : Finite Gal(relativeResidueLiftStage p L R/L) :=
    Nat.finite_of_card_ne_zero ((liftGroup_card p L R).trans_ne (liftDegree_pos p L R).ne')
  let : Finite Gal(relativeResidueLiftStage p F R/F) :=
    Nat.finite_of_card_ne_zero ((liftGroup_card p F R).trans_ne (liftDegree_pos p F R).ne')
  have hIdx : (f p F L hFL R).range.index = fL :=
    rangeIndex_eq_of_card_mul (f p F L hFL R)
      (restrictRelativeLiftBaseChange_injective p F L hFL R) _ hCard
  have hFrob := arithmeticLiftFrobenius_indexPower p F L hFL R n r hr hn gF gL hgF hgL
  change f p F L hFL R (arithmeticLiftGenerator p L R gL) =
    arithmeticLiftGenerator p F R gF ^ (f p F L hFL R).range.index at hFrob
  rw [hIdx] at hFrob
  exact barH2Invariant_restriction (f p F L hFL R) (coeff p F L hFL R)
    (arithmeticLiftGenerator p F R gF) (arithmeticLiftGenerator p L R gL)
    ram fL r₀ n₀ hn₀ hFrob (liftArithmeticGenerator_pow p F R gF)
    (liftArithmeticGenerator_pow p L R gL) (liftBarOrder p F R π hπ)
    (liftBarOrder p L R τ hτ) (liftBarOrder_invariant p F R π hπ)
    (liftBarOrder_invariant p L R τ hτ)
    (liftBarOrder_baseChange p F L hFL R π τ hπ hτ ram hNorm) x

#print axioms liftBarOrder_baseChange
#print axioms liftBarInvariant_baseChange

end CasselsPAdicBarBaseChangeScratch
