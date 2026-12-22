import CasselsUnramifiedBaseClassNormZeroScratch
import CasselsUnramifiedFrobeniusRestrictionScratch
import CasselsUnramifiedStageDegreesScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsUnramifiedFrobeniusRestrictionScratch
open CasselsRelativeLocalCharacterScratch CasselsNativeCyclicBaseChangeScratch
open CasselsUnramifiedBaseClassNormZeroScratch CasselsLocalRamifiedUnramifiedBaseChangeScratch
open CasselsUnramifiedCyclicStagesScratch CasselsLocalRamificationDegreeScratch
open CasselsUnramifiedStageDegreesScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicUnramifiedClassPullbackScratch

variable (p : ℕ) [Fact p.Prime]

theorem relativeLift_finiteDimensional (F : QStage p) (R : RStage p)
    [FiniteDimensional ℚ_[p] F] [Finite R] :
    FiniteDimensional F (relativeResidueLiftStage p F R) := by
  let U := F ⊔ residueLift p R
  let := inclusionAlgebra (show F ≤ U from le_sup_left)
  let : IsScalarTower ℚ_[p] F U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional ℚ_[p] (residueLift p R) := residueLift_finite p R
  let : FiniteDimensional ℚ_[p] U := IntermediateField.finiteDimensional_sup _ _
  exact FiniteDimensional.right ℚ_[p] F U

theorem relativeLift_isCyclic (F : QStage p) (R : RStage p) [Finite R] :
    IsCyclic Gal(relativeResidueLiftStage p F R/F) :=
  (cyclicGalois_sup_residueLift p F R).2

abbrev arithmeticLiftGenerator (F : QStage p) (R : RStage p) [Finite R] (g : F.fixingSubgroup) :
    Gal(relativeResidueLiftStage p F R/F) :=
  (restrictToRelativeResidueLift p F R (F.fixingSubgroupEquiv g))⁻¹

theorem arithmeticLiftGenerator_gen (F : QStage p) (R : RStage p)
    [Finite (res F)] [Finite R] (g : F.fixingSubgroup) (hg : IsGeoFrob g.val (localResCard F)) :
    ∀ y, y ∈ Subgroup.zpowers (arithmeticLiftGenerator p F R g) := by
  intro y
  rw [arithmeticLiftGenerator,Subgroup.zpowers_inv]
  exact relativeResidueLift_geometricFrobenius_generates p F R g hg y

/-- Actual finite relative H² class using the arithmetic-Frobenius
generator on the chosen residue lift. -/
def arithmeticLiftBaseClass (F : QStage p) (R : RStage p)
    [FiniteDimensional ℚ_[p] F] [Finite (res F)] [Finite R]
    (g : F.fixingSubgroup) (hg : IsGeoFrob g.val (localResCard F)) (x : Fˣ) :
    relativeH2 F (relativeResidueLiftStage p F R) :=
  let : FiniteDimensional F (relativeResidueLiftStage p F R) := relativeLift_finiteDimensional p F R
  let : IsGalois F (relativeResidueLiftStage p F R) := relativeResidueLiftStage_isGalois p F R
  let : IsCyclic Gal(relativeResidueLiftStage p F R/F) := relativeLift_isCyclic p F R
  (relativeClassMul F (relativeResidueLiftStage p F R) (arithmeticLiftGenerator p F R g)
    (arithmeticLiftGenerator_gen p F R g hg) x).toAdd

/-- The actual cohomological pullback with the actual inclusion of unit
coefficients of the two relative unramified stages. -/
abbrev liftRelativeH2Restriction (F L : QStage p) (hFL : F ≤ L) (R : RStage p)
    [Finite R] :
    relativeH2 F (relativeResidueLiftStage p F R) ⟶
      relativeH2 L (relativeResidueLiftStage p L R) :=
  let f := restrictRelativeLiftBaseChange p F L hFL R
  groupCohomology.map f
    (coefficientUnitMap f (liftCoefficientInclusion p F L hFL R).toRingHom
      (restrictRelativeLiftBaseChange_commutes p F L hFL R)) 2

/-- Over the actual unramified lift, the arithmetic Frobenius from the
larger base maps to the index power of the smaller-base generator. -/
theorem arithmeticLiftFrobenius_indexPower (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (n e : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hef : letI := inclusionAlgebra hFL; e * Module.finrank (res F) (res L) = n)
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L)) :
    restrictRelativeLiftBaseChange p F L hFL R (arithmeticLiftGenerator p L R gL) =
      arithmeticLiftGenerator p F R gF ^ (restrictRelativeLiftBaseChange p F L hFL R).range.index := by
  let U := relativeResidueLiftStage p F R
  let V := relativeResidueLiftStage p L R
  let := inclusionAlgebra hFL
  let : FiniteDimensional F U := relativeLift_finiteDimensional p F R
  let : FiniteDimensional L V := relativeLift_finiteDimensional p L R
  let : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  let : IsGalois L V := relativeResidueLiftStage_isGalois p L R
  let f := restrictRelativeLiftBaseChange p F L hFL R
  let g := arithmeticLiftGenerator p F R gF
  let g' := arithmeticLiftGenerator p L R gL
  have hf : Function.Injective f := restrictRelativeLiftBaseChange_injective p F L hFL R
  have hdegU : Module.finrank F U = n := lift_degree_from_residue_rank p F R n hr
  have hdegV : Module.finrank L V = e := lift_baseChange_degree_from_residue_rank p F L hFL R n e hr hef
  have hCardU : Nat.card Gal(U/F) = n :=
    (IsGalois.card_aut_eq_finrank F U).trans hdegU
  have hCardV : Nat.card Gal(V/L) = e :=
    (IsGalois.card_aut_eq_finrank L V).trans hdegV
  have hprod : Nat.card Gal(V/L) * Module.finrank (res F) (res L) = Nat.card Gal(U/F) :=
    (congrArg (· * Module.finrank (res F) (res L)) hCardV).trans (hef.trans hCardU.symm)
  have hidx : f.range.index = Module.finrank (res F) (res L) :=
    rangeIndex_eq_of_card_mul f hf _ hprod
  have hgeo := restrictRelativeLiftBaseChange_geometricFrobenius p F L hFL R gF gL hgF hgL
  change f g' = g ^ f.range.index
  rw [hidx]
  change f ((restrictToRelativeResidueLift p L R (L.fixingSubgroupEquiv gL))⁻¹) = _
  rw [map_inv]
  exact (congrArg Inv.inv hgeo).trans (inv_pow _ _).symm

/-- In the unramified stage of degree [L:F], every actual finite relative
class represented by a unit of F becomes zero on passage to L. -/
theorem unramified_degree_base_class_restrict_zero (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hn : letI := inclusionAlgebra hFL; n = Module.finrank F L)
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L))
    (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) (a : Fˣ) :
    liftRelativeH2Restriction p F L hFL R
      (arithmeticLiftBaseClass p F R gF hgF a) = 0 := by
  let U := relativeResidueLiftStage p F R
  let V := relativeResidueLiftStage p L R
  let := inclusionAlgebra hFL
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] _ _
  let : CompleteSpace F := FiniteDimensional.complete ℚ_[p] F
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let : CharZero F := TruthMines.Core.NumberTheory.Arith.Local.charZero p F
  let : FiniteDimensional F U := relativeLift_finiteDimensional p F R
  let : FiniteDimensional L V := relativeLift_finiteDimensional p L R
  let : IsGalois F U := relativeResidueLiftStage_isGalois p F R
  let : IsGalois L V := relativeResidueLiftStage_isGalois p L R
  let : IsCyclic Gal(U/F) := relativeLift_isCyclic p F R
  let : IsCyclic Gal(V/L) := relativeLift_isCyclic p L R
  let f := restrictRelativeLiftBaseChange p F L hFL R
  let ι := liftCoefficientInclusion p F L hFL R
  let β := IntermediateField.inclusion hFL
  let g := arithmeticLiftGenerator p F R gF
  let g' := arithmeticLiftGenerator p L R gL
  have hg : ∀ y, y ∈ Subgroup.zpowers g := arithmeticLiftGenerator_gen p F R gF hgF
  have hg' : ∀ y, y ∈ Subgroup.zpowers g' := arithmeticLiftGenerator_gen p L R gL hgL
  have hf : Function.Injective f := restrictRelativeLiftBaseChange_injective p F L hFL R
  have hι : ∀ s x, ι (f s x) = s (ι x) :=
    restrictRelativeLiftBaseChange_commutes p F L hFL R
  have hβ (b : F) : ι (algebraMap F U b) = algebraMap L V (β b) := rfl
  obtain ⟨e,he,_,hef⟩ := uniformizer_exponent_mul_residue_degree π τ hπ hτ
  have hef' : e * Module.finrank (res F) (res L) = n := hef.trans hn.symm
  have hdegV : Module.finrank L V = e := lift_baseChange_degree_from_residue_rank p F L hFL R n e hr hef'
  have hpow : f g' = g ^ f.range.index :=
    arithmeticLiftFrobenius_indexPower p F L hFL R n e hr hef' gF gL hgF hgL
  have hm : (IsLocalRing.maximalIdeal (integers L)).map (algebraMap (integers L) (integers V)) =
      IsLocalRing.maximalIdeal (integers V) := map_maximalIdeal_sup_residueLift p L R
  obtain ⟨j,hj⟩ := exists_norm_zpow hπ a.ne_zero
  have hNorm : ‖β (a : F)‖ = ‖(τ : L)‖ ^ ((Module.finrank L V : ℤ)*j) := by
    change ‖algebraMap F L (a : F)‖ = _
    have hj' : ‖(a : F)‖ = ‖(π : F)‖ ^ j := hj
    rw [norm_algebraMap',hj',he,hdegV,zpow_mul,zpow_natCast]
  let : NormedAlgebra L V :=
    inferInstanceAs (NormedAlgebra L (relativeResidueLiftStage p L R))
  let : NormedAlgebra ℚ_[p] V := inferInstanceAs (NormedAlgebra ℚ_[p] ↥(L ⊔ residueLift p R))
  let : IsScalarTower ℚ_[p] L V := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : NontriviallyNormedField V := inferInstanceAs (NontriviallyNormedField ↥(L ⊔ residueLift p R))
  have hFinal := native_cyclic_base_class_zero_of_target_order_mul p
    (B := F) (T := U) (V := L) (W := V) f hf ι.toRingHom β.toRingHom hι hβ
      g hg g' hg' hpow hm τ hτ a j hNorm
  exact hFinal

/-- In the unramified stage of degree [L:F], the actual finite relative
uniformizer class becomes zero on passage to L. -/
theorem unramified_degree_base_uniformizer_restrict_zero (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite (res F)] [Finite (res L)] (hFL : F ≤ L)
    (R : RStage p) [Finite R] (n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hn : letI := inclusionAlgebra hFL; n = Module.finrank F L)
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L))
    (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) :
    liftRelativeH2Restriction p F L hFL R
      (arithmeticLiftBaseClass p F R gF hgF
        (Units.mk0 (π : F) (fun h => hπ.ne_zero (Subtype.ext h)))) = 0 := by
  exact unramified_degree_base_class_restrict_zero p F L hFL R n hr hn gF gL hgF hgL π τ hπ hτ
    (Units.mk0 (π : F) (fun h => hπ.ne_zero (Subtype.ext h)))

#print axioms arithmeticLiftFrobenius_indexPower
#print axioms unramified_degree_base_class_restrict_zero
#print axioms unramified_degree_base_uniformizer_restrict_zero

end CasselsPAdicUnramifiedClassPullbackScratch
