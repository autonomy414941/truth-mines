import CasselsUnramifiedFrobeniusGeneratorScratch
import CasselsLocalRamifiedUnramifiedBaseChangeScratch

open IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedFrobeniusGeneratorScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedFrobeniusRestrictionScratch

variable (p : ℕ) [Fact p.Prime]

abbrev fixingSubgroupBaseChange {F L : QStage p} (hFL : F ≤ L) :
    L.fixingSubgroup →* F.fixingSubgroup :=
  Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone hFL)

/-- Geometric Frobenius over L, viewed in the unramified quotient over F,
is the relative residue degree power of geometric Frobenius over F. -/
theorem lift_geometricFrobenius_baseChange (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) [Finite R] [Finite (res F)] [Finite (res L)]
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L)) :
    letI := inclusionAlgebra hFL
    restrictToRelativeResidueLift p F R (F.fixingSubgroupEquiv (fixingSubgroupBaseChange p hFL gL)) =
      (restrictToRelativeResidueLift p F R (F.fixingSubgroupEquiv gF)) ^
        Module.finrank (res F) (res L) := by
  let := inclusionAlgebra hFL
  let f := Module.finrank (res F) (res L)
  let : Module.Finite (res F) (res L) := Module.Finite.of_finite
  let : Module.Free (res F) (res L) := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  have hcard : localResCard L = localResCard F ^ f :=
    Module.natCard_eq_pow_finrank (K := res F) (V := res L)
  have hp : IsGeoFrob (gF.val^f) (localResCard L) := hcard.symm ▸ hgF.pow f
  have hi : (gF.val^f)⁻¹ * gL.val ∈ inertia p := hp.inv_mul_mem_inertia hgL
  let E := relativeResidueLiftStage p F R
  let : IsGalois F E := relativeResidueLiftStage_isGalois p F R
  let q := restrictToRelativeResidueLift p F R
  let e := F.fixingSubgroupEquiv
  let a := gF^f
  let b := fixingSubgroupBaseChange p hFL gL
  have hI : inertia p ≤ (residueLift p R).fixingSubgroup := by
    rw [← fixingSubgroup_unram]
    exact IntermediateField.fixingSubgroup_antitone (residueLift_le_unram p R)
  have hab : (a⁻¹*b).val ∈ (F ⊔ residueLift p R).fixingSubgroup := by
    rw [fixingSubgroup_sup]
    exact ⟨(a⁻¹*b).prop,hI hi⟩
  have hE : e (a⁻¹*b) ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hab ⊢
    exact hab
  have hqK : q.ker = E.fixingSubgroup := E.restrictNormalHom_ker
  have hq : q (e (a⁻¹*b)) = 1 :=
    (show e (a⁻¹*b) ∈ q.ker from hqK.symm ▸ hE)
  have hEq : q (e a) = q (e b) :=
    inv_mul_eq_one.mp (by simpa only [map_mul,map_inv] using hq)
  change q (e b) = q (e gF) ^ f
  simpa only [a,map_pow] using hEq.symm

/-- Restriction on the fixing subgroup, retaining the actual relative
Galois group and the actual induced field automorphisms. -/
abbrev relativeLiftFixingMap (F : QStage p) (R : RStage p) [Finite R] :
    F.fixingSubgroup →* Gal(relativeResidueLiftStage p F R/F) :=
  (restrictToRelativeResidueLift p F R).comp F.fixingSubgroupEquiv.toMonoidHom

theorem relativeLiftFixingMap_surjective (F : QStage p) (R : RStage p) [Finite R] :
    Function.Surjective (relativeLiftFixingMap p F R) := by
  let E := relativeResidueLiftStage p F R
  let : IsGalois F (Qpbar p) := IsGalois.tower_top_of_isGalois ℚ_[p] F (Qpbar p)
  let : IsGalois F E := relativeResidueLiftStage_isGalois p F R
  have h : Function.Surjective (restrictToRelativeResidueLift p F R) :=
    AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := Qpbar p)
  exact h.comp F.fixingSubgroupEquiv.surjective

theorem relativeLiftFixingMap_eq_one_iff (F : QStage p) (R : RStage p) [Finite R]
    (s : F.fixingSubgroup) :
    relativeLiftFixingMap p F R s = 1 ↔ s.val ∈ (residueLift p R).fixingSubgroup := by
  let E := relativeResidueLiftStage p F R
  let : IsGalois F E := relativeResidueLiftStage_isGalois p F R
  let q := restrictToRelativeResidueLift p F R
  have hK : q.ker = E.fixingSubgroup := E.restrictNormalHom_ker
  change F.fixingSubgroupEquiv s ∈ q.ker ↔ _
  rw [hK]
  have hE : F.fixingSubgroupEquiv s ∈ E.fixingSubgroup ↔
      s.val ∈ (F ⊔ residueLift p R).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
    rfl
  rw [hE,fixingSubgroup_sup]
  exact ⟨And.right,fun h => ⟨s.prop,h⟩⟩

private theorem baseChange_ker (F L : QStage p) (hFL : F ≤ L) (R : RStage p) [Finite R] :
    (relativeLiftFixingMap p L R).ker =
      ((relativeLiftFixingMap p F R).comp (fixingSubgroupBaseChange p hFL)).ker := by
  ext x
  change relativeLiftFixingMap p L R x = 1 ↔
    relativeLiftFixingMap p F R (fixingSubgroupBaseChange p hFL x) = 1
  rw [relativeLiftFixingMap_eq_one_iff,relativeLiftFixingMap_eq_one_iff]
  rfl

private theorem baseChange_exists (F L : QStage p) (hFL : F ≤ L) (R : RStage p) [Finite R] :
    ∃ f : Gal(relativeResidueLiftStage p L R/L) →* Gal(relativeResidueLiftStage p F R/F),
      ∀ s, f (relativeLiftFixingMap p L R s) =
        relativeLiftFixingMap p F R (fixingSubgroupBaseChange p hFL s) := by
  let q := relativeLiftFixingMap p L R
  let w := (relativeLiftFixingMap p F R).comp (fixingSubgroupBaseChange p hFL)
  let e := QuotientGroup.quotientKerEquivOfSurjective q (relativeLiftFixingMap_surjective p L R)
  let f := QuotientGroup.lift q.ker w (baseChange_ker p F L hFL R).le
  refine ⟨f.comp e.symm.toMonoidHom,fun s => ?_⟩
  have he : e (QuotientGroup.mk' q.ker s) = q s := rfl
  change f (e.symm (q s)) = w s
  rw [← he,e.symm_apply_apply]
  rfl

/-- The group restriction from L⋅R^lift over L to F⋅R^lift over F,
obtained by descent from actual automorphisms of the common algebraic closure. -/
def restrictRelativeLiftBaseChange (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) [Finite R] :
    Gal(relativeResidueLiftStage p L R/L) →* Gal(relativeResidueLiftStage p F R/F) :=
  (baseChange_exists p F L hFL R).choose

theorem restrictRelativeLiftBaseChange_on_lift (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) [Finite R] (s : L.fixingSubgroup) :
    restrictRelativeLiftBaseChange p F L hFL R
      (restrictToRelativeResidueLift p L R (L.fixingSubgroupEquiv s)) =
      restrictToRelativeResidueLift p F R (F.fixingSubgroupEquiv (fixingSubgroupBaseChange p hFL s)) :=
  (baseChange_exists p F L hFL R).choose_spec s

/-- Faithfulness of the actual restriction: the numerator compositum
is generated by its base and the target intermediate field. -/
theorem restrictRelativeLiftBaseChange_injective (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) [Finite R] : Function.Injective (restrictRelativeLiftBaseChange p F L hFL R) := by
  let g := restrictRelativeLiftBaseChange p F L hFL R
  apply (MonoidHom.ker_eq_bot_iff g).1
  apply eq_bot_iff.2
  intro y hy
  obtain ⟨s,rfl⟩ := relativeLiftFixingMap_surjective p L R y
  have hs : g (relativeLiftFixingMap p L R s) = 1 := MonoidHom.mem_ker.1 hy
  have ht : relativeLiftFixingMap p F R (fixingSubgroupBaseChange p hFL s) = 1 :=
    ((baseChange_exists p F L hFL R).choose_spec s).symm.trans hs
  have hK := (baseChange_ker p F L hFL R).symm
  have hu : s ∈ (relativeLiftFixingMap p L R).ker := hK ▸
    (show s ∈ ((relativeLiftFixingMap p F R).comp (fixingSubgroupBaseChange p hFL)).ker from ht)
  exact Subgroup.mem_bot.2 (MonoidHom.mem_ker.1 hu)

abbrev liftCoefficientInclusion (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) :
    relativeResidueLiftStage p F R →ₐ[ℚ_[p]] relativeResidueLiftStage p L R :=
  IntermediateField.inclusion (show F ⊔ residueLift p R ≤ L ⊔ residueLift p R from sup_le_sup hFL le_rfl)

/-- Pointwise over the actual inclusion of fields: the defined map is
ordinary restriction of algebra automorphisms, not just an abstract group map. -/
theorem restrictRelativeLiftBaseChange_commutes (F L : QStage p) (hFL : F ≤ L)
    (R : RStage p) [Finite R] (s : Gal(relativeResidueLiftStage p L R/L))
    (x : relativeResidueLiftStage p F R) :
    liftCoefficientInclusion p F L hFL R (restrictRelativeLiftBaseChange p F L hFL R s x) =
      s (liftCoefficientInclusion p F L hFL R x) := by
  obtain ⟨t,rfl⟩ := relativeLiftFixingMap_surjective p L R s
  have hEq := restrictRelativeLiftBaseChange_on_lift p F L hFL R t
  change restrictRelativeLiftBaseChange p F L hFL R (relativeLiftFixingMap p L R t) = _ at hEq
  rw [hEq]
  apply Subtype.ext
  let E := relativeResidueLiftStage p F R
  let M := relativeResidueLiftStage p L R
  let : IsGalois F E := relativeResidueLiftStage_isGalois p F R
  let : IsGalois L M := relativeResidueLiftStage_isGalois p L R
  have hF := AlgEquiv.restrictNormalHom_apply E
    (F.fixingSubgroupEquiv (fixingSubgroupBaseChange p hFL t)) x
  have hL := AlgEquiv.restrictNormalHom_apply M (L.fixingSubgroupEquiv t)
    (liftCoefficientInclusion p F L hFL R x)
  exact hF.trans hL.symm

/-- The native restrictions send the oriented generators to the
specific powers required by ramified base change. -/
theorem restrictRelativeLiftBaseChange_geometricFrobenius (F L : QStage p)
    (hFL : F ≤ L) (R : RStage p) [Finite R] [Finite (res F)] [Finite (res L)]
    (gF : F.fixingSubgroup) (gL : L.fixingSubgroup)
    (hgF : IsGeoFrob gF.val (localResCard F)) (hgL : IsGeoFrob gL.val (localResCard L)) :
    letI := inclusionAlgebra hFL
    restrictRelativeLiftBaseChange p F L hFL R
      (restrictToRelativeResidueLift p L R (L.fixingSubgroupEquiv gL)) =
      (restrictToRelativeResidueLift p F R (F.fixingSubgroupEquiv gF)) ^
        Module.finrank (res F) (res L) :=
  (restrictRelativeLiftBaseChange_on_lift p F L hFL R gL).trans
    (lift_geometricFrobenius_baseChange p F L hFL R gF gL hgF hgL)

#print axioms lift_geometricFrobenius_baseChange
#print axioms restrictRelativeLiftBaseChange_on_lift
#print axioms restrictRelativeLiftBaseChange_geometricFrobenius

end CasselsUnramifiedFrobeniusRestrictionScratch
