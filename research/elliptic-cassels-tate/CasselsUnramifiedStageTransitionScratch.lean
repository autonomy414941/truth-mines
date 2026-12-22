import CasselsPAdicUnramifiedClassPullbackScratch

open CategoryTheory Rep groupCohomology IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedFrobeniusGeneratorScratch CasselsUnramifiedFrobeniusRestrictionScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsNativeCyclicBaseChangeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedStageTransitionScratch

variable (p : ℕ) [Fact p.Prime]

theorem residueLift_mono {R S : RStage p} (h : R ≤ S) :
    residueLift p R ≤ residueLift p S :=
  IntermediateField.fixedField_antitone (Subgroup.comap_mono (fixingSubgroup_antitone h))

theorem relativeLift_mono (F : QStage p) {R S : RStage p} (h : R ≤ S) :
    relativeResidueLiftStage p F R ≤ relativeResidueLiftStage p F S := by
  change F ⊔ residueLift p R ≤ F ⊔ residueLift p S
  exact sup_le_sup le_rfl (residueLift_mono p h)

theorem residueStageFor_mono_divides (F : QStage p) [FiniteDimensional ℚ_[p] F]
    {n m : ℕ} [NeZero n] [NeZero m] (h : n ∣ m) :
    residueStageFor p F n ≤ residueStageFor p F m := by
  apply residueStage_le_of_finrank_dvd
  rw [residueStageFor_finrank,residueStageFor_finrank]
  exact Nat.mul_dvd_mul_left _ h

private theorem transitionLiftExists (F : QStage p) {R S : RStage p}
    [Finite R] [Finite S] (h : R ≤ S) :
    ∃ q : Gal(relativeResidueLiftStage p F S/F) →* Gal(relativeResidueLiftStage p F R/F),
      ∀ s, q (relativeLiftFixingMap p F S s) = relativeLiftFixingMap p F R s := by
  let v := relativeLiftFixingMap p F S
  let w := relativeLiftFixingMap p F R
  have hKer : v.ker ≤ w.ker := by
    intro s hs
    have hs' := (relativeLiftFixingMap_eq_one_iff p F S s).1 hs
    exact (relativeLiftFixingMap_eq_one_iff p F R s).2
      (fixingSubgroup_antitone (residueLift_mono p h) hs')
  let e := QuotientGroup.quotientKerEquivOfSurjective v (relativeLiftFixingMap_surjective p F S)
  let q := QuotientGroup.lift v.ker w hKer
  refine ⟨q.comp e.symm.toMonoidHom,fun s => ?_⟩
  have he : e (QuotientGroup.mk' v.ker s) = v s := rfl
  change q (e.symm (v s)) = w s
  rw [← he,e.symm_apply_apply]
  rfl

/-- The actual restriction between two unramified stages of the same
base, descended from restriction on the common absolute group. -/
def liftTransitionRestriction (F : QStage p) {R S : RStage p} [Finite R] [Finite S] (h : R ≤ S) :
    Gal(relativeResidueLiftStage p F S/F) →* Gal(relativeResidueLiftStage p F R/F) :=
  (transitionLiftExists p F h).choose

theorem liftTransitionRestriction_on_lift (F : QStage p) {R S : RStage p}
    [Finite R] [Finite S] (h : R ≤ S) (g : F.fixingSubgroup) :
    liftTransitionRestriction p F h (relativeLiftFixingMap p F S g) =
      relativeLiftFixingMap p F R g :=
  (transitionLiftExists p F h).choose_spec g

private theorem commonAbsoluteRestriction_commutes
    {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]
    (E W : IntermediateField B Ω) [Normal B E] [Normal B W] (h : E ≤ W)
    (f : Gal(W/B) →* Gal(E/B))
    (hs : Function.Surjective (AlgEquiv.restrictNormalHom W : Gal(Ω/B) →* Gal(W/B)))
    (hf : ∀ s : Gal(Ω/B), f (AlgEquiv.restrictNormalHom W s) = AlgEquiv.restrictNormalHom E s)
    (x : Gal(W/B)) (a : E) :
    IntermediateField.inclusion h (f x a) = x (IntermediateField.inclusion h a) := by
  obtain ⟨t,rfl⟩ := hs x
  rw [hf]
  apply Subtype.ext
  have hE := AlgEquiv.restrictNormalHom_apply E t a
  have hW := AlgEquiv.restrictNormalHom_apply W t (IntermediateField.inclusion h a)
  exact hE.trans hW.symm

theorem liftTransitionRestriction_commutes (F : QStage p) {R S : RStage p}
    [Finite R] [Finite S] (h : R ≤ S)
    (s : Gal(relativeResidueLiftStage p F S/F)) (a : relativeResidueLiftStage p F R) :
    IntermediateField.inclusion (relativeLift_mono p F h) (liftTransitionRestriction p F h s a) =
      s (IntermediateField.inclusion (relativeLift_mono p F h) a) := by
  let E := relativeResidueLiftStage p F R
  let W := relativeResidueLiftStage p F S
  let := relativeResidueLiftStage_isGalois p F R
  let := relativeResidueLiftStage_isGalois p F S
  let : IsGalois F (Qpbar p) := IsGalois.tower_top_of_isGalois ℚ_[p] F (Qpbar p)
  have hq : ∀ t : Gal(Qpbar p/F),
      liftTransitionRestriction p F h (AlgEquiv.restrictNormalHom W t) =
        AlgEquiv.restrictNormalHom E t := by
    intro t
    let x := F.fixingSubgroupEquiv.symm t
    have hx := liftTransitionRestriction_on_lift p F h x
    change liftTransitionRestriction p F h (AlgEquiv.restrictNormalHom W (F.fixingSubgroupEquiv x)) =
      AlgEquiv.restrictNormalHom E (F.fixingSubgroupEquiv x) at hx
    simpa only [x,MulEquiv.apply_symm_apply] using hx
  exact commonAbsoluteRestriction_commutes E W (relativeLift_mono p F h) _
    (AlgEquiv.restrictNormalHom_surjective (K₁ := W) (E := Qpbar p)) hq s a

/-- The Frobenius orientation is respected by unramified stage
transitions, without an unspecified cyclic group isomorphism. -/
theorem liftTransitionRestriction_arithmeticGenerator (F : QStage p) {R S : RStage p}
    [Finite R] [Finite S] (h : R ≤ S) (g : F.fixingSubgroup) :
    liftTransitionRestriction p F h (arithmeticLiftGenerator p F S g) =
      arithmeticLiftGenerator p F R g := by
  change liftTransitionRestriction p F h ((relativeLiftFixingMap p F S g)⁻¹) =
    (relativeLiftFixingMap p F R g)⁻¹
  rw [map_inv,liftTransitionRestriction_on_lift p F h g]

/-- All geometric lifts over the same base induce the same arithmetic
Frobenius on its unramified stages. -/
theorem arithmeticLiftGenerator_independent (F : QStage p) {R : RStage p}
    [Finite R] [Finite (res F)] (s t : F.fixingSubgroup)
    (hs : IsGeoFrob s.val (localResCard F)) (ht : IsGeoFrob t.val (localResCard F)) :
    arithmeticLiftGenerator p F R s = arithmeticLiftGenerator p F R t := by
  have hm : inertia p ≤ (residueLift p R).fixingSubgroup := by
    rw [← fixingSubgroup_unram]
    exact fixingSubgroup_antitone (residueLift_le_unram p R)
  have hi : (s⁻¹*t).val ∈ (residueLift p R).fixingSubgroup :=
    hm (hs.inv_mul_mem_inertia ht)
  have hz := (relativeLiftFixingMap_eq_one_iff p F R (s⁻¹*t)).2 hi
  rw [map_mul,map_inv] at hz
  exact congrArg Inv.inv (inv_mul_eq_one.mp hz)

#print axioms liftTransitionRestriction_arithmeticGenerator
#print axioms arithmeticLiftGenerator_independent

end CasselsUnramifiedStageTransitionScratch
