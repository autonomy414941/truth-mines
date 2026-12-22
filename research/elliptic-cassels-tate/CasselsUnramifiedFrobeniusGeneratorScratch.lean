import CasselsUnramifiedCyclicStagesScratch
import Mathlib.FieldTheory.Galois.Profinite

open IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedFrobeniusGeneratorScratch

variable (p : ℕ) [Fact p.Prime]

/-- A genuine geometric Frobenius generates the image of the local
decomposition group in every continuous finite quotient killing inertia. -/
theorem image_fixingSubgroup_eq_zpowers_of_frobenius (F : QStage p) [Finite (res F)]
    {C : Type} [Group C] [Finite C] [TopologicalSpace C] [T1Space C]
    (f : GQp p →* C) (hf : Continuous f)
    (hi : inertia p ⊓ F.fixingSubgroup ≤ f.ker)
    (g : GQp p) (hg : IsGeoFrob g (localResCard F)) (hgF : g ∈ F.fixingSubgroup) :
    F.fixingSubgroup.map f = Subgroup.zpowers (f g) := by
  let H := (Subgroup.zpowers (f g)).comap f
  have hClosed : IsClosed (H : Set (GQp p)) :=
    ((Set.toFinite (Subgroup.zpowers (f g) : Set C)).isClosed).preimage hf
  have hI : inertia p ⊓ F.fixingSubgroup ≤ H := by
    intro x hx
    change f x ∈ Subgroup.zpowers (f g)
    have hx' : f x = 1 := hi hx
    rw [hx']
    exact (Subgroup.zpowers (f g)).one_mem
  have hgH : g ∈ H := Subgroup.mem_zpowers _
  have hGen := fixingSubgroup_le_of_geoFrob F H hClosed hI hg hgF hgH
  exact le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hGen hx)
    (Subgroup.zpowers_le.2 ⟨g,hgF,rfl⟩)

private theorem restriction_continuous {k L : Type} [Field k] [Field L] [Algebra k L]
    [IsGalois k L] (R : IntermediateField k L) [Normal k R] :
    Continuous (AlgEquiv.restrictNormalHom R : Gal(L/k) →* Gal(R/k)) :=
  InfiniteGalois.restrictNormalHom_continuous R

local instance baseResidueFinite : Finite (res ℚ_[p]) :=
  Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)

private abbrev restrictionMap {k L : Type} [Field k] [Field L] [Algebra k L]
    (R : IntermediateField k L) [Normal k R] : Gal(L/k) →* Gal(R/k) :=
  AlgEquiv.restrictNormalHom R

/-- Finite quotient carried by this actual residue lift. The chosen
generator is the image of geometric Frobenius, not an arbitrary generator. -/
def residueLiftAction (R : RStage p) [Finite R] :
    letI : Algebra (res ℚ_[p]) R := IntermediateField.algebra' R
    GQp p →* Gal(R/(res ℚ_[p])) :=
  letI : Algebra (res ℚ_[p]) R := IntermediateField.algebra' R
  (restrictionMap R).comp (residueAction p)

/-- Apply the generation theorem to the exact residue homomorphism
used to construct the unramified stage. -/
theorem residueLiftAction_frobenius_generates (F : QStage p) (R : RStage p)
    [Finite (res F)] [Finite R] (g : GQp p)
    (hg : IsGeoFrob g (localResCard F)) (hgF : g ∈ F.fixingSubgroup) :
    letI : Algebra (res ℚ_[p]) R := IntermediateField.algebra' R
    F.fixingSubgroup.map (residueLiftAction p R) = Subgroup.zpowers (residueLiftAction p R g) := by
  let : Algebra (res ℚ_[p]) R := IntermediateField.algebra' R
  have hc : Continuous (residueLiftAction p R) :=
    (restriction_continuous R).comp (continuous_residueAction p)
  apply image_fixingSubgroup_eq_zpowers_of_frobenius p F (residueLiftAction p R) hc _ g hg hgF
  intro x hx
  have hx' : residueAction p x = 1 := by
    have hI : x ∈ (residueAction p).ker := (ker_residueAction p).symm ▸ hx.1
    exact hI
  change restrictionMap R (residueAction p x) = 1
  rw [hx',map_one]

private theorem generates_of_same_kernel {G C H : Type} [Group G] [Group C] [Group H]
    (q : G →* H) (w : G →* C) (hq : Function.Surjective q) (hK : q.ker = w.ker)
    (g : G) (hg : ∀ x, w x ∈ Subgroup.zpowers (w g)) (y : H) :
    y ∈ Subgroup.zpowers (q g) := by
  obtain ⟨x,rfl⟩ := hq y
  obtain ⟨n,hn⟩ := hg x
  have he : w (g^n) = w x := (map_zpow w g n).trans hn
  have hw : (g^n)⁻¹ * x ∈ w.ker := by
    change w ((g^n)⁻¹*x) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have hq' : (g^n)⁻¹ * x ∈ q.ker := hK.symm ▸ hw
  have hq'' : (q (g^n))⁻¹ * q x = 1 := by
    have h : q ((g^n)⁻¹*x) = 1 := hq'
    simpa only [map_mul,map_inv] using h
  have hh : q (g^n) = q x := inv_mul_eq_one.mp hq''
  exact ⟨n,(map_zpow q g n).symm.trans hh⟩

abbrev relativeResidueLiftStage (F : QStage p) (R : RStage p) :
    IntermediateField F (Qpbar p) :=
  IntermediateField.extendScalars (F := F) (E := F ⊔ residueLift p R) le_sup_left

theorem relativeResidueLiftStage_isGalois (F : QStage p) (R : RStage p) [Finite R] :
    IsGalois F (relativeResidueLiftStage p F R) :=
  (CasselsUnramifiedCyclicStagesScratch.cyclicGalois_sup_residueLift p F R).1

def restrictToRelativeResidueLift (F : QStage p) (R : RStage p) [Finite R] :
    Gal(Qpbar p/F) →* Gal(relativeResidueLiftStage p F R/F) :=
  let : IsGalois F (relativeResidueLiftStage p F R) := relativeResidueLiftStage_isGalois p F R
  AlgEquiv.restrictNormalHom (relativeResidueLiftStage p F R)

private theorem restrictionMap_ker {k L : Type} [Field k] [Field L] [Algebra k L]
    (R : IntermediateField k L) [Normal k R] : (restrictionMap R).ker = R.fixingSubgroup :=
  R.restrictNormalHom_ker

/-- The generator in the relative unramified Galois group really is
the restriction of geometric Frobenius from the absolute group. -/
theorem relativeResidueLift_geometricFrobenius_generates (F : QStage p) (R : RStage p)
    [Finite (res F)] [Finite R] (g : F.fixingSubgroup) (hg : IsGeoFrob g.val (localResCard F))
    (y : Gal(relativeResidueLiftStage p F R/F)) :
    y ∈ Subgroup.zpowers (restrictToRelativeResidueLift p F R (F.fixingSubgroupEquiv g)) := by
  let E := relativeResidueLiftStage p F R
  let : IsGalois F (Qpbar p) := IsGalois.tower_top_of_isGalois ℚ_[p] F (Qpbar p)
  let : IsGalois F E := relativeResidueLiftStage_isGalois p F R
  let : Algebra (res ℚ_[p]) R := IntermediateField.algebra' R
  let e : F.fixingSubgroup ≃* Gal(Qpbar p/F) := F.fixingSubgroupEquiv
  let q := restrictToRelativeResidueLift p F R
  let f := residueLiftAction p R
  let w := f.comp (F.fixingSubgroup.subtype.comp e.symm.toMonoidHom)
  have hq : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := Qpbar p)
  have hw : w.ker = E.fixingSubgroup := by
    ext σ
    let a : F.fixingSubgroup := e.symm σ
    change w σ = 1 ↔ σ ∈ E.fixingSubgroup
    calc
      _ ↔ residueAction p a.val ∈ R.fixingSubgroup := by
        change restrictionMap R (residueAction p a.val) = 1 ↔
          residueAction p a.val ∈ R.fixingSubgroup
        exact SetLike.ext_iff.1 (restrictionMap_ker R) _
      _ ↔ a.val ∈ (F ⊔ residueLift p R).fixingSubgroup := by
        rw [fixingSubgroup_sup,fixingSubgroup_residueLift]
        exact ⟨fun h => ⟨a.prop,h⟩,And.right⟩
      _ ↔ _ := by rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]; rfl
  have hK : q.ker = w.ker := E.restrictNormalHom_ker.trans hw.symm
  have hGen (σ : Gal(Qpbar p/F)) : w σ ∈ Subgroup.zpowers (w (e g)) := by
    have hf : f (e.symm σ).val ∈ F.fixingSubgroup.map f := ⟨_,(e.symm σ).prop,rfl⟩
    have h := residueLiftAction_frobenius_generates p F R g.val hg g.prop
    change F.fixingSubgroup.map f = Subgroup.zpowers (f g.val) at h
    rw [h] at hf
    have he : w (e g) = f g.val := by
      change f (e.symm (e g)).val = f g.val
      rw [e.symm_apply_apply]
    rw [he]
    exact hf
  exact generates_of_same_kernel q w hq hK (e g) hGen y

#print axioms relativeResidueLift_geometricFrobenius_generates

#print axioms image_fixingSubgroup_eq_zpowers_of_frobenius
#print axioms residueLiftAction_frobenius_generates

end CasselsUnramifiedFrobeniusGeneratorScratch
