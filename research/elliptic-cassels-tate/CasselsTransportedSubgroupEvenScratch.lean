import CasselsNativeCyclicEvenAlongScratch

open CategoryTheory Rep groupCohomology Finset
open Rep.FiniteCyclicGroup CasselsEvenCyclicCycleScratch
open CasselsNativeInjectiveRestrictionScratch CasselsNativeCyclicEvenAlongScratch
open CasselsSubgroupPeriodicScratch CasselsPeriodicRestrictionChainScratch
open CasselsPeriodicRestrictionMapScratch CasselsEquivResProjectiveScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTransportedSubgroupEvenScratch

variable {D G : Type} [CommGroup D] [Fintype D] [CommGroup G] [Fintype G]

local instance (S : Subgroup G) : Fintype S := Fintype.ofFinite S

abbrev alongInclusion (S : Subgroup G) (e : D ≃* S) : D →* G := S.subtype.comp e.toMonoidHom

abbrev alongGenerator (S : Subgroup G) (e : D ≃* S) (g : G) : D :=
  e.symm (indexPowerGenerator S g)

theorem alongGenerator_gen (S : Subgroup G) (e : D ≃* S) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∀ x, x ∈ Subgroup.zpowers (alongGenerator S e g) := by
  intro x
  obtain ⟨i,hi⟩ := indexPowerGenerator_gen S g hg (e x)
  exact ⟨i,e.injective ((map_zpow e _ i).trans ((by simp : e (alongGenerator S e g) =
    indexPowerGenerator S g) ▸ hi))⟩

theorem alongGenerator_pow (S : Subgroup G) (e : D ≃* S) (g : G) :
    alongInclusion S e (alongGenerator S e g) = g ^ S.index := by
  change (e (e.symm (indexPowerGenerator S g))).val = _
  rw [e.apply_symm_apply]
  rfl

theorem alongNorm_subgroup (S : Subgroup G) (e : D ≃* S) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (∑ s : D, MonoidAlgebra.single (alongInclusion S e s) (1 : ℤ)) =
      ∑ j ∈ range (Fintype.card D), ((MonoidAlgebra.of ℤ G g) ^ S.index) ^ j := by
  rw [Fintype.card_congr e.toEquiv]
  calc
    _ = ∑ s : S, MonoidAlgebra.single (S.subtype s) (1 : ℤ) :=
      Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
    _ = _ := indexPower_norm_subgroup S g hg

theorem alongNorm_ambient (S : Subgroup G) (e : D ≃* S) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (∑ s : G, MonoidAlgebra.single s (1 : ℤ)) =
      ∑ t ∈ range (S.index * Fintype.card D), (MonoidAlgebra.of ℤ G g) ^ t := by
  rw [Fintype.card_congr e.toEquiv]
  exact indexPower_norm_ambient S g hg

abbrev alongPeriodicComparison (S : Subgroup G) (e : D ≃* S) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :=
  periodicComparison (alongInclusion S e) (alongGenerator S e g) g S.index (Fintype.card D)
    (alongGenerator_pow S e g) (alongNorm_subgroup S e g hg) (alongNorm_ambient S e g hg)

theorem alongPeriodicComparison_two (S : Subgroup G) (e : D ≃* S) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ((alongPeriodicComparison S e g hg).f 2).hom (MonoidAlgebra.single (1 : D) 1) =
      MonoidAlgebra.single (1 : G) 1 := by
  let f := alongInclusion S e
  have ht : (alongPeriodicComparison S e g hg).f 2 = evenComponent f := by
    simp [alongPeriodicComparison, periodicComparison]
    rfl
  have he : (evenComponent f).hom (MonoidAlgebra.single (1 : D) 1) =
      MonoidAlgebra.single (1 : G) 1 := by
    rw [evenComponent_single, map_one]
  let q : leftRegular ℤ D ⟶ res f (leftRegular ℤ G) := (alongPeriodicComparison S e g hg).f 2
  change q.hom (MonoidAlgebra.single (1 : D) 1) = _
  have heq : q = evenComponent f := ht
  exact (congrArg (fun z : leftRegular ℤ D ⟶ res f (leftRegular ℤ G) =>
    z.hom (MonoidAlgebra.single (1 : D) 1)) heq).trans he

/-- The native H² comparison with the index-power generator stays unchanged
when the subgroup is presented in its actual equivalent Galois group. -/
theorem native_map_along_index_power_even_cycle (S : Subgroup G) (e : D ≃* S)
    {A : Rep ℤ G} {B : Rep ℤ D} (φ : res (alongInclusion S e) A ⟶ B)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (z : evenFixed A g) (w : evenFixed B (alongGenerator S e g))
    (hw : w.val = φ.hom z.val) :
    groupCohomology.map (alongInclusion S e) φ 2
      (groupCohomologyπEven A g hg 2 (by decide) z) =
    groupCohomologyπEven B (alongGenerator S e g) (alongGenerator_gen S e g hg) 2 (by decide) w := by
  let f := alongInclusion S e
  letI : (resFunctor (k := ℤ) f).PreservesProjectiveObjects :=
    resSubgroupEquiv_preservesProjective S e
  let h := alongGenerator S e g
  let hh := alongGenerator_gen S e g hg
  let l := alongPeriodicComparison S e g hg
  have hl : l.f 0 ≫ (resResolution f (cycP (k := ℤ) g hg)).π.f 0 =
      (cycP (k := ℤ) h hh).π.f 0 := by
    rw [resResolution_augmentation₀]
    exact periodicComparison_augmentation₀ f h g S.index (Fintype.card D)
      (alongGenerator_pow S e g) (alongNorm_subgroup S e g hg) (alongNorm_ambient S e g hg)
  exact native_map_even_cycle f φ g hg h hh l hl (alongPeriodicComparison_two S e g hg) z w hw

#print axioms native_map_along_index_power_even_cycle

end CasselsTransportedSubgroupEvenScratch
