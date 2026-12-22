import CasselsPeriodicRestrictionChainScratch
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open CategoryTheory Rep Finset
open CasselsPeriodicRestrictionChainScratch
open scoped MonoidAlgebra

set_option autoImplicit false
noncomputable section

namespace CasselsSubgroupPeriodicScratch

theorem sum_cyclic_by_generator {H M : Type} [Group H] [Fintype H] [AddCommMonoid M]
    (a : H) (ha : ∀ x : H, x ∈ Subgroup.zpowers a) (s : H → M) :
    (∑ x : H, s x) = ∑ i ∈ range (Fintype.card H), s (a ^ i) := by
  classical
  have hn : orderOf a = Fintype.card H := (orderOf_eq_card_of_forall_mem_zpowers ha).trans
    Nat.card_eq_fintype_card
  rw [← hn, ← IsCyclic.image_range_orderOf ha]
  exact Finset.sum_image fun i hi j hj he =>
    (pow_eq_pow_iff_modEq.mp he).eq_of_lt_of_lt (mem_range.1 hi) (mem_range.1 hj)

variable {G : Type} [CommGroup G] [Fintype G]

local instance (S : Subgroup G) : Fintype S := Fintype.ofFinite S

/-- In a finite cyclic group the index power of an ambient generator
generates the actual subgroup. -/
theorem subgroup_eq_index_power (S : Subgroup G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    Subgroup.zpowers (g ^ S.index) = S := by
  have htop : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).2 hg
  have he : (Subgroup.zpowers (g ^ S.index)).index = S.index := by
    calc
      _ = (S.index : ℤ).gcd (orderOf g) := by
        simpa only [zpow_natCast] using Subgroup.index_zpowers_zpow htop (S.index : ℤ)
      _ = S.index := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,Int.natAbs_natCast,
          orderOf_eq_card_of_forall_mem_zpowers hg]
        exact (Nat.gcd_eq_left_iff_dvd).2 S.index_dvd_card
  have hd : (Subgroup.zpowers (g ^ S.index)).index ∣ S.index := by rw [he]
  exact Subgroup.eq_of_index_dvd_index (Subgroup.zpowers_le.2 (S.pow_index_mem g)) hd

def indexPowerGenerator (S : Subgroup G) (g : G) : S := ⟨g ^ S.index, S.pow_index_mem g⟩

theorem indexPowerGenerator_gen (S : Subgroup G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∀ s : S, s ∈ Subgroup.zpowers (indexPowerGenerator S g) := by
  intro s
  have hs : s.val ∈ Subgroup.zpowers (g ^ S.index) := (subgroup_eq_index_power S g hg).symm ▸ s.prop
  obtain ⟨i,hi⟩ := hs
  exact ⟨i,Subtype.ext hi⟩

theorem indexPower_norm_subgroup (S : Subgroup G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    (∑ s : S, MonoidAlgebra.single (S.subtype s) (1 : ℤ)) =
      ∑ j ∈ range (Fintype.card S), ((MonoidAlgebra.of ℤ G g) ^ S.index) ^ j := by
  rw [sum_cyclic_by_generator (indexPowerGenerator S g) (indexPowerGenerator_gen S g hg)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow]
  change MonoidAlgebra.single ((g ^ S.index) ^ j) 1 =
    ((MonoidAlgebra.of ℤ G g) ^ S.index) ^ j
  rw [← (MonoidAlgebra.of ℤ G).map_pow g S.index,← (MonoidAlgebra.of ℤ G).map_pow]
  rfl

theorem indexPower_norm_ambient (S : Subgroup G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    (∑ s : G, MonoidAlgebra.single s (1 : ℤ)) =
      ∑ t ∈ range (S.index * Fintype.card S), (MonoidAlgebra.of ℤ G g) ^ t := by
  rw [sum_cyclic_by_generator g hg]
  have hh : S.index * Fintype.card S = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using S.index_mul_card
  rw [hh]
  apply Finset.sum_congr rfl
  intro i _
  exact (MonoidAlgebra.of ℤ G).map_pow g i

/-- Periodic comparison on a genuine finite cyclic group and its
actual subgroup, with no enumeration hypotheses left as inputs. -/
def subgroupPeriodicComparison (S : Subgroup G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    periodicRegular (indexPowerGenerator S g) ⟶
      ((resFunctor S.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj (periodicRegular g) :=
  periodicComparison S.subtype (indexPowerGenerator S g) g S.index (Fintype.card S) rfl
    (indexPower_norm_subgroup S g hg) (indexPower_norm_ambient S g hg)

#print axioms indexPowerGenerator_gen
#print axioms subgroupPeriodicComparison

end CasselsSubgroupPeriodicScratch
