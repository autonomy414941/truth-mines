import CasselsSylowCohomologyDetectionScratch
import CasselsFiniteH2AnnihilatorScratch
import Mathlib.Data.Nat.Factorization.Basic

open CategoryTheory Rep groupCohomology Finset
open CasselsNativeFiniteGroupTransferScratch CasselsFiniteH2AnnihilatorScratch

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CasselsSylowH2SizeScratch

variable {k G : Type} [CommRing k] [Group G] [Finite G]

abbrev SylowPrime (G : Type) := ↥(Nat.card G).primeFactors

abbrev primeSylow (r : SylowPrime G) : Sylow r.val G := Classical.choice Sylow.nonempty

abbrev primeSylowH2 (A : Rep.{0} k G) (r : SylowPrime G) :=
  H2 (res (primeSylow r).toSubgroup.subtype A)

abbrev primeSylowRestriction (A : Rep.{0} k G) (r : SylowPrime G) :
    H2 A ⟶ primeSylowH2 A r :=
  groupCohomology.map (primeSylow r).toSubgroup.subtype
    (𝟙 (res (primeSylow r).toSubgroup.subtype A)) 2

private theorem index_smul_zero_of_restriction_zero (S : Subgroup G) (A : Rep.{0} k G)
    (x : H2 A) (h : groupCohomology.map S.subtype (𝟙 (res S.subtype A)) 2 x = 0) :
    S.index • x = 0 := by
  let : Fintype (G ⧸ S) := Fintype.ofFinite _
  have hi : Fintype.card (G ⧸ S) = S.index := Nat.card_eq_fintype_card.symm.trans S.index_eq_card.symm
  rw [← hi]
  have hh := congrArg (fun z : H2 A ⟶ H2 A => z.hom x) (restriction_transfer_index S A 2)
  change (nativeTransfer S A 2).hom (groupCohomology.map S.subtype (𝟙 (res S.subtype A)) 2 x) =
    (Fintype.card (G ⧸ S) • (LinearMap.id : (H2 A) →ₗ[k] (H2 A))) x at hh
  rw [h,map_zero,LinearMap.smul_apply,LinearMap.id_apply] at hh
  exact hh.symm

/-- The joint native restriction to the chosen Sylow subgroups is
injective on actual H², without assuming H² finite. -/
theorem zero_of_primeSylow_restrictions_zero (A : Rep.{0} k G) (x : H2 A)
    (h : ∀ r : SylowPrime G, primeSylowRestriction A r x = 0) : x = 0 := by
  let : Fintype G := Fintype.ofFinite _
  have hCard : Nat.card G • x = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact card_nsmul_nativeH2_eq_zero A x
  apply AddMonoid.addOrderOf_eq_one_iff.1
  by_contra hn
  obtain ⟨q,hp,hq⟩ := Nat.exists_prime_and_dvd hn
  have hqG : q ∣ Nat.card G := hq.trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 hCard)
  let r : SylowPrime G := ⟨q,Nat.mem_primeFactors.2 ⟨hp,hqG,Nat.card_pos.ne'⟩⟩
  let : Fact r.val.Prime := ⟨hp⟩
  have hZ := index_smul_zero_of_restriction_zero (primeSylow r).toSubgroup A x (h r)
  exact (primeSylow r).not_dvd_index (hq.trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 hZ))

/-- An order bound on the H² groups of the actual Sylow restrictions
bounds the original H² by the group order. The move uses a joint
injection, so no finiteness of the ambient cohomology is presumed. -/
theorem finite_H2_size_of_sylow (A : Rep.{0} k G)
    (hb : ∀ r : SylowPrime G, Finite (primeSylowH2 A r) ∧
      Nat.card (primeSylowH2 A r) ≤ Nat.card (primeSylow r : Subgroup G)) :
    Finite (H2 A) ∧ Nat.card (H2 A) ≤ Nat.card G := by
  let f (x : H2 A) (r : SylowPrime G) : primeSylowH2 A r := primeSylowRestriction A r x
  have hf : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.1
    apply zero_of_primeSylow_restrictions_zero A
    intro r
    have hr : primeSylowRestriction A r x = primeSylowRestriction A r y := congrFun hxy r
    rw [map_sub,hr,sub_self]
  let (r : SylowPrime G) : Finite (primeSylowH2 A r) := (hb r).1
  let : Finite (H2 A) := Finite.of_injective f hf
  refine ⟨inferInstance,?_⟩
  have hprod (r : SylowPrime G) : Nat.card (primeSylow r : Subgroup G) =
      r.val ^ (Nat.card G).factorization r.val := by
    let : Fact r.val.Prime := ⟨(Nat.mem_primeFactors.1 r.prop).1⟩
    exact (primeSylow r).card_eq_multiplicity
  calc
    _ ≤ Nat.card (∀ r : SylowPrime G, primeSylowH2 A r) := Nat.card_le_card_of_injective f hf
    _ = ∏ r : SylowPrime G, Nat.card (primeSylowH2 A r) := Nat.card_pi
    _ ≤ ∏ r : SylowPrime G, Nat.card (primeSylow r : Subgroup G) :=
      Finset.prod_le_prod (fun r _ => (hb r).2)
    _ = ∏ r : SylowPrime G, r.val ^ (Nat.card G).factorization r.val :=
      Finset.prod_congr rfl (fun r _ => hprod r)
    _ = (Nat.card G).factorization.prod (· ^ ·) :=
      (Finset.prod_coe_sort _ _).trans (Nat.prod_factorization_eq_prod_primeFactors (fun a e => a^e)).symm
    _ = Nat.card G := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'

#print axioms zero_of_primeSylow_restrictions_zero
#print axioms finite_H2_size_of_sylow

end CasselsSylowH2SizeScratch
