import CasselsNativeFiniteGroupTransferScratch
import Mathlib.GroupTheory.Sylow

open CategoryTheory Rep groupCohomology
open CasselsNativeFiniteGroupTransferScratch

set_option autoImplicit false
noncomputable section

namespace CasselsSylowCohomologyDetectionScratch

variable {k G : Type} [CommRing k] [Group G] [Finite G]

/-- The native restriction to a p-Sylow detects every p-power-torsion
class, with no assumption on the representation or on degree. -/
theorem native_sylow_detects_primary {p : ℕ} [Fact p.Prime] (S : Sylow p G)
    (A : Rep.{0} k G) (n m : ℕ) (x : groupCohomology A n)
    (hp : p^m • x = 0)
    (hx : groupCohomology.map S.toSubgroup.subtype (𝟙 (res S.toSubgroup.subtype A)) n x = 0) :
    x = 0 := by
  let H := S.toSubgroup
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  let Q := Fintype.card (G ⧸ H)
  have hi : Q = S.index := Nat.card_eq_fintype_card.symm.trans H.index_eq_card.symm
  have hc : Nat.Coprime Q (p^m) := by
    rw [hi]
    exact (Fact.out : Nat.Prime p).coprime_pow_of_not_dvd S.not_dvd_index
  have hh := congrArg (fun z : groupCohomology A n ⟶ groupCohomology A n => z.hom x)
    (restriction_transfer_index H A n)
  have hk : Q • x = 0 := by
    change (nativeTransfer H A n).hom
      (groupCohomology.map H.subtype (𝟙 (res H.subtype A)) n x) =
      (Q • (LinearMap.id : (groupCohomology A n) →ₗ[k] (groupCohomology A n))) x at hh
    rw [hx,map_zero,LinearMap.smul_apply,LinearMap.id_apply] at hh
    exact hh.symm
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc
    (addOrderOf_dvd_iff_nsmul_eq_zero.2 hk) (addOrderOf_dvd_iff_nsmul_eq_zero.2 hp))

#print axioms native_sylow_detects_primary

end CasselsSylowCohomologyDetectionScratch
