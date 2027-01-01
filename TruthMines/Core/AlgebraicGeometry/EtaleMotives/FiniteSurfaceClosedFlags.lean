/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularSurfaceFlags

/-! # Actual closed flags after finite normalization -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
universe u
variable {A B : Type u} [CommRing A] [CommRing B]

/-- Closed points on a prime (or arbitrary) quotient correspond to the closed
points of the original ring containing its defining ideal. -/
def closedPointsOn (q : Ideal B) : MaximalSpectrum (B ⧸ q) ≃ {P : MaximalSpectrum B // q ≤ P.asIdeal} where
  toFun m := ⟨⟨m.asIdeal.comap (Ideal.Quotient.mk q),
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective⟩,
    fun x hx ↦ show Ideal.Quotient.mk q x ∈ m.asIdeal from (Ideal.Quotient.eq_zero_iff_mem.mpr hx) ▸ m.asIdeal.zero_mem⟩
  invFun P := ⟨P.1.asIdeal.map (Ideal.Quotient.mk q),
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa using P.2)⟩
  left_inv m := MaximalSpectrum.ext <| Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  right_inv P := Subtype.ext <| MaximalSpectrum.ext <| by
    change Ideal.comap _ (Ideal.map _ P.1.asIdeal) = _
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective]
    simpa using sup_eq_left.mpr P.2

private theorem quotient_degree_one (J : Ideal B) (m : PrimeSpectrum (B ⧸ J)) :
    m.asIdeal.inertiaDeg B = 1 := by
  let f := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have : IsClosedImmersion (Spec.map f) := IsClosedImmersion.spec_of_surjective
    (f := f) Ideal.Quotient.mk_surjective
  rw [← ChowPush.spec_residueDegree_eq_inertiaDeg]
  apply residueDegree_of_surjective_stalk

variable [Algebra A B] [Module.Finite A B]
variable [IsLocalRing A] (p : PrimeSpectrum A)

/-- In a two-stage flag, the residue degree at the closed end is the degree
of the original closed point. Quotienting by the intermediate component
does not change this integer, even over imperfect fields. -/
theorem flagResidueDegree (q : p.asIdeal.primesOver B) (m : MaximalSpectrum (B ⧸ q.1)) :
    letI := Ideal.primesOver.liesOver p.asIdeal q
    letI : IsLocalRing (A ⧸ p.asIdeal) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    ChowPush.branchDegree (A := A ⧸ p.asIdeal) m = ((closedPointsOn q.1 m).1.asIdeal).inertiaDeg A := by
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  let R := A ⧸ p.asIdeal
  let T := B ⧸ q.1
  letI : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  letI := ChowPush.maximal_liesOver (A := R) m
  let P := (closedPointsOn q.1 m).1.asIdeal
  letI : m.asIdeal.LiesOver P := ⟨rfl⟩
  have a := Ideal.inertiaDeg_tower (R := A) (maximalIdeal R) m.asIdeal
  have b := Ideal.inertiaDeg_tower (R := A) P m.asIdeal
  have a1 := quotient_degree_one p.asIdeal (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R)
  have b1 := quotient_degree_one q.1 m.toPrimeSpectrum
  rw [show (maximalIdeal R).inertiaDeg A = 1 from a1, one_mul] at a
  rw [show m.asIdeal.inertiaDeg B = 1 from b1, mul_one] at b
  exact (Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R) m.asIdeal).symm.trans (a.symm.trans b)

variable [IsDomain A] [IsDomain B] [FaithfulSMul A B] [IsNoetherianRing B] [IsIntegrallyClosed B]
variable (hd : ringKrullDim A = 2)

include hd in
/-- An upstairs closed point participating in a nontrivial flag really has
height two. No equidimensionality of the semilocal normalization is assumed. -/
theorem localSurfaceDimension (q : p.asIdeal.primesOver B) (hp : p.asIdeal.height = 1)
    (P : MaximalSpectrum B) (h : q.1 < P.asIdeal) :
    ringKrullDim (Localization.AtPrime P.asIdeal) = 2 := by
  letI := Ideal.primesOver.isPrime p.asIdeal q
  have hq := branchHeight p hp q
  have lower := Ideal.height_add_one_le_of_lt_of_isPrime h
  rw [hq] at lower
  have bound : ringKrullDim B ≤ ringKrullDim A := Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap A B)) (fun _ _ h ↦ Ideal.IsIntegral.under_lt_under (R := A) h)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)]
  exact le_antisymm ((Ideal.height_le_ringKrullDim_of_isPrime (I := P.asIdeal)).trans (hd ▸ bound))
    (by have hl : (2 : ℕ∞) ≤ P.asIdeal.height := by norm_num at lower ⊢; exact lower
        exact WithBot.coe_le_coe.mpr hl)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
