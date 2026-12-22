import TruthMines.Core.NumberTheory.Arith.Local.Adic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.DedekindDomain.Dvr

open IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith.Local
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsLocalRamificationDegreeScratch

section DVR

variable (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
variable [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
variable [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Module.IsTorsionFree A B]

/-- For finite extensions of DVRs, the exponent of the mapped maximal
ideal times the actual residue degree is the rank of the finite lattice. -/
theorem degree_mul_of_maximalIdeal_map_pow (e : ℕ)
    (he : (maximalIdeal A).map (algebraMap A B) = (maximalIdeal B)^e) :
    e * Module.finrank (ResidueField A) (ResidueField B) = Module.finrank A B := by
  classical
  let P := maximalIdeal A
  let Q := maximalIdeal B
  have hp0 : P ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  have hq0 : Q ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have hOne : P.primesOver B = {Q} := IsLocalRing.primesOver_eq B hp0
  have hMem : Q ∈ P.primesOver B := hOne.symm ▸ Set.mem_singleton Q
  let : Q.LiesOver P := hMem.2
  let u : P.primesOver B := ⟨Q,hMem⟩
  let : Unique (P.primesOver B) :=
    { default := u
      uniq := fun x => Subtype.ext (Set.mem_singleton_iff.1 (hOne ▸ x.prop)) }
  let : Fintype (P.primesOver B) := Fintype.ofFinite _
  have hSum := Ideal.sum_ramification_inertia_eq_finrank (S := B) P
  rw [Finset.univ_unique,Finset.sum_singleton] at hSum
  change Q.ramificationIdx A * Q.inertiaDeg A = Module.finrank A B at hSum
  have hI : Q.inertiaDeg A = Module.finrank (ResidueField A) (ResidueField B) :=
    Ideal.inertiaDeg_eq_of_isMaximal P Q
  let BQ := Localization.AtPrime Q
  let : IsDiscreteValuationRing BQ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq0 BQ
  have he' : P.map (algebraMap A BQ) = (maximalIdeal BQ)^e := by
    rw [IsScalarTower.algebraMap_eq A B BQ,← Ideal.map_map]
    rw [he,Ideal.map_pow,Localization.AtPrime.map_eq_maximalIdeal]
  have hR : Q.ramificationIdx A = e := by
    rw [Ideal.ramificationIdx_eq P Q,he',
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,ENat.toNat_natCast]
  exact hR ▸ hI ▸ hSum

end DVR

section NormedField

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [IsDiscreteValuationRing (integers K)] [IsDiscreteValuationRing (integers L)]

/-- The normalized ramification exponent is the valuation of the image
of a uniformizer and satisfies the full local degree identity. -/
theorem uniformizer_exponent_mul_residue_degree
    (π : integers K) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) :
    ∃ e : ℕ,
      ‖(π : K)‖ = ‖(τ : L)‖ ^ e ∧
      (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
        (maximalIdeal (integers L))^e ∧
      e * Module.finrank (res K) (res L) = Module.finrank K L := by
  let A := integers K
  let B := integers L
  let π' := algebraMap A B π
  have hπ' : π' ≠ 0 := by
    intro h
    apply hπ.ne_zero
    apply Subtype.ext
    apply (algebraMap K L).injective
    have h0 : algebraMap K L (π : K) = 0 := congrArg (fun x : B => (x : L)) h
    exact h0.trans (map_zero (algebraMap K L)).symm
  obtain ⟨e,u,hx⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ' hτ
  have hNorm : ‖(π : K)‖ = ‖(τ : L)‖ ^ e := by
    have h := congrArg (fun x : B => ‖(x : L)‖) hx
    change ‖algebraMap K L (π : K)‖ = ‖(↑(u : B) : L) * (τ : L)^e‖ at h
    simpa only [norm_algebraMap',norm_mul,norm_coe_unit,one_mul,norm_pow] using h
  have hIdeal : (maximalIdeal A).map (algebraMap A B) = (maximalIdeal B)^e := by
    rw [(irreducible_iff_uniformizer π).1 hπ,(irreducible_iff_uniformizer τ).1 hτ,
      Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow]
    change Ideal.span {π'} = Ideal.span {τ^e}
    rw [hx,← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.2 u.isUnit,Ideal.top_mul]
  have hRank := degree_mul_of_maximalIdeal_map_pow A B e hIdeal
  exact ⟨e,hNorm,hIdeal,hRank.trans (IsFractionRing.finrank_eq A K B L).symm⟩

end NormedField

#print axioms degree_mul_of_maximalIdeal_map_pow
#print axioms uniformizer_exponent_mul_residue_degree

end CasselsLocalRamificationDegreeScratch
