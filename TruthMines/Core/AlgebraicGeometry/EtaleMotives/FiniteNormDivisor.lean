/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LatticeDeterminantIndex
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SemilocalDivisorLength
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! # Norms and local orders for proper divisor pushforward

For a finite extension of one-dimensional domains over a local base, the
order of the norm is the sum of the local orders times the residue degrees
(Stacks Project, Tag 02MJ). Neither domain needs to be normal.
-/

@[expose] public noncomputable section

open Function LinearMap Module Submodule
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

variable {R B K L : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Field K] [Field L] [Algebra R B] [Module.Finite R B]
  [Algebra R K] [IsFractionRing R K] [Algebra B L] [IsFractionRing B L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]

/-- The integral order as its actual image in its fraction field. -/
private abbrev orderLattice : Submodule R L :=
  (IsScalarTower.toAlgHom R B L).toLinearMap.range

private theorem orderLattice_isLattice : Submodule.IsLattice K (orderLattice (R := R) (B := B) (L := L)) where
  fg := by simp [orderLattice]
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective B x
    obtain ⟨c,d,hd,hc⟩ := (Algebra.IsIntegral.isIntegral (R := R) b).isAlgebraic.exists_smul_eq_mul a hb
    have hdK : algebraMap R K d ≠ 0 := by simpa using (FaithfulSMul.algebraMap_injective R K).ne hd
    have hbL : algebraMap B L b ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective B L).ne (nonZeroDivisors.coe_ne_zero ⟨b,hb⟩)
    have hx : (algebraMap R K d) • ((algebraMap B L a) / algebraMap B L b) = algebraMap B L c := by
      have hh := congrArg (algebraMap B L) hc
      rw [Algebra.smul_def,map_mul,map_mul,← IsScalarTower.algebraMap_apply R B L] at hh
      rw [Algebra.smul_def,← IsScalarTower.algebraMap_apply R K L,mul_div_assoc',
        div_eq_iff hbL]
      simpa only [mul_comm (algebraMap B L c)] using hh
    rw [← inv_smul_smul₀ hdK ((algebraMap B L a) / algebraMap B L b),hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c,rfl⟩)

private def orderEquiv : B ≃ₗ[R] (orderLattice (R := R) (B := B) (L := L)) :=
  LinearEquiv.ofInjective _ (IsFractionRing.injective B L)

/-- The integral order quotient by multiplication is the ordinary principal
quotient of its algebra; no basis of the order over the base is chosen. -/
private def orderQuotientEquiv {b : B} (hb : b ≠ 0) :
    let u : Lˣ := Units.mk0 (algebraMap B L b) (by simp [hb])
    let U := orderLattice (R := R) (B := B) (L := L)
    RelativeQuotient (latticeImage (Units.mulLeftLinearEquiv K L u) U) U ≃ₗ[R]
      (B ⧸ Ideal.span {b}) := by
  let a := orderEquiv (R := R) (B := B) (L := L)
  let U := orderLattice (R := R) (B := B) (L := L)
  let u : Lˣ := Units.mk0 (algebraMap B L b) (by simp [hb])
  let P := latticeImage (Units.mulLeftLinearEquiv K L u) U
  let I : Ideal B := Ideal.span {b}
  have H : (I.restrictScalars R).map a.toLinearMap = P.comap U.subtype := by
    ext x
    obtain ⟨y,rfl⟩ := a.surjective x
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    change y ∈ I ↔ algebraMap B L y ∈ P
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
      refine ⟨algebraMap B L z,⟨z,rfl⟩,?_⟩
      exact (map_mul (algebraMap B L) b z).symm
    · rintro ⟨_,⟨z,rfl⟩,hy⟩
      apply Ideal.mem_span_singleton.mpr
      refine ⟨z,(IsFractionRing.injective B L) ?_⟩
      rw [map_mul]
      exact hy.symm
  exact (Submodule.Quotient.equiv _ _ a H).symm.trans (Submodule.Quotient.restrictScalarsEquiv R I)

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

/-- The norm on fraction fields measures the length over the base of a
principal quotient of the finite integral algebra. -/
theorem norm_order_eq_quotient_length (b : B) (hb : b ≠ 0) :
    Ring.ordFrac R (Algebra.norm K (algebraMap B L b)) =
      (↑(Multiplicative.ofAdd ((Module.length R (B ⧸ Ideal.span {b})).toNat : ℤ)) :
        WithZero (Multiplicative ℤ)) := by
  let U := orderLattice (R := R) (B := B) (L := L)
  let : Submodule.IsLattice K U := orderLattice_isLattice (R := R) (B := B) (K := K) (L := L)
  let : FiniteDimensional K L := ⟨by
    rw [← Submodule.IsLattice.span_eq_top (A := K) (M := U)]
    exact Submodule.FG.span (Submodule.IsLattice.fg (A := K) (M := U))⟩
  let u : Lˣ := Units.mk0 (algebraMap B L b) (by simp [hb])
  let e := Units.mulLeftLinearEquiv K L u
  have hle : latticeImage e U ≤ U := by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨b*z,map_mul (algebraMap B L) b z⟩
  have H := determinant_order_of_image_le e U hle
  rw [← (orderQuotientEquiv (R := R) (K := K) (L := L) hb).length_eq]
  exact H


section Branches

variable [IsLocalRing R]

omit [IsDomain B] in
private theorem ord_localized_quotient (q : MaximalSpectrum B) (b : B) :
    localComponentLength q.toPrimeSpectrum (B ⧸ Ideal.span {b}) =
      Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap B (Localization.AtPrime q.asIdeal) b) := by
  let T := Localization.AtPrime q.asIdeal
  change Module.length T (T ⊗[B] (B ⧸ Ideal.span {b})) = _
  rw [← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T (Ideal.span {b})).toLinearEquiv.length_eq]
  have hI : (Ideal.span {b}).map (algebraMap B T) = Ideal.span {algebraMap B T b} := by
    rw [Ideal.map_span,Set.image_singleton]
  rw [hI]
  rfl

include R in
private theorem finiteLength_order_principal (b : B) (hb : b ≠ 0) :
    IsFiniteLength B (B ⧸ Ideal.span {b}) := by
  let : Ring.DimensionLEOne R := ⟨fun h hp ↦ hp.isMaximal_of_ne_bot h⟩
  let : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral R B
  let : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  exact isFiniteLength_quotient_span_singleton B (mem_nonZeroDivisors_of_ne_zero hb)

/-- The finite branch-length formula. The norm is the ordinary algebra norm
of the fraction-field extension and the weights are the finite residue-field
degrees of the points in the closed fibre. -/
theorem norm_order_integral (b : B) (hb : b ≠ 0) :
    Ring.ordFrac R (Algebra.norm K (algebraMap B L b)) =
      (↑(Multiplicative.ofAdd ((∑ᶠ q : MaximalSpectrum B,
        Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap B (Localization.AtPrime q.asIdeal) b) *
          (branchDegree (A := R) q : ℕ∞)).toNat : ℤ)) : WithZero (Multiplicative ℤ)) := by
  rw [norm_order_eq_quotient_length (K := K) b hb,
    finite_algebra_length (A := R) (finiteLength_order_principal (R := R) b hb)]
  simp_rw [ord_localized_quotient]


include R in
omit [IsNoetherianRing R] in
theorem branchDim (q : MaximalSpectrum B) : Ring.KrullDimLE 1 (Localization.AtPrime q.asIdeal) := by
  let : Ring.DimensionLEOne R := ⟨fun h hp ↦ hp.isMaximal_of_ne_bot h⟩
  let : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral R B
  let : Ring.DimensionLEOne (Localization.AtPrime q.asIdeal) :=
    Ring.DimensionLEOne.localization _ q.asIdeal.primeCompl_le_nonZeroDivisors
  infer_instance

/-- The native order function of a local branch on the same fraction field.
The base is used only to supply the proven dimension and finiteness instances. -/
def branchOrder (q : MaximalSpectrum B) : FractionRing B →*₀ WithZero (Multiplicative ℤ) :=
  let := branchDim (R := R) q
  let : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  Ring.ordFrac (Localization.AtPrime q.asIdeal)

include R in
private theorem branchOrd_ne_top (q : MaximalSpectrum B) (b : B) (hb : b ≠ 0) :
    Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap B (Localization.AtPrime q.asIdeal) b) ≠ ⊤ := by
  let := branchDim (R := R) q
  let : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  apply Ring.ord_ne_top
  exact mem_nonZeroDivisors_of_ne_zero (by
    simpa using (FaithfulSMul.algebraMap_injective B (Localization.AtPrime q.asIdeal)).ne hb)

private theorem branchOrder_integral (q : MaximalSpectrum B) (b : B) (hb : b ≠ 0) :
    branchOrder (R := R) q (algebraMap B (FractionRing B) b) =
      (↑(Multiplicative.ofAdd ((Ring.ord (Localization.AtPrime q.asIdeal)
        (algebraMap B (Localization.AtPrime q.asIdeal) b)).toNat : ℤ)) :
        WithZero (Multiplicative ℤ)) := by
  let T := Localization.AtPrime q.asIdeal
  let : Ring.KrullDimLE 1 T := branchDim (R := R) q
  let : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have hn : algebraMap B T b ≠ 0 := by simpa using (FaithfulSMul.algebraMap_injective B T).ne hb
  change Ring.ordFrac T _ = _
  rw [IsScalarTower.algebraMap_apply B T (FractionRing B),Ring.ordFrac_eq_ord (R := T) hn]
  exact Ring.ordMonoidWithZeroHom_eq_coe T (mem_nonZeroDivisors_of_ne_zero hn)
    (ENat.natCast_toNat (branchOrd_ne_top (R := R) q b hb)).symm

private theorem norm_order_integral_product (b : B) (hb : b ≠ 0) :
    Ring.ordFrac R (Algebra.norm K (algebraMap B L b)) =
      ∏ᶠ q : MaximalSpectrum B,
        (branchOrder (R := R) q (algebraMap B (FractionRing B) b)) ^ (branchDegree (A := R) q) := by
  classical
  let : Finite (MaximalSpectrum B) := finite_maximalSpectrum (A := R)
  let := Fintype.ofFinite (MaximalSpectrum B)
  rw [norm_order_integral (K := K) b hb,finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype]
  simp_rw [branchOrder_integral (R := R) _ _ hb]
  rw [ENat.toNat_sum (s := Finset.univ) (f := fun q : MaximalSpectrum B ↦
    Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap B (Localization.AtPrime q.asIdeal) b) *
      (branchDegree (A := R) q : ℕ∞))
    (fun q _ ↦ WithTop.mul_ne_top (branchOrd_ne_top (R := R) q b hb) (ENat.natCast_ne_top _))]
  simp only [ENat.toNat_mul,ENat.toNat_natCast,Nat.cast_sum,Nat.cast_mul,ofAdd_sum]
  let o (q : MaximalSpectrum B) : ℤ :=
    (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap B (Localization.AtPrime q.asIdeal) b)).toNat
  let d (q : MaximalSpectrum B) := branchDegree (A := R) q
  calc
    _ = ∏ q, (↑(Multiplicative.ofAdd (o q * (d q : ℤ))) : WithZero (Multiplicative ℤ)) :=
      map_prod (WithZero.coeMonoidHom : Multiplicative ℤ →* WithZero (Multiplicative ℤ)) _ _
    _ = _ := Finset.prod_congr rfl fun q _ ↦ by
      change (↑(Multiplicative.ofAdd (o q * (d q : ℤ))) : WithZero (Multiplicative ℤ)) =
        (↑(Multiplicative.ofAdd (o q)) : WithZero (Multiplicative ℤ)) ^ (d q)
      rw [← WithZero.coe_pow,← ofAdd_nsmul,nsmul_eq_mul,mul_comm]

/-- The full norm/order identity for a nonzero rational function, in the
multiplicative notation of the native order. It counts every branch over the
closed point with its full residue degree, including inseparable extensions. -/
theorem norm_order (z : L) (hz : z ≠ 0) :
    Ring.ordFrac R (Algebra.norm K z) =
      ∏ᶠ q : MaximalSpectrum B, (branchOrder (R := R) q ((FractionRing.algEquiv B L).symm z)) ^
        (branchDegree (A := R) q) := by
  classical
  let : Finite (MaximalSpectrum B) := finite_maximalSpectrum (A := R)
  let := Fintype.ofFinite (MaximalSpectrum B)
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective B z
  have ha : a ≠ 0 := by rintro rfl; simp at hz
  have hb' : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b,hb⟩
  have hbL : algebraMap B L b ≠ 0 := by simpa using (FaithfulSMul.algebraMap_injective B L).ne hb'
  have hn : Algebra.norm K (algebraMap B L b) ≠ 0 :=
    (IsUnit.map (Algebra.norm K) (isUnit_iff_ne_zero.mpr hbL)).ne_zero
  have hd : Algebra.norm K (algebraMap B L a / algebraMap B L b) =
      Algebra.norm K (algebraMap B L a) / Algebra.norm K (algebraMap B L b) :=
    (eq_div_iff hn).mpr (by rw [← map_mul, div_mul_cancel₀ _ hbL])
  rw [hd,map_div₀,norm_order_integral_product (K := K) a ha,
    norm_order_integral_product (K := K) b hb',map_div₀]
  simp only [AlgEquiv.commutes,finprod_eq_prod_of_fintype,map_div₀,div_pow,Finset.prod_div_distrib]

private theorem log_finset_prod {ι : Type*} (s : Finset ι)
    (a : ι → WithZero (Multiplicative ℤ)) (h : ∀ i, a i ≠ 0) :
    WithZero.log (∏ i ∈ s, a i) = ∑ i ∈ s, WithZero.log (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,WithZero.log_mul (h i)
      (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ h j)),hs]

/-- Signed additive form, using the logarithm of the native multiplicative
order. Negative orders at poles are included. -/
theorem norm_order_additive (z : L) (hz : z ≠ 0) :
    WithZero.log (Ring.ordFrac R (Algebra.norm K z)) =
      ∑ᶠ q : MaximalSpectrum B, (branchDegree (A := R) q : ℤ) *
        WithZero.log (branchOrder (R := R) q ((FractionRing.algEquiv B L).symm z)) := by
  classical
  let : Finite (MaximalSpectrum B) := finite_maximalSpectrum (A := R)
  let := Fintype.ofFinite (MaximalSpectrum B)
  rw [norm_order (R := R) (B := B) z hz,finprod_eq_prod_of_fintype,finsum_eq_sum_of_fintype,
    log_finset_prod _ _ (fun q ↦ pow_ne_zero _ ((map_ne_zero (branchOrder (R := R) q)).mpr
      ((map_ne_zero (FractionRing.algEquiv B L).symm).mpr hz)))]
  simp only [WithZero.log_pow,nsmul_eq_mul]

end Branches

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
