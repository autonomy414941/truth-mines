-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderLatticeClassification4
public import Mathlib.GroupTheory.Index

/-! # Finite-index ideals and the actual admissible lattice family -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "R" => AdjoinRoot (monogenicLocalIntegralPoly4 P v)
local notation "e" => (monogenicLocalOrderIntoIntegers4 P v)

@[reducible] local instance localIdealAboveNormedAlgebra4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

/-- Each principal ideal of the maximal product with full support contains
a nonzero scalar ideal from the base valuation ring. -/
theorem exists_scalarIntegralProduct4_dvd (z : Z) (hz : ∀ w : W, z.val w ≠ 0) :
    ∃ b : F, ∃ hb : ‖b‖ ≤ 1, b ≠ 0 ∧ z ∣ scalarIntegralProduct4 P v b hb 1 := by
  have hπ : ‖(v.uniformizer : F)‖ < 1 := by
    rw [v.norm_eq,v.ord_uniformizer,zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ v.one_lt_step
  choose n hn using fun w : W =>
    exists_pow_lt_of_lt_one (norm_pos_iff.mpr (hz w)) hπ
  let N := Finset.univ.sup n
  let b : F := (v.uniformizer : F)^N
  have hb : ‖b‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hπ.le
  have hsmall (w : W) : ‖b‖ < ‖z.val w‖ := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) hπ.le
      (Finset.le_sup (f := n) (Finset.mem_univ w))).trans_lt (hn w)
  let y : (w : W) → w.val.Completion := fun w => algebraMap F w.val.Completion b / z.val w
  have hy : y ∈ Z := by
    intro w
    apply (w.val.mem_subring _).mpr
    intro hw
    change ‖algebraMap F w.val.Completion b / z.val w‖ ≤ 1
    rw [norm_div,norm_algebraMap']
    exact (div_le_one (norm_pos_iff.mpr (hz w))).mpr (hsmall w).le
  refine ⟨b,hb,pow_ne_zero _ v.uniformizer.ne_zero,⟨⟨y,hy⟩,?_⟩⟩
  apply Subtype.ext
  funext w
  change algebraMap F w.val.Completion b * 1 =
    z.val w * (algebraMap F w.val.Completion b / z.val w)
  rw [mul_one,mul_comm,div_mul_cancel₀ _ (hz w)]

theorem scalarIntegralProduct4_range_le_of_dvd (a b : F) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (z : Z) (hd : z * scalarIntegralProduct4 P v a ha 1 ∣ scalarIntegralProduct4 P v b hb 1) :
    (scalarIntegralProduct4 P v b hb).range ≤
      (scalarIntegralProduct4 P v a ha).range.map
        ({ toFun := fun x => z*x, map_zero' := mul_zero _,
           map_add' := fun x y => mul_add z x y } : Z →+ Z) := by
  obtain ⟨d,hd⟩ := hd
  rintro _ ⟨x,rfl⟩
  refine ⟨scalarIntegralProduct4 P v a ha (d*x),⟨d*x,rfl⟩,?_⟩
  change z * scalarIntegralProduct4 P v a ha (d*x) = scalarIntegralProduct4 P v b hb x
  rw [scalarIntegralProduct4_mul,←mul_assoc]
  have hA := scalarIntegralProduct4_mul P v a ha 1 d
  have hB := scalarIntegralProduct4_mul P v b hb 1 x
  rw [one_mul] at hA hB
  rw [hA,←mul_assoc,←hd,←hB]

/-- The actual integral stable lattices all have finite additive index,
without imposing finite index as a separate condition. -/
theorem integralLocalOrderLattice4_finiteQuotient (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP) : Finite (Z ⧸ M.carrier) := by
  obtain ⟨⟨N,k⟩,rfl⟩ := (integralLocalOrderLatticeEquiv4 P v hP).surjective M
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  let A := scalarIntegralProduct4 P v a ha
  let z := localProductValuationGenerator4 P v k
  have hz (w : W) : (z*A 1).val w ≠ 0 := by
    apply mul_ne_zero (localProductValuationGenerator4_ne_zero P v k w)
    change (algebraMap F w.val.Completion a)*1 ≠ 0
    rw [mul_one]
    exact (map_ne_zero (algebraMap F w.val.Completion)).mpr ha0
  obtain ⟨b,hb,hb0,hd⟩ := exists_scalarIntegralProduct4_dvd P v (z*A 1) hz
  let H := (scalarIntegralProduct4 P v b hb).range
  let : Finite (Z ⧸ H) := scalarIntegralProduct4_finiteQuotient P v b hb0 hb
  have hc := normalizedLocalOrderLattice4_containsConductor P v hP a ha hC N
  have hle : H ≤ (valuationMultiplyNormalized4 P v hP N k).carrier :=
    (scalarIntegralProduct4_range_le_of_dvd P v a b ha hb z hd).trans
      (AddSubgroup.map_mono hc)
  let K := (valuationMultiplyNormalized4 P v hP N k).carrier
  have hsub : H ≤ K.comap (AddMonoidHom.id Z) := hle
  exact Finite.of_surjective (QuotientAddGroup.map H K (AddMonoidHom.id Z) hsub)
    (QuotientAddGroup.map_surjective_of_surjective H K (AddMonoidHom.id Z)
      QuotientAddGroup.mk_surjective hsub)


theorem monogenicLocalOrderIntoIntegers4_injective (hP : P.Monic) :
    Function.Injective (e hP) := by
  intro x y h
  apply monogenicLocalOrderEmbed4_injective P v hP
  exact congrArg Subtype.val h

/-- A finite-index ideal of the completed order determines a full-support
integral lattice in the actual maximal product. -/
def integralLocalOrderLatticeOfIdeal4 (hP : P.Monic) (I : Ideal R)
    [Finite (R ⧸ I)] : IntegralLocalOrderLattice4 P v hP where
  carrier := I.toAddSubgroup.map (e hP).toAddMonoidHom
  stable r hr x hx := by
    obtain ⟨r',rfl⟩ := hr
    obtain ⟨x',hx',rfl⟩ := hx
    exact ⟨r'*x',I.mul_mem_left r' hx',map_mul (e hP) _ _⟩
  fullSupport w := by
    let N := Nat.card (R ⧸ I)
    have hN : 0 < N := Nat.card_pos
    have hn : (N : R) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_natCast,←nsmul_one]
      exact card_nsmul_eq_zero'
    refine ⟨e hP (N : R),⟨(N : R),hn,rfl⟩,?_⟩
    have he : ((e hP (N : R)).val w : w.val.Completion) = N := by
      rw [map_natCast]
      rfl
    rw [he]
    exact Nat.cast_ne_zero.mpr hN.ne'

/-- Preimage of an actual stable lattice in the completed order. -/
def localOrderIdealOfLattice4 (hP : P.Monic) (M : IntegralLocalOrderLattice4 P v hP) :
    Ideal R where
  carrier := (e hP) ⁻¹' (M.carrier : Set Z)
  zero_mem' := by change e hP 0 ∈ M.carrier; rw [map_zero]; exact M.carrier.zero_mem
  add_mem' := by
    intro x y hx hy
    change e hP x ∈ M.carrier at hx
    change e hP y ∈ M.carrier at hy
    change e hP (x+y) ∈ M.carrier
    rw [map_add]
    exact M.carrier.add_mem hx hy
  smul_mem' r x hx := by
    change e hP x ∈ M.carrier at hx
    change e hP (r*x) ∈ M.carrier
    rw [map_mul]
    exact M.stable (e hP r) ⟨r,rfl⟩ _ hx

theorem localOrderIdealOfLattice4_finiteQuotient (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP) :
    Finite (R ⧸ localOrderIdealOfLattice4 P v hP M) := by
  let : Finite (Z ⧸ M.carrier) := integralLocalOrderLattice4_finiteQuotient P v hP M
  let : M.carrier.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  change Finite (R ⧸ M.carrier.comap (e hP).toAddMonoidHom)
  infer_instance

theorem localOrderIdealOfLattice4_ofIdeal (hP : P.Monic)
    (I : Ideal R) [Finite (R ⧸ I)] :
    localOrderIdealOfLattice4 P v hP (integralLocalOrderLatticeOfIdeal4 P v hP I) = I := by
  ext x
  change x ∈ (I.toAddSubgroup.map (e hP).toAddMonoidHom).comap
    (e hP).toAddMonoidHom ↔ x ∈ I.toAddSubgroup
  rw [AddSubgroup.comap_map_eq_self_of_injective
    (monogenicLocalOrderIntoIntegers4_injective P v hP)]

theorem integralLocalOrderLatticeOfIdeal4_ofLattice (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP)
    (hM : M.carrier ≤ (e hP).range.toAddSubgroup) :
    letI := localOrderIdealOfLattice4_finiteQuotient P v hP M
    integralLocalOrderLatticeOfIdeal4 P v hP (localOrderIdealOfLattice4 P v hP M) = M := by
  let := localOrderIdealOfLattice4_finiteQuotient P v hP M
  apply IntegralLocalOrderLattice4.ext
  ext x
  change x ∈ (M.carrier.comap (e hP).toAddMonoidHom).map
    (e hP).toAddMonoidHom ↔ x ∈ M.carrier
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · intro hx
    obtain ⟨u,rfl⟩ := hM hx
    exact ⟨u,hx,rfl⟩

/-- Exact finite-index ideal parametrization by the actual normalized finite
lattice family and admissible nonnegative valuation tuples. -/
def localOrderIdealValuationEquiv4 (hP : P.Monic) :
    {I : Ideal R // Finite (R ⧸ I)} ≃
      {m : NormalizedLocalOrderLattice4 P v hP × (W → ℕ) //
        localValuationValid4 P v hP m.1 m.2} where
  toFun I := by
    let : Finite (R ⧸ I.val) := I.property
    let M := integralLocalOrderLatticeOfIdeal4 P v hP I.val
    let E := integralLocalOrderLatticeEquiv4 P v hP
    refine ⟨E.symm M,?_⟩
    have hm := E.apply_symm_apply M
    intro x hx
    have hmem : localProductValuationGenerator4 P v (E.symm M).2*x ∈
        (E (E.symm M)).carrier := ⟨x,hx,rfl⟩
    rw [hm] at hmem
    obtain ⟨u,hu,hEq⟩ := hmem
    exact ⟨u,hEq⟩
  invFun m :=
    let M := valuationMultiplyNormalized4 P v hP m.val.1 m.val.2
    ⟨localOrderIdealOfLattice4 P v hP M,localOrderIdealOfLattice4_finiteQuotient P v hP M⟩
  left_inv I := by
    let : Finite (R ⧸ I.val) := I.property
    apply Subtype.ext
    change localOrderIdealOfLattice4 P v hP
      ((integralLocalOrderLatticeEquiv4 P v hP)
        ((integralLocalOrderLatticeEquiv4 P v hP).symm
          (integralLocalOrderLatticeOfIdeal4 P v hP I.val))) = I.val
    rw [Equiv.apply_symm_apply,localOrderIdealOfLattice4_ofIdeal]
  right_inv m := by
    let M := valuationMultiplyNormalized4 P v hP m.val.1 m.val.2
    let : Finite (R ⧸ localOrderIdealOfLattice4 P v hP M) :=
      localOrderIdealOfLattice4_finiteQuotient P v hP M
    have hM : M.carrier ≤ (e hP).range.toAddSubgroup := by
      rintro _ ⟨x,hx,rfl⟩
      exact m.property x hx
    apply Subtype.ext
    change (integralLocalOrderLatticeEquiv4 P v hP).symm
      (integralLocalOrderLatticeOfIdeal4 P v hP (localOrderIdealOfLattice4 P v hP M)) = m.val
    rw [integralLocalOrderLatticeOfIdeal4_ofLattice P v hP M hM]
    exact (integralLocalOrderLatticeEquiv4 P v hP).symm_apply_apply m.val

/-- Index accounting in the actual product order. -/
theorem localOrderIdealOfLattice4_card_mul_index (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP)
    (hM : M.carrier ≤ (e hP).range.toAddSubgroup) :
    Nat.card (R ⧸ localOrderIdealOfLattice4 P v hP M) *
        (e hP).range.toAddSubgroup.index = M.carrier.index := by
  change (M.carrier.comap (e hP).toAddMonoidHom).index *
        (e hP).range.toAddSubgroup.index = M.carrier.index
  rw [AddSubgroup.index_comap]
  exact AddSubgroup.relIndex_mul_index hM

/-- Multiplication by the valuation generator identifies the relevant
relative index with the actual normalized lattice index. -/
theorem valuationMultiplyNormalized4_index (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ) :
    (valuationMultiplyNormalized4 P v hP M k).carrier.index =
      M.carrier.index * (valuationGeneratorMul4 P v k).toAddMonoidHom.range.index := by
  let f := (valuationGeneratorMul4 P v k).toAddMonoidHom
  change (M.carrier.map f).index = M.carrier.index * f.range.index
  have hf : Function.Injective f := valuationGeneratorMul4_injective P v k
  rw [AddSubgroup.index_map,(AddMonoidHom.ker_eq_bot_iff f).mpr hf,sup_bot_eq]

end Local

end TruthMines.Results.GL4BeyondEndoscopy
