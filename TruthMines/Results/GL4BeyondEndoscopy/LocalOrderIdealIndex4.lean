-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderIdealClassification4
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import Mathlib.GroupTheory.PGroup

/-! # Local index contribution of the actual uniformizer valuations -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial BigOperators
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

local instance localProductDVRIndex4 (w : W) : IsDiscreteValuationRing w.val.subring := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  change IsDiscreteValuationRing (integers (Place.fin z.val).Completion)
  infer_instance

local notation "q" => v.asIdeal.absNorm

/-- The true relative inertia degree of the corresponding prime. -/
def localProductInertiaDegree4 (w : W) : ℕ :=
  ((FinPlace.aboveEquiv (algebraMap ℚ E₀) v).symm w).val.relF (algebraMap ℚ E₀)

theorem localProductInertiaDegree4_pos (w : W) :
    0 < localProductInertiaDegree4 P v w :=
  FinPlace.relF_pos _ _

theorem localProductResidueCard_eq4 (w : W) :
    Nat.card (IsLocalRing.ResidueField w.val.subring) =
      q ^ localProductInertiaDegree4 P v w := by
  obtain ⟨u,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  unfold localProductInertiaDegree4
  rw [Equiv.symm_apply_apply]
  change Nat.card (res u.val.place.Completion) = q ^ u.val.relF (algebraMap ℚ E₀)
  rw [u.val.card_res]
  exact FinPlace.absNorm_relF (i := algebraMap ℚ E₀) (v := v) (w := u.val) u.property

/-- The length of a genuine component DVR quotient at a prescribed
uniformizer power gives the exact prime-power index. -/
theorem localProductComponent_quotient_card4 (w : W) (n : ℕ) :
    Nat.card (w.val.subring ⧸ Ideal.span {(localProductUniformizer4 P v w)^n}) =
      q^(localProductInertiaDegree4 P v w*n) := by
  let D := w.val.subring
  let π := localProductUniformizer4 P v w
  let m := IsLocalRing.maximalIdeal D
  have hπ := localProductUniformizer4_irreducible P v w
  have hmax : m = Ideal.span {π} := hπ.maximalIdeal_eq
  have hm : m ≠ ⊥ := by
    rw [hmax]
    exact Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero
  have hpow : Ideal.span {π^n} = m^n := by
    rw [hmax,Ideal.span_singleton_pow]
  rw [hpow]
  change Submodule.cardQuot (m^n) = _
  rw [cardQuot_pow_of_prime hm,Submodule.cardQuot_apply]
  change (Nat.card (IsLocalRing.ResidueField D))^n = _
  rw [localProductResidueCard_eq4, pow_mul]

/-- Quotient by multiplication by a true uniformizer tuple is the product
of the component DVR quotients. The norm exponents are the actual
inertia degrees, not auxiliary weight parameters. -/
theorem valuationGeneratorMul4_range_index (k : W → ℕ) :
    (valuationGeneratorMul4 P v k).toAddMonoidHom.range.index =
      q ^ (∑ w : W, localProductInertiaDegree4 P v w * k w) := by
  let e := localProductIntegerEquiv4 P v
  let I (w : W) : Ideal w.val.subring := Ideal.span {(localProductUniformizer4 P v w)^k w}
  let f : Z →+ ((w : W) → w.val.subring ⧸ I w) :=
    { toFun := fun x w => Ideal.Quotient.mk (I w) (e x w)
      map_zero' := funext fun w => by simp
      map_add' x y := funext fun w => by simp }
  have hsur : Function.Surjective f := by
    intro y
    choose x hx using fun w : W => Ideal.Quotient.mk_surjective (y w)
    refine ⟨e.symm x,?_⟩
    funext w
    change Ideal.Quotient.mk (I w) (e (e.symm x) w) = y w
    rw [e.apply_symm_apply]
    exact hx w
  let L := (valuationGeneratorMul4 P v k).toAddMonoidHom
  have hker : f.ker = L.range := by
    ext x
    change f x = 0 ↔ x ∈ L.range
    constructor
    · intro hx
      have hm (w : W) : e x w ∈ I w := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        exact congrFun hx w
      choose a ha using fun w : W => Ideal.mem_span_singleton'.mp (hm w)
      refine ⟨e.symm a,?_⟩
      apply e.injective
      change e (localProductValuationGenerator4 P v k * e.symm a) = e x
      rw [map_mul,e.apply_symm_apply]
      funext w
      change (localProductUniformizer4 P v w)^k w * a w = e x w
      rw [mul_comm]
      exact ha w
    · rintro ⟨a,rfl⟩
      funext w
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change e (localProductValuationGenerator4 P v k * a) w ∈ I w
      rw [map_mul]
      apply Ideal.mem_span_singleton'.mpr
      exact ⟨e a w,mul_comm _ _⟩
  calc
    L.range.index = Nat.card (Z ⧸ f.ker) := by rw [hker]; rfl
    _ = Nat.card ((w : W) → w.val.subring ⧸ I w) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsur).toEquiv
    _ = ∏ w : W, q^(localProductInertiaDegree4 P v w*k w) := by
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl
      intro w _
      exact localProductComponent_quotient_card4 P v w (k w)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _


theorem rationalLocalAbsNorm_prime4 : Nat.Prime q := by
  rw [v.absNorm_of_rank_one (by simp)]
  exact v.resPrime.property

@[reducible] local instance localIndexAboveNormedAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

@[reducible] local instance localIndexProductAlgebra4 :
    Algebra F (monogenicLocalProduct4 P v) :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

/-- Each subgroup containing a genuine scalar ideal has index a power
of the base prime. The integer power annihilating the quotient is
derived from the scalar conductor by the local absolute value. -/
theorem localOrderIndex_primePower_of_conductor4 (H : AddSubgroup Z)
    (a : F) (ha0 : a ≠ 0) (ha : ‖a‖ ≤ 1)
    (hle : (scalarIntegralProduct4 P v a ha).range ≤ H) :
    ∃ n : ℕ, H.index = q^n := by
  have hqeq : q = v.resPrime.val := v.absNorm_of_rank_one (by simp)
  let : Fact (Nat.Prime q) := ⟨rationalLocalAbsNorm_prime4 v⟩
  have hq : ‖(q : F)‖ < 1 := by
    have he : ‖(q : F)‖ = v.abv (q : ℚ) := by
      rw [←map_natCast (algebraMap ℚ F)]
      exact (Place.fin v).norm_algebraMap _
    rw [he]
    rw [←map_natCast (algebraMap (NumberField.RingOfIntegers ℚ) ℚ),
      v.abv_lt_one_iff,v.natCast_mem,hqeq]
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha0) hq
  let b : F := (q : F)^N / a
  have hb : ‖b‖ ≤ 1 := by
    change ‖(q : F)^N/a‖ ≤ 1
    rw [norm_div,norm_pow]
    exact (div_le_one (norm_pos_iff.mpr ha0)).mpr hN.le
  have hkill (x : Z) : (q^N) • x ∈ H := by
    apply hle
    refine ⟨scalarIntegralProduct4 P v b hb x,?_⟩
    apply Subtype.ext
    change a • (b • x.val) = (q^N) • x.val
    rw [smul_smul]
    have he : a*b = (q : F)^N := by
      dsimp only [b]
      rw [mul_comm,div_mul_cancel₀ _ ha0]
    rw [he,←Nat.cast_pow,Nat.cast_smul_eq_nsmul]
  let : Finite (Z ⧸ (scalarIntegralProduct4 P v a ha).range) :=
    scalarIntegralProduct4_finiteQuotient P v a ha0 ha
  let : (scalarIntegralProduct4 P v a ha).range.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  let : H.FiniteIndex := AddSubgroup.finiteIndex_of_le hle
  have hG : IsPGroup q (Multiplicative (Z ⧸ H)) := by
    intro g
    refine ⟨N,?_⟩
    change (q^N) • g.toAdd = 0
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective g.toAdd
    change (QuotientAddGroup.mk' H) x = g.toAdd at hx
    rw [←hx,←map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hkill x)
  have ht : ∃ n, Nat.card (Multiplicative (Z ⧸ H)) = q^n := IsPGroup.iff_card.mp hG
  exact ht

theorem normalizedLocalOrderLattice4_index_primePower (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) : ∃ n : ℕ, M.carrier.index = q^n := by
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  exact localOrderIndex_primePower_of_conductor4 P v _ a ha0 ha
    (normalizedLocalOrderLattice4_containsConductor P v hP a ha hC M)

theorem monogenicLocalOrder4_index_primePower (hP : P.Monic) :
    ∃ n : ℕ, (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup.index = q^n := by
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  apply localOrderIndex_primePower_of_conductor4 P v _ a ha0 ha
  rintro y ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := hC x.val x.property
  exact ⟨u,Subtype.ext hu⟩

/-- The additive colength of an actual normalized lattice over the
base DVR, specified by its exact finite index. -/
def normalizedLocalOrderColength4 (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) : ℕ :=
  Classical.choose (normalizedLocalOrderLattice4_index_primePower P v hP M)

theorem normalizedLocalOrderColength4_spec (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) :
    M.carrier.index = q^normalizedLocalOrderColength4 P v hP M :=
  Classical.choose_spec (normalizedLocalOrderLattice4_index_primePower P v hP M)

/-- The colength of the actual monogenic order in the integer product. -/
def monogenicLocalOrderColength4 (hP : P.Monic) : ℕ :=
  Classical.choose (monogenicLocalOrder4_index_primePower P v hP)

theorem monogenicLocalOrderColength4_spec (hP : P.Monic) :
    (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup.index =
      q^monogenicLocalOrderColength4 P v hP :=
  Classical.choose_spec (monogenicLocalOrder4_index_primePower P v hP)

/-- The genuine ideal index for an admissible valuation tuple, including
the exact colength subtraction of the completed order from its
normalization. -/
theorem localOrderIdealValuation_card4 (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ)
    (hk : localValuationValid4 P v hP M k) :
    let d := normalizedLocalOrderColength4 P v hP M +
      ∑ w : W, localProductInertiaDegree4 P v w * k w
    let δ := monogenicLocalOrderColength4 P v hP
    δ ≤ d ∧ Nat.card
      (AdjoinRoot (monogenicLocalIntegralPoly4 P v) ⧸
        localOrderIdealOfLattice4 P v hP (valuationMultiplyNormalized4 P v hP M k)) =
      q^(d-δ) := by
  let d := normalizedLocalOrderColength4 P v hP M +
      ∑ w : W, localProductInertiaDegree4 P v w * k w
  let δ := monogenicLocalOrderColength4 P v hP
  let L := valuationMultiplyNormalized4 P v hP M k
  let n := Nat.card (AdjoinRoot (monogenicLocalIntegralPoly4 P v) ⧸
      localOrderIdealOfLattice4 P v hP L)
  have hL : L.carrier ≤ (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup := by
    rintro _ ⟨x,hx,rfl⟩
    exact hk x hx
  have he := localOrderIdealOfLattice4_card_mul_index P v hP L hL
  rw [monogenicLocalOrderColength4_spec,valuationMultiplyNormalized4_index,
      normalizedLocalOrderColength4_spec,valuationGeneratorMul4_range_index,←pow_add] at he
  change n*q^δ = q^d at he
  have hq := rationalLocalAbsNorm_prime4 v
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := Nat.eq_zero_of_le_zero h
    rw [hz,zero_mul] at he
    exact (pow_ne_zero _ hq.ne_zero) he.symm
  have hle : δ ≤ d := by
    apply (pow_le_pow_iff_right₀ hq.one_lt).mp
    rw [←he]
    exact Nat.le_mul_of_pos_left _ hn
  have hmult : q^(d-δ)*q^δ = q^d := by
    rw [←pow_add,Nat.sub_add_cancel hle]
  exact ⟨hle,Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos _) (he.trans hmult.symm)⟩

end Local

end TruthMines.Results.GL4BeyondEndoscopy
