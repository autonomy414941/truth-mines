-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalLatticeShellShift4

/-! # The local Yun functional equation

The finite conductor shell of the dual is averaged over all genuine
normalized integral stable lattices. Normalizing the dual gives the
involution and exact length identity needed for the polynomial
functional equation. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "q" => v.asIdeal.absNorm
attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)
local notation "U" => (localConductorUnitGroup4 P v hP)
local notation "L" => (NormalizedLocalOrderLattice4 P v hP)
local notation "ℓ" => normalizedLocalOrderColength4 P v hP
local notation "δ" => monogenicLocalOrderColength4 P v hP
local notation "ϕ" => localConductorQuotientMap4 P v hP
local notation "D" => localConductorLatticeDual4 P v hP
local notation "S" => localConductorShellPolynomial4 P v hP

local instance : Fintype L := by
  let : Finite L := normalizedLocalOrderLattice4_finite P v hP
  exact Fintype.ofFinite _

local instance : Fintype U := by
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Finite Gˣ := Finite.of_injective Units.val Units.val_injective
  let : Finite U := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

private theorem unitMeanDual_sum4 (M : L) (t : T) :
    (localConductorUnitMean4 P v hP ((D M.carrier).map ϕ) t : ℂ) =
      (∑ u : U, if localValuationValid4 P v hP
        (localNormalizedUnitAction4 P v hP (localConductorUnitRep4 P v hP u) M)
        (fun w => (t w).val) then (1 : ℂ) else 0) / Fintype.card U := by
  let p : U → Prop := fun u => localValuationValid4 P v hP
        (localNormalizedUnitAction4 P v hP (localConductorUnitRep4 P v hP u) M)
        (fun w => (t w).val)
  have hc : Nat.card {u : U // (u.val : G)*Ideal.Quotient.mk C₀
      (localConductorBoxGenerator4 P v hP t) ∈ (D M.carrier).map ϕ} =
      Nat.card {u : U // p u} :=
    Nat.card_congr (Equiv.subtypeEquivRight (localConductorUnitDualIndicator4 P v hP M t))
  unfold localConductorUnitMean4
  rw [hc]
  push_cast
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  change (Fintype.card {u : U // p u} : ℂ) / Fintype.card U =
    (∑ u : U, if p u then (1 : ℂ) else 0) / Fintype.card U
  congr 1
  simp [Fintype.card_subtype]

/-- Averaging actual dual membership preserves the full admissible
lattice sum, because multiplication by a unit is a permutation
preserving colength. -/
private theorem unitMeanDual_weightedSum4 (t : T) (X : ℂ) :
    (∑ M : L, X^ℓ M * (localConductorUnitMean4 P v hP ((D M.carrier).map ϕ) t : ℂ)) =
      ∑ M : L, X^ℓ M * (if localValuationValid4 P v hP M (fun w => (t w).val) then 1 else 0) := by
  let f : L → ℂ := fun M => X^ℓ M *
    (if localValuationValid4 P v hP M (fun w => (t w).val) then 1 else 0)
  have hperm (u : U) : (∑ M : L, X^ℓ M *
      (if localValuationValid4 P v hP
        (localNormalizedUnitAction4 P v hP (localConductorUnitRep4 P v hP u) M)
        (fun w => (t w).val) then (1 : ℂ) else 0)) = ∑ M : L, f M := by
    apply Fintype.sum_equiv (localNormalizedUnitEquiv4 P v hP (localConductorUnitRep4 P v hP u))
    intro M
    dsimp [f,localNormalizedUnitEquiv4]
    rw [localNormalizedUnitAction4_colength]
  simp_rw [unitMeanDual_sum4 P v hP, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hperm]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn : (Fintype.card U : ℂ)≠0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm, mul_div_cancel_right₀ _ hn]

private theorem eval_truncatedShell4 (t : T) (X : ℂ) :
    X^(∑ w : W, localProductInertiaDegree4 P v w*(t w).val) *
      (∏ w : W, localTruncatedTailFactor4 P v hP w (t w)).eval X =
      ∏ w : W, conductorShellWeight4 (X^localProductInertiaDegree4 P v w) (t w) := by
  rw [Polynomial.eval_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  have he : (localTruncatedTailFactor4 P v hP w (t w)).eval X =
      if (t w).val<d w then 1-X^localProductInertiaDegree4 P v w else 1 := by
    change Polynomial.eval X (if (t w).val<d w then (1:ℂ[X])-
      Polynomial.X^localProductInertiaDegree4 P v w else 1) = _
    by_cases h : (t w).val<d w <;> simp [h]
  rw [he,conductorShellWeight4,pow_mul]

/-- The genuine polynomial numerator, written as a sum of dual lattice
shell polynomials. No choice of unit representative enters the result. -/
theorem localOrderShiftedEulerNumerator4_shells (X : ℂ) :
    (localOrderShiftedEulerNumerator4 P v hP).eval X =
      ∑ M : L, X^ℓ M * S ((D M.carrier).map ϕ) X := by
  let g : T → ℂ := fun t => ∏ w : W, conductorShellWeight4 (X^localProductInertiaDegree4 P v w) (t w)
  have he (M : L) (t : T) :
      (if localValuationValid4 P v hP M (fun w => (t w).val) then
        Polynomial.X^(localTruncatedTupleWeight4 P v hP M t) *
          ∏ w : W, localTruncatedTailFactor4 P v hP w (t w) else 0).eval X =
      (X^ℓ M * (if localValuationValid4 P v hP M (fun w => (t w).val) then 1 else 0)) * g t := by
    split_ifs
    · rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,mul_one]
      change X^(ℓ M + ∑ w : W,localProductInertiaDegree4 P v w*(t w).val) * _ = _
      rw [pow_add,mul_assoc,eval_truncatedShell4 P v hP t X]
    · simp
  unfold localOrderShiftedEulerNumerator4 localConductorShellPolynomial4
  simp only [Polynomial.eval_finsetSum]
  change (∑ M : L, ∑ t : T, _) = _
  simp_rw [he]
  simp_rw [Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ M : L, X^ℓ M * ((if localValuationValid4 P v hP M
    (fun w => (t w).val) then 1 else 0) * g t)) =
    ∑ M : L, X^ℓ M * ((localConductorUnitMean4 P v hP ((D M.carrier).map ϕ) t : ℂ)*g t)
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,←Finset.sum_mul,unitMeanDual_weightedSum4 P v hP]

private theorem normalizedDualShiftLe4 (M : L) :
    ∀ w, (localNormalizedDual4 P v hP M).2 w≤d w := by
  let N := (localNormalizedDual4 P v hP M).1
  let j := (localNormalizedDual4 P v hP M).2
  let A := valuationGeneratorMul4 P v j
  have he : N.carrier.map A.toAddMonoidHom=D M.carrier :=
    congrArg IntegralLocalOrderLattice4.carrier (localNormalizedDual4_spec P v hP M)
  have hj : C₀ ≤ Ideal.span {localProductValuationGenerator4 P v j} := by
    intro x hx
    have hm := localConductorLatticeDual4_containsConductor P v hP M.carrier hx
    rw [← he] at hm
    obtain ⟨y,hy,hy'⟩ := hm
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨y,by change localProductValuationGenerator4 P v j*y=x at hy'; rw [mul_comm]; exact hy'⟩
  rw [localConductorValuations4_spec] at hj
  exact (localValuationIdeal4_le_iff P v j d).mp hj

private def normalizedDualEquiv4 : L ≃ L where
  toFun M := (localNormalizedDual4 P v hP M).1
  invFun M := (localNormalizedDual4 P v hP M).1
  left_inv M := congrArg Prod.fst (localNormalizedDual4_involutive P v hP M)
  right_inv M := congrArg Prod.fst (localNormalizedDual4_involutive P v hP M)

private theorem shiftedDualShell4 (M : L) (X : ℂ) :
    S ((D (localNormalizedDual4 P v hP M).1.carrier).map ϕ) X =
      X^(∑ w : W, localProductInertiaDegree4 P v w*(localNormalizedDual4 P v hP M).2 w) *
        S (M.carrier.map ϕ) X := by
  let N := (localNormalizedDual4 P v hP M).1
  let j := (localNormalizedDual4 P v hP M).2
  let A := valuationGeneratorMul4 P v j
  have he : D N.carrier = M.carrier.map A.toAddMonoidHom :=
    congrArg IntegralLocalOrderLattice4.carrier (localNormalizedDual4_reciprocal P v hP M)
  change S ((D N.carrier).map ϕ) X = _
  rw [he]
  exact localConductorShellPolynomial4_shift P v hP M.carrier j
    (normalizedLocalOrderLattice4_containsExactConductor P v hP M)
    (normalizedDualShiftLe4 P v hP M)
    (he ▸ localConductorLatticeDual4_containsConductor P v hP N.carrier) X

/-- The shifted numerator's self reciprocity, before removing the
ordinary order-colength shift. -/
theorem localOrderShiftedEulerNumerator4_functional (X : ℂ) (hX : X≠0) :
    (localOrderShiftedEulerNumerator4 P v hP).eval X =
      (q : ℂ)^(2*δ) * X^(4*δ) *
        (localOrderShiftedEulerNumerator4 P v hP).eval ((q*X)⁻¹) := by
  let e := normalizedDualEquiv4 P v hP
  let Y := ((q:ℂ)*X)⁻¹
  have hq : (q : ℂ)≠0 := Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  have hY : Y≠0 := inv_ne_zero (mul_ne_zero hq hX)
  have hYY : ((q:ℂ)*Y)⁻¹=X := by
    dsimp [Y]
    field_simp
  rw [localOrderShiftedEulerNumerator4_shells,localOrderShiftedEulerNumerator4_shells,Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro N
  let M := e N
  have hNM : e M=N := e.left_inv N
  change X^ℓ N * S ((D N.carrier).map ϕ) X =
    (q : ℂ)^(2*δ)*X^(4*δ)*(Y^ℓ M * S ((D M.carrier).map ϕ) Y)
  have hsub : (D M.carrier).map ϕ = localConductorAnnihilator4 P v hP (M.carrier.map ϕ) :=
    localConductorLatticeDual4_map P v hP M.carrier
  rw [hsub,localConductorShellPolynomial4_dual P v hP M Y hY,hYY]
  have hshift := shiftedDualShell4 P v hP M X
  change S ((D (e M).carrier).map ϕ) X = _ at hshift
  rw [hNM] at hshift
  rw [hshift,←mul_assoc,←pow_add]
  have hLen := localNormalizedDual4_colengthSum P v hP M
  change ℓ M + ℓ (e M) + (∑ w : W, localProductInertiaDegree4 P v w*
      (localNormalizedDual4 P v hP M).2 w) = 2*δ at hLen
  rw [hNM,add_assoc] at hLen
  let n := ℓ M
  let m := ℓ N + ∑ w : W,localProductInertiaDegree4 P v w*(localNormalizedDual4 P v hP M).2 w
  change X^m * S (M.carrier.map ϕ) X = _
  have heq : 4*δ = (2*δ)+n+m := by dsimp [m,n]; omega
  dsimp [Y]
  rw [heq,pow_add,pow_add]
  simp only [inv_pow,mul_pow]
  field_simp
  ring

/-- Yun's local polynomial functional equation for the actual
monogenic order. Every parameter is determined by the local order. -/
theorem localOrderEulerNumerator4_functional (X : ℂ) (hX : X≠0) :
    (localOrderEulerNumerator4 P v hP).eval X =
      (q : ℂ)^δ * X^(2*δ) *
        (localOrderEulerNumerator4 P v hP).eval ((q*X)⁻¹) := by
  have h := localOrderShiftedEulerNumerator4_functional P v hP X hX
  simp_rw [localOrderShiftedEulerNumerator4_eq,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at h
  apply (mul_left_cancel₀ (pow_ne_zero δ hX))
  rw [h]
  have hq : (q : ℂ)≠0 := Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  simp only [show 2*δ=δ+δ by omega,show 4*δ=δ+δ+δ+δ by omega, pow_add,inv_pow,mul_pow]
  field_simp

end Local
end TruthMines.Results.GL4BeyondEndoscopy
