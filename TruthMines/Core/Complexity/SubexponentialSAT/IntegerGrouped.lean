module

public import TruthMines.Core.Complexity.SubexponentialSAT.IntegerLocalTable
public import TruthMines.Core.Complexity.SubexponentialSAT.ExactCounting

/-! Integer implementation of the separated Taylor jets. All variable-
size polynomial arithmetic can be carried out over the integers or
after reduction modulo a prime; the rational table is cleared once. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ}
variable (F : ClauseIncidenceSystem V E I)
variable (L : IncidenceLayout F.variableOf F.clauseOf Q B α)

noncomputable local instance groupingFintypeIntegerGrouped (R : ℕ) : Fintype (GroupMeasurements α Q B R) := by
  unfold GroupMeasurements
  infer_instance

local notation "D" => localScale (α := α) (Q := Q)

/-- Scaled correction polynomial at an actual integral interpolation
node, with its constant coefficient removed. -/
noncomputable def integerCorrection (R : ℕ) (t : Fin Q) (i : I) (v : V) : Polynomial ℤ :=
  let p := integerPlacedBasis L R i v
  p.taylor ((t.val : ℤ) + 1) - C (p.eval ((t.val : ℤ) + 1))

omit [Fintype V] [Fintype E] in
theorem integerCorrection_map (R : ℕ) (t : Fin Q) (i : I) (v : V) :
    (integerCorrection F L R t i v).map (Int.castRingHom ℚ) =
      C (D R : ℚ) * correction (placedBasis L R) ((t.val : ℚ) + 1) i v := by
  unfold integerCorrection correction
  rw [Polynomial.map_sub, Polynomial.map_taylor, Polynomial.map_C]
  rw [← Polynomial.eval_map_apply]
  rw [show (Int.castRingHom ℚ) ((t.val : ℤ) + 1) = (t.val : ℚ) + 1 by simp]
  rw [integerPlacedBasis_map, Polynomial.taylor_mul, Polynomial.taylor_C,
    Polynomial.eval_mul, Polynomial.eval_C, map_mul]
  ring

/-- Local array data at a node are processed as literal integers. -/
noncomputable def integerLocalForm (R : ℕ) (t : Fin Q) (x : V → Bool) (i : I) : ℤ :=
  ∑ y ∈ univ.filter (fun y : ArrayLabel (Fin Q) α =>
    (y t).1 = L.factorSchedule (F.clauseOf i) t),
      integerLocalCoefficient R (L.label i) y t * placedBit L x (L.copy i) y

omit [Fintype V] [Fintype E] in
theorem integerLocalForm_cast (R : ℕ) (t : Fin Q) (x : V → Bool) (i : I) :
    (integerLocalForm F L R t x i : ℚ) = (D R : ℚ) * localForm L R t x i := by
  unfold integerLocalForm localForm
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [integerLocalCoefficient_cast]
  ring

noncomputable def integerGroupedShift (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) (i : I) : Polynomial ℤ :=
  C (integerLocalForm F L R t (extendGroup (fun v => L.varSchedule v t) g x) i +
    ∑ a ∈ (exceptionalModes α Q R).attach, integerExceptionalCoefficient R (L.label i) a.1 *
      ∑ h : α, (y h (L.copy i, a)).1) +
    ∑ v ∈ U, integerCorrection F L R t i v

omit [Fintype V] [Fintype E] in
theorem integerGroupedShift_map (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) (i : I) :
    (integerGroupedShift F L R t U g x y i).map (Int.castRingHom ℚ) =
      C (D R : ℚ) * groupedShiftedIncidence L R t U g x y i := by
  unfold integerGroupedShift groupedShiftedIncidence
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  simp_rw [integerCorrection_map]
  rw [mul_add, Finset.mul_sum]
  congr 1
  rw [← map_mul]
  congr 1
  change ((integerLocalForm F L R t (extendGroup (fun v => L.varSchedule v t) g x) i +
    ∑ a ∈ (exceptionalModes α Q R).attach, integerExceptionalCoefficient R (L.label i) a.1 *
      ∑ h : α, (y h (L.copy i, a)).1 : ℤ) : ℚ) = _
  push_cast
  simp_rw [integerLocalForm_cast, integerExceptionalCoefficient_cast]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  ring

noncomputable def integerGroupProduct (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) : Polynomial ℤ :=
  ∏ e ∈ univ.filter (fun e => L.factorSchedule e t = g),
    scaledClauseFactor F (D R : ℤ) (integerGroupedShift F L R t U g x y) e

/-- Number of incidences in all factors assigned to this group. -/
noncomputable def groupIncidences (t : Fin Q) (g : α) : ℕ :=
  ∑ e ∈ univ.filter (fun e => L.factorSchedule e t = g),
    (univ.filter fun i => F.clauseOf i = e).card

omit [Fintype V] in
theorem integerGroupProduct_map (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) :
    (integerGroupProduct F L R t U g x y).map (Int.castRingHom ℚ) =
      C ((D R : ℚ) ^ groupIncidences F L t g) * groupedClauseProduct L F R t U g x y := by
  unfold integerGroupProduct groupIncidences groupedClauseProduct
  rw [Polynomial.map_prod]
  simp_rw [scaledClauseFactor_map, integerGroupedShift_map]
  have he : (Int.castRingHom ℚ) ((D R : ℕ) : ℤ) = (D R : ℚ) := by simp
  rw [he]
  simp_rw [scaledClauseFactor_eq, Finset.prod_mul_distrib, map_pow, Finset.prod_pow_eq_pow_sum]

omit [Fintype V] in
theorem sum_groupIncidences (t : Fin Q) :
    ∑ g : α, groupIncidences F L t g = Fintype.card I := by
  unfold groupIncidences
  rw [sum_fiberwise]
  have hs := sum_card_fiberwise_eq_card_filter
    (univ : Finset I) (univ : Finset E) F.clauseOf
  simp at hs
  exact hs

noncomputable def integerGroupedSum (R : ℕ) (t : Fin Q) (H U : Finset V) : Polynomial ℤ :=
  ∑ y : α → GroupMeasurements α Q B R,
    ∏ g : α,
      ∑ a ∈ univ.filter (fun a => groupMeasurements L R t g a = y g ∧ groupAdmissible L t H g a),
        integerGroupProduct F L R t U g a y

theorem integerGroupedSum_map (R : ℕ) (t : Fin Q) (H U : Finset V) :
    (integerGroupedSum F L R t H U).map (Int.castRingHom ℚ) =
      C ((D R : ℚ) ^ Fintype.card I) *
      (∑ y : α → GroupMeasurements α Q B R,
        ∏ g : α,
          ∑ a ∈ univ.filter (fun a => groupMeasurements L R t g a = y g ∧
            groupAdmissible L t H g a),
            groupedClauseProduct L F R t U g a y) := by
  classical
  unfold integerGroupedSum
  rw [Polynomial.map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro y hy
  simp_rw [Polynomial.map_prod, Polynomial.map_sum, integerGroupProduct_map, ← Finset.mul_sum]
  rw [Finset.prod_mul_distrib]
  simp_rw [map_pow, Finset.prod_pow_eq_pow_sum, sum_groupIncidences]

/-- An explicit integer evaluation of the complete separated Taylor
jet. The only exponential sums are precisely those bounded in the
enumeration theorem. -/
noncomputable def integerSeparatedJet (R : ℕ) (t : Fin Q) (j : ℕ) : ℤ :=
  ∑ H ∈ (univ : Finset (Finset V)).filter (fun H => H.card ≤ j),
    ∑ U ∈ H.powerset, (-1 : ℤ) ^ (H.card - U.card) *
      (integerGroupedSum F L R t H U).coeff j

theorem integerSeparatedJet_cast (R : ℕ) (t : Fin Q) (j : ℕ) :
    (integerSeparatedJet F L R t j : ℚ) = (D R : ℚ) ^ Fintype.card I *
      separatedJet F L R t j := by
  unfold integerSeparatedJet separatedJet
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro H hH
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro U hU
  rw [← show ((integerGroupedSum F L R t H U).map (Int.castRingHom ℚ)).coeff j =
      ((integerGroupedSum F L R t H U).coeff j : ℚ) from Polynomial.coeff_map _ _,
    integerGroupedSum_map, Polynomial.coeff_C_mul]
  ring

end TruthMines.Core.Complexity.SubexponentialSAT

