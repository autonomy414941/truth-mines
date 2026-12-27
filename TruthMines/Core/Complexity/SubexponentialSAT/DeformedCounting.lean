module

public import TruthMines.Core.Complexity.SubexponentialSAT.Counting
public import TruthMines.Core.Complexity.SubexponentialSAT.Placement
public import TruthMines.Core.Complexity.SubexponentialSAT.GroupedSum
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Prod

/-! Connect the actual clause incidence system to its balanced array
layout. The Taylor recovery uses precisely the integer group measurements
constructed from the original shared variables. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ} {var : I → V} {factor : I → E}
variable (L : IncidenceLayout var factor Q B α)

/-- Coefficients of a placed linear form, in the basis of the actual
original variables. -/
noncomputable def placedBasis (R : ℕ) (i : I) (v : V) : Polynomial ℚ :=
  placedForm L R (fun w => if w = v then 1 else 0) i

omit [Fintype E] [Fintype α] in
private lemma placedValue_eq_basis_sum (x : V → ℚ) (b : Fin B) (a : ArrayLabel (Fin Q) α) :
    placedValue L x b a = ∑ v : V, x v * placedValue L (fun w => if w = v then 1 else 0) b a := by
  classical
  unfold placedValue
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  rw [Finset.sum_eq_single (var i)]
  · simp
  · intro v hv hne
    simp [Ne.symm hne]
  · simp

omit [Fintype E] in
theorem placedForm_eq_basis_sum (R : ℕ) (x : V → ℚ) (i : I) :
    placedForm L R x i = ∑ v : V, C (x v) * placedBasis L R i v := by
  classical
  unfold placedForm placedBasis
  simp_rw [placedValue_eq_basis_sum L x, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  unfold placedForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

omit [Fintype E] in
theorem affineForm_placedBasis (R : ℕ) (x : V → Bool) (i : I) :
    affineForm (placedBasis L R) x i = placedForm L R (fun v => bitValue (x v)) i := by
  rw [placedForm_eq_basis_sum]
  apply Finset.sum_congr rfl
  intro v hv
  cases x v <;> simp [bitValue]

omit [Fintype V] [Fintype E] in
theorem placedBasis_eval_zero (R : ℕ) (i : I) (v : V) :
    (placedBasis L R i v).eval 0 = if v = var i then 1 else 0 := by
  simp [placedBasis, placedForm_eval_zero, eq_comm]

omit [Fintype V] [Fintype E] in
theorem placedBasis_natDegree (R : ℕ) (i : I) (v : V) :
    (placedBasis L R i v).natDegree ≤ 2 * R :=
  placedForm_natDegree L R _ i

/-- The finite set of all possible values of an integer measurement. -/
abbrev MeasurementValue (D : ℕ) := ↥(Finset.Icc (-(D : ℤ)) (D : ℤ))

lemma measurementValue_card (D : ℕ) : Fintype.card (MeasurementValue D) = 2 * D + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- All the measurement values belonging to one variable group. -/
abbrev GroupMeasurements (α : Type) [Fintype α] [LinearOrder α] (Q B R : ℕ) :=
  (Fin B × ↥(exceptionalModes α Q R)) →
    MeasurementValue (Fintype.card (ArrayLabel (Fin Q) α))

noncomputable local instance groupMeasurementsFintype (α : Type) [Fintype α] [LinearOrder α]
    (Q B R : ℕ) : Fintype (GroupMeasurements α Q B R) := by
  unfold GroupMeasurements
  infer_instance

/-- A genuine measurement value represented in its finite integer range. -/
noncomputable def groupMeasurements (R : ℕ) (t : Fin Q)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool) :
    GroupMeasurements α Q B R := fun p =>
  ⟨groupMeasurement L t (extendGroup (fun v => L.varSchedule v t) g x) p.1 p.2.1 g,
    by
      rw [mem_Icc]
      exact abs_le.mp (groupMeasurement_abs_le L t _ _ _ _)⟩

/-- Exact size of the finite measurement tuple space; every individual
measurement includes the dummy zero array positions without increasing
the range. -/
theorem card_all_groupMeasurements (R : ℕ) :
    Fintype.card (α → GroupMeasurements α Q B R) =
      (2 * Fintype.card (ArrayLabel (Fin Q) α) + 1) ^
        (B * (exceptionalModes α Q R).card * Fintype.card α) := by
  classical
  simp [GroupMeasurements, Fintype.card_prod, pow_mul]
  congr 3
  simp only [← Nat.cast_mul, ← Nat.cast_pow]
  omega

variable (F : ClauseIncidenceSystem V E I)
variable (hffactor : F.clauseOf = factor)

/-- Replace the base value of an incidence by its own local group
calculation and the formally supplied tuple of all measurements. -/
noncomputable def groupedShiftedIncidence (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) (i : I) : Polynomial ℚ :=
  C (localForm L R t (extendGroup (fun v => L.varSchedule v t) g x) i +
      ∑ a ∈ (exceptionalModes α Q R).attach, exceptionalCoeff R (L.label i) a.1 *
        ∑ h : α, ((y h (L.copy i, a)).1 : ℚ)) +
    ∑ v ∈ U, correction (placedBasis L R) ((t.val : ℚ) + 1) i v

/-- Product of the actual clauses assigned to this group, using fixed
measurement values and the independent Taylor-mask corrections. -/
noncomputable def groupedClauseProduct (R : ℕ) (t : Fin Q) (U : Finset V)
    (g : α) (x : GroupVariables (fun v => L.varSchedule v t) g → Bool)
    (y : α → GroupMeasurements α Q B R) : Polynomial ℚ :=
  ∏ e ∈ univ.filter (fun e => L.factorSchedule e t = g),
    clauseFactor F (groupedShiftedIncidence L R t U g x y) e

omit [Fintype V] [Fintype E] in
private theorem clauseFactor_congr {u v : I → Polynomial ℚ} (e : E)
    (h : ∀ i, F.clauseOf i = e → u i = v i) :
    clauseFactor F u e = clauseFactor F v e := by
  unfold clauseFactor
  split
  · rfl
  · congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [h i (mem_filter.mp hi).2]

omit [Fintype V] [Fintype E] in
lemma groupMeasurements_actual (R : ℕ) (t : Fin Q) (g : α) (x : V → Bool)
    (p : Fin B × ↥(exceptionalModes α Q R)) :
    (groupMeasurements L R t g (assignmentByGroup (fun v => L.varSchedule v t) x g) p).1 =
      groupMeasurement L t x p.1 p.2.1 g := by
  unfold groupMeasurements
  apply groupMeasurement_congr
  intro v hv
  exact extendGroup_eq _ _ _ _ hv

omit [Fintype E] in
theorem groupedShiftedIncidence_actual (R : ℕ) (t : Fin Q) (U : Finset V)
    (x : V → Bool) (i : I) :
    groupedShiftedIncidence L R t U (L.factorSchedule (factor i) t)
      (assignmentByGroup (fun v => L.varSchedule v t) x _)
      (fun g => groupMeasurements L R t g (assignmentByGroup (fun v => L.varSchedule v t) x g))
      i =
      shiftedIncidence (placedBasis L R) ((t.val : ℚ) + 1) x i U := by
  unfold groupedShiftedIncidence shiftedIncidence
  rw [affineForm_placedBasis, placedForm_eval_node]
  rw [localForm_congr L R t _ x i (fun v hv => extendGroup_eq _ _ _ _ hv)]
  simp_rw [groupMeasurements_actual]
  rw [Finset.sum_attach (exceptionalModes α Q R)
    (fun a => exceptionalCoeff R (L.label i) a * ∑ h : α, (groupMeasurement L t x (L.copy i) a h : ℚ))]

include hffactor in
private theorem groupedClauseProducts_actual (R : ℕ) (t : Fin Q) (U : Finset V)
    (x : V → Bool) :
    (∏ g : α, groupedClauseProduct L F R t U g
      (assignmentByGroup (fun v => L.varSchedule v t) x g)
      (fun h => groupMeasurements L R t h (assignmentByGroup (fun v => L.varSchedule v t) x h))) =
      shiftedProduct F (placedBasis L R) ((t.val : ℚ) + 1) x U := by
  classical
  unfold groupedClauseProduct shiftedProduct clauseProduct
  rw [← Finset.prod_fiberwise univ (fun e : E => L.factorSchedule e t)
    (fun e => clauseFactor F (fun i => shiftedIncidence (placedBasis L R) ((t.val : ℚ) + 1) x i U) e)]
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro e he
  apply clauseFactor_congr F e
  intro i hi
  have hs : L.factorSchedule (factor i) t = g := by
    have hfi : factor i = e := (congrFun hffactor i).symm.trans hi
    rw [hfi]
    exact (mem_filter.mp he).2
  rw [← hs]
  exact groupedShiftedIncidence_actual L R t U x i

/-- Fixed-bit constraints are retained on each group assignment, exactly
as required by the support-Möbius coefficient recovery. -/
def groupAdmissible (t : Fin Q) (H : Finset V) (g : α)
    (x : GroupVariables (fun v => L.varSchedule v t) g → Bool) : Prop :=
  ∀ v, v.1 ∈ H → x v = true

omit [Fintype E] [Fintype I] [Fintype α] [LinearOrder α] in
private theorem groupAdmissible_iff (t : Fin Q) (H : Finset V) (x : V → Bool) :
    (∀ g, groupAdmissible L t H g (assignmentByGroup (fun v => L.varSchedule v t) x g)) ↔
      H ⊆ activeSupport x := by
  unfold groupAdmissible
  constructor
  · intro h v hv
    have hx := h (L.varSchedule v t) ⟨v, rfl⟩ hv
    simpa [activeSupport, assignmentByGroup] using hx
  · intro h g v hv
    have hx := h hv
    simpa [activeSupport, assignmentByGroup] using hx

include hffactor in
/-- Complete separation of the true Taylor summation into group-local
assignment sums indexed by the bounded integer measurements. -/
theorem shiftedProduct_grouped_sum (R : ℕ) (t : Fin Q) (H U : Finset V) :
    (∑ x ∈ (univ : Finset (V → Bool)).filter (fun x => H ⊆ activeSupport x),
      shiftedProduct F (placedBasis L R) ((t.val : ℚ) + 1) x U) =
      ∑ y : α → GroupMeasurements α Q B R,
        ∏ g : α,
          ∑ a ∈ univ.filter (fun a => groupMeasurements L R t g a = y g ∧
            groupAdmissible L t H g a),
            groupedClauseProduct L F R t U g a y := by
  classical
  rw [Finset.sum_filter]
  have hg := grouped_sum (groupMeasurements L R t) (groupAdmissible L t H)
    (groupedClauseProduct L F R t U)
  trans (∑ a : ∀ g : α, GroupVariables (fun v => L.varSchedule v t) g → Bool,
    if ∀ g, groupAdmissible L t H g (a g) then
      ∏ g, groupedClauseProduct L F R t U g (a g) (fun h => groupMeasurements L R t h (a h)) else 0)
  swap
  · convert hg using 1
    apply Finset.sum_congr (by ext y; simp)
    intro y hy
    apply Finset.prod_congr (by ext g; simp)
    intro g hg
    apply Finset.sum_congr (by ext a; simp)
    intro a ha
    rfl
  rw [← Equiv.sum_comp (assignmentByGroup (fun v => L.varSchedule v t))]
  apply Finset.sum_congr rfl
  intro x hx
  have hh := groupAdmissible_iff L t H x
  by_cases h : H ⊆ activeSupport x
  · rw [ite_eq_left h, ite_eq_left (hh.mpr h), groupedClauseProducts_actual L F hffactor]
  · rw [ite_eq_right h, ite_eq_right (fun hh' => h (hh.mp hh'))]

end TruthMines.Core.Complexity.SubexponentialSAT
