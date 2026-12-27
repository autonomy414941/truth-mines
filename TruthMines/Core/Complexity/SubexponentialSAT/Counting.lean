module

public import TruthMines.Core.Complexity.SubexponentialSAT.SupportTaylor
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

/-! Recovery of the actual count of Boolean solutions of a finite
clause-incidence system from low-order Taylor data. The factor graph
remembers repeated occurrences via its incidence index; each incidence
references one of the original shared variables. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I R : Type*} [Fintype V] [Fintype E] [Fintype I]
variable [CommRing R]

/-- Incidences are the individual literal slots of clauses; dummy factors
permit variables unused by real clauses without changing the count. -/
structure ClauseIncidenceSystem (V E I : Type*) where
  variableOf : I → V
  clauseOf : I → E
  positive : I → Bool
  dummy : E → Bool

variable (F : ClauseIncidenceSystem V E I)

/-- Exact clause satisfaction polynomial in the underlying literal
values. A dummy factor is one. -/
noncomputable def clauseFactor (u : I → R) (e : E) : R :=
  if F.dummy e then 1 else
    1 - ∏ i ∈ univ.filter (fun i => F.clauseOf i = e),
      if F.positive i then 1 - u i else u i

/-- The complete product of clause indicators. -/
noncomputable def clauseProduct (u : I → R) : R :=
  ∏ e : E, clauseFactor F u e

/-- Evaluation on true Boolean data. -/
def boolScalar (b : Bool) : R := if b then 1 else 0

def satisfiedClause (x : V → Bool) (e : E) : Prop :=
  F.dummy e = true ∨ ∃ i, F.clauseOf i = e ∧ x (F.variableOf i) = F.positive i

def satisfied (x : V → Bool) : Prop := ∀ e, satisfiedClause F x e

omit [Fintype V] [Fintype E] in
theorem clauseFactor_bool (x : V → Bool) (e : E) :
    clauseFactor F (fun i => boolScalar (R := R) (x (F.variableOf i))) e =
      if satisfiedClause F x e then 1 else 0 := by
  classical
  unfold clauseFactor satisfiedClause
  by_cases hd : F.dummy e
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, false_or, ite_false]
    by_cases h : ∃ i, F.clauseOf i = e ∧ x (F.variableOf i) = F.positive i
    · rw [ite_eq_left h]
      obtain ⟨i, hi, hxi⟩ := h
      have hz : (if F.positive i then 1 - boolScalar (R := R) (x (F.variableOf i))
        else boolScalar (R := R) (x (F.variableOf i))) = 0 := by
        rw [hxi]
        cases F.positive i <;> simp [boolScalar]
      have hz' : (∏ j ∈ univ.filter (fun j => F.clauseOf j = e),
          if F.positive j then 1 - boolScalar (R := R) (x (F.variableOf j))
          else boolScalar (R := R) (x (F.variableOf j))) = 0 :=
        Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hi⟩) hz
      rw [hz', sub_zero]
    · rw [ite_eq_right h]
      have hprod : (∏ i ∈ univ.filter (fun i => F.clauseOf i = e),
          if F.positive i then 1 - boolScalar (R := R) (x (F.variableOf i))
          else boolScalar (R := R) (x (F.variableOf i))) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hn : x (F.variableOf i) ≠ F.positive i :=
          fun hh => h ⟨i, (mem_filter.mp hi).2, hh⟩
        cases hp : F.positive i <;> cases hx : x (F.variableOf i) <;>
          simp_all [boolScalar]
      rw [hprod, sub_self]

omit [Fintype V] in
theorem clauseProduct_bool (x : V → Bool) :
    clauseProduct F (fun i => boolScalar (R := R) (x (F.variableOf i))) =
      if satisfied F x then 1 else 0 := by
  classical
  unfold clauseProduct satisfied
  simp_rw [clauseFactor_bool]
  rw [Finset.prod_boole]
  simp

/-- The actual number of satisfying assignments, including every declared
variable whether or not it occurs in a clause. -/
noncomputable def countAssignments : ℕ :=
  (univ.filter (fun x : V → Bool => satisfied F x)).card

/-- The counting polynomial for rational or integral coefficient
deformations linear in the Boolean data. -/
noncomputable def affineForm (p : I → V → Polynomial R) (x : V → Bool) (i : I) : Polynomial R :=
  ∑ v : V, if x v then p i v else 0

noncomputable def countingPolynomial (p : I → V → Polynomial R) : Polynomial R :=
  ∑ x : V → Bool, clauseProduct F (affineForm p x)

omit [Fintype V] [Fintype E] in
private lemma eval_clauseFactor (u : I → Polynomial R) (e : E) (t : R) :
    (clauseFactor F u e).eval t = clauseFactor F (fun i => (u i).eval t) e := by
  unfold clauseFactor
  split <;> simp [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  split <;> simp

omit [Fintype V] in
private lemma eval_clauseProduct (u : I → Polynomial R) (t : R) :
    (clauseProduct F u).eval t = clauseProduct F (fun i => (u i).eval t) := by
  simp [clauseProduct, Polynomial.eval_prod, eval_clauseFactor]

/-- A deformation which equals the original shared variable at zero
has the exact original satisfying-assignment count as its constant
coefficient. -/
theorem countingPolynomial_eval_zero (p : I → V → Polynomial R)
    (hp : ∀ i v, (p i v).eval 0 = if v = F.variableOf i then 1 else 0) :
    (countingPolynomial F p).eval 0 = (countAssignments F : R) := by
  classical
  have h (x : V → Bool) (i : I) :
      (affineForm p x i).eval 0 = boolScalar (x (F.variableOf i)) := by
    simp only [affineForm, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single (F.variableOf i)]
    · cases x (F.variableOf i) <;> simp [hp, boolScalar]
    · intro v hv hne
      cases x v <;> simp [hp, hne]
    · simp
  simp_rw [countingPolynomial, Polynomial.eval_finsetSum, eval_clauseProduct, h, clauseProduct_bool]
  rw [← Finset.sum_filter]
  simp [countAssignments]

omit [Fintype V] [Fintype E] in
/-- Degree bound of a concrete clause polynomial in terms of its number
of literal slots. -/
private lemma clauseFactor_natDegree (u : I → Polynomial R) (D : ℕ)
    (hu : ∀ i, (u i).natDegree ≤ D) (e : E) :
    (clauseFactor F u e).natDegree ≤
      (univ.filter (fun i => F.clauseOf i = e)).card * D := by
  unfold clauseFactor
  split
  · simp
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ univ.filter (fun i => F.clauseOf i = e), D := by
        apply Finset.sum_le_sum
        intro i hi
        split
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hu i))
        · exact hu i
      _ = _ := by simp

theorem countingPolynomial_natDegree (p : I → V → Polynomial R) (D : ℕ)
    (hp : ∀ i v, (p i v).natDegree ≤ D) :
    (countingPolynomial F p).natDegree ≤ Fintype.card I * D := by
  have ha (x : V → Bool) (i : I) : (affineForm p x i).natDegree ≤ D := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro v hv
    by_cases h : x v <;> simp [h, hp]
  unfold countingPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  unfold clauseProduct
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ e : E, (univ.filter (fun i => F.clauseOf i = e)).card * D :=
      Finset.sum_le_sum fun e _ => clauseFactor_natDegree F (affineForm p x) D (ha x) e
    _ = _ := by
      rw [← Finset.sum_mul]
      have hc := Finset.sum_card_fiberwise_eq_card_filter
        (univ : Finset I) (univ : Finset E) F.clauseOf
      simp only [mem_univ, filter_true, card_univ] at hc
      rw [hc]

/-- The Boolean assignment whose active variables are exactly the
specified support. -/
noncomputable def maskAssignment (U : Finset V) : V → Bool := fun v => decide (v ∈ U)

/-- Boolean support of an assignment. -/
def activeSupport (x : V → Bool) : Finset V := univ.filter fun v => x v

lemma mask_activeSupport (x : V → Bool) : maskAssignment (activeSupport x) = x := by
  funext v
  cases h : x v <;> simp [maskAssignment, activeSupport, h]

/-- An incidence's shifted first-order correction for one variable.
It has zero constant coefficient. -/
noncomputable def correction (p : I → V → Polynomial R) (t : R) (i : I) (v : V) :
    Polynomial R :=
  Polynomial.taylor t (p i v) - C ((p i v).eval t)

omit [Fintype V] [Fintype I] in
lemma correction_dvd (p : I → V → Polynomial R) (t : R) (i : I) (v : V) :
    X ∣ correction p t i v := by
  rw [Polynomial.X_dvd_iff]
  simp [correction, Polynomial.taylor_coeff_zero]

/-- At a node, keep the true assignment only in the base values, and
use the supplied small Boolean mask in the Taylor corrections. -/
noncomputable def shiftedIncidence (p : I → V → Polynomial R) (t : R)
    (x : V → Bool) (i : I) (U : Finset V) : Polynomial R :=
  C ((affineForm p x i).eval t) + ∑ v ∈ U, correction p t i v

noncomputable def shiftedProduct (p : I → V → Polynomial R) (t : R)
    (x : V → Bool) (U : Finset V) : Polynomial R :=
  clauseProduct F (fun i => shiftedIncidence p t x i U)

omit [Fintype I] in
theorem shiftedIncidence_active (p : I → V → Polynomial R) (t : R)
    (x : V → Bool) (i : I) :
    shiftedIncidence p t x i (activeSupport x) = Polynomial.taylor t (affineForm p x i) := by
  classical
  unfold shiftedIncidence affineForm activeSupport
  simp only [Polynomial.eval_finsetSum, correction, Finset.sum_filter, map_sum]
  have hmap (v : V) : (Polynomial.taylor t) (if x v then p i v else 0) =
      if x v then Polynomial.taylor t (p i v) else 0 := by cases x v <;> simp
  have heval (v : V) : (if x v then p i v else 0).eval t =
      if x v then (p i v).eval t else 0 := by cases x v <;> simp
  simp only [hmap, heval]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  cases x v <;> simp

theorem shiftedProduct_active (p : I → V → Polynomial R) (t : R)
    (x : V → Bool) :
    shiftedProduct F p t x (activeSupport x) =
      Polynomial.taylor t (clauseProduct F (affineForm p x)) := by
  classical
  simp only [shiftedProduct, shiftedIncidence_active, clauseProduct, clauseFactor]
  rw [show (Polynomial.taylor t) = (Polynomial.taylorAlgHom t).toLinearMap from rfl]
  simp only [AlgHom.toLinearMap_apply, map_prod]
  apply Finset.prod_congr rfl
  intro e he
  split
  · simp
  · simp only [map_sub, map_one, map_prod]
    apply congrArg (fun a : Polynomial R => 1 - a)
    apply Finset.prod_congr rfl
    intro i hi
    split <;> simp

omit [Fintype I] in
theorem shiftedIncidence_filtered (p : I → V → Polynomial R) (t : R)
    (x : V → Bool) (i : I) :
    SupportFiltered (shiftedIncidence p t x i) := by
  classical
  unfold shiftedIncidence
  apply SupportFiltered.add
  · exact SupportFiltered.const _
  · have he : (fun U : Finset V => ∑ v ∈ U, correction p t i v) =
        (fun U => ∑ v : V, if v ∈ U then correction p t i v else 0) := by
      funext U
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [he]
    exact SupportFiltered.sum _ _ fun v _ =>
      SupportFiltered.singleton v (correction p t i v) (correction_dvd p t i v)

theorem shiftedProduct_filtered (p : I → V → Polynomial R) (t : R)
    (x : V → Bool) : SupportFiltered (shiftedProduct F p t x) := by
  classical
  unfold shiftedProduct clauseProduct
  apply SupportFiltered.prod
  intro e he
  unfold clauseFactor
  by_cases hd : F.dummy e
  · simpa [hd] using SupportFiltered.const (V := V) (1 : Polynomial R)
  · simp only [hd, Bool.false_eq_true, ite_false]
    apply SupportFiltered.sub (SupportFiltered.const _)
    apply SupportFiltered.prod
    intro i hi
    by_cases hp : F.positive i
    · simpa [hp] using (SupportFiltered.const (V := V) (1 : Polynomial R)).sub
        (shiftedIncidence_filtered p t x i)
    · simpa [hp] using shiftedIncidence_filtered p t x i

/-- A Taylor coefficient of the global count is recovered by enumerating
only small supports E; the summation over actual assignments retains
the constraint that every bit in E is one. -/
theorem countingPolynomial_coeff_recover (p : I → V → Polynomial R) (t : R) (j : ℕ) :
    (Polynomial.taylor t (countingPolynomial F p)).coeff j =
      ∑ E ∈ (univ : Finset (Finset V)).filter (fun E => E.card ≤ j),
        ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) *
          (∑ x ∈ (univ : Finset (V → Bool)).filter (fun x => E ⊆ activeSupport x),
            shiftedProduct F p t x U).coeff j := by
  classical
  have hl : (Polynomial.taylor t (countingPolynomial F p)).coeff j =
      ∑ x : V → Bool, (shiftedProduct F p t x (activeSupport x)).coeff j := by
    simp only [countingPolynomial, map_sum, Polynomial.finsetSum_coeff, shiftedProduct_active]
  rw [hl, Finset.sum_congr rfl (fun x _ => (shiftedProduct_filtered F p t x).coeff_eval _ _)]
  have h (x : V → Bool) :
      (∑ E ∈ (activeSupport x).powerset.filter (fun E => E.card ≤ j),
          (supportMobius (shiftedProduct F p t x) E).coeff j) =
        ∑ E ∈ (univ : Finset (Finset V)).filter (fun E => E.card ≤ j),
          if E ⊆ activeSupport x then (supportMobius (shiftedProduct F p t x) E).coeff j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext E
    simp [and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E hE
  rw [← Finset.sum_filter]
  simp_rw [supportMobius, Polynomial.finsetSum_coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  simp_rw [show ((-1 : Polynomial R) ^ (E.card - U.card)) =
      C ((-1 : R) ^ (E.card - U.card)) by simp, Polynomial.coeff_C_mul]
  rw [← Finset.mul_sum]

end TruthMines.Core.Complexity.SubexponentialSAT
