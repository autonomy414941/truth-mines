module

public import TruthMines.Results.DigitIndependence.Operator

/-!
# The indicial polynomial and injectivity on tails

The bottom shift of an operator detects the first exponent of a
nonzero solution as a root of a fixed polynomial. In particular
orders of nonzero solutions have an upper bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence.Series

open HahnSeries
open scoped Classical

variable {K : Type} [Field K] [Algebra ℝ K]

namespace Op

variable (A : Op K)

/-- The set of shifts in degree arising in the equation. -/
def shifts : Set ℝ := ⋃ i, (A.p i).support

omit [Algebra ℝ K] in
theorem finite_shifts : A.shifts.Finite :=
  Set.finite_iUnion A.finite

omit [Algebra ℝ K] in
theorem shift_min : ∃ t, IsLeast A.shifts t := by
  obtain ⟨i,hi⟩ := A.nonzero
  obtain ⟨t,ht⟩ := support_nonempty_iff.mpr hi
  obtain ⟨s,hs,h⟩ := A.finite_shifts.exists_minimal ⟨t,Set.mem_iUnion.mpr ⟨i,ht⟩⟩
  exact ⟨s,hs, fun u hu => le_of_not_gt fun h' => h'.not_ge (h hu h'.le)⟩

theorem source {x : K⟦ℝ⟧} {w : ℝ} (hw : w ∈ (A.act x).support) :
    ∃ t ∈ A.shifts, ∃ r ∈ x.support, t+r = w := by
  rw [mem_support, A.apply, coeff_sum] at hw
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨t,ht,r,hr,he⟩ := Set.mem_add.mp (support_mul_subset ((mem_support _ _).mpr hi))
  rw [mem_support, coeff_iter] at hr
  exact ⟨t, Set.mem_iUnion.mpr ⟨i,ht⟩, r, right_ne_zero_of_mul hr, he⟩

/-- At the least shift this is the indicial polynomial. -/
def indicial (t : ℝ) : Polynomial K :=
  ∑ i, Polynomial.monomial i.val ((A.p i).coeff t)

omit [Algebra ℝ K] in
theorem indicial_ne {t : ℝ} (ht : t ∈ A.shifts) : A.indicial t ≠ 0 := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  intro h
  have he := congrArg (fun p : Polynomial K => p.coeff i.val) h
  simp only [indicial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Polynomial.coeff_zero] at he
  exact hi he

private theorem leading_term {t : ℝ} (ht : IsLeast A.shifts t) (x : K⟦ℝ⟧) (i : Fin A.n) :
    (A.p i * iter i.val x).coeff (t+x.order) =
      (A.p i).coeff t * (iter i.val x).coeff x.order := by
  rw [coeff_mul, Finset.sum_eq_single (t,x.order)]
  · rintro ⟨a,b⟩ h hne
    obtain ⟨ha,hb,he⟩ := Finset.mem_antidiagonal.mp h
    change a + b = _ at he
    have hu : t ≤ a := ht.2 (Set.mem_iUnion.mpr ⟨i,ha⟩)
    have hv : x.order ≤ b := by
      change (iter i.val x).coeff b ≠ 0 at hb
      rw [coeff_iter] at hb
      exact order_le_of_coeff_ne_zero (right_ne_zero_of_mul hb)
    exact (hne (Prod.ext (by dsimp; linarith) (by dsimp; linarith))).elim
  · intro hn
    by_contra h
    exact hn (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h,rfl⟩)

theorem leading {t : ℝ} (ht : IsLeast A.shifts t) (x : K⟦ℝ⟧) :
    (A.act x).coeff (t+x.order) =
      (A.indicial t).eval (algebraMap ℝ K x.order) * x.coeff x.order := by
  rw [A.apply, coeff_sum, indicial, Polynomial.eval_finsetSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [A.leading_term ht, coeff_iter, Polynomial.eval_monomial, mul_assoc]

theorem tail_injective : ∃ C : ℝ, ∀ x : K⟦ℝ⟧, (∀ t ∈ x.support, C < t) →
    A.act x = 0 → x = 0 := by
  obtain ⟨t,ht⟩ := A.shift_min
  have h := (A.indicial t).roots.finite_toSet.preimage (algebraMap ℝ K).injective.injOn
  obtain ⟨C,hC⟩ := h.bddAbove
  refine ⟨C, fun x hx he => ?_⟩
  by_contra hn
  have ho : x.coeff x.order ≠ 0 := mt coeff_order_eq_zero.mp hn
  have h0 := A.leading ht x
  rw [he,coeff_zero] at h0
  apply (hx _ ho).not_ge
  exact hC ((Polynomial.mem_roots (A.indicial_ne ht.1)).mpr
    ((mul_eq_zero.mp h0.symm).resolve_right ho))

end Op

end TruthMines.DigitIndependence.Series
