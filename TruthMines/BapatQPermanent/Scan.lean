import TruthMines.BapatQPermanent.Binary

/-!
# Row recurrence for the two polynomials

The verifier maintains the product on both alphabets, the product on the
first alphabet alone and the single and double marks on that alphabet.
Induction by the last index identifies this computation with the unordered
sums and products in the certificate.
-/

noncomputable section

namespace TruthMines.BapatQPermanent

open MvPolynomial
open TruthMines.CholletBipartiteCorrelations

variable {n : ℕ} (v : Fin n → Bool → ℂ)

structure Marks where
  full : MvPolynomial (Bool ⊕ Bool) ℂ
  binary : MvPolynomial Letters ℂ
  first : MvPolynomial Letters ℂ
  second : MvPolynomial Letters ℂ
  both : MvPolynomial Letters ℂ

private def base : Marks := ⟨1, 1, 0, 0, 0⟩

def pushRow (i : Fin n) (m : Marks) : Marks :=
  let L := line (v i) (false, false)
  let x := C (v i false)
  let y := C (v i true)
  ⟨m.full * linForm (paired v i), m.binary * L, m.first * L + x * m.binary,
   m.second * L + y * m.binary, m.both * L + y * m.first - x * m.second⟩

/-- A right fold of the descending list processes rows from smallest to largest. -/
def scan : Marks :=
  (Finset.univ.sort (· ≥ ·)).foldr (pushRow v) base

private def ordinary (s : Finset (Fin n)) :=
  ∏ i ∈ s, line (v i) (false, false)

private def single (s : Finset (Fin n)) (k : Bool) :=
  ∑ i ∈ s, C (v i k) * ordinary v (s.erase i)

private def double (s : Finset (Fin n)) :=
  ∑ i ∈ s, ∑ j ∈ s, C (orientation i j * v i false * v j true) *
    ordinary v ((s.erase i).erase j)

private def state (s : Finset (Fin n)) : Marks :=
  ⟨∏ i ∈ s, linForm (paired v i), ordinary v s, single v s false, single v s true, double v s⟩

private theorem single_push (s : Finset (Fin n)) (k : Bool) (a : Fin n) (ha : a ∉ s) :
    single v (insert a s) k = single v s k * line (v a) (false, false) +
      C (v a k) * ordinary v s := by
  rw [single, Finset.sum_insert ha, Finset.erase_insert ha, add_comm, single, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.erase_insert_of_ne (show a ≠ i by rintro rfl; contradiction)]
  simp [ordinary, Finset.prod_insert, ha, mul_comm, mul_left_comm]

private theorem double_push (s : Finset (Fin n)) (a : Fin n) (h : ∀ i ∈ s, i < a) :
    double v (insert a s) = double v s * line (v a) (false, false) +
      C (v a true) * single v s false - C (v a false) * single v s true := by
  have ha : a ∉ s := fun he => (h a he).false
  rw [double, Finset.sum_insert ha, Finset.sum_insert ha, Finset.erase_insert ha,
    sub_eq_add_neg, add_comm]
  congr 1
  · simp only [double, single, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_insert ha, Finset.erase_insert_of_ne (h i hi).ne',
      Finset.erase_insert (show a ∉ s.erase i by simp [ha]), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (h j hj).ne']
      simp [ordinary, Finset.prod_insert, ha, mul_assoc, mul_comm, mul_left_comm]
    · simp [orientation, h i hi, mul_comm, mul_left_comm]
  · simp only [show orientation a a = 0 by simp [orientation], zero_mul, map_zero, zero_add,
      single, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [orientation, h j hj, (h j hj).not_gt, mul_assoc]

private theorem scan_state (s : Finset (Fin n)) :
    (s.sort (· ≥ ·)).foldr (pushRow v) base = state v s := by
  induction s using Finset.induction_on_max with
  | empty => simp [base, state, ordinary, single, double]
  | insert a s h ih =>
    have ha : a ∉ s := fun he => (h a he).false
    rw [Finset.sort_insert _ (fun i hi => (h i hi).le) ha, List.foldr_cons, ih]
    simp only [state, pushRow, single_push v s _ a ha, double_push v s a h,
      ordinary, Finset.prod_insert ha, mul_comm]

theorem scan_polynomials :
    (scan v).full = productForm (paired v) ∧ (scan v).both = wedgeForm v := by
  unfold scan
  rw [scan_state]
  exact ⟨rfl, rfl⟩

end TruthMines.BapatQPermanent
