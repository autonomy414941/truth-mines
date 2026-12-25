module

public import TruthMines.Results.FourColor.Comparison

/-!
# Sums and differences at the first discrepancy

D is the sum of the letters in one pair and U their difference.
Changing to the complementary pair in a D-power or moving a U past
a matching D-power can only affect the sign of a discrepancy.
-/

@[expose] public section


namespace TruthMines.Results.FourColor.Comparison
noncomputable section

def lo (t : Bool) : Color := if t then 2 else 0
def hi (t : Bool) : Color := if t then 3 else 1
def choose (q : Labeling) (t : Bool) : Labeling := if t then other q else q

def D (p : List Color → ℝ) (q : Labeling) (t : Bool) : Double p :=
  atom p q (lo t) + atom p q (hi t)

def U (p : List Color → ℝ) (q : Labeling) (t : Bool) : Double p :=
  atom p q (lo t) - atom p q (hi t)

variable {p : List Color → ℝ} {q : Labeling} {h : OneDependent p}
  {m n k : ℕ} {X Y : Double p}

theorem spanD (t) : Span p q 1 (D p q t) := (Span.atom _).add (.atom _)
theorem spanU (t) : Span p q 1 (U p q t) := (Span.atom _).sub (.atom _)

theorem D_eq (t) :
    D p q t = (pair p (choose q t), pair p (choose q t)) := by
  cases t <;> apply Prod.ext
  · rfl
  · exact add_comm (letter p (q 1)) (letter p (q 0))
  · rfl
  · exact add_comm (letter p (q 3)) (letter p (q 2))

theorem U_eq (t) :
    U p q t = (diff p (choose q t), -diff p (choose q t)) := by
  cases t <;> apply Prod.ext
  · rfl
  · exact (neg_sub (letter p (q 0)) (letter p (q 1))).symm
  · rfl
  · exact (neg_sub (letter p (q 2)) (letter p (q 3))).symm

theorem D_total (t) : D p q t + D p q (!t) = gapLetter p := by
  rw [D_eq, D_eq, Prod.mk_add_mk]
  cases t
  · exact Prod.ext (pair_total q) (pair_total q)
  · exact Prod.ext (pair_total (other q)) (pair_total (other q))

theorem DU (t) : D p q t * U p q t = -(U p q t * D p q t) := by
  rw [D_eq, U_eq]
  simp only [Prod.mk_mul_mk, Prod.neg_mk, mul_neg, neg_mul, pair_diff, neg_neg]

theorem UU (t) : U p q t * U p q t = -(D p q t * D p q t) := by
  rw [D_eq, U_eq]
  simp only [Prod.mk_mul_mk, Prod.neg_mk, neg_mul_neg, diff_diff]

theorem Short.ends (s : Short h q n) (hx : Span p q m X) (hn : m+2 = n) (t) :
    test h (U p q t * X * U p q t) = -test h (D p q t * X * D p q t) := by
  simp only [U, D, sub_mul, mul_sub, add_mul, mul_add, map_sub, map_add,
    s.endpoint (lo t) hx hn, s.endpoint (hi t) hx hn]
  ring

private theorem Short.opposite (s : Short h q n) (hx : Span p q m X) (hy : Span p q k Y)
    (t : Bool) (a : ℕ) (hn : m + a + k = n) :
    test h (X * D p q t ^ a * Y) = (-1 : ℝ)^a * test h (X * D p q (!t) ^ a * Y) := by
  induction a generalizing m X with
  | zero => simp
  | succ a ih =>
    have g := s.gap hx (((spanD t).pow a).mul hy) (by omega)
    rw [← D_total t, mul_add, add_mul, map_add, ← mul_assoc, ← mul_assoc _ (_ ^ a)] at g
    rw [pow_succ', pow_succ' (D p q (!t)), ← mul_assoc, ← mul_assoc X (D p q (!t)),
      eq_neg_of_add_eq_zero_left g, ih (hx.mul (spanD (!t))) (by omega), pow_succ]
    ring

theorem Short.powers (s : Short h q n) (hx : Span p q m X) (hy : Span p q k Y)
    (t u : Bool) (a : ℕ) (hn : m + a + k = n) :
    test h (X * D p q t ^ a * Y) = 0 ↔ test h (X * D p q u ^ a * Y) = 0 := by
  by_cases e : t = u
  · rw [e]
  have e' : u = !t := by cases t <;> cases u <;> simp_all
  rw [e', s.opposite hx hy t a hn, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]

theorem commute_zero (X Y : Double p) (t : Bool) (a : ℕ) :
    test h (X * D p q t ^ a * U p q t * Y) = 0 ↔
      test h (X * U p q t * D p q t ^ a * Y) = 0 := by
  induction a generalizing X Y with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, mul_assoc (X * _ ^ a), DU, mul_neg, neg_mul,
      map_neg, neg_eq_zero, ← mul_assoc _ (U p q t), mul_assoc _ (D p q t) Y, ih X (D p q t * Y)]
    simp only [mul_assoc]

end
end TruthMines.Results.FourColor.Comparison
