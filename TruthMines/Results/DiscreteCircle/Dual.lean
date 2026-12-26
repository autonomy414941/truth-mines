module

public import TruthMines.Results.DiscreteCircle.Chains

/-!
# Verifying the dual certificates

Give ordered pairs nonnegative scores A. For each x,z the values
A(x,y) − A(z,y), as y ranges over their common neighbors, must lie
in an interval of length at most D. Then the antisymmetrization
A − Aᵀ has circulation at most 2D on every square, by applying the
test to each of the two diagonals.

A packed row stores 7 bits per entry, starting at the low end.
The verifier first proves that nonzero entries cover all adjacencies.
It may then scan just the support of a row in computing the maximum.
-/

@[expose] public section

namespace TruthMines.Results.DiscreteCircle

def isAdj (n x y : ℕ) : Bool :=
  x < 2^n && y < 2^n &&
    (List.range (n+1)).all fun i ↦
      let a := height n x i
      let b := height n y i
      Nat.beq (a+1) b || Nat.beq (b+1) a

theorem isAdj_iff {n x y : ℕ} : isAdj n x y = true ↔ Adj n x y := by
  simp only [isAdj, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true, Nat.beq_eq, Adj, UnitStep, and_assoc]

def Square.check (n : ℕ) (q : Square) : Bool :=
  isAdj n q.a q.b && isAdj n q.b q.c && isAdj n q.c q.d && isAdj n q.d q.a

theorem Square.check_iff {n : ℕ} {q : Square} : q.check n = true ↔ q.valid n := by
  simp only [check, Bool.and_eq_true, isAdj_iff, valid, and_assoc]

namespace Dual

abbrev Rows := List ℕ

def get (t : Rows) (x y : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (t.getD x 0) (7*y)) 128

def weight (t : Rows) : Weight := fun x y ↦ (get t x y : ℤ) - get t y x

theorem skew (t : Rows) : Skew (weight t) := by
  intro x y
  unfold weight
  omega

def support (n : ℕ) (t : Rows) (x : ℕ) : List ℕ :=
  (List.range (2^n)).filter fun y ↦ decide (get t x y ≠ 0)

def covers (n : ℕ) (t : Rows) : Bool :=
  (List.range (2^n)).all fun x ↦
    (List.range (2^n)).all fun y ↦ !(isAdj n x y) || decide (get t x y ≠ 0)

/-- Largest score difference, shifted by 128, or zero when no
candidate is present. -/
def top (t : Rows) (x z : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys =>
    let r := top t x z ys
    if Nat.beq (get t z y) 0 then r
    else max (128 + get t x y - get t z y) r

def bound (n : ℕ) (t : Rows) (x z : ℕ) : ℕ := top t x z (support n t x)

def test (n D : ℕ) (t : Rows) : Bool :=
  (List.range (2^n)).all fun x ↦
    (List.range (2^n)).all fun z ↦
      Nat.ble (bound n t x z + bound n t z x) (256+D)

variable {n x y z D : ℕ} {t : Rows}

private theorem nonzero (hc : covers n t = true) (h : Adj n x y) : get t x y ≠ 0 := by
  have hx := List.all_eq_true.mp hc _ (List.mem_range.mpr h.1)
  have hy := List.all_eq_true.mp hx _ (List.mem_range.mpr h.2.1)
  simpa [isAdj_iff.mpr h] using hy

private theorem le_top (ys : List ℕ) (hy : y ∈ ys) (hz : get t z y ≠ 0) :
    128 + get t x y - get t z y ≤ top t x z ys := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    rw [top]
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [Nat.beq_eq, hz]
    · specialize ih hy
      split
      · exact ih
      · exact ih.trans (le_max_right _ _)

private theorem le_bound (hc : covers n t = true) (h : Adj n x y) (g : Adj n z y) :
    128 + get t x y - get t z y ≤ bound n t x z := by
  apply le_top _ _ (nonzero hc g)
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h.2.1, by simp [nonzero hc h]⟩

private theorem diagonal (hc : covers n t = true) (ht : test n D t = true)
    {a b c d : ℕ} (hab : Adj n a b) (hbc : Adj n b c) (hcd : Adj n c d) (hda : Adj n d a) :
    get t a b + get t c d ≤ D + get t c b + get t a d := by
  have ha := List.all_eq_true.mp ht _ (List.mem_range.mpr hab.1)
  have he := List.all_eq_true.mp ha _ (List.mem_range.mpr hcd.1)
  rw [Nat.ble_eq] at he
  have := le_bound hc hab hbc.symm
  have := le_bound hc hcd hda.symm
  omega

theorem circulation (hc : covers n t = true) (ht : test n D t = true)
    (q : Square) (hq : q.valid n) : q.value (weight t) ≤ 2 * (D : ℤ) := by
  obtain ⟨h, i, j, k⟩ := hq
  have := diagonal hc ht h i j k
  have := diagonal hc ht i j k h
  unfold Square.value weight
  omega

end Dual
end TruthMines.Results.DiscreteCircle
