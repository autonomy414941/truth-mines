module

public import TruthMines.Results.NonOverlappingCodes.Basic
public import TruthMines.Results.NonOverlappingCodes.SplitTree

/-!
# Reduction of binary non-overlapping maxima to split trees

Represent a profile by its two power series, assigning all the words at
the target length to the first side. Up to exchanging sides, the first
two levels are always (1,1) and (1,0). The residual mass at the root is
therefore the single term X³.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes
namespace FractionalBound

open PowerSeries Finset

variable {A B P U V W : PowerSeries ℕ} {a b k n M : ℕ}

def tailSeries (n : ℕ) (f : ℕ → ℕ) (last : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun i => if i = n then last else if 2 ≤ i then f i else 0

lemma tailSeries_zero (hn : 3 ≤ n) (f : ℕ → ℕ) (z : ℕ) :
    coeff 0 (tailSeries n f z) = 0 := by
  rw [tailSeries, coeff_mk, ite_eq_right (by omega), ite_eq_right (by decide)]

lemma full_coeff {f : ℕ → ℕ} (hf : f 1 = 1) (z : ℕ) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    coeff i (X + tailSeries n f z) = f i := by
  rw [map_add, coeff_X, tailSeries, coeff_mk, ite_eq_right hin.ne]
  by_cases h : i = 1
  · subst i
    simp [hf]
  rw [ite_eq_right h, ite_eq_left (by omega), zero_add]

lemma full_product (hn : 3 ≤ n) (F : FeasibleProfile 2 n) {i : ℕ} (hi : 0 < i)
    (hin : i ≤ n) :
    coeff i ((X + tailSeries n F.l F.size) * (X + tailSeries n F.r 0)) =
      ∑ j ∈ Icc 1 (i-1), F.l j * F.r (i-j) := by
  have hl := F.l1_pos
  have hr := F.r1_pos
  have h := F.level1_sum
  have fl : F.l 1 = 1 := by omega
  have fr : F.r 1 = 1 := by omega
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let g (j : ℕ) := coeff j (X + tailSeries n F.l F.size) *
    coeff (i-j) (X + tailSeries n F.r 0)
  have incl : Icc 1 (i-1) ⊆ range (i+1) := by
    intro j hj
    simp only [mem_Icc, mem_range] at *
    omega
  rw [← sum_subset (f := g) incl]
  · apply sum_congr rfl
    intro j hj
    have := mem_Icc.mp hj
    unfold g
    rw [full_coeff fl F.size (by omega) (by omega), full_coeff fr 0 (by omega) (by omega)]
  · intro j hj hnj
    simp only [mem_Icc, mem_range] at *
    unfold g
    rcases (show j = 0 ∨ i-j = 0 by omega) with hz|hz
    · rw [hz, map_add, coeff_zero_X, tailSeries_zero hn, zero_add, zero_mul]
    rw [hz, map_add (coeff 0), coeff_zero_X, tailSeries_zero hn, zero_add, mul_zero]

lemma profile_residual (hn : 3 ≤ n) (F : FeasibleProfile 2 n) :
    Residual n X X (X^2) (tailSeries n F.l F.size) (tailSeries n F.r 0) := by
  intro i hi
  rw [show (X:PowerSeries ℕ)^2 + X * tailSeries n F.l F.size + X * tailSeries n F.r 0 +
      tailSeries n F.l F.size * tailSeries n F.r 0 =
      (X + tailSeries n F.l F.size) * (X + tailSeries n F.r 0) by ring, map_add]
  by_cases h : i = 0
  · subst i
    rw [tailSeries_zero hn, tailSeries_zero hn, coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, map_add, coeff_zero_X, tailSeries_zero hn, zero_add,
      zero_mul]
  rw [full_product hn F (by omega) hi, tailSeries, tailSeries, coeff_mk, coeff_mk]
  by_cases he : i = n
  · subst i
    simp [FeasibleProfile.size]
  rw [ite_eq_right he, ite_eq_right he]
  by_cases h1 : i = 1
  · subst i
    simp
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  exact F.level_step i (by omega) (by omega)

lemma root_side (hn : 3 ≤ n) (t : Tree n M (X + X^2) X (X^3))
    (hU : coeff 0 U = 0) (hV : coeff 0 V = 0)
    (r : Residual n X X (X^2) U V) (hu : 1 ≤ coeff 2 U) : coeff n (U + V) ≤ M := by
  have e : (X:PowerSeries ℕ)^2 + monomial 2 1 * X = X^3 + monomial 2 1 := by
    rw [← X_pow_eq]; ring
  obtain ⟨T,ht,he,rT⟩ := r.consume (by decide) (by omega) hU hu e
  rw [← X_pow_eq] at rT
  rw [map_add, ← he, ← map_add]
  exact t.sound (by rw [map_add, coeff_zero_X, coeff_X_pow, ite_eq_right (by decide), zero_add])
    coeff_zero_X ht hV rT

/-- A split tree at the canonical root bounds every binary non-overlapping code. -/
theorem binary_upper (hn : 3 ≤ n) (t : Tree n M (X + X^2) X (X^3)) :
    maxNonOverlappingCard 2 n ≤ M := by
  apply maxNonOverlappingCard_le_of_profile_bound (by decide) (by omega)
  intro F _
  let U := tailSeries n F.l F.size
  let V := tailSeries n F.r 0
  have hU : coeff 0 U = 0 := tailSeries_zero hn _ _
  have hV : coeff 0 V = 0 := tailSeries_zero hn _ _
  have r : Residual n X X (X^2) U V := profile_residual hn F
  have e : F.size = coeff n (U+V) := by
    simp only [map_add, U, V, tailSeries, coeff_mk, ite_true, add_zero]
  rw [e]
  have h := r 2 (by omega)
  simp only [map_add, coeff_X_pow_self] at h
  rcases (show 1 ≤ coeff 2 U ∨ 1 ≤ coeff 2 V by omega) with hu|hv
  · exact root_side hn t hU hV r hu
  rw [add_comm U V]
  exact root_side hn t hV hU r.swap hv

theorem binary_exact (hn : 3 ≤ n) (t : Tree n M (X + X^2) X (X^3))
    (F : FeasibleProfile 2 n) (hF : F.size = M) :
    maxNonOverlappingCard 2 n = M := by
  apply le_antisymm (binary_upper hn t)
  obtain ⟨C,hC,h⟩ := exists_code_of_feasibleProfile (by omega) F
  rw [← hF, ← h]
  exact card_le_maxNonOverlappingCard hC

end FractionalBound

end TruthMines.NonOverlappingCodes
