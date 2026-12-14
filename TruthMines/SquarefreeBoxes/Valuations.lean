import TruthMines.SquarefreeBoxes.Inequality
import TruthMines.AbcCounting.Charges

/-!
# Local gains from triangular polynomial charts

We use the negative logarithm of the normalized absolute value. At a
finite place each nonunit integer supplies at least the penalty of the
entire chart.
-/

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

noncomputable section
namespace SquarefreeBoxes

def ord (v : Place ℚ) (x : ℚ) := -log (v.abv x)

variable {σ ι : Type}

structure Smooth (q : ι → Poly σ) (z : σ ⊕ ι → ℚ) : Prop where
  base : ∀ i, z (.inl i) ≠ 0
  val : ∀ i, value (q i) z i ≠ 0
  deriv : ∀ i, value (Polynomial.derivative (q i)) z i ≠ 0

section
variable [Fintype σ] [Fintype ι] {q : ι → Poly σ} {z : σ ⊕ ι → ℚ}

lemma Smooth.jac_ne (h : Smooth q z) : jac q z ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h.base i))
    (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (inv_ne_zero (h.val i)) (h.deriv i))

lemma Smooth.log_jac (h : Smooth q z) (v : Place ℚ) :
    log (v.abv (jac q z)) = (∑ i, ord v (z (.inl i))) +
      ∑ i, (ord v (value (q i) z i) - ord v (value (Polynomial.derivative (q i)) z i)) := by
  have hl (i) (_ : i ∈ (univ : Finset σ)) : v.abv ((z (.inl i))⁻¹) ≠ 0 :=
    (v.abv.pos (inv_ne_zero (h.base i))).ne'
  have hr (j) (_ : j ∈ (univ : Finset ι)) :
      v.abv ((value (q j) z j)⁻¹ * value (Polynomial.derivative (q j)) z j) ≠ 0 :=
    (v.abv.pos (mul_ne_zero (inv_ne_zero (h.val j)) (h.deriv j))).ne'
  rw [jac, map_mul, map_prod, map_prod, log_mul (prod_ne_zero_iff.mpr hl)
    (prod_ne_zero_iff.mpr hr), log_prod hl, log_prod hr]
  congr 1
  · simp [ord]
  · refine sum_congr rfl fun j _ => ?_
    rw [map_mul, log_mul (v.abv.pos (inv_ne_zero (h.val j))).ne' (v.abv.pos (h.deriv j)).ne',
      map_inv₀, log_inv, ord, ord, sub_neg_eq_add]

end

lemma int_le (v : FinPlace ℚ) (m : ℤ) : v.abv m ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (map_one _) (fun x => by simp) v.isNonarchimedean

lemma ord_nat (v : FinPlace ℚ) (m : ℕ) : 0 ≤ ord v.place m :=
  neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (AbcCounting.nat_le v m))

lemma ord_dvd (v : FinPlace ℚ) {m n : ℤ} (hn : n ≠ 0) (hd : m ∣ n) :
    ord v.place m ≤ ord v.place n := by
  obtain ⟨k, rfl⟩ := hd
  refine neg_le_neg (log_le_log (v.abv.pos (Int.cast_ne_zero.mpr hn)) ?_)
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (int_le v k)

lemma ord_square (v : FinPlace ℚ) {g : ℕ} {n : ℤ} (hn : n ≠ 0) (hd : (g : ℤ)^2 ∣ n) :
    2 * ord v.place g ≤ ord v.place n := by
  refine le_trans ?_ (ord_dvd v hn hd)
  simp [ord, map_pow, log_pow]

lemma step_le_ord (v : FinPlace ℚ) {g : ℕ} (hg : 0 < g) (hne : v.abv g ≠ 1) :
    step v.place ≤ ord v.place g := by
  rw [step_eq_log]
  exact AbcCounting.log_step_le v (Nat.cast_ne_zero.mpr hg.ne')
    ((AbcCounting.nat_le v g).lt_of_ne hne)

lemma unit_coprime (v : FinPlace ℚ) {g : ℕ} {z : ℤ} (hc : IsCoprime (g : ℤ) z)
    (hne : v.abv g ≠ 1) : v.abv z = 1 := by
  obtain ⟨a,b,h⟩ := hc
  by_contra hn
  have h' : (a : ℚ) * g + (b : ℚ) * z = 1 := by exact_mod_cast h
  have hle := v.isNonarchimedean ((a : ℚ) * g) ((b : ℚ) * z)
  rw [h',map_one,map_mul,map_mul] at hle
  apply hle.not_gt
  exact max_lt
    ((mul_le_of_le_one_left (v.abv.nonneg _) (int_le v a)).trans_lt
      ((AbcCounting.nat_le v g).lt_of_ne hne))
    ((mul_le_of_le_one_left (v.abv.nonneg _) (int_le v b)).trans_lt
      ((int_le v z).lt_of_ne hn))

end SquarefreeBoxes
