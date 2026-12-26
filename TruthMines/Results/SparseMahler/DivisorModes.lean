module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Detecting an exponent with angular moments

A signed regular polygon of size n and weight c contributes n c to every
moment with index divisible by n. Möbius inversion detects any nonzero
integer weight. The small divisors are cheap in the sum of absolute values,
and on the large divisors we can afford an additive error for each moment.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Power sum of a signed collection of regular polygons. -/
def polygonSum (s : Finset ℕ) (c : ℕ → ℤ) (m : ℕ) : ℂ :=
  ∑ l ∈ s, if l ∣ m then (l : ℂ) * c l else 0

variable {s : Finset ℕ} {c : ℕ → ℤ} {n L U B g : ℕ}

private lemma polygon_invert (hn : 0 < n) (hns : n ∈ s) (hc : c n ≠ 0) :
    (n : ℝ) ≤ ∑ m ∈ n.divisors, ‖polygonSum s c m‖ := by
  let f : ℕ → ℂ := fun i ↦ if i ∈ s then (i : ℂ) * c i else 0
  have he (m : ℕ) (hm : 0 < m) : ∑ i ∈ m.divisors, f i = polygonSum s c m := by
    unfold f polygonSum
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext i
    simp [Nat.mem_divisors, hm.ne', and_comm]
  have h := sum_eq_iff_sum_smul_moebius_eq.mp he n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun a b ↦ μ a • polygonSum s c b)] at h
  have h1 : (1 : ℝ) ≤ ‖(c n : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc
  calc
    _ ≤ ‖f n‖ := by
      rw [show f n = _ from ite_eq_left hns, norm_mul, Complex.norm_natCast]
      exact le_mul_of_one_le_right (by positivity) h1
    _ = _ := congrArg norm h.symm
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ by
      rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
      exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one))

private lemma multiples_count {l : ℕ} (hl : 0 < l) (L : ℕ) :
    #((Icc 1 L).filter (l ∣ ·)) * l ≤ L := by
  rw [← Nat.le_div_iff_mul_le hl]
  refine le_trans (card_le_card_of_injOn (t := Icc 1 (L / l)) (· / l) ?_ ?_) (by simp)
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmL⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hd) hl, Nat.div_le_div_right hmL⟩
  · intro i hi j hj hij
    change i / l = j / l at hij
    rw [← Nat.div_mul_cancel (mem_filter.mp hi).2,
      ← Nat.div_mul_cancel (mem_filter.mp hj).2, hij]

private lemma polygon_prefix (hs : ∀ l ∈ s, 0 < l)
    (hB : ∑ l ∈ s, (c l).natAbs ≤ B) (L : ℕ) :
    ∑ m ∈ Icc 1 L, ‖polygonSum s c m‖ ≤ (L : ℝ) * B := by
  calc
    _ ≤ ∑ m ∈ Icc 1 L, ∑ l ∈ s, ‖if l ∣ m then (l : ℂ) * c l else 0‖ :=
      sum_le_sum fun m _ ↦ norm_sum_le _ _
    _ ≤ ∑ l ∈ s, (L : ℝ) * (c l).natAbs := by
      rw [sum_comm]
      refine sum_le_sum fun l hl ↦ ?_
      simp only [apply_ite norm, norm_zero, norm_mul, Complex.norm_natCast, Complex.norm_intCast,
        ← Int.cast_abs, ← Nat.cast_natAbs, ← sum_filter, sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiples_count (hs l hl) L)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (by positivity)


private lemma inv_sq_sum (n : ℕ) :
    ∑ i ∈ Ico 1 (n+1), (1 / (i : ℝ)) ^ 2 ≤ 2 := by
  let f (i : ℕ) := -(2 / (i : ℝ))
  have he (i : ℕ) (hi : i ∈ Ico 1 (n+1)) :
      (1 / (i : ℝ)) ^ 2 ≤ f (i+1) - f i := by
    have h : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    have h' : (0 : ℝ) < i := by linarith
    dsimp [f]
    push_cast
    field_simp
    linarith
  refine (sum_le_sum he).trans ?_
  rw [sum_Ico_sub f (by omega)]
  dsimp [f]
  push_cast
  linarith [show (0 : ℝ) ≤ 2 / (n + 1 : ℝ) by positivity]

private lemma divisor_squares (hn : 0 < n) :
    ∑ m ∈ n.divisors, (m : ℝ)^2 ≤ (n : ℝ)^2 * 2 := by
  rw [← Nat.sum_div_divisors _ (fun m ↦ (m : ℝ)^2)]
  have he (i : ℕ) (hi : i ∈ n.divisors) :
      ((n / i : ℕ) : ℝ) ^ 2 = (n : ℝ)^2 * (1 / (i : ℝ))^2 := by
    have hd := (Nat.mem_divisors.mp hi).1
    have h' : (i : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne'
    rw [← mul_pow, ← mul_div_assoc, mul_one]
    congr 1
    exact (eq_div_iff h').mpr (by exact_mod_cast Nat.div_mul_cancel hd)
  rw [sum_congr rfl he, ← mul_sum]
  have hsub : n.divisors ⊆ Ico 1 (n+1) :=
    fun m hm ↦ mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hm,
      Nat.lt_succ_of_le (Nat.le_of_dvd hn (Nat.mem_divisors.mp hm).1)⟩
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)).trans (inv_sq_sum n))
    (sq_nonneg _)

private lemma large_card (hn : 0 < n) (hL : 0 < L) :
    #(n.divisors.filter (L ≤ ·)) * L ≤ n := by
  rw [← Nat.le_div_iff_mul_le hL]
  refine le_trans (card_le_card_of_injOn (t := Icc 1 (n / L)) (n / ·) ?_ ?_) (by simp)
  · intro m hm
    obtain ⟨hm,hmL⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hm).1)
      (Nat.pos_of_mem_divisors hm), Nat.div_le_div_left hmL hL⟩
  · intro i hi j hj hij
    change n / i = n / j at hij
    rw [← Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hi).1).1 hn.ne',
      ← Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hj).1).1 hn.ne', hij]

private lemma large_modes (A : ℕ → ℂ) (hn : 0 < n) (hnu : n < U)
    (hsmall : ∑ m ∈ Ico L U, ‖A m / (m : ℂ)‖ ^ 2 < 1 / 16) :
    ∑ m ∈ n.divisors.filter (L ≤ ·), ‖A m‖ < (n : ℝ) / 2 := by
  let T := n.divisors.filter (L ≤ ·)
  have ht (m : ℕ) (hm : m ∈ T) := (mem_filter.mp hm).1
  have ht' : T ⊆ Ico L U := fun m hm ↦
    mem_Ico.mpr ⟨(mem_filter.mp hm).2,
      lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.mem_divisors.mp (ht m hm)).1) hnu⟩
  have hA := (sum_le_sum_of_subset_of_nonneg (f := fun m ↦ ‖A m / (m : ℂ)‖^2)
    ht' (fun _ _ _ ↦ sq_nonneg _)).trans hsmall.le
  have hB := (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ ↦ (m : ℝ)^2)
    (show T ⊆ n.divisors from filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)).trans
    (divisor_squares hn)
  have h := (sum_mul_sq_le_sq_mul_sq T (fun m ↦ ‖A m / (m : ℂ)‖) (fun m ↦ (m : ℝ))).trans
    (mul_le_mul hA hB (sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by norm_num))
  have he (m : ℕ) (hm : m ∈ T) : ‖A m / (m : ℂ)‖ * m = ‖A m‖ := by
    rw [norm_div, Complex.norm_natCast, div_mul_cancel₀ _ (by
      exact_mod_cast (Nat.pos_of_mem_divisors (ht m hm)).ne')]
  rw [sum_congr rfl he] at h
  change ∑ m ∈ T, ‖A m‖ < _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  nlinarith [sq_pos_of_pos hn', show 0 ≤ ∑ m ∈ T, ‖A m‖ from sum_nonneg (fun _ _ ↦ norm_nonneg _)]


/-- Every nonzero weight at an index in a wide interval forces a definite
amount of squared angular mass in a slightly larger interval. -/
theorem detect (A : ℕ → ℂ) (hs : ∀ l ∈ s, 0 < l)
    (hB : ∑ l ∈ s, (c l).natAbs ≤ B)
    (hA : ∀ m > 0, ‖polygonSum s c m‖ ≤ ‖A m‖ + g)
    (hL : 0 < L) (hg : 4*g ≤ L)
    (hn : n ∈ s) (hc : c n ≠ 0) (hnL : 4*B*L ≤ n) (hnu : n < U) :
    1 / 16 ≤ ∑ m ∈ Ico L U, ‖A m / (m : ℂ)‖ ^ 2 := by
  by_contra! hsmall
  have hn0 := hs n hn
  let T := n.divisors.filter (L ≤ ·)
  have he := polygon_invert (c := c) hn0 hn hc
  rw [← sum_filter_add_sum_filter_not n.divisors (L ≤ ·)] at he
  have hsub : n.divisors.filter (fun m ↦ ¬ L ≤ m) ⊆ Icc 1 L := fun m hm ↦
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hm).1,
      (lt_of_not_ge (mem_filter.mp hm).2).le⟩
  have hfirst := (sum_le_sum_of_subset_of_nonneg (f := fun m ↦ ‖polygonSum s c m‖)
    hsub (fun _ _ _ ↦ norm_nonneg _)).trans (polygon_prefix hs hB L)
  have hsecond := sum_le_sum (s := T) fun m hm ↦
    hA m (Nat.pos_of_mem_divisors (mem_filter.mp hm).1)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsecond
  have hthird : (#T : ℝ) * (4 * g : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left #T hg).trans (large_card hn0 hL)
  have hfourth := large_modes A hn0 hnu hsmall
  have hlast : (4 : ℝ) * B * L ≤ n := by exact_mod_cast hnL
  dsimp [T] at *
  linarith


/-- Width of one interval on a geometric scale. -/
def ratio (k B : ℕ) := (k+2) * (4*B*B + 1)

/-- Factor by which the sparse witness can be longer than its nontorsion part. -/
def spanFactor (k B : ℕ) := ratio k B ^ (2048*k^2) * 4

private lemma small_interval (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) {k : ℕ} (hk : 0 < k)
    (hbound : ∀ u, ∑ m ∈ Ico 1 u, E m ≤ 64 * (k : ℝ)^2) {F : ℕ → ℕ}
    (hF : 1 ≤ F 0) (hmon : Monotone F) :
    ∃ i < 2048*k^2, ∑ m ∈ Ico (F i) (F (i+1)), E m < 1 / 16 := by
  by_contra! h
  have ht (i : ℕ) (hi : i ≤ 2048*k^2) :
      (i : ℝ) / 16 ≤ ∑ m ∈ Ico 1 (F i), E m := by
    induction i with
    | zero => simpa using sum_nonneg (s := Ico 1 (F 0)) (fun m _ ↦ hE m)
    | succ i ih =>
      rw [← sum_Ico_consecutive E (hF.trans (hmon (Nat.zero_le i))) (hmon (Nat.le_succ i))]
      push_cast
      linarith [ih (Nat.le_of_succ_le hi), h i hi]
  have h1 := (ht _ le_rfl).trans (hbound _)
  push_cast at h1
  nlinarith [sq_pos_of_pos (by exact_mod_cast hk : (0 : ℝ) < k)]

/-- Find a gap in the indices of the signed regular polygons, with quantitative
room for truncation and a bound on the upper endpoint. -/
theorem exponent_gap (A : ℕ → ℂ) (hs : ∀ l ∈ s, 0 < l)
    (hB : ∑ l ∈ s, (c l).natAbs ≤ B)
    (hA : ∀ m > 0, ‖polygonSum s c m‖ ≤ ‖A m‖ + g)
    {k : ℕ} (hk : 0 < k) (hg : 0 < g)
    (hbound : ∀ u, ∑ m ∈ Ico 1 u, ‖A m / (m : ℂ)‖ ^ 2 ≤ 64 * (k : ℝ)^2) :
    ∃ L, g ≤ L ∧ ratio k B * L ≤ spanFactor k B * g ∧
      ∀ n ∈ s, c n ≠ 0 → n < 4*B*L ∨ ratio k B * L ≤ n := by
  let F (i : ℕ) := ratio k B ^ i * (4*g)
  have hR : 0 < ratio k B := by unfold ratio; positivity
  have hmon : Monotone F := fun _ _ h ↦
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR h)
  have hF : 4*g = F 0 := by simp [F]
  obtain ⟨i,hi,h⟩ := small_interval (fun m ↦ ‖A m / (m : ℂ)‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hk hbound (F := F) (by omega) hmon
  have hsuc : F (i+1) = ratio k B * F i := by simp [F, pow_succ', mul_assoc]
  have hL : 4*g ≤ F i := hF.le.trans (hmon (Nat.zero_le i))
  refine ⟨F i, by omega, ?_, ?_⟩
  · rw [← hsuc, spanFactor, mul_assoc]
    exact hmon hi
  · intro n hn hc
    rw [← hsuc]
    by_contra! he
    exact h.not_ge (detect A hs hB hA (by omega) hL hn hc he.1 he.2)

end TruthMines.Results.SparseMahler
