import TruthMines.PolynomialPowerFree.Divisibility
import Mathlib.Data.ZMod.Basic

/-!
# Periodic predictions and integer zeros

The residue count includes the zeros of the polynomial. They must be
removed from the observed counts, at a cost at most the degree for
each modulus. When a full period fits in the range we get a relative
comparison, useful for bounding the residue counts themselves.
-/

open Filter Polynomial Real Finset

noncomputable section

namespace PolynomialPowerFree

def congruence (F : ℤ[X]) (q n : ℕ) : ℝ := if q ∣ value F n then 1 else 0

def rawCount (F : ℤ[X]) (q N : ℕ) : ℝ := ∑ n ∈ range N, congruence F q n

/-- Number of roots in a complete system of residues, with ρ(0) = 0. -/
def rho (F : ℤ[X]) (q : ℕ) : ℝ := rawCount F q q

def frequency (F : ℤ[X]) (k m : ℕ) : ℝ := rho F (m^k) / (m : ℝ)^k

theorem rho_eq_card (F : ℤ[X]) (q : ℕ) :
    rho F q = #((range q).filter (fun n => q ∣ value F n)) := by
  simp [rho, rawCount, congruence]

lemma rho_nonneg (F : ℤ[X]) (q : ℕ) : 0 ≤ rho F q := by rw [rho_eq_card]; positivity

lemma rho_le (F : ℤ[X]) (q : ℕ) : rho F q ≤ q := by
  rw [rho_eq_card]
  exact Nat.cast_le.mpr ((card_filter_le ..).trans_eq (card_range _))

lemma frequency_nonneg (F : ℤ[X]) (k m : ℕ) : 0 ≤ frequency F k m :=
  div_nonneg (rho_nonneg ..) (by positivity)

lemma certifies (F : ℤ[X]) (q n : ℕ) :
    q ∣ value F n ↔ (F.map (Int.castRingHom (ZMod q))).eval (n : ZMod q) = 0 := by
  have he := eval_map_apply (p := F) (Int.castRingHom (ZMod q)) (n : ℤ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at he
  rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]; rfl

lemma periodic (F : ℤ[X]) (q : ℕ) : Function.Periodic (congruence F q) q := by
  intro n
  simp only [congruence, certifies, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma raw_mul (F : ℤ[X]) (q b : ℕ) : rawCount F q (b*q) = b * rho F q := by
  induction b with
  | zero => simp [rawCount]
  | succ b ih =>
    rw [Nat.succ_mul, rawCount, sum_range_add]
    have hi (n : ℕ) : congruence F q (b*q+n) = congruence F q n := by
      rw [add_comm]
      simpa using (periodic F q).nat_mul b n
    simp only [hi, Nat.cast_succ, add_mul, one_mul]
    exact congrArg (· + rho F q) ih

lemma raw_mono (F : ℤ[X]) (q : ℕ) : Monotone (rawCount F q) := by
  intro a b h
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro n _ _
  unfold congruence; split <;> norm_num

lemma raw_sandwich (F : ℤ[X]) (q N : ℕ) (hq : 0 < q) :
    ((N/q : ℕ) : ℝ) * rho F q ≤ rawCount F q N ∧
      rawCount F q N ≤ (((N/q : ℕ) : ℝ) + 1) * rho F q := by
  rw [← raw_mul, ← Nat.cast_succ, ← raw_mul]
  exact ⟨raw_mono _ _ (Nat.div_mul_le_self ..),
    raw_mono _ _ (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hq).le)⟩

lemma relative (F : ℤ[X]) {q N : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    (N : ℝ) * rho F q ≤ 2 * q * rawCount F q N := by
  have hn : (N : ℝ) ≤ 2 * q * ((N/q : ℕ) : ℝ) := by
    have hh : N ≤ 2 * q * (N/q) := by
      have ht := Nat.div_mul_le_self N q
      have hh := Nat.lt_div_mul_add (a := N) hq
      have hg := Nat.le_mul_of_pos_left q (Nat.div_pos hN hq)
      nlinarith
    exact_mod_cast hh
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (rho_nonneg F q)
    _ = _ := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (raw_sandwich F q N hq).1 (by positivity)

lemma Simple.ne_zero {F : ℤ[X]} (hF : Simple F) : F ≠ 0 := by
  intro he
  exact Polynomial.Separable.ne_zero hF (by rw [he, Polynomial.map_zero])

lemma raw_compare {F : ℤ[X]} (hn : F ≠ 0) (k N m : ℕ) :
    actual F k N m ≤ rawCount F (m^k) N ∧
      rawCount F (m^k) N ≤ actual F k N m + F.natDegree := by
  have ht : rawCount F (m^k) N =
      actual F k N m + (#((range N).filter (fun n => value F n = 0)) : ℝ) := by
    rw [← sum_boole, rawCount, actual, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : value F n = 0 <;> simp [hit, congruence, h]
  rw [ht]
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
  apply Nat.cast_le.mpr
  apply count_roots hn
  intro i hi
  exact Int.natAbs_eq_zero.mp (mem_filter.mp hi).2

lemma raw_error (F : ℤ[X]) (k N : ℕ) {m : ℕ} (hm : 0 < m) :
    |rawCount F (m^k) N - N * frequency F k m| ≤ rho F (m^k) := by
  let q := m^k
  have hq : 0 < q := pow_pos hm _
  have hq' := Nat.cast_pos (α := ℝ) |>.mpr hq
  have hl : ((N/q : ℕ) : ℝ) ≤ N/(q : ℝ) := by
    rw [le_div_iff₀ hq']; exact_mod_cast Nat.div_mul_le_self N q
  have hu : N/(q : ℝ) ≤ ((N/q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hq', add_mul, one_mul]; exact_mod_cast (Nat.lt_div_mul_add (a := N) hq).le
  have he : N * frequency F k m = N / (q : ℝ) * rho F q := by
    rw [frequency, show (q : ℝ) = (m : ℝ)^k by simp [q], div_mul_eq_mul_div, mul_div_assoc]
  rw [he]
  obtain ⟨ha,hb⟩ := raw_sandwich F q N hq
  change |rawCount F q N - N / (q : ℝ) * rho F q| ≤ rho F q
  exact abs_sub_le_iff.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hl (rho_nonneg F q)],
    by linarith [mul_le_mul_of_nonneg_right hu (rho_nonneg F q)]⟩

def discrepancy (F : ℤ[X]) (k N m : ℕ) := |actual F k N m - N * frequency F k m|

lemma small_error {F : ℤ[X]} (hn : F ≠ 0) (k N : ℕ) {m : ℕ} (hm : 0 < m) :
    discrepancy F k N m ≤ rho F (m^k) + F.natDegree := by
  obtain ⟨ha,hb⟩ := raw_compare hn k N m
  obtain ⟨hc,hd⟩ := abs_sub_le_iff.mp (raw_error F k N hm)
  exact abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg (α := ℝ) F.natDegree)], by linarith⟩

end PolynomialPowerFree
