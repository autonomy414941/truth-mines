import TruthMines.SquarefreeBoxes.Periods

/-! # Boundary and zero errors in a cube -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {N m : ℕ}

def degree (F : MvPolynomial α ℤ) := (MvPolynomial.map (Int.castRingHom ℚ) F).totalDegree

lemma zero_error {F : MvPolynomial α ℤ} (hF : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0)
    (hN : 0 < N) (m : ℕ) :
    (N : ℝ) * |actual F N m - raw F (m^2) N| ≤ degree F * (N : ℝ)^Fintype.card α := by
  let s := residues F (m^2) N
  let z := s.filter (fun x => ¬output F x ≠ 0)
  have he : #(hits F N m) + #z = #s := by
    have hh := card_filter_add_card_filter_not (s := s) (fun x => output F x ≠ 0)
    have h : hits F N m = s.filter (fun x => output F x ≠ 0) := by
      ext x
      simp only [s, residues, hits, mem_filter, Nat.cast_pow]
      tauto
    rwa [h]
  have hz : #z * N ≤ degree F * N^Fintype.card α := by
    apply zeros_bound hF hN
    intro x hx
    obtain ⟨hs,ho⟩ := mem_filter.mp hx
    refine ⟨(mem_filter.mp hs).1,?_⟩
    rw [aeval_eq_eval]
    change eval (fun i => (x i : ℚ)) _ = 0
    rw [← output_cast, not_not.mp ho, Int.cast_zero]
  have he' : actual F N m + #z = raw F (m^2) N := by
    unfold actual raw
    exact_mod_cast he
  rw [← he', sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  exact_mod_cast hz

lemma block (F : MvPolynomial α ℤ) (hm : 0 < m) (b : ℕ) :
    raw F (m^2) (b*m^2) = ((b*m^2 : ℕ) : ℝ)^Fintype.card α * frequency F m := by
  rw [raw_mul F (by positivity) b, frequency, Nat.cast_mul, Nat.cast_pow, mul_pow]
  field_simp

lemma enclose (F : MvPolynomial α ℤ) (hm : 0 < m) (hn : m^2 ≤ N) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ (N : ℝ) ∧ (N : ℝ) ≤ a + (m : ℝ)^2 ∧ (m : ℝ)^2 ≤ a ∧
      a^Fintype.card α * frequency F m ≤ raw F (m^2) N ∧
      raw F (m^2) N ≤ (a + (m : ℝ)^2)^Fintype.card α * frequency F m := by
  let b := N / m^2
  have hp := pow_pos hm 2
  have h₁ : b*m^2 ≤ N := Nat.div_mul_le_self _ _
  have h₂ : N ≤ (b+1)*m^2 := by rw [mul_comm]; exact (Nat.lt_mul_div_succ N hp).le
  have he : ((b*m^2 : ℕ) : ℝ) + (m : ℝ)^2 = (((b+1)*m^2 : ℕ) : ℝ) := by
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_pow (α := ℝ) m]
  refine ⟨(b*m^2 : ℕ), Nat.cast_nonneg _, by exact_mod_cast h₁, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact_mod_cast h₂
  · exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.div_pos hn hp)
  · rw [← block F hm b]
    exact raw_mono F _ h₁
  · rw [he, ← block F hm (b+1)]
    exact raw_mono F _ h₂

lemma relative (F : MvPolynomial α ℤ) (hm : 0 < m) (hn : m^2 ≤ N) :
    (N : ℝ)^Fintype.card α * frequency F m ≤ 2^Fintype.card α * raw F (m^2) N := by
  obtain ⟨a,ha,-,h,h',hl,-⟩ := enclose F hm hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (frequency_nonneg ..)

def boundary (n : ℕ) : ℝ := n * 2^(n-1)

lemma volume_error {a b q : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hq : 0 ≤ q) (hl : q ≤ b)
    {n : ℕ} (hn : 0 < n) :
    b * ((a+q)^n - a^n) ≤ boundary n * q * b^n := by
  have he := (le_abs_self _).trans (abs_pow_sub_pow_le (a+q) a n)
  rw [add_sub_cancel_left, abs_of_nonneg hq, abs_of_nonneg (add_nonneg ha hq),
    abs_of_nonneg ha, max_eq_left (le_add_of_nonneg_right hq)] at he
  apply (mul_le_mul_of_nonneg_left he (ha.trans hb)).trans
  calc
    _ ≤ b * (q * n * (2*b)^(n-1)) := by
      have := ha.trans hb
      gcongr; linarith
    _ = _ := by
      rw [mul_pow, boundary, show b^n = b^(n-1) * b by rw [← pow_succ, Nat.sub_add_cancel hn]]
      ring

def discrepancy (F : MvPolynomial α ℤ) (N m : ℕ) :=
  |actual F N m - (N : ℝ)^Fintype.card α * frequency F m|

theorem small_error [Nonempty α] {F : MvPolynomial α ℤ}
    (hF : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0) (hm : 0 < m) (hn : m^2 ≤ N) :
    (N : ℝ) * discrepancy F N m ≤ (N : ℝ)^Fintype.card α *
      (degree F + boundary (Fintype.card α) * ((m : ℝ)^2 * frequency F m)) := by
  obtain ⟨a,ha,hl,hu,-,h₁,h₂⟩ := enclose F hm hn
  have hf := frequency_nonneg F m
  have he := abs_sub_le_of_le_of_le h₁ h₂
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl _) hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _) hf)
  rw [← sub_mul] at he
  have h := mul_le_mul_of_nonneg_right (volume_error ha hl
    (by positivity : 0 ≤ (m : ℝ)^2) (by exact_mod_cast hn) (Fintype.card_pos (α := α))) hf
  unfold discrepancy
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (raw F (m^2) N) _) (Nat.cast_nonneg N)).trans
  rw [mul_add]
  have hn' := (pow_pos hm 2).trans_le hn
  linarith only [zero_error hF hn' m, mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α := ℝ) N), h]

end SquarefreeBoxes
