module

public import TruthMines.Results.SevenQuadratics.Complete
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Absorb all fixed losses and the divisor function into the saving. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

lemma exponent_count {d p : ℕ} (hd : 0 < d) (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^d ≤ (if p < 2^d then d^d else 1) * p^e := by
  split_ifs with h
  · have hh : e + 1 ≤ d * (e / d + 1) := by
      rw [mul_add,mul_one]
      have := Nat.div_add_mod e d
      have := Nat.mod_lt e hd
      omega
    calc
      _ ≤ (d * 2^(e/d))^d := Nat.pow_le_pow_left
        (hh.trans (Nat.mul_le_mul_left d (Nat.succ_le_of_lt Nat.lt_two_pow_self))) d
      _ = d^d * 2^(e/d*d) := by rw [mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e d)))
  · rw [one_mul]
    calc
      _ ≤ (2^e)^d := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) d
      _ = (2^d)^e := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _

/-- An elementary integer-power form of the divisor bound. -/
lemma divisor_power (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ q : ℕ, 0 < q → #q.divisors ^ d ≤ C * q := by
  refine ⟨(d^d)^(2^d), fun q hq ↦ ?_⟩
  have hc : #(q.primeFactors.filter fun p ↦ p < 2^d) ≤ 2^d := by
    refine le_trans (card_le_card ?_) (card_range (2^d)).le
    exact fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
  rw [Nat.card_divisors hq.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (if p < 2^d then d^d else 1) * p^q.factorization p :=
      prod_le_prod fun _ hp ↦ exponent_count hd (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = (d^d)^#(q.primeFactors.filter fun p ↦ p < 2^d) * q := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
      exact congrArg (fun x ↦ (d^d)^#(q.primeFactors.filter fun p ↦ p < 2^d) * x)
        (Nat.prod_primeFactors_pow_factorization hq.ne').symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos hd _) hc)

lemma divisor_eventual (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ q : ℕ, C ≤ q → 0 < q → (#q.divisors:ℝ) ≤ (q:ℝ)^((d:ℝ)⁻¹) := by
  obtain ⟨C,hC⟩ := divisor_power (d*2) (by omega)
  refine ⟨C,fun q hq hq' ↦ ?_⟩
  apply le_of_pow_le_pow_left₀ (show d*2 ≠ 0 by omega) (by positivity)
  rw [pow_mul _ d 2, pow_mul _ d 2,Real.rpow_inv_natCast_pow (by positivity) hd.ne',
    ← pow_mul, sq (q:ℝ)]
  exact_mod_cast (hC q hq').trans (Nat.mul_le_mul_right q hq)

lemma complete_trivial (Q : Form) {q : ℕ} [NeZero q]
    {f : I → ZMod q → ℂ} {g h : ZMod q → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ∑ r ∈ numerators q, ‖complete Q f g h r‖ ≤ (q:ℝ)^8 := by
  have hc (r : ZMod q) : ‖complete Q f g h r‖ ≤ (q:ℝ)^7 := by
    rw [complete]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p : Pts (ZMod q), (1:ℝ) := by
        apply sum_le_sum
        intro p _
        rw [norm_mul,AddChar.norm_apply, one_mul,norm_mul,norm_mul,norm_prod]
        have hp : ∏ i, ‖f i (p.1 i)‖ ≤ 1 :=
          prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hf _ _)
        exact (mul_le_of_le_one_right (by positivity) (hh _)).trans
          ((mul_le_of_le_one_right (by positivity) (hg _)).trans hp)
      _ = _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Pts,V,I,Fintype.card_prod,
          Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
        ring
  calc
    _ ≤ ∑ _r ∈ numerators q, (q:ℝ)^7 := sum_le_sum fun r _ ↦ hc r
    _ ≤ (q:ℝ) * (q:ℝ)^7 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_le_univ (numerators q)).trans_eq (ZMod.card q)) (by positivity)
    _ = _ := by ring

/-- A power saving at the critical exponent, uniform in all seven input functions. -/
theorem complete_power_saving (Q : Form) (hQ : Q.Generic) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (f : I → ZMod q → ℂ) (g h : ZMod q → ℂ),
    (∀ i x, ‖f i x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
    (q : ℝ) ^ η * ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit,
      ‖complete Q f g h r‖ ≤ C * (q : ℝ) ^ 6 := by
  let d := savingExp Q + 1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨C,hC⟩ := divisor_eventual d hd
  let B := (C:ℝ) + Q.height + 2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨(d:ℝ)⁻¹,by positivity, 8 + B * (B^d)^2, by positivity, ?_⟩
  intro q hq f g h hf hg hh
  let u := (q:ℝ)^((d:ℝ)⁻¹)
  have he : u^d = (q:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  have hu : 0 ≤ u := by unfold u; positivity
  let A := ∑ r ∈ numerators q, ‖complete Q f g h r‖
  change u * A ≤ _
  by_cases hu' : u ≤ B
  · have hq' : (q:ℝ) ≤ B^d := he.symm.le.trans (pow_le_pow_left₀ hu hu' d)
    calc
      _ ≤ B * (q:ℝ)^8 := mul_le_mul hu' (complete_trivial Q hf hg hh)
        (sum_nonneg fun _ _ ↦ norm_nonneg _) hb.le
      _ = B * (q:ℝ)^2 * (q:ℝ)^6 := by ring
      _ ≤ B * (B^d)^2 * (q:ℝ)^6 := by gcongr
      _ ≤ _ := by gcongr; linarith
  have hB : B < u := lt_of_not_ge hu'
  have h2 : 2 < u := by
    unfold B at hB
    linarith [Nat.cast_nonneg (α := ℝ) Q.height, Nat.cast_nonneg (α := ℝ) C]
  let K := ⌊u⌋₊
  have hk : Q.height ≤ K := Nat.le_floor (by unfold B at hB; linarith [Nat.cast_nonneg (α := ℝ) C])
  have ht : #q.divisors ≤ K := by
    apply Nat.le_floor
    apply hC q _ (NeZero.pos _)
    have hc : (C:ℝ) < u := by unfold B at hB; linarith [Nat.cast_nonneg (α := ℝ) Q.height]
    have huq : u ≤ (q:ℝ) := by
      rw [← he]
      exact le_self_pow₀ (by linarith) hd.ne'
    exact_mod_cast hc.le.trans huq
  have hlt : K ^ savingExp Q < q := by
    have hc : (K:ℝ) ^ savingExp Q < (q:ℝ) := by
      rw [← he]
      refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (Nat.floor_le hu) _) ?_
      exact pow_lt_pow_right₀ (by linarith) (Nat.lt_succ_self _)
    exact_mod_cast hc
  have hA : (K:ℝ) * A ≤ 4 * (q:ℝ)^6 := complete_saving hQ hk ht hlt hf hg hh
  have hKu : u ≤ 2 * K := by unfold K; linarith [Nat.lt_floor_add_one u]
  calc
    _ ≤ 2 * K * A := mul_le_mul_of_nonneg_right hKu (sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = 2 * ((K:ℝ) * A) := by ring
    _ ≤ 2 * (4 * (q:ℝ)^6) := by gcongr
    _ = 8 * (q:ℝ)^6 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

end TruthMines.Results.SevenQuadratics
