import TruthMines.ExponentialRank.Bridge
import Mathlib.Data.Nat.Log

/-! A logarithmic extension suffices. The field size in the transfer
estimate is then polynomial in the number of input slots. -/

namespace TruthMines.ExponentialRank
open Finset
noncomputable section

def overhead (s : ℕ) : ℕ := ((3*s)^4) ^ (Nat.log 2 s + 1)

theorem overhead_pos {s : ℕ} (hs : 0 < s) : 0 < overhead s := by unfold overhead; positivity

variable {F S O : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] [Nonempty S]
  {I : S → Type} [∀ i, Fintype (I i)] [Fintype O]

private theorem small_extension (F : Type) [Field F] [Fintype F]
    {s : ℕ} (hq : Fintype.card F < (3*s)^2) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      (3*s)^2 ≤ Fintype.card K ∧ Fintype.card K ≤ (3*s)^4 := by
  let n := Nat.log (Fintype.card F) ((3*s)^2) + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let : Fact (ringChar F).Prime := ⟨(FiniteField.card F (ringChar F)).choose_spec.1⟩
  let K := FiniteField.Extension F (ringChar F) n
  let : Fintype K := Fintype.ofFinite K
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
  have he : Fintype.card K = Fintype.card F ^ n := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  rw [he]
  refine ⟨(Nat.lt_pow_succ_log_self Fintype.one_lt_card _).le, ?_⟩
  unfold n
  rw [pow_succ, show (3*s)^4 = (3*s)^2 * (3*s)^2 by ring]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ (Nat.ne_of_gt (by omega))) hq.le

theorem from_budget {T : O → (∀ i, I i) → F} {r : ℕ} (h : GeomAtLeast T r)
    {c : ℝ} (hc : Budget (Fintype.card F) c) :
    (r : ℝ) ≤ 2 * overhead (Fintype.card S) * c^Fintype.card S * analyticRank T := by
  let s := Fintype.card S
  have hp := ar_nonneg T
  have hc' : 1 ≤ c := hc.one
  by_cases hq : (3*s)^2 ≤ Fintype.card F
  · have hb : (1 : ℝ) ≤ overhead s := by exact_mod_cast overhead_pos Fintype.card_pos
    refine (ar_large h hq).trans (mul_le_mul_of_nonneg_right ?_ hp)
    exact le_trans (le_mul_of_one_le_right (by norm_num) hb)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc'))
  obtain ⟨K,_,_,_,hl,hu⟩ := small_extension F (not_le.mp hq)
  obtain ⟨n,hn,ht⟩ := transfer K T hc (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hh : (n : ℝ) ≤ (overhead s : ℝ) * c^s := by
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _))
    exact_mod_cast Nat.pow_le_pow_left hu (Nat.log 2 s + 1)
  have he := (ar_large (h.baseChange K) hl).trans
    (mul_le_mul_of_nonneg_left ((ar_transfer ht).trans (mul_le_mul_of_nonneg_right hh hp))
      (by norm_num))
  simpa only [s, mul_assoc] using he

theorem finite_extension (F : Type) [Field F] [Fintype F] (n : ℕ) [NeZero n] :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Module.finrank F K = n ∧ Fintype.card K = Fintype.card F ^ n := by
  let : Fact (ringChar F).Prime := ⟨(FiniteField.card F (ringChar F)).choose_spec.1⟩
  let K := FiniteField.Extension F (ringChar F) n
  let : Fintype K := Fintype.ofFinite K
  have hn := FiniteField.finrank_extension F (ringChar F) n
  exact ⟨K,inferInstance,inferInstance,inferInstance,hn,by
    rw [Module.card_eq_pow_finrank (K := F),hn]⟩

private theorem binary {T : O → (∀ i, I i) → F} {r : ℕ} (h : GeomAtLeast T r)
    (hq : Fintype.card F = 2) :
    (r : ℝ) ≤ 57330 * overhead (Fintype.card S) * (307/100)^Fintype.card S * analyticRank T := by
  obtain ⟨A,_,_,_,ha,ha'⟩ := finite_extension F 3
  obtain ⟨B,_,_,_,hb,hb'⟩ := finite_extension A 2
  obtain ⟨C,_,_,_,hc,hc'⟩ := finite_extension B 2
  norm_num [hq] at ha'
  norm_num [ha'] at hb'
  norm_num [hb'] at hc'
  have h₁ := ar_blocks (by decide) (cubic_rule hq ha) (a := 2178/1000) (by norm_num)
    (by norm_num [Fintype.card_fun]) T
  have h₂ := ar_blocks (by decide) (quadratic_rule ha' hb (by decide))
    (a := 13161/10000) (by norm_num) (by norm_num [Fintype.card_fun]) (extend A T)
  have h₃ := ar_blocks (by decide) (quadratic_rule hb' hc (by decide))
    (a := 10675/10000) (by norm_num) (by norm_num [Fintype.card_fun]) (extend B (extend A T))
  have h₄ := from_budget (((h.baseChange A).baseChange B).baseChange C)
    (budget_large hc'.ge)
  set s := Fintype.card S
  have har := ar_nonneg T
  refine h₄.trans ?_
  calc
    _ ≤ 2 * overhead s * (401/400 : ℝ)^s *
        ((Fintype.card (Unit → Fin 65) * (10675/10000 : ℝ)^s) *
          ((Fintype.card (Unit → Fin 9) * (13161/10000 : ℝ)^s) *
            ((Fintype.card (Bool → Fin 7) * (2178/1000 : ℝ)^s) * analyticRank T))) := by
      exact mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) (by positivity))) (by positivity)
    _ = 57330 * overhead s * ((401/400 : ℝ) * (10675/10000) * (13161/10000) *
        (2178/1000))^s * analyticRank T := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool,
        Nat.cast_pow, mul_pow]
      push_cast
      ring
    _ ≤ _ := by gcongr; norm_num

/-- Uniform in the finite field and all dimensions. The tensor has order
s+1 where s is the number of input blocks. -/
theorem geometric_le_analytic {T : O → (∀ i, I i) → F} {r : ℕ} (h : GeomAtLeast T r) :
    (r : ℝ) ≤ 57330 * overhead (Fintype.card S) * (307/100)^Fintype.card S * analyticRank T := by
  by_cases hq : Fintype.card F = 2
  · exact binary h hq
  have hq' := Fintype.one_lt_card (α := F)
  have har := ar_nonneg T
  refine (from_budget h (budget_three (by omega))).trans ?_
  gcongr <;> norm_num

end
end TruthMines.ExponentialRank
