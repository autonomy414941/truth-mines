module

public import TruthMines.StrongCancellation.Cumulative
public import TruthMines.StrongCancellation.Tangent
public import TruthMines.StrongCancellation.Marginals

/-!
# Entropy at a threshold drawn from the same distribution

Fix a letter x. At each other output letter only one of the
two projections can have positive probability, and this equals
its original mass. At x there are two cumulative masses.
Average the resulting identity over x and use the tie penalty.
-/

@[expose] public section

noncomputable section

namespace TruthMines.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {m : ℕ} (p : Law (Fin m))

private theorem lower_mass (x : Fin m) :
    p.cell (fun y ↦ x ⊔ y) x = cdf p x.val + p.w x := by
  rw [← cdf_succ,Law.cell,cdf]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and,sup_eq_left]
  exact (show y ≤ x ↔ y.val < x.val+1 from Nat.lt_succ_iff.symm)

private theorem upper_mass (x : Fin m) :
    p.cell (fun y ↦ x ⊓ y) x = 1 - cdf p x.val := by
  rw [Law.cell,cdf,eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ ((sum_filter_add_sum_filter_not univ
    (fun y : Fin m ↦ y.val < x.val) p.w).trans p.total)
  refine congrArg (_ + ·) (sum_congr ?_ (fun _ _ ↦ rfl))
  ext y
  simp only [mem_filter,mem_univ,true_and,inf_eq_left,not_lt]
  rfl

private theorem at_letter (x z : Fin m) :
    negMulLog (p.cell (fun y ↦ x ⊔ y) z) + negMulLog (p.cell (fun y ↦ x ⊓ y) z) =
      negMulLog (p.w z) + if z = x then extra (p.w x) (cdf p x.val) else 0 := by
  rcases lt_trichotomy z x with hz|rfl|hz
  · have h₁ (y : Fin m) : x ⊔ y ≠ z :=
      (hz.trans_le le_sup_left).ne'
    have h₂ (y : Fin m) : x ⊓ y = z ↔ y = z := by
      by_cases hy : y ≤ x
      · rw [inf_eq_right.mpr hy]
      rw [inf_eq_left.mpr (le_of_not_ge hy)]
      exact iff_of_false hz.ne' (fun h ↦ hy (h.le.trans hz.le))
    simp [Law.cell,sum_filter,h₁,h₂,hz.ne]
  · rw [lower_mass,upper_mass,ite_eq_left rfl,extra]
    ring
  have h₁ (y : Fin m) : x ⊓ y ≠ z := (inf_le_left.trans_lt hz).ne
  have h₂ (y : Fin m) : x ⊔ y = z ↔ y = z := by
    by_cases hy : x ≤ y
    · rw [sup_eq_right.mpr hy]
    rw [sup_eq_left.mpr (le_of_not_ge hy)]
    exact iff_of_false hz.ne (fun h ↦ hy (hz.le.trans h.ge))
  simp [Law.cell,sum_filter,h₁,h₂,hz.ne']

theorem threshold (x : Fin m) :
    p.info (fun y ↦ x ⊔ y) + p.info (fun y ↦ x ⊓ y) =
      ∑ z, negMulLog (p.w z) + extra (p.w x) (cdf p x.val) := by
  rw [info_sum,info_sum,← sum_add_distrib]
  simp_rw [at_letter p x]
  rw [sum_add_distrib]
  simp

/-- An upper bound for the sum of the two conditional entropies, in nats. -/
def cost (m : ℕ) := 1/2 + m*corrected (1/(m:ℝ))

theorem expected (hm : 2 ≤ m) :
    p.mean (fun x ↦ p.info (fun y ↦ x ⊔ y) + p.info (fun y ↦ x ⊓ y)) ≤ cost m := by
  simp_rw [threshold]
  rw [Law.add,Law.const,Law.mean,cost]
  have he := corrected_sum hm p
  simp only [corrected,sum_sub_distrib] at he ⊢
  linarith only [he,cumulative p]

theorem for_symbol {Ω : Type} [Fintype Ω] (q : Law Ω) (f : Ω → Fin m) (hm : 2 ≤ m) :
    q.mean (fun x ↦ q.info (fun y ↦ f x ⊔ f y) + q.info (fun y ↦ f x ⊓ f y)) ≤ cost m := by
  have he := expected (q.observe f) hm
  rw [Law.mean_observe] at he
  refine le_trans (le_of_eq ?_) he
  apply q.congr
  intro x _
  rw [info_comp q f (fun z ↦ f x ⊔ z),info_comp q f (fun z ↦ f x ⊓ z)]


theorem cost_upper (hm : 2 ≤ m) : cost m ≤ log m + 1/2 := by
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have he : (m:ℝ) * negMulLog (1/(m:ℝ)) = log m := by
    simp only [negMulLog_def,log_div one_ne_zero hp.ne',log_one]
    field_simp
    ring
  have hu := area_nonneg (x := 1/(m:ℝ)) (by positivity)
    (div_le_self (by norm_num) (by linarith))
  rw [cost,corrected]
  linarith only [he,mul_nonneg hp.le hu]


end TruthMines.StrongCancellation
