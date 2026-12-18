module

public import TruthMines.TotallyPadic.Local

/-!
# A degree-sensitive lower bound over the totally p-adic field

Evaluate the minimal polynomial at the p-th power of the argument. Its
value is nonzero and the full local saving holds at every embedding above p.
Average using the product formula for the absolute logarithmic Weil height.
-/

@[expose] public noncomputable section

namespace TruthMines.TotallyPadic

open Core.NumberTheory.Arith Emb Real Finset
open scoped Classical
attribute [local instance] primes_fact

private def L (x : A) (v : Emb A) := v.logsAff (fun _ : Unit ↦ x)

private lemma cost (x : A) : Budget (L x) (height x) :=
  Budget.logsAff Set.finite_range_const

private lemma max_le_exp (x : A) (v : Emb A) : max 1 (v.abv x) ≤ exp (L x v) :=
  max_le (one_le_exp (cost x |>.nonneg v)) (v.abv_le_exp_logsAff Set.finite_range_const ())

private def loss (p : Nat.Primes) (x y : A) (v : Emb A) :=
  v.arch (log 2) + (p.val * L x v + L y v)

private lemma loss_budget (p : Nat.Primes) (x : A) :
    Budget (fun v ↦ ∑ y ∈ conjugates p x, loss p x y v)
      (relativeDegree p x * (log 2 + (p.val + 1 : ℝ) * height x)) := by
  have H (y) (hy : y ∈ conjugates p x) :
      Budget (loss p x y) (log 2 + (p.val + 1 : ℝ) * height x) := by
    have H := (Budget.arch (K := A) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add
      (((cost x).mul (Nat.cast_nonneg (α := ℝ) p.val)).add (cost y))
    rw [height_conjugate hy] at H
    rw [add_mul, one_mul]
    exact H
  simpa only [sum_const, card_conjugates, nsmul_eq_mul] using Budget.sum H

private def value (p : Nat.Primes) (x : A) := ∏ y ∈ conjugates p x, (x ^ p.val - y)

private lemma all_places (p : Nat.Primes) (x : A) (v : Emb A) :
    v.abv (value p x) ≤ exp (∑ y ∈ conjugates p x, loss p x y v) := by
  apply v.abv_prod_le
  intro y _
  apply v.abv_sub_le
  · exact (v.abv_pow_le ((le_max_right ..).trans (max_le_exp x v)) _).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right ((cost y).nonneg v)))
  · exact ((le_max_right ..).trans (max_le_exp y v)).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ((cost x).nonneg v))))

private lemma prime_place (p : Nat.Primes) (x : A) (σ : A →+* PadicAlgCl p.val) :
    let v : Emb A := ⟨some p, σ⟩
    v.abv (value p x) ≤ exp ((∑ y ∈ conjugates p x, loss p x y v) - log p.val) := by
  intro v
  have H : v.abv (value p x) ≤
      (∏ y ∈ conjugates p x, max 1 (v.abv y)) * (1 / (p.val : ℝ)) *
      (max 1 (v.abv x) ^ relativeDegree p x)^p.val := local_gain p σ x
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  have ha : v.arch (log 2) = 0 := by simp [v,arch]
  refine H.trans ?_
  have h1 : (∏ y ∈ conjugates p x, max 1 (v.abv y)) ≤
      exp (∑ y ∈ conjugates p x, L y v) := by
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) (fun y _ ↦ max_le_exp y v)
  have h2 := pow_le_pow_left₀ (pow_nonneg (by positivity : 0 ≤ max 1 (v.abv x))
    (relativeDegree p x)) (pow_le_pow_left₀ (by positivity) (max_le_exp x v)
      (relativeDegree p x)) p.val
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
    (by positivity) (by positivity)).trans_eq ?_
  simp only [loss, ha, zero_add, sum_add_distrib, sum_const, card_conjugates, nsmul_eq_mul]
  rw [← exp_nat_mul, ← exp_nat_mul, one_div, ← exp_log hp, ← exp_neg, ← exp_add, ← exp_add]
  congr 1
  rw [log_exp]
  ring

private def charge (p : Nat.Primes) (v : Emb A) :=
  if v.base = some p then log p.val else 0

/-- All relative degrees, with no restriction on the denominator of x. -/
theorem relative_lower (p : Nat.Primes) {x : A} (h : x^p.val ∉ conjugates p x) :
    log p.val ≤ relativeDegree p x * (log 2 + (p.val + 1 : ℝ) * height x) := by
  have hn : value p x ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ hy ↦ sub_ne_zero.mpr (fun he ↦ h (he.symm ▸ hy)))
  have hb := (loss_budget p x).sub_log (all_places p x)
  have hc : light (charge p) := by
    refine light_of_supported (some p) |log p.val| ?_ (fun _ he ↦ ite_eq_right he)
    intro v
    unfold charge
    split <;> simp
  have he : mean A (charge p) = log p.val := by
    rw [mean_eq_of_supported (f := charge p) (some p) (fun _ h ↦ ite_eq_right h)]
    simp [charge]
    exact localMean_const _
  refine he.symm.trans_le ((mean_mono hc hb.light ?_).trans hb.cost)
  intro v
  unfold charge
  split
  · rename_i hv
    obtain ⟨b, σ⟩ := v
    change b = some p at hv
    subst b
    rw [le_sub_comm]
    exact (log_le_iff_le_exp (AbsoluteValue.pos _ hn)).mpr (prime_place p x σ)
  · exact hb.nonneg v

end TruthMines.TotallyPadic
