module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.TotallyPadic.Frobenius

/-!
# Local Weil heights, projective Frobenius gains, and p-adic chordal contraction

Combines three tightly linked local height primitives over `A := AlgebraicClosure ℚ`:
- Single-coordinate local height `localHeight x v := v.logsAff (fun _ : Unit ↦ x)`
  and its budget, mean, and branch formulas.
- Projective `p`-adic Frobenius gain on relative conjugates (`local_gain_iterate`,
  `local_gain`) and the degree-sensitive relative height lower bound (`relative_lower`).
- Projective `p`-adic chordal distance `chord`, single-step Frobenius contraction
  (`chord_step`), and product-level amplification (`truncate`, `amplify`).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.TotallyPadic

open Core.NumberTheory.Arith Emb Polynomial Real Finset
open scoped Classical
attribute [local instance] primes_fact

/-! ## Single-coordinate local height -/

def localHeight (x : A) (v : Emb A) : ℝ := v.logsAff (fun _ : Unit ↦ x)

private lemma budget_localHeight (x : A) : Budget (localHeight x) (height x) :=
  Budget.logsAff Set.finite_range_const

lemma mean_local (x : A) : mean A (localHeight x) = height x :=
  mean_logsAff Set.finite_range_const

lemma local_high {x : A} {v : Emb A} (h : 1 ≤ v.abv x) :
    localHeight x v = log (v.abv x) := by
  have ht := zero_lt_one.trans_le h
  exact le_antisymm (v.logsAff_le (log_nonneg h) (fun _ ↦ (exp_log ht).symm.le))
    ((log_le_iff_le_exp ht).mpr (v.abv_le_exp_logsAff Set.finite_range_const ()))

lemma local_low {x : A} {v : Emb A} (h : v.abv x ≤ 1) :
    localHeight x v = 0 :=
  le_antisymm (v.logsAff_le le_rfl (fun _ ↦ h.trans_eq exp_zero.symm))
    (v.logsAff_nonneg Set.finite_range_const)

lemma local_eq (x : A) (v : Emb A) :
    localHeight x v = log (max 1 (v.abv x)) := by
  rcases le_total 1 (v.abv x) with h | h
  · rw [max_eq_right h, local_high h]
  · rw [max_eq_left h, log_one, local_low h]

/-! ## Local projective Frobenius gain -/

section

variable {p : ℕ} [Fact p.Prime]

lemma coeff_le {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p) (j : ℕ) :
    ‖(∏ i ∈ s, (X - C (f i))).coeff j‖ ≤ ∏ i ∈ s, max 1 ‖f i‖ := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp [coeff_one]; split <;> simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_comm, mul_comm (max _ _)]
    let P := ∏ i ∈ s, (X - C (f i))
    let B := ∏ i ∈ s, max 1 ‖f i‖
    have hB : 0 ≤ B := prod_nonneg fun i _ ↦ by positivity
    have hr (m : ℕ) : ‖P.coeff m * f a‖ ≤ B * max 1 ‖f a‖ := by
      rw [norm_mul]
      exact mul_le_mul (ih m) (le_max_right ..) (norm_nonneg _) hB
    cases j with
    | zero =>
      rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg]
      exact hr 0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine ((PadicAlgCl.isNonarchimedean p) _ _).trans (max_le ?_ ?_)
      · exact (ih j).trans (le_mul_of_one_le_right hB (le_max_left ..))
      · rw [norm_neg]
        exact hr _

lemma scale_powers (z : PadicAlgCl p) (n : ℕ) :
    ∃ t : PadicAlgCl p, ‖t‖ = (max 1 ‖z‖ ^ n)⁻¹ ∧ ∀ i ≤ n, ‖z ^ i * t‖ ≤ 1 := by
  rcases le_total ‖z‖ 1 with h | h
  · refine ⟨1, by simp [max_eq_left h], fun i _ ↦ ?_⟩
    rw [mul_one, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h
  · refine ⟨(z ^ n)⁻¹, by rw [max_eq_right h, norm_inv, norm_pow], fun i hi ↦ ?_⟩
    rw [norm_mul, norm_inv, norm_pow, norm_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ h hi) (by positivity)

private lemma eval_bound (k : ℕ) (P : (PadicAlgCl p)[X]) (z : PadicAlgCl p) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, P.coeff i ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange)
    (hb : ∀ i, ‖P.coeff i‖ ≤ B) (hz : P.eval z = 0) :
    ‖P.eval (z ^ (p ^ k))‖ ≤ B * (1 / (p : ℝ)) * (max 1 ‖z‖ ^ P.natDegree) ^ (p ^ k) := by
  obtain ⟨t, ht, ht'⟩ := scale_powers z P.natDegree
  rw [eval_eq_sum_range] at hz ⊢
  have H := linear_iterate k (s := range (P.natDegree + 1)) P.coeff (fun i ↦ z ^ i * t) hB
    (fun i _ ↦ hc i) (fun i _ ↦ hb i)
    (fun i hi ↦ ht' i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (by simp_rw [← mul_assoc]; rw [← sum_mul, hz, zero_mul])
  simp_rw [mul_pow, pow_right_comm z _ (p ^ k), ← mul_assoc] at H
  rw [← sum_mul, norm_mul, norm_pow, ht, inv_pow, ← div_eq_mul_inv] at H
  exact (div_le_iff₀ (by positivity)).mp H

end

/-- The projective `p`-adic gain for `x` raised to any iterated Frobenius power. -/
theorem local_gain_iterate (k : ℕ) (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) (x : A) :
    ‖σ (∏ y ∈ conjugates p x, (x ^ (p.val ^ k) - y))‖ ≤
      (∏ y ∈ conjugates p x, max 1 ‖σ y‖) * (1 / (p.val : ℝ)) *
      (max 1 ‖σ x‖ ^ relativeDegree p x) ^ (p.val ^ k) := by
  let f := σ.comp (algebraMap (totallyPadic p) A)
  let P := (minpoly (totallyPadic p) x).map f
  have he : P = ∏ y ∈ conjugates p x, (X - C (σ y)) := by
    unfold P f
    rw [← Polynomial.map_map, factorization, Polynomial.map_prod]
    simp
  have hd : P.natDegree = relativeDegree p x := natDegree_map f
  have hx : x ∈ conjugates p x := mem_conjugates.mpr IsConjRoot.refl
  have hz : P.eval (σ x) = 0 := by
    rw [he]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero hx (sub_self _)
  have hc (i : ℕ) :
      P.coeff i ∈ (algebraMap ℚ_[p.val] (PadicAlgCl p.val)).fieldRange := by
    unfold P
    rw [coeff_map]
    exact mem_totallyPadic.mp (Subtype.property _) σ
  have H := eval_bound k P _ (B := ∏ y ∈ conjugates p x, max 1 ‖σ y‖)
    (prod_nonneg fun _ _ ↦ by positivity) hc (fun i ↦ he ▸ coeff_le _ σ i) hz
  rw [hd, he] at H
  simpa only [map_prod, map_sub, map_pow, eval_prod, eval_sub, eval_X, eval_C] using H

private theorem local_gain (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) (x : A) :
    ‖σ (∏ y ∈ conjugates p x, (x ^ p.val - y))‖ ≤
      (∏ y ∈ conjugates p x, max 1 ‖σ y‖) * (1 / (p.val : ℝ)) *
      (max 1 ‖σ x‖ ^ relativeDegree p x) ^ p.val := by
  simpa only [pow_one] using local_gain_iterate 1 p σ x

/-! ## Degree-sensitive lower bound over the totally `p`-adic field -/

private lemma max_le_exp (x : A) (v : Emb A) : max 1 (v.abv x) ≤ exp (localHeight x v) :=
  max_le (one_le_exp ((budget_localHeight x).nonneg v))
    (v.abv_le_exp_logsAff Set.finite_range_const ())

private def loss (p : Nat.Primes) (x y : A) (v : Emb A) :=
  v.arch (log 2) + (p.val * localHeight x v + localHeight y v)

private lemma loss_budget (p : Nat.Primes) (x : A) :
    Budget (fun v ↦ ∑ y ∈ conjugates p x, loss p x y v)
      (relativeDegree p x * (log 2 + (p.val + 1 : ℝ) * height x)) := by
  have H (y) (hy : y ∈ conjugates p x) :
      Budget (loss p x y) (log 2 + (p.val + 1 : ℝ) * height x) := by
    have H := (Budget.arch (K := A) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
      (((budget_localHeight x).mul (Nat.cast_nonneg (α := ℝ) p.val)).add (budget_localHeight y))
    rw [height_conjugate hy] at H
    rw [add_mul, one_mul]
    exact H
  simpa only [sum_const, card_conjugates, nsmul_eq_mul] using Budget.sum H

private def frobValue (p : Nat.Primes) (x : A) := ∏ y ∈ conjugates p x, (x ^ p.val - y)

private lemma all_places (p : Nat.Primes) (x : A) (v : Emb A) :
    v.abv (frobValue p x) ≤ exp (∑ y ∈ conjugates p x, loss p x y v) := by
  apply v.abv_prod_le
  intro y _
  apply v.abv_sub_le
  · exact (v.abv_pow_le ((le_max_right ..).trans (max_le_exp x v)) _).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right ((budget_localHeight y).nonneg v)))
  · exact ((le_max_right ..).trans (max_le_exp y v)).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) ((budget_localHeight x).nonneg v))))

private lemma prime_place (p : Nat.Primes) (x : A) (σ : A →+* PadicAlgCl p.val) :
    let v : Emb A := ⟨some p, σ⟩
    v.abv (frobValue p x) ≤ exp ((∑ y ∈ conjugates p x, loss p x y v) - log p.val) := by
  intro v
  have H : v.abv (frobValue p x) ≤
      (∏ y ∈ conjugates p x, max 1 (v.abv y)) * (1 / (p.val : ℝ)) *
      (max 1 (v.abv x) ^ relativeDegree p x) ^ p.val := local_gain p σ x
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  have ha : v.arch (log 2) = 0 := by simp [v, arch]
  refine H.trans ?_
  have h1 : (∏ y ∈ conjugates p x, max 1 (v.abv y)) ≤
      exp (∑ y ∈ conjugates p x, localHeight y v) := by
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

/-- All relative degrees, with no restriction on the denominator of `x`. -/
theorem relative_lower (p : Nat.Primes) {x : A} (h : x ^ p.val ∉ conjugates p x) :
    log p.val ≤ relativeDegree p x * (log 2 + (p.val + 1 : ℝ) * height x) := by
  have hn : frobValue p x ≠ 0 :=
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

/-! ## Projective `p`-adic chordal distance and Frobenius amplification -/

section

variable {ι : Type*} {p : ℕ} [hp : Fact p.Prime]

def chord (x y : PadicAlgCl p) : ℝ := ‖x - y‖ / (max 1 ‖x‖ * max 1 ‖y‖)

lemma chord_nonneg (x y : PadicAlgCl p) : 0 ≤ chord x y := by unfold chord; positivity

lemma chord_le (x y : PadicAlgCl p) : chord x y ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  have h := PadicAlgCl.isNonarchimedean p x (-y)
  rw [← sub_eq_add_neg, norm_neg] at h
  exact h.trans (max_le
    ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..)))
    ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))))

private lemma bound_sum (s : Finset ι) (f : ι → PadicAlgCl p)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  rcases s.eq_empty_or_nonempty with h | h
  · simpa only [h, sum_empty, norm_zero] using hb
  · exact ((PadicAlgCl.isNonarchimedean p).apply_sum_le_sup h).trans (sup'_le _ _ hf)

private lemma lipschitz {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply bound_sum _ _ zero_le_one
  intro i _
  rw [norm_mul, norm_pow, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (pow_le_one₀ (norm_nonneg _) hy)

private lemma integral_step {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x ^ p - y ^ p‖ ≤ ‖x - y‖ * max (1 / (p : ℝ)) ‖x - y‖ := by
  let S := ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i)
  have h : ‖S - p * y ^ (p - 1)‖ ≤ ‖x - y‖ := by
    have hc : ∑ _i ∈ range p, y ^ (p - 1) = p * y ^ (p - 1) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    unfold S
    rw [← hc, ← sum_sub_distrib]
    apply bound_sum _ _ (norm_nonneg _)
    intro i hi
    have hi' := mem_range.mp hi
    have he : x ^ i * y ^ (p - 1 - i) - y ^ (p - 1) = (x ^ i - y ^ i) * y ^ (p - 1 - i) := by
      rw [sub_mul, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
    rw [he, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans
      (lipschitz hx hy i)
  have H := PadicAlgCl.isNonarchimedean p ((p : PadicAlgCl p) * y ^ (p - 1)) (S - p * y ^ (p - 1))
  rw [add_sub_cancel, norm_mul, norm_prime, norm_pow] at H
  rw [← geom_sum₂_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (H.trans (max_le_max
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy)) h)) (norm_nonneg _)

lemma normalize (x : PadicAlgCl p) : ∃ t : PadicAlgCl p, ‖t‖ = max 1 ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · exact ⟨1, by rw [max_eq_left h, norm_one]⟩
  · exact ⟨x, (max_eq_right h).symm⟩

lemma max_power (x : PadicAlgCl p) (n : ℕ) : max 1 ‖x ^ n‖ = max 1 ‖x‖ ^ n := by
  rw [norm_pow]
  rcases le_total ‖x‖ 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]

private theorem chord_step (x y : PadicAlgCl p) :
    chord (x ^ p) (y ^ p) ≤ chord x y * max (1 / (p : ℝ)) (chord x y) := by
  obtain ⟨a, ha⟩ := normalize x
  obtain ⟨b, hb⟩ := normalize y
  have hn : ‖a * b‖ = max 1 ‖x‖ * max 1 ‖y‖ := by rw [norm_mul, ha, hb]
  have hx : ‖x / (a * b)‖ ≤ 1 := by
    rw [norm_div, hn]
    apply div_le_one_of_le₀ _ (by positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  have hy : ‖y / (a * b)‖ ≤ 1 := by
    rw [norm_div, hn]
    apply div_le_one_of_le₀ _ (by positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  have H := integral_step hx hy
  rw [div_pow, div_pow, ← sub_div, ← sub_div, norm_div, norm_div, norm_pow, hn, mul_pow] at H
  unfold chord
  rw [max_power, max_power]
  exact H

lemma truncate {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, d i ≤ 1) (h : ∏ i ∈ s, d i ≤ u) :
    ∏ i ∈ s, max u (d i) ≤ u := by
  by_cases H : ∀ i ∈ s, u ≤ d i
  · rwa [prod_congr rfl (fun i hi ↦ max_eq_right (H i hi))]
  push Not at H
  obtain ⟨j, hj, hj'⟩ := H
  have hh : ∏ i ∈ s, max u (d i) ≤ ∏ i ∈ s, if i = j then u else 1 := by
    refine prod_le_prod₀ (fun _ _ ↦ hu.trans (le_max_left ..)) ?_
    intro i hi
    split
    · subst i; exact (max_eq_left hj'.le).le
    · exact max_le hu' (hd i hi)
  simpa only [prod_ite_eq', ite_eq_left hj] using hh

theorem amplify (s : Finset ι) (x : PadicAlgCl p) (y : ι → PadicAlgCl p)
    (h : ∏ i ∈ s, chord x (y i) ≤ 1 / (p : ℝ)) (k : ℕ) :
    ∏ i ∈ s, chord (x ^ (p ^ k)) ((y i) ^ (p ^ k)) ≤ (1 / (p : ℝ)) ^ (k + 1) := by
  induction k with
  | zero => simpa only [pow_zero, pow_one, zero_add] using h
  | succ k ih =>
    have hu : 1 / (p : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hp.out.one_lt.le) (by positivity)
    have ht := truncate (by positivity) hu s (fun i ↦ chord (x ^ (p ^ k)) ((y i) ^ (p ^ k)))
      (fun i _ ↦ chord_le ..) (ih.trans (pow_le_of_le_one (by positivity) hu (Nat.succ_ne_zero _)))
    rw [pow_succ (1 / (p : ℝ)) (k + 1), pow_succ p k]
    simp_rw [pow_mul]
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ chord_nonneg ..)
      (fun i _ ↦ chord_step (x ^ (p ^ k)) ((y i) ^ (p ^ k)))) ?_
    rw [prod_mul_distrib]
    exact mul_le_mul ih ht (prod_nonneg fun _ _ ↦ (by positivity : 0 ≤ 1 / (p : ℝ)).trans
      (le_max_left ..)) (by positivity)

end

end TruthMines.Core.NumberTheory.TotallyPadic
