import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import TruthMines.NumberFieldNonWieferich.CyclotomicPlaceOrder
import TruthMines.NumberFieldNonWieferich.AdelicHeightAndMasserAbc

/-!
# Quantitative Progression Lower Bound for Base-`α` Non-Wieferich Places

Assuming `NumberFieldAbcOn K` (or equivalently `MasserNumberFieldAbcOn K`), this module proves
our main theorem: for **every** algebraic number field `K` (without assuming `K / ℚ` is Galois),
every `k ≥ 1`, and every nonzero non-root-of-unity `α : 𝓞 K`,
`#{𝔭 : Nm(𝔭) ≤ x, Nm(𝔭) ≡ 1 [MOD k], α ∉ 𝔭, α ^ (Nm(𝔭) - 1) ≢ 1 (mod 𝔭²)} ≥
  log x / (2 * k * [K : ℚ] * h_K(α)) - C_{K, α, k}`,
without Galois or `|σ(α)| ≥ 2` hypotheses and without Siegel's theorem or Baker's linear forms
in logarithms, and yielding the exact `iff` characterization of infinitude (`α ≠ 0 ∧ ¬ IsOfFinOrder α`).
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldNonWieferich

open NumberField
open TruthMines.NumberFieldNonWieferich.Arith
open TruthMines.NumberFieldSubexponentialAbc
open scoped Classical BigOperators

/-! ## Section 1: Elementary Multiplicative Inequalities for `φ`, `σ₁`, `τ` -/

section MultiplicativeBounds

lemma totient_le_totient_mul_left {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    Nat.totient r ≤ Nat.totient (k * r) :=
  Nat.le_of_dvd (Nat.totient_pos.mpr (mul_pos hk hr))
    (Nat.totient_dvd_of_dvd (dvd_mul_left r k))

lemma divisors_mul_subset_image {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    (k * r).divisors ⊆ (k.divisors ×ˢ r.divisors).image (fun p => p.1 * p.2) := by
  intro d hd
  have hd_dvd : d ∣ k * r := Nat.dvd_of_mem_divisors hd
  set g := Nat.gcd d k
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d k
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right d k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hk
  have hcop : Nat.Coprime (d / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' hg_dvd_d).symm
  have hk_eq : k = g * (k / g) := (Nat.mul_div_cancel' hg_dvd_k).symm
  have hdvd_mul : g * (d / g) ∣ g * ((k / g) * r) := by
    rw [← hd_eq, ← mul_assoc, ← hk_eq]
    exact hd_dvd
  have hdg_dvd_kr : d / g ∣ (k / g) * r := (mul_dvd_mul_iff_left hg_pos.ne').mp hdvd_mul
  have hdg_dvd_r : d / g ∣ r := hcop.dvd_of_dvd_mul_left hdg_dvd_kr
  refine Finset.mem_image.mpr ⟨(g, d / g), Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨hg_dvd_k, hk.ne'⟩, Nat.mem_divisors.mpr ⟨hdg_dvd_r, hr.ne'⟩⟩,
    hd_eq.symm⟩

lemma sigmaOne_mul_le {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    sigmaOne (k * r) ≤ sigmaOne k * sigmaOne r := by
  unfold sigmaOne
  calc
    ∑ d ∈ (k * r).divisors, d
      ≤ ∑ d ∈ (k.divisors ×ˢ r.divisors).image (fun p => p.1 * p.2), d :=
        Finset.sum_le_sum_of_subset (divisors_mul_subset_image hk hr)
    _ ≤ ∑ p ∈ k.divisors ×ˢ r.divisors, p.1 * p.2 := by
        classical
        induction (k.divisors ×ˢ r.divisors) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.image_insert, Finset.sum_insert ha]
          by_cases hmem : a.1 * a.2 ∈ s.image (fun p => p.1 * p.2)
          · rw [Finset.insert_eq_of_mem hmem]; omega
          · rw [Finset.sum_insert hmem]; omega
    _ = (∑ a ∈ k.divisors, a) * ∑ b ∈ r.divisors, b := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]

lemma tauCount_mul_le {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    tauCount (k * r) ≤ tauCount k * tauCount r := by
  unfold tauCount
  calc
    (k * r).divisors.card
      ≤ ((k.divisors ×ˢ r.divisors).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card (divisors_mul_subset_image hk hr)
    _ ≤ (k.divisors ×ˢ r.divisors).card := Finset.card_image_le
    _ = k.divisors.card * r.divisors.card := Finset.card_product _ _

lemma tauCount_le_two_mul_sqrt {n : ℕ} (hn : 0 < n) :
    (tauCount n : ℝ) ≤ 2 * Real.sqrt n := by
  have hsplit : n.divisors.card ≤ 2 * Nat.sqrt n := by
    let S₁ := n.divisors.filter fun d => d ^ 2 ≤ n
    let S₂ := n.divisors.filter fun d => n < d ^ 2
    have hcard_eq : n.divisors.card = S₁.card + S₂.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := n.divisors) (p := fun d => d ^ 2 ≤ n)]
      simp [S₁, S₂, not_le]
    have hS1_sub : S₁ ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro d hd
      simp only [S₁, Finset.mem_filter, Nat.mem_divisors] at hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hd.1)
      exact Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_sqrt.mpr (by simpa [sq] using hd.2)⟩
    have hS1_le : S₁.card ≤ Nat.sqrt n := by
      calc
        S₁.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hS1_sub
        _ = Nat.sqrt n := by simp
    have hS2_le : S₂.card ≤ Nat.sqrt n := by
      have hinj : ∀ d₁ ∈ S₂, ∀ d₂ ∈ S₂, n / d₁ = n / d₂ → d₁ = d₂ := by
        intro d₁ hd₁ d₂ hd₂ heq
        have h1 : d₁ ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
        have h2 : d₂ ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
        have hmul1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' h1
        have hmul2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' h2
        have hnd1_pos : 0 < n / d₁ :=
          Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmul1; exact hn.ne' hmul1.symm
        rw [← heq] at hmul2
        exact mul_right_cancel₀ hnd1_pos.ne' (hmul1.trans hmul2.symm)
      have himg_sub : S₂.image (fun d => n / d) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        simp only [S₂, Finset.mem_filter, Nat.mem_divisors] at hd
        have hd_dvd : d ∣ n := hd.1.1
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hq_pos : 0 < n / d :=
          Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmul; exact hn.ne' hmul.symm
        have hq_lt_d : n / d < d := by
          by_contra hge
          have hle : d ≤ n / d := not_lt.mp hge
          have hsq_le : d * d ≤ d * (n / d) := Nat.mul_le_mul_left d hle
          rw [hmul, ← sq] at hsq_le
          exact not_lt.mpr hsq_le hd.2
        have hq_sq : (n / d) * (n / d) ≤ n := by
          calc
            (n / d) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ hq_lt_d.le
            _ = n := hmul
        exact Finset.mem_Icc.mpr ⟨hq_pos, Nat.le_sqrt.mpr hq_sq⟩
      calc
        S₂.card = (S₂.image (fun d => n / d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card himg_sub
        _ = Nat.sqrt n := by simp
    omega
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt' (by positivity)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
  unfold tauCount
  have hcast : (n.divisors.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast hsplit
  linarith

/-- Telescoping bound `∑_{n ∈ Icc 2 N} 1 / (n * (n - 1)) ≤ 1`. -/
lemma sum_inv_mul_pred_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst hN; simp
    · have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : N + 1 ∉ Finset.Icc 2 N := by simp
      have htel :
          ∀ n ∈ Finset.Icc 2 (N + 1),
            (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
        intro n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1
          exact_mod_cast this
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hn0, hn1]
        ring
      have hsum_tel :
          ∀ (M : ℕ), 1 ≤ M → (∑ n ∈ Finset.Icc 2 M, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
            1 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ihM =>
          by_cases hM0 : M = 0
          · subst hM0; simp
          · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
            have hIccM : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnotM : M + 1 ∉ Finset.Icc 2 M := by simp
            rw [hIccM, Finset.sum_insert hnotM, ihM hM1]
            push_cast
            ring
      have h1 :
          (∑ n ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
            1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl htel, hsum_tel (N + 1) (by omega)]
      rw [h1]
      have hpos : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- For every `R : ℕ`, at least `R / 2` integers `r ∈ Icc 1 R` satisfy both
`Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ)` and `(sigmaOne r : ℝ) < 8 * (r : ℝ)`. -/
lemma card_good_totient_sigmaOne_ge (R : ℕ) :
    R / 2 ≤
      ((Finset.Icc 1 R).filter fun (r : ℕ) =>
        Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧
        (sigmaOne r : ℝ) < 8 * (r : ℝ)).card := by
  let S : Finset ℕ := Finset.Icc 1 R
  let f : ℕ → ℝ := fun r => ∑ p ∈ r.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
  have hf_nn : ∀ r, 0 ≤ f r := by
    intro r
    refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  -- 1. `∑ r ∈ S, f r ≤ R`
  have hsum_f_le : ∑ r ∈ S, f r ≤ (R : ℝ) := by
    by_cases hR0 : R = 0
    · subst hR0; simp [S]
    · let P := S.filter Nat.Prime
      have hf_eq : ∀ r ∈ S, f r = ∑ p ∈ P, if p ∣ r then (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
        intro r hr
        have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p
        rw [Nat.mem_primeFactors]
        simp only [P, S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hp_pr, hp_dvd, _⟩
          exact ⟨⟨⟨hp_pr.pos, (Nat.le_of_dvd hr_pos hp_dvd).trans (Finset.mem_Icc.mp hr).2⟩, hp_pr⟩,
            hp_dvd⟩
        · rintro ⟨⟨⟨_, _⟩, hp_pr⟩, hp_dvd⟩
          exact ⟨hp_pr, hp_dvd, hr_pos.ne'⟩
      rw [Finset.sum_congr rfl hf_eq, Finset.sum_comm]
      have hterm :
          ∀ p ∈ P, (∑ r ∈ S, if p ∣ r then (1 : ℝ) / ((p : ℝ) - 1) else 0) ≤
            (R : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        intro p hp
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_pos : 0 < p := hp_pr.pos
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hmult_card : (S.filter (fun r => p ∣ r)).card = R / p := by
          have heq : S.filter (fun r => p ∣ r) = (Finset.Icc 1 (R / p)).image (fun q => p * q) := by
            ext r
            simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
            constructor
            · rintro ⟨⟨hr1, hrR⟩, q, rfl⟩
              refine ⟨q, ⟨?_, ?_⟩, rfl⟩
              · by_contra hq0
                have hq_eq : q = 0 := by omega
                rw [hq_eq, mul_zero] at hr1
                omega
              · exact Nat.le_div_iff_mul_le hp_pos |>.mpr (by simpa [mul_comm] using hrR)
            · rintro ⟨q, ⟨hq1, hqR⟩, rfl⟩
              refine ⟨⟨Nat.mul_pos hp_pos hq1, ?_⟩, dvd_mul_right p q⟩
              calc
                p * q ≤ p * (R / p) := Nat.mul_le_mul_left p hqR
                _ ≤ R := Nat.mul_div_le R p
          rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne')]
          simp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult_card]
        have hdiv_le : ((R / p : ℕ) : ℝ) ≤ (R : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self R p
        have hinv_nn : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        calc
          ((R / p : ℕ) : ℝ) * (1 / ((p : ℝ) - 1)) ≤ ((R : ℝ) / (p : ℝ)) * (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hdiv_le hinv_nn
          _ = (R : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp_pos.ne', hp1_ne]
      calc
        ∑ p ∈ P, ∑ r ∈ S, (if p ∣ r then (1 : ℝ) / ((p : ℝ) - 1) else 0)
          ≤ ∑ p ∈ P, (R : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 2 R, (R : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro p hp
              have hp_mem := Finset.mem_filter.mp hp
              exact Finset.mem_Icc.mpr ⟨hp_mem.2.two_le, (Finset.mem_Icc.mp hp_mem.1).2⟩
            · intro n hn _
              have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
              positivity
        _ = (R : ℝ) * ∑ n ∈ Finset.Icc 2 R, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (R : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_inv_mul_pred_le R) (by positivity)
        _ = (R : ℝ) := mul_one _
  -- 2. `∑ r ∈ S, (sigmaOne r : ℝ) / r ≤ 2 * R`
  have hsum_sig_le : ∑ r ∈ S, (sigmaOne r : ℝ) / (r : ℝ) ≤ 2 * (R : ℝ) := by
    have hinv_sum : ∀ r ∈ S, (sigmaOne r : ℝ) / (r : ℝ) = ∑ d ∈ r.divisors, (1 : ℝ) / (d : ℝ) := by
      intro r hr
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      unfold sigmaOne
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_bij'
        (fun d _ => r / d)
        (fun q _ => r / q)
        (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hr_pos.ne'⟩)
        (fun q hq => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hq), hr_pos.ne'⟩)
        (fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hr_pos.ne')
        (fun q hq => Nat.div_div_self (Nat.dvd_of_mem_divisors hq) hr_pos.ne')
        (fun d hd => by
          have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hmul : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
          have hmulR : (d : ℝ) * ((r / d : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hmul
          have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
          have hqR : ((r / d : ℕ) : ℝ) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hmulR
            exact hrR hmulR.symm
          field_simp [hrR, hqR]
          linarith [hmulR])
    rw [Finset.sum_congr rfl hinv_sum]
    have hrew : ∀ r ∈ S,
        (∑ d ∈ r.divisors, (1 : ℝ) / (d : ℝ)) =
          ∑ d ∈ S, if d ∣ r then (1 : ℝ) / (d : ℝ) else 0 := by
      intro r hr
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd_dvd, _⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hr_pos
        exact ⟨⟨hd_pos, (Nat.le_of_dvd hr_pos hd_dvd).trans (Finset.mem_Icc.mp hr).2⟩, hd_dvd⟩
      · rintro ⟨_, hd_dvd⟩
        exact ⟨hd_dvd, hr_pos.ne'⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hterm_d :
        ∀ d ∈ S, (∑ r ∈ S, if d ∣ r then (1 : ℝ) / (d : ℝ) else 0) ≤ (R : ℝ) / (d : ℝ) ^ 2 := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hmult_card : (S.filter (fun r => d ∣ r)).card = R / d := by
        have heq : S.filter (fun r => d ∣ r) = (Finset.Icc 1 (R / d)).image (fun q => d * q) := by
          ext r
          simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hr1, hrR⟩, q, rfl⟩
            refine ⟨q, ⟨?_, ?_⟩, rfl⟩
            · by_contra hq0
              have hq_eq : q = 0 := by omega
              rw [hq_eq, mul_zero] at hr1
              omega
            · exact Nat.le_div_iff_mul_le hd_pos |>.mpr (by simpa [mul_comm] using hrR)
          · rintro ⟨q, ⟨hq1, hqR⟩, rfl⟩
            refine ⟨⟨Nat.mul_pos hd_pos hq1, ?_⟩, dvd_mul_right d q⟩
            calc
              d * q ≤ d * (R / d) := Nat.mul_le_mul_left d hqR
              _ ≤ R := Nat.mul_div_le R d
        rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
        simp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult_card]
      have hdiv_le : ((R / d : ℕ) : ℝ) ≤ (R : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self R d
      have hinv_nn : 0 ≤ (1 : ℝ) / (d : ℝ) := by positivity
      calc
        ((R / d : ℕ) : ℝ) * (1 / (d : ℝ)) ≤ ((R : ℝ) / (d : ℝ)) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv_le hinv_nn
        _ = (R : ℝ) / (d : ℝ) ^ 2 := by ring
    have hsum_inv_sq : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
      by_cases hR0 : R = 0
      · subst hR0; simp [S]
      · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR0
        have hS_split : S = insert 1 (Finset.Icc 2 R) := by
          ext d
          simp only [S, Finset.mem_insert, Finset.mem_Icc]
          omega
        have h1_not : 1 ∉ Finset.Icc 2 R := by simp
        rw [hS_split, Finset.sum_insert h1_not]
        have hle_tel :
            (∑ d ∈ Finset.Icc 2 R, (1 : ℝ) / (d : ℝ) ^ 2) ≤
              ∑ d ∈ Finset.Icc 2 R, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
          have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
          rw [one_div_le_one_div (by positivity) (by positivity)]
          nlinarith
        have htel := sum_inv_mul_pred_le R
        have h1_val : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
        linarith [h1_val, hle_tel, htel]
    calc
      ∑ d ∈ S, ∑ r ∈ S, (if d ∣ r then (1 : ℝ) / (d : ℝ) else 0)
        ≤ ∑ d ∈ S, (R : ℝ) / (d : ℝ) ^ 2 := Finset.sum_le_sum hterm_d
      _ = (R : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (R : ℝ) * 2 := mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
      _ = 2 * (R : ℝ) := by ring
  -- 3. Markov bounds on bad sets `B₁ = {r ∈ S | 4 ≤ f r}` and `B₂ = {r ∈ S | 8 * r ≤ sigmaOne r}`
  let B₁ : Finset ℕ := S.filter fun r => 4 ≤ f r
  let B₂ : Finset ℕ := S.filter fun r => 8 * (r : ℝ) ≤ (sigmaOne r : ℝ)
  have hB1_le : 4 * (B₁.card : ℝ) ≤ (R : ℝ) := by
    calc
      4 * (B₁.card : ℝ) = ∑ _ ∈ B₁, (4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ B₁, f r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ S, f r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => hf_nn r
      _ ≤ (R : ℝ) := hsum_f_le
  have hB2_le : 8 * (B₂.card : ℝ) ≤ 2 * (R : ℝ) := by
    calc
      8 * (B₂.card : ℝ) = ∑ _ ∈ B₂, (8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ B₂, (sigmaOne r : ℝ) / (r : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_pos : (0 : ℝ) < (r : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          rw [le_div_iff₀ hr_pos]
          exact (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ S, (sigmaOne r : ℝ) / (r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => by positivity
      _ ≤ 2 * (R : ℝ) := hsum_sig_le
  -- 4. Any `r ∈ S \ (B₁ ∪ B₂)` satisfies `exp(-4) * r < totient r` and `sigmaOne r < 8 * r`
  have hsub_good :
      S \ (B₁ ∪ B₂) ⊆ S.filter fun r =>
        Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧ (sigmaOne r : ℝ) < 8 * (r : ℝ) := by
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_union] at hr
    obtain ⟨hrS, hnot⟩ := hr
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hrS).1
    have hnot1 : f r < 4 := by
      by_contra hge
      exact hnot (Or.inl (Finset.mem_filter.mpr ⟨hrS, not_lt.mp hge⟩))
    have hnot2 : (sigmaOne r : ℝ) < 8 * (r : ℝ) := by
      by_contra hge
      exact hnot (Or.inr (Finset.mem_filter.mpr ⟨hrS, not_lt.mp hge⟩))
    refine Finset.mem_filter.mpr ⟨hrS, ?_, hnot2⟩
    have htot_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hr_pos
    have hprod_pos : 0 < ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
    have hmul_id :
        (Nat.totient r : ℝ) * ∏ p ∈ r.primeFactors, (p : ℝ) =
          (r : ℝ) * ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
      have hnat := Nat.totient_mul_prod_primeFactors r
      have hcast :
          ((Nat.totient r * ∏ p ∈ r.primeFactors, p : ℕ) : ℝ) =
            ((r * ∏ p ∈ r.primeFactors, (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      have hsub :
          (∏ p ∈ r.primeFactors, ((p - 1 : ℕ) : ℝ)) =
            ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [hsub] at hcast
      exact hcast
    have hdiv_eq :
        (r : ℝ) / (Nat.totient r : ℝ) =
          ∏ p ∈ r.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      have hprod_rew :
          (∏ p ∈ r.primeFactors, (p : ℝ)) / (∏ p ∈ r.primeFactors, ((p : ℝ) - 1)) =
            ∏ p ∈ r.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp1]
        ring
      rw [← hprod_rew]
      rw [div_eq_div_iff htot_pos.ne' hprod_pos.ne']
      linarith [hmul_id]
    have hdiv_le_exp : (r : ℝ) / (Nat.totient r : ℝ) ≤ Real.exp (f r) := by
      rw [hdiv_eq]
      have hprod_le : ∀ (s : Finset ℕ) (a b : ℕ → ℝ),
          (∀ p ∈ s, 0 ≤ a p) → (∀ p ∈ s, a p ≤ b p) → ∏ p ∈ s, a p ≤ ∏ p ∈ s, b p := by
        intro s a b ha hab
        induction s using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          exact mul_le_mul (hab p (Finset.mem_insert_self p s))
            (ih (fun q hq => ha q (Finset.mem_insert_of_mem hq))
                (fun q hq => hab q (Finset.mem_insert_of_mem hq)))
            (Finset.prod_nonneg fun q hq => ha q (Finset.mem_insert_of_mem hq))
            ((ha p (Finset.mem_insert_self p s)).trans (hab p (Finset.mem_insert_self p s)))
      calc
        ∏ p ∈ r.primeFactors, (1 + 1 / ((p : ℝ) - 1))
          ≤ ∏ p ∈ r.primeFactors, Real.exp (1 / ((p : ℝ) - 1)) := by
            refine hprod_le _ _ _ (fun p hp => ?_) (fun p _ => ?_)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity
            · exact (Real.add_one_le_exp _).trans_eq' (add_comm _ 1)
        _ = Real.exp (f r) := by
            rw [Real.exp_sum]
    have hlt_exp4 : (r : ℝ) / (Nat.totient r : ℝ) < Real.exp 4 :=
      hdiv_le_exp.trans_lt (Real.exp_lt_exp.mpr hnot1)
    rw [div_lt_iff₀ htot_pos] at hlt_exp4
    calc
      Real.exp (-4) * (r : ℝ) = (Real.exp 4)⁻¹ * (r : ℝ) := by rw [Real.exp_neg]
      _ < (Real.exp 4)⁻¹ * (Real.exp 4 * (Nat.totient r : ℝ)) :=
          mul_lt_mul_of_pos_left hlt_exp4 (inv_pos.mpr (Real.exp_pos 4))
      _ = (Nat.totient r : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos 4).ne', one_mul]
  have hS_card : S.card = R := by simp [S]
  have hcard_sdiff : (R : ℝ) / 2 ≤ ((S \ (B₁ ∪ B₂)).card : ℝ) := by
    have h1 : S.card ≤ (S \ (B₁ ∪ B₂)).card + (B₁.card + B₂.card) := by
      calc
        S.card ≤ (S \ (B₁ ∪ B₂)).card + (B₁ ∪ B₂).card := Finset.card_le_card_sdiff_add_card
        _ ≤ (S \ (B₁ ∪ B₂)).card + (B₁.card + B₂.card) := by
            gcongr
            exact Finset.card_union_le B₁ B₂
    have h1R : (R : ℝ) ≤ ((S \ (B₁ ∪ B₂)).card : ℝ) + ((B₁.card : ℝ) + (B₂.card : ℝ)) := by
      rw [← hS_card]
      exact_mod_cast h1
    linarith [hB1_le, hB2_le]
  have hle_good : ((R / 2 : ℕ) : ℝ) ≤
      ((S.filter fun (r : ℕ) =>
        Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧ (sigmaOne r : ℝ) < 8 * (r : ℝ)).card : ℝ) := by
    have hdiv2 : ((R / 2 : ℕ) : ℝ) ≤ (R : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self R 2
    have hsubR : ((S \ (B₁ ∪ B₂)).card : ℝ) ≤
        ((S.filter fun (r : ℕ) =>
          Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧ (sigmaOne r : ℝ) < 8 * (r : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_good
    linarith
  exact_mod_cast hle_good

end MultiplicativeBounds

/-! ## Section 2: Main Quantitative Progression Lower Bound & `iff` Dichotomy -/

section MainTheorem

/-- The set of base-`α` non-Wieferich finite places `𝔭` of `K` with `Nm(𝔭) ≤ x` and
`Nm(𝔭) ≡ 1 [MOD k]`. -/
def nonWieferichPlacesUpTo {K : Type*} [Field K] [NumberField K]
    (α : 𝓞 K) (k : ℕ) (x : ℝ) : Set (FinPlace K) :=
  {𝔭 : FinPlace K |
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧
    Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧
    IsNonWieferichPlace α 𝔭}

lemma nonWieferichPlacesUpTo_finite {K : Type*} [Field K] [NumberField K]
    (α : 𝓞 K) (k : ℕ) (x : ℝ) :
    (nonWieferichPlacesUpTo α k x).Finite := by
  set B : ℕ := Nat.floor (max x 0)
  have hfin_id : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ B}.Finite :=
    Ideal.finite_setOfPred_absNorm_le B
  refine (hfin_id.preimage (fun (v₁ : FinPlace K) _ (v₂ : FinPlace K) _ h =>
    IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
  intro (v : FinPlace K) hv
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hx : (Ideal.absNorm v.asIdeal : ℝ) ≤ max x 0 := hv.1.trans (le_max_left x 0)
  exact Nat.le_floor hx

/-- **Main Quantitative Progression Lower Bound (under `NumberFieldAbcOn K`)**:
For **every** algebraic number field `K` (no Galois hypothesis), every `k ≥ 1`, and every nonzero
non-root-of-unity `α : 𝓞 K`, there exists `C : ℝ` (with `0 ≤ C`) such that for all `x > 0`,
`log x / (2 * k * [K : ℚ] * absoluteLogHeight (α : K)) - C ≤ Nat.card (nonWieferichPlacesUpTo α k x)`.
This improves Fellini–Murty (*J. Number Theory* 278 (2026), `arXiv:2508.08472v2`, `≫ log x / log log x`
without progressions), Bhakta (*arXiv:2002.11941* Theorem 1.0.3, `≫ log x` in progressions restricted to
units), and Graves–Weiss (*arXiv:2503.19144v1* Theorem 2, `≫ log x` in progressions for Galois `K / ℚ`
and `|σ(a)| ≥ 2`, and Theorem 1, `≫ log x / log log x` in Galois `K / ℚ`). -/
theorem numberField_nonWieferich_progression_lower_bound {K : Type*} [Field K] [NumberField K]
    (habc : NumberFieldAbcOn K) {k : ℕ} (hk : 0 < k)
    {α : 𝓞 K} (hα0 : α ≠ 0) (hord : ¬ IsOfFinOrder α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x →
        Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤
          (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ) := by
  have ha0 : (α : K) ≠ 0 := fun h =>
    hα0 (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
  have ha_ord : ¬ IsOfFinOrder (α : K) := by
    intro hfin
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    apply hord
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simpa [← RingOfIntegers.coe_eq_algebraMap] using hpow
  set h0 : ℝ := Height.logHeight₁ (α : K)
  have hh0_pos : 0 < h0 := logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder ha0 ha_ord
  set d_r : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d_r := finrank_rat_cast_pos K
  have hh_eq : d_r * absoluteLogHeight (α : K) = h0 :=
    (logHeight₁_eq_finrank_mul_absoluteLogHeight (α : K)).symm
  -- Choose `ε = Real.exp (-4) / (32 * sigmaOne k) > 0`
  have hsigk_pos : (0 : ℝ) < (sigmaOne k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hk (self_le_sigmaOne hk))
  set ε : ℝ := Real.exp (-4) / (32 * (sigmaOne k : ℝ))
  have hε_pos : 0 < ε := div_pos (Real.exp_pos (-4)) (by positivity)
  obtain ⟨A, hA_pos, hsum_ge⟩ := sum_unitary_cyclotomicEval_ge habc hα0 hord hε_pos
  -- Threshold `r₀` beyond which `2 * A * (2 * tauCount k * sqrt r + 1) < Real.exp (-4) * r * h0`
  have htauk_pos : (0 : ℝ) < (tauCount k : ℝ) := by
    unfold tauCount
    exact_mod_cast Finset.card_pos.mpr ⟨k, Nat.mem_divisors_self k hk.ne'⟩
  let r0_real : ℝ :=
    (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) ^ 2 + 4 * A / (Real.exp (-4) * h0) + 1
  set r0 : ℕ := Nat.ceil r0_real
  have hr0_ge : r0_real ≤ (r0 : ℝ) := Nat.le_ceil r0_real
  let C : ℝ := (r0 : ℝ) + d_r * Real.log 2 / (2 * (k : ℝ) * h0) + 1
  have hC_nn : 0 ≤ C := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C]
    positivity
  refine ⟨C, hC_nn, ?_⟩
  intro x hx
  by_cases hx_small : Real.log x ≤ d_r * Real.log 2
  · -- When `log x ≤ d_r * log 2`, the LHS is `≤ 0 ≤ RHS`
    have hden_pos : 0 < 2 * (k : ℝ) * d_r * absoluteLogHeight (α : K) := by
      rw [mul_assoc (2 * (k : ℝ)), hh_eq]
      positivity
    have hlhs : Real.log x / (2 * (k : ℝ) * d_r * absoluteLogHeight (α : K)) - C ≤ 0 := by
      have h1 : Real.log x / (2 * (k : ℝ) * d_r * absoluteLogHeight (α : K)) ≤
          (d_r * Real.log 2) / (2 * (k : ℝ) * d_r * absoluteLogHeight (α : K)) :=
        div_le_div_of_nonneg_right hx_small hden_pos.le
      have h2 : (d_r * Real.log 2) / (2 * (k : ℝ) * d_r * absoluteLogHeight (α : K)) =
          d_r * Real.log 2 / (2 * (k : ℝ) * h0) := by
        rw [mul_assoc (2 * (k : ℝ)), hh_eq]
      dsimp only [C]
      linarith [show (0 : ℝ) ≤ (r0 : ℝ) from by positivity]
    exact hlhs.trans (by positivity)
  · -- When `d_r * log 2 < Real.log x`, set `R = Nat.floor ((Real.log x - d_r * Real.log 2) / (k * h0))`
    have hx_big : d_r * Real.log 2 < Real.log x := not_le.mp hx_small
    set R : ℕ := Nat.floor ((Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0))
    have hR_gt : (Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) - 1 < (R : ℝ) :=
      Nat.sub_one_lt_floor _
    have hR_le : (R : ℝ) ≤ (Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) :=
      Nat.floor_le (by positivity)
    -- Good indices `r ∈ Icc 1 R` with `r0 < r`, `exp (-4) * r < totient r`, `sigmaOne r < 8 * r`
    let G : Finset ℕ := (Finset.Icc 1 R).filter fun r =>
      Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧
      (sigmaOne r : ℝ) < 8 * (r : ℝ) ∧
      r0 < r
    have hG_card : (R / 2 : ℕ) - r0 ≤ G.card := by
      let G₀ : Finset ℕ := (Finset.Icc 1 R).filter fun (r : ℕ) =>
        Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧ (sigmaOne r : ℝ) < 8 * (r : ℝ)
      have hG0_le : R / 2 ≤ G₀.card := card_good_totient_sigmaOne_ge R
      have hsub : G₀ ⊆ G ∪ Finset.Icc 1 r0 := by
        intro r hr
        rw [Finset.mem_union]
        by_cases hgt : r0 < r
        · left
          have h1 := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, h1.2.2, hgt⟩
        · right
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1, not_lt.mp hgt⟩
      have hcard_u := Finset.card_le_card hsub
      have hcard_u2 : G₀.card ≤ G.card + r0 := by
        calc
          G₀.card ≤ (G ∪ Finset.Icc 1 r0).card := hcard_u
          _ ≤ G.card + (Finset.Icc 1 r0).card := Finset.card_union_le _ _
          _ = G.card + r0 := by simp
      omega
    -- For each `r ∈ G`, extract a base-`α` non-Wieferich place `𝔭` with `orderOf (residueUnit _) = k * r`
    have hplace_of_G :
        ∀ r ∈ G, ∃ 𝔭 : FinPlace K,
          𝔭 ∈ nonWieferichPlacesUpTo α k x ∧
          ∃ hα : α ∉ 𝔭.asIdeal, orderOf (residueUnit hα) = k * r := by
      intro r hr
      simp only [G, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrR⟩, htot_gt, hsig_lt, hr_gt_r0⟩ := hr
      set m : ℕ := k * r
      have hm_pos : 0 < m := mul_pos hk hr1
      -- Show `0 < ((totient m : ℝ) - 2 * ε * sigmaOne m) * h0 - A * (tauCount m + 1)`
      have htot_m : Real.exp (-4) * (r : ℝ) < (Nat.totient m : ℝ) :=
        htot_gt.trans_le (by exact_mod_cast totient_le_totient_mul_left hk hr1)
      have hsig_m : (sigmaOne m : ℝ) < 8 * (sigmaOne k : ℝ) * (r : ℝ) := by
        have h1 : (sigmaOne m : ℝ) ≤ (sigmaOne k : ℝ) * (sigmaOne r : ℝ) := by
          exact_mod_cast sigmaOne_mul_le hk hr1
        have h2 : (sigmaOne k : ℝ) * (sigmaOne r : ℝ) < (sigmaOne k : ℝ) * (8 * (r : ℝ)) :=
          mul_lt_mul_of_pos_left hsig_lt hsigk_pos
        linarith
      have h2eps_sig : 2 * ε * (sigmaOne m : ℝ) < (1 / 2) * Real.exp (-4) * (r : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hsig_m (mul_pos two_pos hε_pos)
        have hid : 2 * ε * (8 * (sigmaOne k : ℝ) * (r : ℝ)) = (1 / 2) * Real.exp (-4) * (r : ℝ) := by
          dsimp only [ε]
          field_simp [hsigk_pos.ne']
          ring
        linarith
      have hdiff_gt : (1 / 2) * Real.exp (-4) * (r : ℝ) * h0 <
          ((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * h0 := by
        have h1 : (1 / 2) * Real.exp (-4) * (r : ℝ) <
            (Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ) := by linarith
        exact mul_lt_mul_of_pos_right h1 hh0_pos
      have htau_m : (tauCount m : ℝ) ≤ 2 * (tauCount k : ℝ) * Real.sqrt (r : ℝ) := by
        have h1 : (tauCount m : ℝ) ≤ (tauCount k : ℝ) * (tauCount r : ℝ) := by
          exact_mod_cast tauCount_mul_le hk hr1
        have h2 := mul_le_mul_of_nonneg_left (tauCount_le_two_mul_sqrt hr1) htauk_pos.le
        linarith
      have hr_gt_real : r0_real < (r : ℝ) := hr0_ge.trans_lt (by exact_mod_cast hr_gt_r0)
      have hsqrt_bound :
          2 * A * (tauCount k : ℝ) * Real.sqrt (r : ℝ) < (1 / 4) * Real.exp (-4) * (r : ℝ) * h0 := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
        have hr_gt_sq : (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) ^ 2 < (r : ℝ) := by
          dsimp only [r0_real] at hr_gt_real
          have : 0 < 4 * A / (Real.exp (-4) * h0) + 1 := by positivity
          linarith
        have hsqrt_gt : 8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0) < Real.sqrt (r : ℝ) := by
          rw [← Real.sqrt_sq (show 0 ≤ 8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0) by positivity)]
          exact Real.sqrt_lt_sqrt (by positivity) hr_gt_sq
        have hmul := mul_lt_mul_of_pos_left hsqrt_gt (show 0 < Real.exp (-4) * h0 * Real.sqrt (r : ℝ) by positivity)
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
        have hcancel :
            Real.exp (-4) * h0 * Real.sqrt (r : ℝ) * (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) =
              8 * A * (tauCount k : ℝ) * Real.sqrt (r : ℝ) := by
          have hne : Real.exp (-4) * h0 ≠ 0 := (mul_pos (Real.exp_pos (-4)) hh0_pos).ne'
          field_simp [hne]
        rw [hcancel] at hmul
        have hrhs_eq :
            Real.exp (-4) * h0 * Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) =
              Real.exp (-4) * (r : ℝ) * h0 := by
          rw [mul_assoc (Real.exp (-4) * h0), hsq]
          ring
        rw [hrhs_eq] at hmul
        linarith
      have hA_bound : A < (1 / 4) * Real.exp (-4) * (r : ℝ) * h0 := by
        have hgt : 4 * A / (Real.exp (-4) * h0) < (r : ℝ) := by
          dsimp only [r0_real] at hr_gt_real
          have h1 : 0 ≤ (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) ^ 2 := sq_nonneg _
          linarith
        have hmul := mul_lt_mul_of_pos_left hgt (mul_pos (Real.exp_pos (-4)) hh0_pos)
        have hne : Real.exp (-4) * h0 ≠ 0 := (mul_pos (Real.exp_pos (-4)) hh0_pos).ne'
        have hcancel : Real.exp (-4) * h0 * (4 * A / (Real.exp (-4) * h0)) = 4 * A := by
          field_simp [hne]
        rw [hcancel] at hmul
        linarith
      have hpos_sum : 0 < ∑ v ∈ unitaryPlaces (α ^ m - 1), localLogVal v (cyclotomicEval α m) := by
        have hge := hsum_ge hm_pos
        have hAtau : A * ((tauCount m : ℝ) + 1) ≤ 2 * A * (tauCount k : ℝ) * Real.sqrt (r : ℝ) + A := by
          nlinarith [hA_pos]
        linarith
      -- Extract `𝔭 ∈ unitaryPlaces (α ^ m - 1)` with `localLogVal 𝔭 (cyclotomicEval α m) > 0`
      have hsum_zero : (∑ v ∈ unitaryPlaces (α ^ m - 1), (0 : ℝ)) <
          ∑ v ∈ unitaryPlaces (α ^ m - 1), localLogVal v (cyclotomicEval α m) := by
        simpa using hpos_sum
      obtain ⟨𝔭, h𝔭_mem, h𝔭_pos⟩ :=
        Finset.exists_lt_of_sum_lt hsum_zero
      have hcyc_ne : cyclotomicEval α m ≠ 0 :=
        cyclotomicEval_ne_zero_of_not_isOfFinOrder hord hm_pos
      have hcyc_mem : cyclotomicEval α m ∈ 𝔭.asIdeal :=
        (localLogVal_pos_iff 𝔭 hcyc_ne).mp h𝔭_pos
      have hβ_mem : α ^ m - 1 ∈ 𝔭.asIdeal := by
        rw [unitaryPlaces, Finset.mem_filter, mem_activePlaces_iff] at h𝔭_mem
        exact h𝔭_mem.1.2
      have hβ_notsq : α ^ m - 1 ∉ 𝔭.asIdeal ^ 2 := (Finset.mem_filter.mp h𝔭_mem).2
      obtain ⟨hα_not, hord_eq, hdvd_N, hnw⟩ :=
        unitary_cyclotomic_place_order_and_nonWieferich hm_pos hcyc_mem hβ_mem hβ_notsq
      -- Bound `Nm(𝔭) ≤ x`
      have hlogN_le : Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ Real.log x := by
        have h1 : Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ logNormInt (α ^ m - 1) :=
          log_absNorm_le_logNormInt_of_mem_unitaryPlaces h𝔭_mem
        have hβ_ne : α ^ m - 1 ≠ 0 := by
          intro h0_β
          exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, sub_eq_zero.mp h0_β⟩)
        have h2 : logNormInt (α ^ m - 1) ≤ Height.logHeight₁ ((α ^ m - 1 : 𝓞 K) : K) :=
          logNormInt_le_logHeight₁ hβ_ne
        have hcoe : ((α ^ m - 1 : 𝓞 K) : K) = (α : K) ^ m - 1 := by simp
        rw [hcoe] at h2
        have h3 := Height.logHeight₁_sub_le ((α : K) ^ m) 1
        rw [Height.logHeight₁_pow, Height.logHeight₁_one, add_zero,
          NumberField.totalWeight_eq_finrank] at h3
        have hr_le_real : (r : ℝ) ≤ (Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) :=
          (show (r : ℝ) ≤ (R : ℝ) from by exact_mod_cast hrR).trans hR_le
        have hmk_pos : 0 < (k : ℝ) * h0 := mul_pos (by positivity) hh0_pos
        have hm_h0 : (m : ℝ) * h0 ≤ Real.log x - d_r * Real.log 2 := by
          have hm_cast : (m : ℝ) = (k : ℝ) * (r : ℝ) := by exact_mod_cast rfl
          rw [hm_cast, mul_assoc]
          have hmul := mul_le_mul_of_nonneg_left hr_le_real hmk_pos.le
          rw [mul_div_cancel₀ _ hmk_pos.ne'] at hmul
          linarith
        dsimp only [h0, d_r] at h1 h2 h3 hm_h0 ⊢
        linarith
      have hN_le_x : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x := by
        have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
          exact_mod_cast zero_lt_one.trans (one_lt_absNorm_of_finPlace 𝔭)
        exact (Real.log_le_log_iff hN_pos hx).mp hlogN_le
      have hN_mod : Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] := by
        have hdvd_k : k ∣ Ideal.absNorm 𝔭.asIdeal - 1 := (dvd_mul_right k r).trans hdvd_N
        have hN_ge1 : 1 ≤ Ideal.absNorm 𝔭.asIdeal := (one_lt_absNorm_of_finPlace 𝔭).le
        exact Nat.modEq_iff_dvd' hN_ge1 |>.mpr hdvd_k |>.symm
      exact ⟨𝔭, ⟨hN_le_x, hN_mod, hnw⟩, hα_not, hord_eq⟩
    -- Inject `G` into `(nonWieferichPlacesUpTo α k x).toFinset`
    choose f_place hf_mem hf_not hf_ord using hplace_of_G
    have hf_inj : ∀ r₁ (hr₁ : r₁ ∈ G) r₂ (hr₂ : r₂ ∈ G),
        f_place r₁ hr₁ = f_place r₂ hr₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_ord r₁ hr₁
      have h2 := hf_ord r₂ hr₂
      have heq' : ∀ {p₁ p₂ : FinPlace K} (_ : p₁ = p₂)
          (h₁ : α ∉ p₁.asIdeal) (h₂ : α ∉ p₂.asIdeal),
          orderOf (residueUnit h₁) = orderOf (residueUnit h₂) := by
        rintro p₁ _ rfl h₁ h₂
        rfl
      have heq_ord : k * r₁ = k * r₂ := by
        rw [← h1, ← h2, heq' heq]
      exact mul_left_cancel₀ hk.ne' heq_ord
    have hfin_nw := nonWieferichPlacesUpTo_finite α k x
    have himg_sub : G.attach.image (fun r => f_place r.1 r.2) ⊆ hfin_nw.toFinset := by
      intro 𝔭 h𝔭
      rcases Finset.mem_image.mp h𝔭 with ⟨⟨r, hr⟩, _, rfl⟩
      exact hfin_nw.mem_toFinset.mpr (hf_mem r hr)
    have hG_le_card : G.card ≤ Nat.card (nonWieferichPlacesUpTo α k x) := by
      have h1 : G.attach.card = (G.attach.image (fun r => f_place r.1 r.2)).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro ⟨r₁, hr₁⟩ _ ⟨r₂, hr₂⟩ _ heq
        exact Subtype.ext (hf_inj r₁ hr₁ r₂ hr₂ heq)
      rw [Finset.card_attach] at h1
      have h2 : G.card ≤ hfin_nw.toFinset.card := h1 ▸ Finset.card_le_card himg_sub
      have h3 : hfin_nw.toFinset.card = Nat.card (nonWieferichPlacesUpTo α k x) := by
        let : Fintype (nonWieferichPlacesUpTo α k x) := hfin_nw.fintype
        rw [Set.Finite.card_toFinset]
        exact (Nat.card_eq_fintype_card).symm
      omega
    -- Finish the arithmetic comparison: `log x / (2 * k * h0) - C ≤ (R / 2) - r0 ≤ G.card ≤ Nat.card ...`
    have hR2_ge : ((R : ℝ) - 1) / 2 ≤ ((R / 2 : ℕ) : ℝ) := by
      have hnat : R ≤ 2 * (R / 2) + 1 := by omega
      have hreal : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hsub_le : ((R / 2 : ℕ) : ℝ) - (r0 : ℝ) ≤ (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ) := by
      have hnat : (R / 2 : ℕ) - r0 ≤ Nat.card (nonWieferichPlacesUpTo α k x) := hG_card.trans hG_le_card
      have hreal : ((R / 2 : ℕ) : ℝ) - (r0 : ℝ) ≤ (((R / 2 : ℕ) - r0 : ℕ) : ℝ) := by
        by_cases hle : r0 ≤ R / 2
        · rw [Nat.cast_sub hle]
        · have hz : (R / 2 : ℕ) - r0 = 0 := Nat.sub_eq_zero_of_le (not_le.mp hle).le
          rw [hz]
          have : ((R / 2 : ℕ) : ℝ) < (r0 : ℝ) := by exact_mod_cast not_le.mp hle
          simp only [Nat.cast_zero]
          linarith
      exact hreal.trans (by exact_mod_cast hnat)
    have hden_eq : 2 * (k : ℝ) * d_r * absoluteLogHeight (α : K) = 2 * (k : ℝ) * h0 := by
      rw [mul_assoc (2 * (k : ℝ)), hh_eq]
    rw [hden_eq]
    have hlog_step :
        Real.log x / (2 * (k : ℝ) * h0) - C ≤ ((R : ℝ) - 1) / 2 - (r0 : ℝ) := by
      have h1 : (Real.log x - d_r * Real.log 2) / (2 * (k : ℝ) * h0) - 1 < ((R : ℝ) - 1) / 2 := by
        have hdiv := div_lt_div_of_pos_right hR_gt (by norm_num : (0 : ℝ) < 2)
        have heq1 :
            ((Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) - 1) / 2 =
              (Real.log x - d_r * Real.log 2) / (2 * (k : ℝ) * h0) - 1 / 2 := by
          ring
        linarith
      dsimp only [C]
      have heq2 :
          (Real.log x - d_r * Real.log 2) / (2 * (k : ℝ) * h0) =
            Real.log x / (2 * (k : ℝ) * h0) - d_r * Real.log 2 / (2 * (k : ℝ) * h0) := by
        ring
      linarith
    linarith

/-- **Masser-`abc` Version of the Main Quantitative Progression Lower Bound**:
Assuming `MasserNumberFieldAbcOn K` (matching Fellini–Murty 2026), the same `≫ log x` progression
lower bound holds without Galois, unit, or archimedean lower-bound hypotheses. -/
theorem numberField_nonWieferich_progression_lower_bound_of_masserAbc {K : Type*} [Field K]
    [NumberField K] (hmasser : MasserNumberFieldAbcOn K) {k : ℕ} (hk : 0 < k)
    {α : 𝓞 K} (hα0 : α ≠ 0) (hord : ¬ IsOfFinOrder α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x →
        Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤
          (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ) :=
  numberField_nonWieferich_progression_lower_bound
    ((numberFieldAbcOn_iff_masserNumberFieldAbcOn K).mpr hmasser) hk hα0 hord

/-- **Exact `iff` Characterization of Infinitely Many Base-`α` Non-Wieferich Places**:
Assuming `NumberFieldAbcOn K`, for every `α : 𝓞 K` and every `k ≥ 1`, there are infinitely many
finite places `𝔭` of `K` with `Nm(𝔭) ≡ 1 [MOD k]` that are base-`α` non-Wieferich if and only if
`α ≠ 0` and `α` is not a root of unity (`¬ IsOfFinOrder α`). -/
theorem nonWieferichPlaces_progression_infinite_iff {K : Type*} [Field K] [NumberField K]
    (habc : NumberFieldAbcOn K) {k : ℕ} (hk : 0 < k) (α : 𝓞 K) :
    {𝔭 : FinPlace K |
      Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭}.Infinite ↔
      α ≠ 0 ∧ ¬ IsOfFinOrder α := by
  constructor
  · intro hinf
    by_contra hnot
    have hfin_all : {𝔭 : FinPlace K | IsNonWieferichPlace α 𝔭}.Finite :=
      finite_nonWieferichPlaces_of_zero_or_isOfFinOrder
        (by
          by_cases h0 : α = 0
          · exact Or.inl h0
          · exact Or.inr (not_not.mp fun hn => hnot ⟨h0, hn⟩))
    have hsub :
        {𝔭 : FinPlace K |
          Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭} ⊆
        {𝔭 : FinPlace K | IsNonWieferichPlace α 𝔭} := fun _ h => h.2
    exact hinf (hfin_all.subset hsub)
  · rintro ⟨hα0, hord⟩
    intro hfin
    obtain ⟨C, _, hbound⟩ :=
      numberField_nonWieferich_progression_lower_bound habc hk hα0 hord
    set N : ℕ := Nat.card {𝔭 : FinPlace K |
      Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭}
    have hden_pos :
        0 < 2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K) := by
      have ha0 : (α : K) ≠ 0 := fun h =>
        hα0 (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
      have ha_ord : ¬ IsOfFinOrder (α : K) := by
        intro hfin_ord
        obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_ord
        apply hord
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        simpa [← RingOfIntegers.coe_eq_algebraMap] using hpow
      have hh1 := logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder ha0 ha_ord
      rw [mul_assoc (2 * (k : ℝ)), ← logHeight₁_eq_finrank_mul_absoluteLogHeight]
      positivity
    set X : ℝ :=
      Real.exp (((N : ℝ) + C + 1) * (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)))
    have hX_pos : 0 < X := Real.exp_pos _
    have hb := hbound X hX_pos
    have hcard_le :
        Nat.card (nonWieferichPlacesUpTo α k X) ≤ N := by
      have : Finite {𝔭 : FinPlace K |
        Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭} := hfin
      have hsub : nonWieferichPlacesUpTo α k X ⊆
          {𝔭 : FinPlace K | Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭} :=
        fun _ h => ⟨h.2.1, h.2.2⟩
      exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hlogX :
        Real.log X / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) =
          (N : ℝ) + C + 1 := by
      dsimp only [X]
      rw [Real.log_exp, mul_div_cancel_right₀ _ hden_pos.ne']
    have hcard_leR : (Nat.card (nonWieferichPlacesUpTo α k X) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hcard_le
    linarith

end MainTheorem

end TruthMines.NumberFieldNonWieferich
