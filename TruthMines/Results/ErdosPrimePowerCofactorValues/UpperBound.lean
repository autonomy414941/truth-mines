module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
public import TruthMines.Results.ErdosPrimePowerCofactorValues.Basic

/-!
# Nontrivial Upper Bound $\limsup_{x \to \infty} V(x) / x \le 17 / 30 < 1$

In *Congress. Numer.* XXVII (1980), 3–21 (also Guy, *Unsolved Problems in Number Theory*, Problem
B41), Erdős asked whether $V(x) = |\{w_1(n) : 1 \le n \le x\}|$ satisfies $V(x) = o(x)$. John M.
Campbell (`arXiv:2611.07617v1`, Nov 5, 2026) resolved Erdős's question negatively by proving
$\liminf_{x \to \infty} V(x) / x > 0$, noting in Section 4 (*Conclusion*) only the immediate bound
$\liminf_{x \to \infty} V(x) / x \le 1$ and asking whether $\lim_{x \to \infty} V(x) / x$ exists,
without establishing any upper bound strictly below $1$ on $V(x) / x$.

Combining **Exact Even-Input Parity Rigidity** (`odd_primePowerCofactorSum_of_even`: every even
$n \ge 2$ produces an *odd* value $w_1(n)$, so all even values in $\{w_1(n) : 1 \le n \le x\}$
come exclusively from odd inputs $n \le x$) with minimum-sum bounds on distinct even and distinct
odd integers (`card_mul_pred_le_sum_of_even`, `sq_card_le_sum_of_odd`), parity-split first-moment
bounds on $\sum_{n \le N} w_1(n)$ via a depth-$4$ prime-power valuation majorant for $p \le 29$
and telescoping odd-square tail control for $p \ge 31$, and the quadratic inequality
$(43 E - 25 O)^2 \ge 0$, we establish unconditionally that `(valueCount x : ℝ) ≤ (17 / 30) * x`
for all $x \ge 2 \times 10^8$, and hence
$$\limsup_{x \to \infty} \frac{V(x)}{x} \le \frac{17}{30} < 1.$$
-/

public noncomputable section

open Finset Filter
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

/-! ### 1. Minimum sum of distinct even and distinct odd natural numbers -/

/-- Any finite set `S` of even natural numbers satisfies `|S| * (|S| - 1) ≤ ∑_{v ∈ S} v` in `ℝ`. -/
theorem card_mul_pred_le_sum_of_even (S : Finset ℕ) (hEven : ∀ v ∈ S, Even v) :
    (S.card : ℝ) * ((S.card : ℝ) - 1) ≤ ∑ v ∈ S, (v : ℝ) := by
  induction hn : S.card generalizing S with
  | zero =>
    have h0 : S = ∅ := Finset.card_eq_zero.mp hn
    subst h0; simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    have hEven' : ∀ v ∈ S', Even v := fun v hv ↦ hEven v (Finset.mem_of_mem_erase hv)
    have hih := ih S' hEven' hcard'
    rcases hEven m hm_mem with ⟨r, hr⟩
    have hm_eq : m = 2 * r := by omega
    have hsub : S' ⊆ (Finset.range r).image (2 * ·) := fun v hv ↦ by
      rcases Finset.mem_erase.mp hv with ⟨hvm, hvS⟩
      have hlt : v < m := lt_of_le_of_ne (Finset.le_max' S v hvS) hvm
      rcases hEven v hvS with ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
    have hk_le_r : k ≤ r := by
      have hc := (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_range]))
      omega
    have hm_ge : (2 * (k : ℝ)) ≤ (m : ℝ) := by
      have : 2 * k ≤ m := by omega
      exact_mod_cast this
    rw [← Finset.add_sum_erase S (fun v : ℕ ↦ (v : ℝ)) hm_mem]
    change ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ≤ (m : ℝ) + ∑ v ∈ S', (v : ℝ)
    push_cast; linarith

/-- Any finite set `S` of odd natural numbers satisfies `|S|^2 ≤ ∑_{v ∈ S} v` in `ℝ`. -/
theorem sq_card_le_sum_of_odd (S : Finset ℕ) (hOdd : ∀ v ∈ S, Odd v) :
    (S.card : ℝ) ^ 2 ≤ ∑ v ∈ S, (v : ℝ) := by
  induction hn : S.card generalizing S with
  | zero =>
    have h0 : S = ∅ := Finset.card_eq_zero.mp hn
    subst h0; simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    have hOdd' : ∀ v ∈ S', Odd v := fun v hv ↦ hOdd v (Finset.mem_of_mem_erase hv)
    have hih := ih S' hOdd' hcard'
    rcases hOdd m hm_mem with ⟨r, hr⟩
    have hsub : S' ⊆ (Finset.range r).image (fun j ↦ 2 * j + 1) := fun v hv ↦ by
      rcases Finset.mem_erase.mp hv with ⟨hvm, hvS⟩
      have hlt : v < m := lt_of_le_of_ne (Finset.le_max' S v hvS) hvm
      rcases hOdd v hvS with ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
    have hk_le_r : k ≤ r := by
      have hc := (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_range]))
      omega
    have hm_ge : 2 * (k : ℝ) + 1 ≤ (m : ℝ) := by
      have : 2 * k + 1 ≤ m := by omega
      exact_mod_cast this
    rw [← Finset.add_sum_erase S (fun v : ℕ ↦ (v : ℝ)) hm_mem]
    change (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (m : ℝ) + ∑ v ∈ S', (v : ℝ)
    push_cast; nlinarith

/-! ### 2. Divisibility-weighted linear sums on `[1, N]` and on odd integers in `[1, N]` -/

private lemma sum_Icc_nat_eq (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma sum_Icc_filter_dvd_bounds {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (N : ℝ) ^ 2 / (2 * (d : ℝ)) - (N : ℝ) / 2 ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), (n : ℝ) ∧
      ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), (n : ℝ) ≤
        (N : ℝ) ^ 2 / (2 * (d : ℝ)) + (N : ℝ) / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hbij : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨⟨hn1, hnN⟩, m, hnm⟩ ↦ ⟨m, ⟨?_, ?_⟩, hnm.symm⟩,
      fun ⟨m, ⟨hm1, hmN⟩, hnm⟩ ↦ ⟨⟨?_, ?_⟩, m, hnm.symm⟩⟩
    · by_contra hm0; have : m = 0 := by omega
      rw [this, mul_zero] at hnm; omega
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    · rw [← hnm]; exact Nat.mul_pos hd hm1
    · rw [← hnm, mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hmN
  have heval : ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), (n : ℝ) =
      (d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
    rw [hbij, Finset.sum_image (fun a _ b _ h ↦ mul_left_cancel₀ (by omega) h)]
    have hcast : ∀ m ∈ Finset.Icc 1 (N / d), ((d * m : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) :=
      fun _ _ ↦ by push_cast; rfl
    rw [Finset.sum_congr rfl hcast, ← Finset.mul_sum, sum_Icc_nat_eq]
  rw [heval]
  set q : ℝ := ((N / d : ℕ) : ℝ)
  have hq_hi : (d : ℝ) * q ≤ (N : ℝ) := by
    have hc : ((d * (N / d) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N d
    push_cast at hc; exact hc
  have hq_lo : (N : ℝ) - (d : ℝ) ≤ (d : ℝ) * q := by
    have hlt : N < N / d * d + d := Nat.lt_div_mul_add hd
    have hc : (N : ℝ) ≤ ((N / d * d + d : ℕ) : ℝ) := by exact_mod_cast hlt.le
    push_cast at hc; linarith
  constructor
  · have h1 : (N : ℝ) * ((N : ℝ) - (d : ℝ)) ≤ ((d : ℝ) * q) * ((d : ℝ) * (q + 1)) := by
      by_cases hNd : (N : ℝ) - (d : ℝ) ≤ 0
      · have hlhs : (N : ℝ) * ((N : ℝ) - (d : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hNd
        have hrhs : 0 ≤ ((d : ℝ) * q) * ((d : ℝ) * (q + 1)) := by positivity
        linarith
      · push Not at hNd
        have hN_le : (N : ℝ) ≤ (d : ℝ) * (q + 1) := by linarith
        calc (N : ℝ) * ((N : ℝ) - (d : ℝ))
            = ((N : ℝ) - (d : ℝ)) * (N : ℝ) := mul_comm _ _
          _ ≤ ((d : ℝ) * q) * ((d : ℝ) * (q + 1)) :=
              mul_le_mul hq_lo hN_le (Nat.cast_nonneg N) (by positivity)
    have hid1 : (N : ℝ) ^ 2 / (2 * (d : ℝ)) - (N : ℝ) / 2 =
        ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
    have hid2 : (d : ℝ) * (q * (q + 1) / 2) =
        (((d : ℝ) * q) * ((d : ℝ) * (q + 1))) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
    linarith
  · have h2 : ((d : ℝ) * q) * ((d : ℝ) * (q + 1)) ≤ (N : ℝ) * ((N : ℝ) + (d : ℝ)) := by
      have hqp1 : (d : ℝ) * (q + 1) ≤ (N : ℝ) + (d : ℝ) := by linarith
      exact mul_le_mul hq_hi hqp1 (by positivity) (Nat.cast_nonneg N)
    have hid1 : (N : ℝ) ^ 2 / (2 * (d : ℝ)) + (N : ℝ) / 2 =
        ((N : ℝ) * ((N : ℝ) + (d : ℝ))) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
    have hid2 : (d : ℝ) * (q * (q + 1) / 2) =
        (((d : ℝ) * q) * ((d : ℝ) * (q + 1))) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
    have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
    linarith

private lemma sum_Icc_odd_filter_dvd_bounds {d : ℕ} (hd : 1 ≤ d) (hd_odd : ¬ 2 ∣ d) (N : ℕ) :
    (N : ℝ) ^ 2 / (4 * (d : ℝ)) - (N : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ d ∣ n), (n : ℝ) ∧
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ d ∣ n), (n : ℝ) ≤
        (N : ℝ) ^ 2 / (4 * (d : ℝ)) + (N : ℝ) := by
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd
  have hpart : (Finset.Icc 1 N).filter (d ∣ ·) =
      (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ d ∣ n) ∪
        (Finset.Icc 1 N).filter ((2 * d) ∣ ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hI, hdn⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases h2 : 2 ∣ n
      · exact Or.inr ⟨hI, hcop.mul_dvd_of_dvd_of_dvd h2 hdn⟩
      · exact Or.inl ⟨hI, h2, hdn⟩
    · rcases h with ⟨hI, _, hdn⟩ | ⟨hI, h2d⟩
      · exact ⟨hI, hdn⟩
      · exact ⟨hI, (dvd_mul_left d 2).trans h2d⟩
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ d ∣ n))
      ((Finset.Icc 1 N).filter ((2 * d) ∣ ·)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2
    exact hn1.2.1 ((dvd_mul_right 2 d).trans hn2.2)
  have hsum : ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), (n : ℝ) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ d ∣ n), (n : ℝ)) +
        ∑ n ∈ (Finset.Icc 1 N).filter ((2 * d) ∣ ·), (n : ℝ) := by
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  have hb1 := sum_Icc_filter_dvd_bounds hd N
  have hb2 := sum_Icc_filter_dvd_bounds (d := 2 * d) (by omega) N
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have halg : (N : ℝ) ^ 2 / (2 * (d : ℝ)) - (N : ℝ) ^ 2 / (2 * ((2 * d : ℕ) : ℝ)) =
      (N : ℝ) ^ 2 / (4 * (d : ℝ)) := by
    push_cast; field_simp [hd_pos.ne']; ring
  constructor <;> linarith

/-! ### 3. Depth-4 prime-power valuation majorant for $p \le 29$ and tail $p \ge 31$ -/

private def smallPrimes29 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}

private def oddSmallPrimes29 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29}

private lemma smallPrimes29_eq_insert : smallPrimes29 = insert 2 oddSmallPrimes29 := by decide

private lemma notMem_oddSmallPrimes29_two : (2 : ℕ) ∉ oddSmallPrimes29 := by decide

private lemma prime_of_mem_smallPrimes29 {p : ℕ} (hp : p ∈ smallPrimes29) : p.Prime := by
  fin_cases hp <;> decide

private lemma odd_of_mem_oddSmallPrimes29 {p : ℕ} (hp : p ∈ oddSmallPrimes29) :
    1 ≤ p ∧ ¬ 2 ∣ p := by
  fin_cases hp <;> decide

private lemma prime_le_29_mem_smallPrimes29 {p : ℕ} (hp : p.Prime) (hle : p ≤ 29) :
    p ∈ smallPrimes29 := by
  interval_cases p <;> simp_all [smallPrimes29] <;> contradiction

private def localMajorant (p n : ℕ) : ℝ :=
  (if p ∣ n then (n : ℝ) / (p : ℝ) else 0) -
    (if p ^ 2 ∣ n then (((p - 1 : ℕ) : ℝ) * (n : ℝ)) / ((p : ℝ) ^ 2) else 0) -
    (if p ^ 3 ∣ n then (((p - 1 : ℕ) : ℝ) * (n : ℝ)) / ((p : ℝ) ^ 3) else 0) -
    (if p ^ 4 ∣ n then (((p - 1 : ℕ) : ℝ) * (n : ℝ)) / ((p : ℝ) ^ 4) else 0)

private lemma localMajorant_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    localMajorant p n = 0 := by
  have h2 : ¬ p ^ 2 ∣ n := fun hd ↦ h ((dvd_pow_self p (by decide)).trans hd)
  have h3 : ¬ p ^ 3 ∣ n := fun hd ↦ h ((dvd_pow_self p (by decide)).trans hd)
  have h4 : ¬ p ^ 4 ∣ n := fun hd ↦ h ((dvd_pow_self p (by decide)).trans hd)
  simp [localMajorant, h, h2, h3, h4]

private lemma cofactor_le_localMajorant {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hpn : p ∣ n) :
    ((n / p ^ (n.factorization p) : ℕ) : ℝ) ≤ localMajorant p n := by
  have hn0 : n ≠ 0 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  let a := n.factorization p
  have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp hn0 hpn
  have hdvd_a : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hdiv_eq : ((n / p ^ a : ℕ) : ℝ) = (n : ℝ) / ((p : ℝ) ^ a) := by
    have hmul : (n / p ^ a) * p ^ a = n := Nat.div_mul_cancel hdvd_a
    rw [eq_div_iff (pow_ne_zero a hp_pos.ne')]
    exact_mod_cast hmul
  rw [hdiv_eq]
  have hp_iff : ∀ k : ℕ, p ^ k ∣ n ↔ k ≤ a := fun k ↦
    Nat.Prime.pow_dvd_iff_le_factorization hp hn0
  unfold localMajorant
  rw [hsub1]
  simp only [hpn, ↓reduceIte, hp_iff 2, hp_iff 3, hp_iff 4]
  by_cases ha2 : 2 ≤ a
  · by_cases ha3 : 3 ≤ a
    · by_cases ha4 : 4 ≤ a
      · simp only [ha2, ha3, ha4, ↓reduceIte]
        have hpow_le : (p : ℝ) ^ 4 ≤ (p : ℝ) ^ a :=
          pow_le_pow_right₀ (by exact_mod_cast hp.one_le) ha4
        have hrhs : (n : ℝ) / (p : ℝ) - ((p : ℝ) - 1) * (n : ℝ) / (p : ℝ) ^ 2 -
            ((p : ℝ) - 1) * (n : ℝ) / (p : ℝ) ^ 3 - ((p : ℝ) - 1) * (n : ℝ) / (p : ℝ) ^ 4 =
            (n : ℝ) / (p : ℝ) ^ 4 := by field_simp [hp_pos.ne']; ring
        rw [hrhs]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos hp_pos 4) hpow_le
      · have ha_eq : a = 3 := by omega
        rw [ha_eq]; norm_num
        field_simp [hp_pos.ne']; ring_nf; exact le_rfl
    · have ha_eq : a = 2 := by omega
      rw [ha_eq]; norm_num
      field_simp [hp_pos.ne']; ring_nf; exact le_rfl
  · have ha_eq : a = 1 := by omega
    rw [ha_eq]; norm_num

private lemma primePowerCofactorSum_le_majorant {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (primePowerCofactorSum n : ℝ) ≤
      (∑ p ∈ smallPrimes29, localMajorant p n) +
        ∑ k ∈ Finset.Icc 15 N, if (2 * k + 1) ∣ n then (n : ℝ) / ((2 * k + 1 : ℕ) : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [primePowerCofactorSum_def, Nat.cast_sum]
  have hsplit : n.primeFactors =
      (n.primeFactors ∩ smallPrimes29) ∪ (n.primeFactors \ smallPrimes29) := by
    ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (n.primeFactors ∩ smallPrimes29) (n.primeFactors \ smallPrimes29) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · calc ∑ p ∈ n.primeFactors ∩ smallPrimes29, ((n / p ^ (n.factorization p) : ℕ) : ℝ)
        ≤ ∑ p ∈ n.primeFactors ∩ smallPrimes29, localMajorant p n :=
          Finset.sum_le_sum fun p hp ↦ by
            have hpf := (Finset.mem_inter.mp hp).1
            exact cofactor_le_localMajorant (Nat.prime_of_mem_primeFactors hpf) hn1
              (Nat.dvd_of_mem_primeFactors hpf)
      _ = ∑ p ∈ smallPrimes29, localMajorant p n := by
          refine Finset.sum_subset Finset.inter_subset_right fun p hpS hpnot ↦ ?_
          have hnotdvd : ¬ p ∣ n := fun hd ↦ hpnot (Finset.mem_inter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨prime_of_mem_smallPrimes29 hpS, hd, hn0⟩, hpS⟩)
          exact localMajorant_eq_zero_of_not_dvd hnotdvd
  · have hinj : ∀ p ∈ n.primeFactors \ smallPrimes29,
        (p - 1) / 2 ∈ Finset.Icc 15 N ∧ 2 * ((p - 1) / 2) + 1 = p := fun p hp ↦ by
      rcases Finset.mem_sdiff.mp hp with ⟨hpf, hpnot⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hgt29 : 29 < p := by
        by_contra hle; push Not at hle
        exact hpnot (prime_le_29_mem_smallPrimes29 hpr hle)
      have hp_odd : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with rfl | h <;> omega
      have hp_leN : p ≤ N := (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hpf)).trans hnN
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    calc ∑ p ∈ n.primeFactors \ smallPrimes29, ((n / p ^ (n.factorization p) : ℕ) : ℝ)
        ≤ ∑ p ∈ n.primeFactors \ smallPrimes29, (n : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hpf := (Finset.mem_sdiff.mp hp).1
            have hpr := Nat.prime_of_mem_primeFactors hpf
            have ha1 : 1 ≤ n.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hpr hn0 (Nat.dvd_of_mem_primeFactors hpf)
            have h1 : n / p ^ (n.factorization p) ≤ n / p :=
              Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right hpr.pos ha1) hpr.pos
            have h2 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hpr.pos)]
              exact_mod_cast Nat.div_mul_le_self n p
            exact (by exact_mod_cast h1 : ((n / p ^ _ : ℕ) : ℝ) ≤ (n / p : ℕ)).trans h2
      _ = ∑ k ∈ (n.primeFactors \ smallPrimes29).image (fun p ↦ (p - 1) / 2),
            (if (2 * k + 1) ∣ n then (n : ℝ) / ((2 * k + 1 : ℕ) : ℝ) else 0) := by
          rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have h1 := (hinj p₁ hp₁).2; have h2 := (hinj p₂ hp₂).2; omega)]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
          rw [(hinj p hp).2]; simp only [hdvd, ↓reduceIte]
      _ ≤ ∑ k ∈ Finset.Icc 15 N,
            if (2 * k + 1) ∣ n then (n : ℝ) / ((2 * k + 1 : ℕ) : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ by
              rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
              exact (hinj p hp).1)
            (fun _ _ _ ↦ by split_ifs <;> positivity)

/-! ### 4. First-moment asymptotic bounds over `[1, N]` and odd integers in `[1, N]` -/

private def coeffP (p : ℕ) : ℚ :=
  1 / (p : ℚ) ^ 2 - ((p : ℚ) - 1) / (p : ℚ) ^ 4 - ((p : ℚ) - 1) / (p : ℚ) ^ 6 -
    ((p : ℚ) - 1) / (p : ℚ) ^ 8

private def cOddRat : ℚ := (∑ p ∈ oddSmallPrimes29, coeffP p) + 1 / 58

private def cAllRat : ℚ := coeffP 2 + cOddRat

private lemma dual_cauchy_rat_lt :
    ((cAllRat / 2) + (18 / 25 : ℚ) * (cOddRat / 4)) * (1 + 25 / 43 : ℚ) <
      (5655 / 10000 : ℚ) ^ 2 := by
  norm_num [cAllRat, cOddRat, oddSmallPrimes29, coeffP]

private lemma sum_Icc_tail_odd_sq_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 15 N, 1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 58 : ℝ) := by
  by_cases hN : N < 15
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push Not at hN
    let M : ℕ := N - 14
    have hsub : Finset.Icc 15 N = (Finset.range M).map ⟨(· + 15), add_left_injective 15⟩ := by
      ext k; simp only [M, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 15, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    rw [hsub, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have htele : ∑ j ∈ Finset.range M,
        ((1 / 2 : ℝ) * (1 / (2 * ((j + 15 : ℕ) : ℝ) - 1) - 1 / (2 * ((j + 15 : ℕ) : ℝ) + 1))) =
        (1 / 2 : ℝ) * (1 / 29 - 1 / (2 * ((M + 15 : ℕ) : ℝ) - 1)) := by
      have h1 := Finset.sum_range_sub'
        (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / (2 * ((j + 15 : ℕ) : ℝ) - 1))) M
      convert h1 using 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have : ((j + 1 + 15 : ℕ) : ℝ) = ((j + 15 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [this]; ring
      · simp only [zero_add]; push_cast; ring
    calc ∑ j ∈ Finset.range M, 1 / (((2 * (j + 15) + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ j ∈ Finset.range M,
            ((1 / 2 : ℝ) * (1 / (2 * ((j + 15 : ℕ) : ℝ) - 1) -
              1 / (2 * ((j + 15 : ℕ) : ℝ) + 1))) := Finset.sum_le_sum fun j _ ↦ by
            set u : ℝ := 2 * ((j + 15 : ℕ) : ℝ) + 1
            have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have hu_ge : 31 ≤ u := by dsimp [u]; push_cast; linarith
            have hu2 : 0 < u - 2 := by linarith
            have hu0 : 0 < u := by linarith
            have hcast : ((2 * (j + 15) + 1 : ℕ) : ℝ) = u := by dsimp [u]; push_cast; ring
            rw [hcast, show 2 * ((j + 15 : ℕ) : ℝ) - 1 = u - 2 by dsimp [u]; ring]
            have hrhs : (1 / 2 : ℝ) * (1 / (u - 2) - 1 / u) = 1 / ((u - 2) * u) := by
              field_simp [hu2.ne', hu0.ne']; ring
            rw [hrhs, one_div_le_one_div (sq_pos_of_pos hu0) (mul_pos hu2 hu0)]
            nlinarith
      _ = (1 / 2 : ℝ) * (1 / 29 - 1 / (2 * ((M + 15 : ℕ) : ℝ) - 1)) := htele
      _ ≤ 1 / 58 := by
          set rem : ℝ := 1 / (2 * ((M + 15 : ℕ) : ℝ) - 1)
          have hrem_nn : 0 ≤ rem := by
            dsimp [rem]
            apply one_div_nonneg.mpr
            have hm15 : (15 : ℝ) ≤ ((M + 15 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 15 M
            linarith
          linarith

private lemma sum_Icc_tail_inv_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 15 N, 1 / ((2 * k + 1 : ℕ) : ℝ) ≤ 1 + Real.log ((2 * N + 1 : ℕ) : ℝ) := by
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k + 1, fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega⟩
  have hsub : (Finset.Icc 15 N).map emb ⊆ Finset.Icc 1 (2 * N + 1) := by
    intro m hm; rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    change 2 * k + 1 ∈ Finset.Icc 1 (2 * N + 1)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc ∑ k ∈ Finset.Icc 15 N, 1 / ((2 * k + 1 : ℕ) : ℝ)
      = ∑ m ∈ (Finset.Icc 15 N).map emb, (m : ℝ)⁻¹ := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun k _ ↦ one_div _
    _ ≤ ∑ m ∈ Finset.Icc 1 (2 * N + 1), (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ 1 + Real.log ((2 * N + 1 : ℕ) : ℝ) := sum_inv_le_log (2 * N + 1) (by omega)

private lemma sum_localMajorant_all_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, localMajorant p n ≤
      ((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 2) + 2 * (N : ℝ) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hrew : ∑ n ∈ Finset.Icc 1 N, localMajorant p n =
      (1 / (p : ℝ)) * (∑ n ∈ (Finset.Icc 1 N).filter (p ∣ ·), (n : ℝ)) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (∑ n ∈ (Finset.Icc 1 N).filter (p ^ 2 ∣ ·), (n : ℝ)) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ n ∈ (Finset.Icc 1 N).filter (p ^ 3 ∣ ·), (n : ℝ)) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 4) * (∑ n ∈ (Finset.Icc 1 N).filter (p ^ 4 ∣ ·), (n : ℝ)) := by
    unfold localMajorant
    simp only [Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, hsub1]
    congr 1; congr 1; congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  rw [hrew]
  have hb1 := (sum_Icc_filter_dvd_bounds hp1 N).2
  have hb2 := (sum_Icc_filter_dvd_bounds (Nat.one_le_pow 2 p hp.pos) N).1
  have hb3 := (sum_Icc_filter_dvd_bounds (Nat.one_le_pow 3 p hp.pos) N).1
  have hb4 := (sum_Icc_filter_dvd_bounds (Nat.one_le_pow 4 p hp.pos) N).1
  have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
  have hm1 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  have hm2 := mul_le_mul_of_nonneg_left hb2 (div_nonneg hpm1_nn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2))
  have hm3 := mul_le_mul_of_nonneg_left hb3 (div_nonneg hpm1_nn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3))
  have hm4 := mul_le_mul_of_nonneg_left hb4 (div_nonneg hpm1_nn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 4))
  have hc_eq : ((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 2) =
      (1 / (p : ℝ)) * ((N : ℝ) ^ 2 / (2 * (p : ℝ))) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((N : ℝ) ^ 2 / (2 * ((p ^ 2 : ℕ) : ℝ))) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * ((N : ℝ) ^ 2 / (2 * ((p ^ 3 : ℕ) : ℝ))) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 4) * ((N : ℝ) ^ 2 / (2 * ((p ^ 4 : ℕ) : ℝ))) := by
    unfold coeffP; push_cast; field_simp [hp_pos.ne']
  have herr_le : (1 / (p : ℝ)) * ((N : ℝ) / 2) +
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((N : ℝ) / 2) +
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * ((N : ℝ) / 2) +
      (((p : ℝ) - 1) / (p : ℝ) ^ 4) * ((N : ℝ) / 2) ≤ 2 * (N : ℝ) := by
    have hle1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp.one_le) (by positivity)
    have hle2 : ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]) (by positivity)
    have hle3 : ((p : ℝ) - 1) / (p : ℝ) ^ 3 ≤ 1 :=
      div_le_one_of_le₀ (by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith [sq_nonneg ((p : ℝ) - 2)]) (by positivity)
    have hle4 : ((p : ℝ) - 1) / (p : ℝ) ^ 4 ≤ 1 :=
      div_le_one_of_le₀ (by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 2)]) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  linarith

private lemma sum_localMajorant_odd_le {p : ℕ} (hp : p.Prime) (hp_odd : ¬ 2 ∣ p) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n), localMajorant p n ≤
      ((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 4) + 4 * (N : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hodd_pow : ∀ k : ℕ, ¬ 2 ∣ p ^ k := fun k h2 ↦ hp_odd (Nat.prime_two.dvd_of_dvd_pow h2)
  have hrew : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n), localMajorant p n =
      (1 / (p : ℝ)) * (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ p ∣ n), (n : ℝ)) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ p ^ 2 ∣ n), (n : ℝ)) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ p ^ 3 ∣ n), (n : ℝ)) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 4) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ p ^ 4 ∣ n), (n : ℝ)) := by
    unfold localMajorant
    simp only [Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, hsub1]
    congr 1; congr 1; congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ by by_cases h1 : ¬ 2 ∣ n <;> by_cases h2 : p ∣ n <;> simp [h1, h2]; ring
    · exact Finset.sum_congr rfl fun n _ ↦ by by_cases h1 : ¬ 2 ∣ n <;> by_cases h2 : p ^ 2 ∣ n <;> simp [h1, h2]; ring
    · exact Finset.sum_congr rfl fun n _ ↦ by by_cases h1 : ¬ 2 ∣ n <;> by_cases h2 : p ^ 3 ∣ n <;> simp [h1, h2]; ring
    · exact Finset.sum_congr rfl fun n _ ↦ by by_cases h1 : ¬ 2 ∣ n <;> by_cases h2 : p ^ 4 ∣ n <;> simp [h1, h2]; ring
  rw [hrew]
  have hb1 := (sum_Icc_odd_filter_dvd_bounds hp.one_le hp_odd N).2
  have hb2 := (sum_Icc_odd_filter_dvd_bounds (Nat.one_le_pow 2 p hp.pos) (hodd_pow 2) N).1
  have hb3 := (sum_Icc_odd_filter_dvd_bounds (Nat.one_le_pow 3 p hp.pos) (hodd_pow 3) N).1
  have hb4 := (sum_Icc_odd_filter_dvd_bounds (Nat.one_le_pow 4 p hp.pos) (hodd_pow 4) N).1
  have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
  have hm1 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  have hm2 := mul_le_mul_of_nonneg_left hb2 (div_nonneg hpm1_nn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2))
  have hm3 := mul_le_mul_of_nonneg_left hb3 (div_nonneg hpm1_nn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3))
  have hm4 := mul_le_mul_of_nonneg_left hb4 (div_nonneg hpm1_nn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 4))
  have hc_eq : ((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 4) =
      (1 / (p : ℝ)) * ((N : ℝ) ^ 2 / (4 * (p : ℝ))) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((N : ℝ) ^ 2 / (4 * ((p ^ 2 : ℕ) : ℝ))) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * ((N : ℝ) ^ 2 / (4 * ((p ^ 3 : ℕ) : ℝ))) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 4) * ((N : ℝ) ^ 2 / (4 * ((p ^ 4 : ℕ) : ℝ))) := by
    unfold coeffP; push_cast; field_simp [hp_pos.ne']
  have herr_le : (1 / (p : ℝ)) * (N : ℝ) +
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (N : ℝ) +
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (N : ℝ) +
      (((p : ℝ) - 1) / (p : ℝ) ^ 4) * (N : ℝ) ≤ 4 * (N : ℝ) := by
    have hle1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp.one_le) (by positivity)
    have hle2 : ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]) (by positivity)
    have hle3 : ((p : ℝ) - 1) / (p : ℝ) ^ 3 ≤ 1 :=
      div_le_one_of_le₀ (by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith [sq_nonneg ((p : ℝ) - 2)]) (by positivity)
    have hle4 : ((p : ℝ) - 1) / (p : ℝ) ^ 4 ≤ 1 :=
      div_le_one_of_le₀ (by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 2)]) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  linarith

private lemma first_moment_all_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (primePowerCofactorSum n : ℝ) ≤
      ((cAllRat / 2 : ℚ) : ℝ) * (N : ℝ) ^ 2 +
        21 * (N : ℝ) * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N + 1))
  calc ∑ n ∈ Finset.Icc 1 N, (primePowerCofactorSum n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, ((∑ p ∈ smallPrimes29, localMajorant p n) +
          ∑ k ∈ Finset.Icc 15 N,
            if (2 * k + 1) ∣ n then (n : ℝ) / ((2 * k + 1 : ℕ) : ℝ) else 0) :=
        Finset.sum_le_sum fun n hn ↦
          primePowerCofactorSum_le_majorant (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    _ = (∑ p ∈ smallPrimes29, ∑ n ∈ Finset.Icc 1 N, localMajorant p n) +
          ∑ k ∈ Finset.Icc 15 N,
            (1 / ((2 * k + 1 : ℕ) : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 N).filter ((2 * k + 1) ∣ ·), (n : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm,
          Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 15 N)]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    _ ≤ (∑ p ∈ smallPrimes29, (((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 2) + 2 * (N : ℝ))) +
          ∑ k ∈ Finset.Icc 15 N,
            (1 / ((2 * k + 1 : ℕ) : ℝ)) *
              ((N : ℝ) ^ 2 / (2 * ((2 * k + 1 : ℕ) : ℝ)) + (N : ℝ) / 2) := by
        refine add_le_add
          (Finset.sum_le_sum fun p hp ↦ sum_localMajorant_all_le (prime_of_mem_smallPrimes29 hp) N)
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (sum_Icc_filter_dvd_bounds (by omega) N).2 (by positivity))
    _ ≤ ((cAllRat / 2 : ℚ) : ℝ) * (N : ℝ) ^ 2 +
          21 * (N : ℝ) * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) := by
        have hcard10 : smallPrimes29.card = 10 := by decide
        have h1 : ∑ p ∈ smallPrimes29, (((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 2) + 2 * (N : ℝ)) =
            (∑ p ∈ smallPrimes29, ((coeffP p : ℚ) : ℝ)) * ((N : ℝ) ^ 2 / 2) + 20 * (N : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hcard10, nsmul_eq_mul]
          norm_num; ring
        have h2 : ∑ k ∈ Finset.Icc 15 N,
            (1 / ((2 * k + 1 : ℕ) : ℝ)) *
              ((N : ℝ) ^ 2 / (2 * ((2 * k + 1 : ℕ) : ℝ)) + (N : ℝ) / 2) =
            ((N : ℝ) ^ 2 / 2) * (∑ k ∈ Finset.Icc 15 N, 1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) +
              ((N : ℝ) / 2) * (∑ k ∈ Finset.Icc 15 N, 1 / ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, h2]
        have hsq := mul_le_mul_of_nonneg_left (sum_Icc_tail_odd_sq_le N)
          (by positivity : 0 ≤ (N : ℝ) ^ 2 / 2)
        have hinv := mul_le_mul_of_nonneg_left (sum_Icc_tail_inv_le N)
          (by positivity : 0 ≤ (N : ℝ) / 2)
        have hc : (∑ p ∈ smallPrimes29, ((coeffP p : ℚ) : ℝ)) + (1 / 58 : ℝ) =
            (cAllRat : ℝ) := by
          rw [smallPrimes29_eq_insert, Finset.sum_insert notMem_oddSmallPrimes29_two]
          unfold cAllRat cOddRat; push_cast; ring
        have hcast_div : ((cAllRat / 2 : ℚ) : ℝ) * (N : ℝ) ^ 2 =
            (cAllRat : ℝ) * ((N : ℝ) ^ 2 / 2) := by push_cast; ring
        nlinarith [Nat.cast_nonneg (α := ℝ) N]

private lemma first_moment_odd_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n), (primePowerCofactorSum n : ℝ) ≤
      ((cOddRat / 4 : ℚ) : ℝ) * (N : ℝ) ^ 2 +
        37 * (N : ℝ) * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N + 1))
  let Iodd := (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n)
  calc ∑ n ∈ Iodd, (primePowerCofactorSum n : ℝ)
      ≤ ∑ n ∈ Iodd, ((∑ p ∈ oddSmallPrimes29, localMajorant p n) +
          ∑ k ∈ Finset.Icc 15 N,
            if (2 * k + 1) ∣ n then (n : ℝ) / ((2 * k + 1 : ℕ) : ℝ) else 0) :=
        Finset.sum_le_sum fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnI, hn2⟩
          have hmaj := primePowerCofactorSum_le_majorant
            (Finset.mem_Icc.mp hnI).1 (Finset.mem_Icc.mp hnI).2
          rw [smallPrimes29_eq_insert, Finset.sum_insert notMem_oddSmallPrimes29_two,
            localMajorant_eq_zero_of_not_dvd hn2, zero_add] at hmaj
          exact hmaj
    _ = (∑ p ∈ oddSmallPrimes29, ∑ n ∈ Iodd, localMajorant p n) +
          ∑ k ∈ Finset.Icc 15 N,
            (1 / ((2 * k + 1 : ℕ) : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n ∧ (2 * k + 1) ∣ n), (n : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm,
          Finset.sum_comm (s := Iodd) (t := Finset.Icc 15 N)]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [Iodd]
        simp only [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by
          by_cases h1 : ¬ 2 ∣ n <;> by_cases h2 : (2 * k + 1) ∣ n <;> simp [h1, h2]; ring
    _ ≤ (∑ p ∈ oddSmallPrimes29, (((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 4) + 4 * (N : ℝ))) +
          ∑ k ∈ Finset.Icc 15 N,
            (1 / ((2 * k + 1 : ℕ) : ℝ)) *
              ((N : ℝ) ^ 2 / (4 * ((2 * k + 1 : ℕ) : ℝ)) + (N : ℝ)) := by
        refine add_le_add
          (Finset.sum_le_sum fun p hp ↦ sum_localMajorant_odd_le
            (prime_of_mem_smallPrimes29 (by rw [smallPrimes29_eq_insert]; exact Finset.mem_insert_of_mem hp))
            (odd_of_mem_oddSmallPrimes29 hp).2 N)
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (sum_Icc_odd_filter_dvd_bounds (by omega) (by omega) N).2 (by positivity))
    _ ≤ ((cOddRat / 4 : ℚ) : ℝ) * (N : ℝ) ^ 2 +
          37 * (N : ℝ) * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) := by
        have hcard9 : oddSmallPrimes29.card = 9 := by decide
        have h1 : ∑ p ∈ oddSmallPrimes29, (((coeffP p : ℚ) : ℝ) * ((N : ℝ) ^ 2 / 4) + 4 * (N : ℝ)) =
            (∑ p ∈ oddSmallPrimes29, ((coeffP p : ℚ) : ℝ)) * ((N : ℝ) ^ 2 / 4) + 36 * (N : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hcard9, nsmul_eq_mul]
          norm_num; ring
        have h2 : ∑ k ∈ Finset.Icc 15 N,
            (1 / ((2 * k + 1 : ℕ) : ℝ)) *
              ((N : ℝ) ^ 2 / (4 * ((2 * k + 1 : ℕ) : ℝ)) + (N : ℝ)) =
            ((N : ℝ) ^ 2 / 4) * (∑ k ∈ Finset.Icc 15 N, 1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) +
              (N : ℝ) * (∑ k ∈ Finset.Icc 15 N, 1 / ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, h2]
        have hsq := mul_le_mul_of_nonneg_left (sum_Icc_tail_odd_sq_le N)
          (by positivity : 0 ≤ (N : ℝ) ^ 2 / 4)
        have hinv := mul_le_mul_of_nonneg_left (sum_Icc_tail_inv_le N)
          (Nat.cast_nonneg (α := ℝ) N)
        have hc : (∑ p ∈ oddSmallPrimes29, ((coeffP p : ℚ) : ℝ)) + (1 / 58 : ℝ) =
            (cOddRat : ℝ) := by unfold cOddRat; push_cast; ring
        have hcast_div : ((cOddRat / 4 : ℚ) : ℝ) * (N : ℝ) ^ 2 =
            (cOddRat : ℝ) * ((N : ℝ) ^ 2 / 4) := by push_cast; ring
        nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-! ### 5. Explicit finite-$x$ and $\limsup$ upper bounds $V(x) / x \le 17 / 30 < 1$ -/

/-- **Explicit Nontrivial Finite-$x$ Upper Bound**: there exists an explicit threshold $x_0 \ge 1$
such that for all real $x \ge x_0$,
$$V(x) \le \frac{17}{30} x.$$ -/
theorem exists_valueCount_le_seventeen_thirtieths :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (valueCount x : ℝ) ≤ (17 / 30 : ℝ) * x := by
  refine ⟨(200000000 : ℝ), by norm_num, fun x hx ↦ ?_⟩
  let N := ⌊x⌋₊
  have hN_ge : 200000000 ≤ N := (Nat.le_floor_iff (by linarith)).mpr hx
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNR_ge : (200000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  let VE := (valueSet x).filter Even
  let VO := (valueSet x).filter Odd
  have hpart : valueSet x = VE ∪ VO := by
    ext v; simp only [VE, VO, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hv ↦ (Nat.even_or_odd v).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint VE VO := by
    rw [Finset.disjoint_left]; intro v hvE hvO
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hvO).2) (Finset.mem_filter.mp hvE).2
  have hV_eq : (valueCount x : ℝ) = (VE.card : ℝ) + (VO.card : ℝ) := by
    rw [valueCount_def, hpart, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  set E : ℝ := (VE.card : ℝ)
  set O : ℝ := (VO.card : ℝ)
  have hsum_VE : E * (E - 1) ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n), (primePowerCofactorSum n : ℝ) := by
    refine (card_mul_pred_le_sum_of_even VE fun _ hv ↦ (Finset.mem_filter.mp hv).2).trans ?_
    classical
    choose f hf_mem hf_odd hf_eq using fun v (hv : v ∈ VE) ↦
      exists_odd_mem_of_even_mem_valueSet (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    let g : ℕ → ℕ := fun v ↦ if hv : v ∈ VE then f v hv else 0
    have hg_maps : ∀ v ∈ VE, g v ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n) := fun v hv ↦ by
      simp only [g, hv, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨hf_mem v hv, hf_odd v hv⟩
    have hg_inj : Set.InjOn g ↑VE := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have h1 : v₁ ∈ VE := hv₁; have h2 : v₂ ∈ VE := hv₂
      simp only [g, h1, h2, ↓reduceDIte] at heq
      rw [← hf_eq v₁ h1, ← hf_eq v₂ h2, heq]
    calc ∑ v ∈ VE, (v : ℝ)
        = ∑ v ∈ VE, (primePowerCofactorSum (g v) : ℝ) := Finset.sum_congr rfl fun v hv ↦ by
            simp only [g, hv, ↓reduceDIte, hf_eq v hv]
      _ = ∑ n ∈ VE.image g, (primePowerCofactorSum n : ℝ) :=
          (Finset.sum_image (f := fun n ↦ (primePowerCofactorSum n : ℝ)) hg_inj).symm
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n), (primePowerCofactorSum n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ by rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩; exact hg_maps v hv)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hsum_all : E * (E - 1) + O ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, (primePowerCofactorSum n : ℝ) := by
    have hlow : E * (E - 1) + O ^ 2 ≤ ∑ v ∈ valueSet x, (v : ℝ) := by
      rw [hpart, Finset.sum_union hdisj]
      exact add_le_add
        (card_mul_pred_le_sum_of_even VE fun _ hv ↦ (Finset.mem_filter.mp hv).2)
        (sq_card_le_sum_of_odd VO fun _ hv ↦ (Finset.mem_filter.mp hv).2)
    refine hlow.trans ?_
    classical
    have hv_ex : ∀ v ∈ valueSet x, ∃ n ∈ Finset.Icc 1 N, primePowerCofactorSum n = v :=
      fun v hv ↦ by rw [valueSet_def] at hv; exact Finset.mem_image.mp hv
    choose f hf_mem hf_eq using hv_ex
    let g : ℕ → ℕ := fun v ↦ if hv : v ∈ valueSet x then f v hv else 0
    have hg_inj : Set.InjOn g ↑(valueSet x) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have h1 : v₁ ∈ valueSet x := hv₁; have h2 : v₂ ∈ valueSet x := hv₂
      simp only [g, h1, h2, ↓reduceDIte] at heq
      rw [← hf_eq v₁ h1, ← hf_eq v₂ h2, heq]
    calc ∑ v ∈ valueSet x, (v : ℝ)
        = ∑ v ∈ valueSet x, (primePowerCofactorSum (g v) : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ by simp only [g, hv, ↓reduceDIte, hf_eq v hv]
      _ = ∑ n ∈ (valueSet x).image g, (primePowerCofactorSum n : ℝ) :=
          (Finset.sum_image (f := fun n ↦ (primePowerCofactorSum n : ℝ)) hg_inj).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (primePowerCofactorSum n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ by
              rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
              simp only [g, hv, ↓reduceDIte]; exact hf_mem v hv)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hlog_bound : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) / 1048576 + 20 := by
    have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0 : ℝ) < 1048576))
    rw [Real.log_div hpos.ne' (by norm_num)] at h1
    have h2 : Real.log (1048576 : ℝ) ≤ 20 := by
      rw [show (1048576 : ℝ) = (2 : ℝ) ^ 20 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hE_le_N : E ≤ (N : ℝ) := by
    have hcard_le : VE.card ≤ N := by
      refine (Finset.card_le_card (Finset.filter_subset Even (valueSet x))).trans ?_
      rw [valueSet_def]
      exact Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
    exact Nat.cast_le.mpr hcard_le
  have hM_all := first_moment_all_le N
  have hM_odd := first_moment_odd_le N
  have hdual : (E + O) ^ 2 ≤ ((E ^ 2 + O ^ 2) + (18 / 25 : ℝ) * E ^ 2) * (1 + 25 / 43 : ℝ) := by
    nlinarith [sq_nonneg ((43 : ℝ) * E - 25 * O)]
  have hrat_real : (((((cAllRat / 2) + (18 / 25 : ℚ) * (cOddRat / 4)) *
      (1 + 25 / 43 : ℚ) : ℚ)) : ℝ) ≤ (((5655 / 10000 : ℚ) ^ 2 : ℚ) : ℝ) :=
    Rat.cast_le.mpr dual_cauchy_rat_lt.le
  set cA : ℝ := ((cAllRat / 2 : ℚ) : ℝ)
  set cO : ℝ := ((cOddRat / 4 : ℚ) : ℝ)
  have hprod_main : (cA + (18 / 25 : ℝ) * cO) * (1 + 25 / 43 : ℝ) ≤ (5655 / 10000 : ℝ) ^ 2 := by
    dsimp [cA, cO]
    have hcast_eq : (((((cAllRat / 2) + (18 / 25 : ℚ) * (cOddRat / 4)) *
        (1 + 25 / 43 : ℚ) : ℚ)) : ℝ) =
        (((cAllRat / 2 : ℚ) : ℝ) + (18 / 25 : ℝ) * ((cOddRat / 4 : ℚ) : ℝ)) *
          (1 + 25 / 43 : ℝ) := by push_cast; ring
    have hrhs_eq : ((((5655 / 10000 : ℚ) ^ 2 : ℚ)) : ℝ) = (5655 / 10000 : ℝ) ^ 2 := by norm_num
    linarith
  have hsq_le : (E + O) ^ 2 ≤ ((17 / 30 : ℝ) * (N : ℝ)) ^ 2 := by
    set L : ℝ := Real.log ((2 * N + 1 : ℕ) : ℝ)
    have hL_le : L ≤ (2 * (N : ℝ) + 1) / 1048576 + 20 := by
      dsimp [L]; convert hlog_bound using 2; push_cast; ring
    have hcomb : (E ^ 2 + O ^ 2) + (18 / 25 : ℝ) * E ^ 2 ≤
        (cA + (18 / 25 : ℝ) * cO) * (N : ℝ) ^ 2 +
          50 * (N : ℝ) * (1 + ((2 * (N : ℝ) + 1) / 1048576 + 20)) := by
      have hEnn : 0 ≤ E := Nat.cast_nonneg _
      have h1 : E ^ 2 + O ^ 2 ≤ (E * (E - 1) + O ^ 2) + E := by ring_nf; exact le_rfl
      have h2 : E ^ 2 ≤ E * (E - 1) + E := by ring_nf; exact le_rfl
      have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N + 1))
      nlinarith
    have hmargin : ((5655 / 10000 : ℝ) ^ 2) * (N : ℝ) ^ 2 +
        (1 + 25 / 43 : ℝ) * (50 * (N : ℝ) * (1 + ((2 * (N : ℝ) + 1) / 1048576 + 20))) ≤
        ((17 / 30 : ℝ) * (N : ℝ)) ^ 2 := by
      nlinarith [hNR_ge]
    nlinarith [mul_le_mul_of_nonneg_right hprod_main (sq_nonneg (N : ℝ))]
  have hEO_le : E + O ≤ (17 / 30 : ℝ) * (N : ℝ) := by
    by_contra hgt; push Not at hgt
    have : ((17 / 30 : ℝ) * (N : ℝ)) ^ 2 < (E + O) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  rw [hV_eq]
  exact hEO_le.trans (mul_le_mul_of_nonneg_left hN_le_x (by norm_num))

/-- **Unconditional Nontrivial Upper Bound on $\limsup_{x \to \infty} V(x) / x$**:
$$\limsup_{x \to \infty} \frac{V(x)}{x} \le \frac{17}{30} < 1.$$ -/
theorem limsup_valueCount_div_le :
    Filter.limsup (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ≤ (17 / 30 : ℝ) := by
  rcases exists_valueCount_le_seventeen_thirtieths with ⟨x₀, hx₀, hbound⟩
  have hcob : Filter.IsCobounded (· ≤ ·) (Filter.map (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    rcases ((Filter.eventually_map.mp ha).and (eventually_ge_atTop (1 : ℝ))).exists with
      ⟨x, hxa, hx1⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    exact le_trans (div_nonneg (Nat.cast_nonneg _) hx_pos.le) hxa
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hx₀.trans hx)
  exact (div_le_iff₀ hx_pos).mpr (hbound x hx)

end TruthMines.Results.ErdosPrimePowerCofactorValues
