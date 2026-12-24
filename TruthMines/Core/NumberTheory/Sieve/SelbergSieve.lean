module

public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Finset.NatDivisors
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-!
# General Multiplicative Selberg $\Lambda^2$ Sieve and Admissible $k$-Tuple Upper Bounds

Extends Mathlib's `BoundingSieve` and `TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms`
with the general theory of the Selberg $\Lambda^2$ upper-bound sieve (Halberstam–Richert Ch. 3 &
Theorem 5.7; Friedlander–Iwaniec *Opera de Cribro* Ch. 7):

1. **Diagonalization, Möbius inversion, and exact optimality**:
   * Linear transform `selbergTransform` ($u_l = \sum_{d \mid P,\, l \mid d} \nu(d) \lambda_d$) and
     dual variable `selbergDualWeight` ($y_l = g(l)^{-1} u_l$, where $g = \texttt{selbergTerms}$).
   * Exact Möbius recovery (`selbergWeight_eq_sum_moebius_div_nu`) and normalization
     (`sum_moebius_mul_selbergTransform_eq_apply_one`).
   * Exact Pythagorean excess identity (`mainSum_lambdaSquared_sub_inv_selbergSum_eq`), proving
     both global optimality (`inv_selbergSum_le_mainSum_lambdaSquared`) and uniqueness of
     `selbergWeight s z` on `{d ∣ P : d ≤ z}` (`mainSum_lambdaSquared_eq_inv_selbergSum_iff`).

2. **Sharp $\tau_3(d) = 3^{\omega(d)}$ remainder bound**:
   * Combinatorial identity `card_lcm_eq_eq_three_pow_omega`.
   * Weighted upper bound (`siftedSum_le_mainSum_add_weighted`), sharp $\tau_3$ upper bound
     (`siftedSum_le_div_selbergSum_add_three_pow_omega`), and divisor-power remainder corollary
     (`siftedSum_le_div_selbergSum_add_of_rem_le`) via `DivisorHarmonicBounds`.

3. **General admissible $k$-tuple linear-form Selberg upper bound**:
   * Exact $k$-fold harmonic simplex lower bound (`log_pow_div_factorial_le_sum_pi_inv_prod`).
   * Truncated Hardy–Littlewood singular-series denominator bound and Halberstam–Richert
     Theorem 5.7 (`linearFormsPrimeCount_le_of_cutoff`) for arbitrary $k \ge 1$ integer linear
     forms.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

namespace TruthMines.Core.NumberTheory.Sieve

/-! ### 0. Small local helpers -/

private lemma card_primeFactors_eq_omega (n : ℕ) : n.primeFactors.card = ω n := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors,
    List.card_toFinset]

private lemma sum_moebius_div_eq_ite (q : ℕ) :
    (∑ t ∈ q.divisors, (μ t : ℝ)) = if q = 1 then 1 else 0 := by
  have h1 : (∑ t ∈ q.divisors, μ t) = if q = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using
    congrArg (Int.cast (R := ℝ)) h1

private lemma coprime_of_disjoint_primeFactors {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : Disjoint m.primeFactors n.primeFactors) : m.Coprime n := by
  rw [Nat.Coprime]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact Finset.disjoint_left.mp h
    (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left m n), hm⟩)
    (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right m n), hn⟩)

private lemma gcd_mul_gcd_of_dvd_mul_coprime {a m n : ℕ} (ha0 : a ≠ 0) (hm0 : m ≠ 0)
    (hn0 : n ≠ 0) (hcop : m.Coprime n) (hdvd : a ∣ m * n) : a.gcd m * a.gcd n = a := by
  have hcop_g : (a.gcd m).Coprime (a.gcd n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right a m)).coprime_dvd_right (Nat.gcd_dvd_right a n)
  refine Nat.dvd_antisymm (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a m) (Nat.gcd_dvd_left a n)) ?_
  have hgm0 : a.gcd m ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a m) (Nat.pos_of_ne_zero ha0)).ne'
  have hgn0 : a.gcd n ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a n) (Nat.pos_of_ne_zero ha0)).ne'
  refine (Nat.factorization_le_iff_dvd ha0 (mul_ne_zero hgm0 hgn0)).mp fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hgm0 hgn0, Finsupp.add_apply,
      Nat.factorization_gcd ha0 hm0, Nat.factorization_gcd ha0 hn0,
      Finsupp.inf_apply, Finsupp.inf_apply]
    have hle : a.factorization p ≤ m.factorization p + n.factorization p := by
      have := (Nat.factorization_le_iff_dvd ha0 (mul_ne_zero hm0 hn0)).mpr hdvd p
      rwa [Nat.factorization_mul hm0 hn0, Finsupp.add_apply] at this
    change a.factorization p ≤ min (a.factorization p) (m.factorization p) +
      min (a.factorization p) (n.factorization p)
    by_cases hpm : p ∣ m
    · have hpn : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
      rw [Nat.factorization_eq_zero_of_not_dvd hpn] at hle ⊢
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm] at hle ⊢
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### 1. Exact diagonalization, Möbius recovery, and optimality of Selberg weights -/

/-- The Selberg linear change of variables `u(l) = ∑_{d ∣ P, l ∣ d} ν(d) w(d)`. -/
def selbergTransform (s : BoundingSieve) (w : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0

/-- The diagonalized Selberg dual variable `y(l) = g(l)⁻¹ u(l)`, where `g = s.selbergTerms`. -/
def selbergDualWeight (s : BoundingSieve) (w : ℕ → ℝ) (l : ℕ) : ℝ :=
  (s.selbergTerms l)⁻¹ * selbergTransform s w l

/-- Relation `u(l) = g(l) y(l)` on divisors of `s.prodPrimes`. -/
theorem selbergTransform_eq_mul_selbergDualWeight (s : BoundingSieve) (w : ℕ → ℝ) {l : ℕ}
    (hl : l ∣ s.prodPrimes) :
    selbergTransform s w l = s.selbergTerms l * selbergDualWeight s w l := by
  rw [selbergDualWeight, ← mul_assoc, mul_inv_cancel₀ (s.selbergTerms_pos hl).ne', one_mul]

/-- The diagonalized quadratic form `mainSum (λ²) = ∑_{l ∣ P} g(l) y(l)²`. -/
theorem mainSum_lambdaSquared_eq_sum_selbergDualWeight_sq (s : BoundingSieve) (w : ℕ → ℝ) :
    s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ l ∈ s.prodPrimes.divisors, s.selbergTerms l * (selbergDualWeight s w l) ^ 2 := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
  change (s.selbergTerms l)⁻¹ * (selbergTransform s w l) ^ 2 =
    s.selbergTerms l * ((s.selbergTerms l)⁻¹ * selbergTransform s w l) ^ 2
  field_simp [hg]

private lemma sum_moebius_div_between {P a b : ℕ} (hb : b ∈ P.divisors) :
    (∑ l ∈ P.divisors, if a ∣ l ∧ l ∣ b then (μ (l / a) : ℝ) else 0) =
      if b = a then 1 else 0 := by
  rcases Nat.mem_divisors.mp hb with ⟨hbP, hP0⟩
  have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hbP
  by_cases hab : a ∣ b
  · have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hb0 hab
    let q := b / a
    have hbq : a * q = b := Nat.mul_div_cancel' hab
    have hq0 : q ≠ 0 := fun h ↦ hb0 (by rw [← hbq, h, mul_zero])
    have hsub : P.divisors.filter (fun l ↦ a ∣ l ∧ l ∣ b) = q.divisors.image (a * ·) := by
      ext l
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨_, hal, hlb⟩
        exact ⟨l / a, ⟨(mul_dvd_mul_iff_left ha0).mp (by rwa [Nat.mul_div_cancel' hal, hbq]), hq0⟩,
          Nat.mul_div_cancel' hal⟩
      · rintro ⟨t, ⟨ht, _⟩, rfl⟩
        exact ⟨⟨(hbq ▸ mul_dvd_mul_left a ht).trans hbP, hP0⟩, dvd_mul_right a t,
          hbq ▸ mul_dvd_mul_left a ht⟩
    rw [← Finset.sum_filter, hsub, Finset.sum_image fun _ _ _ _ h ↦ mul_left_cancel₀ ha0 h]
    have hrew : ∀ t ∈ q.divisors, (μ (a * t / a) : ℝ) = (μ t : ℝ) := fun t _ ↦ by
      rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero ha0)]
    rw [Finset.sum_congr rfl hrew, sum_moebius_div_eq_ite q]
    simp [q, Nat.div_eq_iff_eq_mul_left (Nat.pos_of_ne_zero ha0) hab]
  · rw [ite_eq_right (by rintro rfl; exact hab dvd_rfl)]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hab (h.1.trans h.2)

/-- Exact Möbius inversion recovering `w(d)` from `selbergTransform s w` for every `d ∣ P`. -/
theorem selbergWeight_eq_sum_moebius_div_nu (s : BoundingSieve) (w : ℕ → ℝ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    w d = (s.nu d)⁻¹ *
      ∑ l ∈ s.prodPrimes.divisors,
        if d ∣ l then (μ (l / d) : ℝ) * selbergTransform s w l else 0 := by
  have hsum :
      (∑ l ∈ s.prodPrimes.divisors,
          if d ∣ l then (μ (l / d) : ℝ) * selbergTransform s w l else 0) = s.nu d * w d := by
    calc
      _ = ∑ l ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
            if d ∣ l ∧ l ∣ b then (μ (l / d) : ℝ) * (s.nu b * w b) else 0 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [selbergTransform]
          by_cases hdl : d ∣ l
          · simp only [hdl, true_and, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
          · simp [hdl]
      _ = ∑ b ∈ s.prodPrimes.divisors,
            (∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ∣ b then (μ (l / d) : ℝ) else 0) *
              (s.nu b * w b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      _ = ∑ b ∈ s.prodPrimes.divisors, if b = d then s.nu b * w b else 0 :=
          Finset.sum_congr rfl fun b hb ↦ by
            rw [sum_moebius_div_between hb]; split_ifs <;> ring
      _ = s.nu d * w d := by
          rw [Finset.sum_ite_eq']
          simp [Nat.mem_divisors.mpr ⟨hd, s.prodPrimes_ne_zero⟩]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (s.nu_ne_zero hd), one_mul]

/-- Normalization identity `∑_{l ∣ P} μ(l) u(l) = w(1)`. -/
theorem sum_moebius_mul_selbergTransform_eq_apply_one (s : BoundingSieve) (w : ℕ → ℝ) :
    ∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * selbergTransform s w l = w 1 := by
  have h := selbergWeight_eq_sum_moebius_div_nu s w (one_dvd s.prodPrimes)
  rw [s.nu_mult.map_one, inv_one, one_mul] at h
  simpa using h.symm

private lemma selbergTransform_eq_zero_of_lt (s : BoundingSieve) {w : ℕ → ℝ} {z l : ℕ}
    (hw : ∀ d, z < d → w d = 0) (hl : z < l) : selbergTransform s w l = 0 := by
  rw [selbergTransform]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  split_ifs with hld
  · have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hld
    rw [hw d (by omega), mul_zero]
  · rfl

private lemma moebius_sq_eq_one_of_dvd_prodPrimes (s : BoundingSieve) {l : ℕ}
    (hl : l ∣ s.prodPrimes) : (μ l : ℝ) ^ 2 = 1 := by
  rw [← sq_abs, ← Int.cast_abs,
    ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hl),
    Int.cast_one, one_pow]

/-- Exact Pythagorean excess identity for the Selberg quadratic form: for any `w` with `w 1 = 1`
and `w d = 0` for `d > z`, the excess of `mainSum (λ²)` over `(selbergSum s z)⁻¹` is a sum of
weighted squares centered at the optimal Selberg transform. -/
theorem mainSum_lambdaSquared_sub_inv_selbergSum_eq (s : BoundingSieve) {w : ℕ → ℝ} {z : ℕ}
    (hz : 1 ≤ z) (hw1 : w 1 = 1) (hw_supp : ∀ d, z < d → w d = 0) :
    s.mainSum (BoundingSieve.lambdaSquared w) - (selbergSum s z)⁻¹ =
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
        (s.selbergTerms l)⁻¹ *
          (selbergTransform s w l - (μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2 := by
  set S := selbergSum s z
  have hS_ne : S ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)).ne'
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
        (s.selbergTerms l)⁻¹ * (selbergTransform s w l) ^ 2 := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (s.selbergTerms l)⁻¹ * (selbergTransform s w l) ^ 2 = _
    split_ifs with hlz
    · rfl
    · rw [selbergTransform_eq_zero_of_lt s hw_supp (not_le.mp hlz)]; ring
  have hlin :
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
        (μ l : ℝ) * selbergTransform s w l = 1 := by
    rw [Finset.sum_filter]
    have heq : (∑ l ∈ s.prodPrimes.divisors,
        if l ≤ z then (μ l : ℝ) * selbergTransform s w l else 0) =
        ∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * selbergTransform s w l :=
      Finset.sum_congr rfl fun l _ ↦ by
        split_ifs with hlz
        · rfl
        · rw [selbergTransform_eq_zero_of_lt s hw_supp (not_le.mp hlz), mul_zero]
    rw [heq, sum_moebius_mul_selbergTransform_eq_apply_one, hw1]
  have hexp :
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
        (s.selbergTerms l)⁻¹ *
          (selbergTransform s w l - (μ l : ℝ) * s.selbergTerms l / S) ^ 2 =
      (∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
          (s.selbergTerms l)⁻¹ * (selbergTransform s w l) ^ 2) -
        2 / S * (∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
          (μ l : ℝ) * selbergTransform s w l) +
        (∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z), s.selbergTerms l) / S ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
    have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
    have hmu : (μ l : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_dvd_prodPrimes s hlP
    field_simp [hg, hS_ne]
    nlinarith [hmu]
  rw [hmain, hexp, hlin, show (∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
    s.selbergTerms l) = S from rfl]
  field_simp [hS_ne]
  ring

/-- Global quadratic optimality of the Selberg $\Lambda^2$ sieve: for any real weights `w` with
`w 1 = 1` and `w d = 0` for `d > z`, `(selbergSum s z)⁻¹ ≤ s.mainSum (lambdaSquared w)`. -/
theorem inv_selbergSum_le_mainSum_lambdaSquared (s : BoundingSieve) {w : ℕ → ℝ} {z : ℕ}
    (hz : 1 ≤ z) (hw1 : w 1 = 1) (hw_supp : ∀ d, z < d → w d = 0) :
    (selbergSum s z)⁻¹ ≤ s.mainSum (BoundingSieve.lambdaSquared w) := by
  have hex := mainSum_lambdaSquared_sub_inv_selbergSum_eq s hz hw1 hw_supp
  have hnn : 0 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
      (s.selbergTerms l)⁻¹ *
        (selbergTransform s w l - (μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2 :=
    Finset.sum_nonneg fun l hl ↦ mul_nonneg
      (inv_nonneg.mpr (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
      (sq_nonneg _)
  linarith

/-- Exact uniqueness of the optimal Selberg weights: `mainSum (λ²) = (selbergSum s z)⁻¹` holds
if and only if `w d = selbergWeight s z d` for every divisor `d ∣ P` with `d ≤ z`. -/
theorem mainSum_lambdaSquared_eq_inv_selbergSum_iff (s : BoundingSieve) {w : ℕ → ℝ} {z : ℕ}
    (hz : 1 ≤ z) (hw1 : w 1 = 1) (hw_supp : ∀ d, z < d → w d = 0) :
    s.mainSum (BoundingSieve.lambdaSquared w) = (selbergSum s z)⁻¹ ↔
      ∀ d, d ∣ s.prodPrimes → d ≤ z → w d = selbergWeight s z d := by
  constructor
  · intro heq d hdP hdz
    have hex := mainSum_lambdaSquared_sub_inv_selbergSum_eq s hz hw1 hw_supp
    rw [heq, sub_self] at hex
    have hall : ∀ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z),
        selbergTransform s w l = selbergTransform s (selbergWeight s z) l := fun l hl ↦ by
      have hterm_eq : (s.selbergTerms l)⁻¹ *
          (selbergTransform s w l - (μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ mul_nonneg
          (inv_nonneg.mpr
            (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le)
          (sq_nonneg _)).mp hex.symm l hl
      rcases Finset.mem_filter.mp hl with ⟨hlP, hlz⟩
      have hpos : (s.selbergTerms l)⁻¹ ≠ 0 :=
        inv_ne_zero (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hlP)).ne'
      have hsq : (selbergTransform s w l - (μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm_eq).resolve_left hpos
      have hopt : selbergTransform s (selbergWeight s z) l =
          if l ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergSum s z else 0 :=
        sum_divisors_ite_dvd_nu_mul_selbergWeight s z hlP
      rw [hopt, ite_eq_left hlz]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [selbergWeight_eq_sum_moebius_div_nu s w hdP,
      selbergWeight_eq_sum_moebius_div_nu s (selbergWeight s z) hdP]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    by_cases hdl : d ∣ l
    · rw [ite_eq_left hdl, ite_eq_left hdl]
      by_cases hlz : l ≤ z
      · rw [hall l (Finset.mem_filter.mpr ⟨hl, hlz⟩)]
      · rw [selbergTransform_eq_zero_of_lt s hw_supp (not_le.mp hlz),
          selbergTransform_eq_zero_of_lt s (fun _ hm ↦ selbergWeight_eq_zero_of_lt s hm)
            (not_le.mp hlz)]
    · simp [hdl]
  · intro hmatch
    have hEq_all : ∀ d, d ∣ s.prodPrimes → w d = selbergWeight s z d := fun d hdP ↦ by
      by_cases hdz : d ≤ z
      · exact hmatch d hdP hdz
      · rw [hw_supp d (not_le.mp hdz), selbergWeight_eq_zero_of_lt s (not_le.mp hdz)]
    have htr : ∀ l, selbergTransform s w l = selbergTransform s (selbergWeight s z) l := fun l ↦
      Finset.sum_congr rfl fun d hd ↦ by rw [hEq_all d (Nat.dvd_of_mem_divisors hd)]
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq,
      ← mainSum_lambdaSquared_selbergWeight s hz,
      s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (s.selbergTerms l)⁻¹ * (selbergTransform s w l) ^ 2 =
      (s.selbergTerms l)⁻¹ * (selbergTransform s (selbergWeight s z) l) ^ 2
    rw [htr l]

/-! ### 2. Sharp $\tau_3(d) = 3^{\omega(d)}$ remainder bound on `BoundingSieve` -/

/-- For every nonzero squarefree `d`, the number of ordered divisor pairs `(d₁, d₂)` with
`lcm(d₁, d₂) = d` is exactly `3^{ω(d)}`. -/
theorem card_lcm_eq_eq_three_pow_omega {d : ℕ} (hd : Squarefree d) :
    ((d.divisors ×ˢ d.divisors).filter fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d).card = 3 ^ ω d := by
  classical
  have hd0 : d ≠ 0 := hd.ne_zero
  let S := d.primeFactors
  let f : ℕ × ℕ → S → Fin 3 := fun p q ↦
    if (q : ℕ) ∣ p.1 then (if (q : ℕ) ∣ p.2 then 2 else 0) else 1
  have heq_dvd : ∀ {a b : ℕ}, a ∈ d.divisors → b ∈ d.divisors →
      (∀ q ∈ S, (q ∣ a ↔ q ∣ b)) → a = b := fun ha hb hiff ↦ by
    have ha_sq := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hb_sq := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [← Nat.prod_primeFactors_of_squarefree ha_sq,
      ← Nat.prod_primeFactors_of_squarefree hb_sq]
    congr 1; ext q
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hqa, _⟩
      exact ⟨hq, (hiff q (Nat.mem_primeFactors.mpr
        ⟨hq, hqa.trans (Nat.dvd_of_mem_divisors ha), hd0⟩)).mp hqa,
        (Nat.pos_of_mem_divisors hb).ne'⟩
    · rintro ⟨hq, hqb, _⟩
      exact ⟨hq, (hiff q (Nat.mem_primeFactors.mpr
        ⟨hq, hqb.trans (Nat.dvd_of_mem_divisors hb), hd0⟩)).mpr hqb,
        (Nat.pos_of_mem_divisors ha).ne'⟩
  have hbij : ((d.divisors ×ˢ d.divisors).filter fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d).card =
      (Finset.univ : Finset (S → Fin 3)).card := by
    refine Finset.card_bij (fun p _ ↦ f p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hfeq
      rcases Finset.mem_filter.mp hp₁ with ⟨hmem₁, hlcm₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hmem₂, hlcm₂⟩
      rcases Finset.mem_product.mp hmem₁ with ⟨h11, h12⟩
      rcases Finset.mem_product.mp hmem₂ with ⟨h21, h22⟩
      have hcoord : ∀ q ∈ S, (q ∣ p₁.1 ↔ q ∣ p₂.1) ∧ (q ∣ p₁.2 ↔ q ∣ p₂.2) := fun q hq ↦ by
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
        have hor₁ : q ∣ p₁.1 ∨ q ∣ p₁.2 :=
          hqp.prime.dvd_or_dvd ((hlcm₁ ▸ hqd).trans (Nat.lcm_dvd_mul p₁.1 p₁.2))
        have hor₂ : q ∣ p₂.1 ∨ q ∣ p₂.2 :=
          hqp.prime.dvd_or_dvd ((hlcm₂ ▸ hqd).trans (Nat.lcm_dvd_mul p₂.1 p₂.2))
        have h := congrFun hfeq ⟨q, hq⟩
        have h1_iff : ∀ (p : ℕ × ℕ), q ∣ p.1 ↔ f p ⟨q, hq⟩ ≠ 1 := fun p ↦ by
          dsimp only [f]
          by_cases a1 : q ∣ p.1
          · by_cases a2 : q ∣ p.2 <;> simp [a1, a2]
          · simp [a1]
        have h2_iff : ∀ (p : ℕ × ℕ), (q ∣ p.1 ∨ q ∣ p.2) → (q ∣ p.2 ↔ f p ⟨q, hq⟩ ≠ 0) :=
          fun p hor ↦ by
            dsimp only [f]
            by_cases a1 : q ∣ p.1
            · by_cases a2 : q ∣ p.2 <;> simp [a1, a2]
            · simp [a1, hor.resolve_left a1]
        exact ⟨by rw [h1_iff p₁, h1_iff p₂, h], by rw [h2_iff p₁ hor₁, h2_iff p₂ hor₂, h]⟩
      refine Prod.ext (heq_dvd h11 h21 fun q hq ↦ (hcoord q hq).1)
        (heq_dvd h12 h22 fun q hq ↦ (hcoord q hq).2)
    · intro g _
      let d₁ := ∏ q ∈ S.attach.filter (fun q ↦ g q ≠ 1), (q : ℕ)
      let d₂ := ∏ q ∈ S.attach.filter (fun q ↦ g q ≠ 0), (q : ℕ)
      have hattach_prod : ∏ q ∈ S.attach, (q : ℕ) = d := by
        rw [Finset.prod_attach S (fun q : ℕ ↦ q), Nat.prod_primeFactors_of_squarefree hd]
      have hd₁_dvd : d₁ ∣ d := hattach_prod ▸
        Finset.prod_dvd_prod_of_subset _ _ (fun q : S ↦ (q : ℕ)) (Finset.filter_subset _ _)
      have hd₂_dvd : d₂ ∣ d := hattach_prod ▸
        Finset.prod_dvd_prod_of_subset _ _ (fun q : S ↦ (q : ℕ)) (Finset.filter_subset _ _)
      have hlcm : d₁.lcm d₂ = d := by
        refine Nat.dvd_antisymm (Nat.lcm_dvd hd₁_dvd hd₂_dvd) ?_
        have hsq_lcm : Squarefree (d₁.lcm d₂) :=
          hd.squarefree_of_dvd (Nat.lcm_dvd hd₁_dvd hd₂_dvd)
        rw [← Nat.prod_primeFactors_of_squarefree hd, ← Nat.prod_primeFactors_of_squarefree hsq_lcm]
        refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
        have hp' := Nat.mem_primeFactors.mp hp
        have hq : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2.1, hd0⟩
        have hmem : p ∣ d₁ ∨ p ∣ d₂ := by
          by_cases h1 : g ⟨p, hq⟩ = 1
          · exact Or.inr (Finset.dvd_prod_of_mem (fun q : S ↦ (q : ℕ))
              (Finset.mem_filter.mpr ⟨Finset.mem_attach S ⟨p, hq⟩, by dsimp; rw [h1]; decide⟩))
          · exact Or.inl (Finset.dvd_prod_of_mem (fun q : S ↦ (q : ℕ))
              (Finset.mem_filter.mpr ⟨Finset.mem_attach S ⟨p, hq⟩, h1⟩))
        exact Nat.mem_primeFactors.mpr ⟨hp'.1,
          hmem.elim (fun h ↦ h.trans (Nat.dvd_lcm_left _ _))
            (fun h ↦ h.trans (Nat.dvd_lcm_right _ _)), hsq_lcm.ne_zero⟩
      have hdvd_d1 : ∀ q : S, (q : ℕ) ∣ d₁ ↔ g q ≠ 1 := fun q ↦
        ⟨fun h ↦ by
          rcases ((Nat.prime_of_mem_primeFactors q.2).prime.dvd_finsetProd_iff
            (fun r : S ↦ (r : ℕ))).mp h with ⟨r, hr, hqr⟩
          have hrq : r = q := Subtype.ext ((Nat.prime_of_mem_primeFactors r.2).dvd_iff_eq
            (Nat.prime_of_mem_primeFactors q.2).ne_one |>.mp hqr)
          exact hrq ▸ (Finset.mem_filter.mp hr).2,
        fun h ↦ Finset.dvd_prod_of_mem (fun r : S ↦ (r : ℕ))
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)⟩
      have hdvd_d2 : ∀ q : S, (q : ℕ) ∣ d₂ ↔ g q ≠ 0 := fun q ↦
        ⟨fun h ↦ by
          rcases ((Nat.prime_of_mem_primeFactors q.2).prime.dvd_finsetProd_iff
            (fun r : S ↦ (r : ℕ))).mp h with ⟨r, hr, hqr⟩
          have hrq : r = q := Subtype.ext ((Nat.prime_of_mem_primeFactors r.2).dvd_iff_eq
            (Nat.prime_of_mem_primeFactors q.2).ne_one |>.mp hqr)
          exact hrq ▸ (Finset.mem_filter.mp hr).2,
        fun h ↦ Finset.dvd_prod_of_mem (fun r : S ↦ (r : ℕ))
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)⟩
      refine ⟨(d₁, d₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd, hd0⟩, Nat.mem_divisors.mpr ⟨hd₂_dvd, hd0⟩⟩, hlcm⟩, ?_⟩
      funext q
      dsimp only [f]
      by_cases h1 : (q : ℕ) ∣ d₁ <;> by_cases h2 : (q : ℕ) ∣ d₂
      · rw [ite_eq_left h1, ite_eq_left h2]
        have g1 : g q ≠ 1 := (hdvd_d1 q).mp h1
        have g0 : g q ≠ 0 := (hdvd_d2 q).mp h2
        have h0 : (g q).val ≠ 0 := fun e ↦ g0 (Fin.ext e)
        have h1' : (g q).val ≠ 1 := fun e ↦ g1 (Fin.ext e)
        have hlt := (g q).isLt
        exact Fin.ext (by change 2 = (g q).val; omega)
      · have g0 : g q = 0 := by_contra fun h ↦ h2 ((hdvd_d2 q).mpr h)
        simp [h1, h2, g0]
      · have g1 : g q = 1 := by_contra fun h ↦ h1 ((hdvd_d1 q).mpr h)
        simp [h1, g1]
      · have g1 : g q = 1 := by_contra fun h ↦ h1 ((hdvd_d1 q).mpr h)
        simp [h1, g1]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_primeFactors_eq_omega]

/-- Weighted Selberg $\Lambda^2$ upper bound for arbitrary weights `w` with `w 1 = 1` and
`w d = 0` for `d > z`. -/
theorem siftedSum_le_mainSum_add_weighted (s : BoundingSieve) {w : ℕ → ℝ} {z : ℕ}
    (hw1 : w 1 = 1) (hw_supp : ∀ d, z < d → w d = 0) :
    s.siftedSum ≤ s.totalMass * s.mainSum (BoundingSieve.lambdaSquared w) +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
          |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| := by
  have hmain := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  refine hmain.trans (add_le_add_right ?_ _)
  rw [BoundingSieve.errSum]
  have herr_term : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d₁ ↦ d₁ ≤ z),
          ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d₂ ↦ d₂ ≤ z),
            if d = d₁.lcm d₂ then |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| else 0 := fun d hd ↦ by
    have htri : |BoundingSieve.lambdaSquared w d| ≤
        ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          if d₁ ≤ z ∧ d₂ ≤ z ∧ d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0 := by
      rw [BoundingSieve.lambdaSquared]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_)
      by_cases hlcm : d = d₁.lcm d₂
      · by_cases h1 : d₁ ≤ z
        · by_cases h2 : d₂ ≤ z
          · simp [hlcm, h1, h2, abs_mul]
          · simp [hlcm, h1, h2, hw_supp d₂ (not_le.mp h2)]
        · simp [hlcm, h1, hw_supp d₁ (not_le.mp h1)]
      · simp [hlcm]
    refine (mul_le_mul_of_nonneg_right htri (abs_nonneg _)).trans ?_
    have hdP := Nat.mem_divisors.mp hd
    simp_rw [Finset.sum_mul, ite_mul, zero_mul, ← Nat.divisors_filter_dvd_of_dvd hdP.2 hdP.1,
      Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun d₁ _ ↦ ?_)
    by_cases hd₁ : d₁ ∣ d <;> by_cases h1z : d₁ ≤ z <;> simp only [hd₁, h1z, ↓reduceIte]
    · exact Finset.sum_congr rfl fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm
        · simp [Nat.dvd_lcm_right]
        · simp [hlcm]
    · exact Finset.sum_eq_zero fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm <;> simp [*]
    · exact (Finset.sum_eq_zero fun d₂ _ ↦ by
        by_cases hlcm : d = d₁.lcm d₂
        · exact False.elim (hd₁ (hlcm ▸ Nat.dvd_lcm_left d₁ d₂))
        · simp [hlcm]).symm
  refine (Finset.sum_le_sum herr_term).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  rw [Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors (d₁.lcm d₂) _
    (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1), s.prodPrimes_ne_zero⟩)]

/-- Sharp Selberg $\Lambda^2$-sieve upper bound with $\tau_3(d) = 3^{\omega(d)}$ remainder
multiplicity (Halberstam–Richert Theorem 3.1 / Friedlander–Iwaniec Theorem 7.1). -/
theorem siftedSum_le_div_selbergSum_add_three_pow_omega (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / selbergSum s z +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z ^ 2),
        (3 : ℝ) ^ ω d * |s.rem d| := by
  have h := siftedSum_le_mainSum_add_weighted s (selbergWeight_one s hz)
    (fun _ hd ↦ selbergWeight_eq_zero_of_lt s hd)
  rw [mainSum_lambdaSquared_selbergWeight s hz, ← div_eq_mul_inv] at h
  refine h.trans (add_le_add_right ?_ _)
  have hle1 :
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
          |selbergWeight s z d₁| * |selbergWeight s z d₂| * |s.rem (d₁.lcm d₂)| ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z), |s.rem (d₁.lcm d₂)| :=
    Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum fun d₂ _ ↦ by
      have h1 := abs_selbergWeight_le_one s z d₁
      have h2 := abs_selbergWeight_le_one s z d₂
      have hm : |selbergWeight s z d₁| * |selbergWeight s z d₂| ≤ 1 := by
        nlinarith [abs_nonneg (selbergWeight s z d₁)]
      nlinarith [abs_nonneg (s.rem (d₁.lcm d₂))]
  refine hle1.trans ?_
  rw [← Finset.sum_product']
  have hgroup :
      ∑ p ∈ (s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)) ×ˢ
          (s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)), |s.rem (p.1.lcm p.2)| =
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z ^ 2),
        ∑ p ∈ ((s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)) ×ˢ
            (s.prodPrimes.divisors.filter (fun d ↦ d ≤ z))).filter (fun p ↦ p.1.lcm p.2 = d),
          |s.rem d| := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)) ×ˢ
        (s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)))
      (t := s.prodPrimes.divisors.filter (fun d ↦ d ≤ z ^ 2))
      (g := fun p : ℕ × ℕ ↦ p.1.lcm p.2)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hd1, h1z⟩
        rcases Finset.mem_filter.mp hp2 with ⟨hd2, h2z⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
          (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2), s.prodPrimes_ne_zero⟩,
          (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2))
            (Nat.lcm_dvd_mul p.1 p.2)).trans (by nlinarith)⟩)
      (fun p ↦ |s.rem (p.1.lcm p.2)|)
    rw [← hfib]
    exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2]
  rw [hgroup]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hsub : ((s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)) ×ˢ
        (s.prodPrimes.divisors.filter (fun d ↦ d ≤ z))).filter (fun p ↦ p.1.lcm p.2 = d) ⊆
      (d.divisors ×ˢ d.divisors).filter (fun p ↦ p.1.lcm p.2 = d) := fun p hp ↦ by
    have hlcm := (Finset.mem_filter.mp hp).2
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left _ _, hd0⟩,
       Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right _ _, hd0⟩⟩, hlcm⟩
  have hcard_le := (Finset.card_le_card hsub).trans_eq
    (card_lcm_eq_eq_three_pow_omega (s.squarefree_of_mem_divisors_prodPrimes
      (Finset.mem_filter.mp hd).1))
  exact_mod_cast hcard_le

/-- Selberg $\Lambda^2$ upper bound under a multiplicative divisor-power remainder bound
`|s.rem d| ≤ C * κ^{ω(d)}` on squarefree `d ∣ P`, `d ≤ z²`. -/
theorem siftedSum_le_div_selbergSum_add_of_rem_le (s : BoundingSieve) {z κ : ℕ} {C : ℝ}
    (hz : 1 ≤ z) (hC : 0 ≤ C)
    (hrem : ∀ d, d ∣ s.prodPrimes → d ≤ z ^ 2 → |s.rem d| ≤ C * (κ : ℝ) ^ ω d) :
    s.siftedSum ≤ s.totalMass / selbergSum s z +
      C * (z : ℝ) ^ 2 * (1 + 2 * Real.log (z : ℝ)) ^ (3 * κ) := by
  refine (siftedSum_le_div_selbergSum_add_three_pow_omega s hz).trans (add_le_add_right ?_ _)
  have h1 :
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z ^ 2), (3 : ℝ) ^ ω d * |s.rem d| ≤
        C * ∑ d ∈ s.prodPrimes.divisors,
          if (d : ℝ) ≤ (z : ℝ) ^ 2 then ((3 * κ : ℕ) : ℝ) ^ ω d else 0 := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    by_cases hdz : d ≤ z ^ 2
    · have hdzR : (d : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hdz
      rw [ite_eq_left hdz, ite_eq_left hdzR]
      calc (3 : ℝ) ^ ω d * |s.rem d|
          ≤ (3 : ℝ) ^ ω d * (C * (κ : ℝ) ^ ω d) :=
            mul_le_mul_of_nonneg_left (hrem d (Nat.dvd_of_mem_divisors hd) hdz) (by positivity)
        _ = C * ((3 * κ : ℕ) : ℝ) ^ ω d := by push_cast; rw [mul_pow]; ring
    · have hdzR : ¬ (d : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hdz
      rw [ite_eq_right hdz, ite_eq_right hdzR, mul_zero]
  have hz2 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith
  have hb := sum_pow_cardDistinctFactors_le_self_mul_log_pow (P := s.prodPrimes) (h := 3 * κ)
    ((z : ℝ) ^ 2) hz2 s.prodPrimes_squarefree
  have hlog : Real.log ((z : ℝ) ^ 2) = 2 * Real.log (z : ℝ) := by
    rw [Real.log_pow]; norm_num
  rw [hlog] at hb
  calc
    _ ≤ C * ∑ d ∈ s.prodPrimes.divisors,
          if (d : ℝ) ≤ (z : ℝ) ^ 2 then ((3 * κ : ℕ) : ℝ) ^ ω d else 0 := h1
    _ ≤ C * ((z : ℝ) ^ 2 * (1 + 2 * Real.log (z : ℝ)) ^ (3 * κ)) :=
        mul_le_mul_of_nonneg_left hb hC
    _ = C * (z : ℝ) ^ 2 * (1 + 2 * Real.log (z : ℝ)) ^ (3 * κ) := by ring

/-! ### 3. General admissible $k$-tuple linear-form Selberg upper bound -/

/-- Exact $k$-fold harmonic simplex lower bound: for every `k ≥ 1` and real `x ≥ 1`,
`(log x)^k / k! ≤ ∑_{a ∈ [1, ⌊x⌋₊]^k, ∏ a_i ≤ x} ∏ a_i⁻¹`. -/
theorem log_pow_div_factorial_le_sum_pi_inv_prod {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ k / (k.factorial : ℝ) ≤
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 ⌊x⌋₊),
        if (∏ i, (a i : ℝ)) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hrew :
          (∑ a ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 ⌊x⌋₊),
            if (∏ i : Fin 1, (a i : ℝ)) ≤ x then ∏ i : Fin 1, (a i : ℝ)⁻¹ else 0) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ := by
        refine Finset.sum_bij (fun a _ ↦ a 0) (fun a ha ↦ Fintype.mem_piFinset.mp ha 0)
          (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
          (fun n hn ↦ ⟨fun _ ↦ n, Fintype.mem_piFinset.mpr fun _ ↦ hn, rfl⟩)
          (fun a ha ↦ ?_)
        have hle : (a 0 : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha 0)).2
        simp [hle]
      rw [hrew]
      exact (Real.log_le_log (by linarith) (Nat.lt_floor_add_one x).le).trans
        (log_add_one_le_sum_inv ⌊x⌋₊ |> fun h ↦ by simpa [Nat.cast_add, Nat.cast_one] using h)
    | succ r =>
      let m := r + 1
      have hm : 1 ≤ m := Nat.succ_pos r
      have hsplit :
          ∑ a ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.Icc 1 ⌊x⌋₊),
            (if (∏ i, (a i : ℝ)) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ *
            ∑ b ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊),
              if (∏ j, (b j : ℝ)) ≤ x / (n : ℝ) then ∏ j, (b j : ℝ)⁻¹ else 0 := by
        let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
          { toFun := fun a ↦ (a 0, fun j ↦ a j.succ)
            invFun := fun p ↦ Fin.cons p.1 p.2
            left_inv := fun a ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hrew :
            ∑ a ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.Icc 1 ⌊x⌋₊),
              (if (∏ i, (a i : ℝ)) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0) =
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ b ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 ⌊x⌋₊),
              if (n : ℝ) * (∏ j, (b j : ℝ)) ≤ x then (n : ℝ)⁻¹ * ∏ j, (b j : ℝ)⁻¹ else 0 := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun a _ ↦ e a) (fun a ha ↦ ?_)
            (fun _ _ _ _ h ↦ e.injective h)
            (fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
            (fun a _ ↦ ?_)
          · rw [Fintype.mem_piFinset] at ha
            exact Finset.mem_product.mpr ⟨ha 0, Fintype.mem_piFinset.mpr fun j ↦ ha j.succ⟩
          · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            rw [Fintype.mem_piFinset] at hp2 ⊢
            intro i
            refine Fin.cases ?_ ?_ i
            · exact hp1
            · intro j; exact hp2 j
          · simp [e, Fin.prod_univ_succ, mul_comm]
        rw [hrew]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [Finset.mul_sum]
        have hsub : Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊) ⊆
            Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 ⌊x⌋₊) := by
          intro b hb
          rw [Fintype.mem_piFinset] at hb ⊢
          intro j
          refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hb j)).1,
            (Finset.mem_Icc.mp (hb j)).2.trans (Nat.floor_mono ?_)⟩
          exact div_le_self (by linarith) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hiff : (n : ℝ) * (∏ j, (b j : ℝ)) ≤ x ↔ (∏ j, (b j : ℝ)) ≤ x / (n : ℝ) :=
            (le_div_iff₀' hn_pos).symm
          by_cases h : (∏ j, (b j : ℝ)) ≤ x / (n : ℝ)
          · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), mul_zero]
        · intro b hb hnot
          rw [Fintype.mem_piFinset] at hb hnot
          push Not at hnot
          rcases hnot with ⟨j₀, hj₀⟩
          have hge1 : ∀ j, (1 : ℝ) ≤ (b j : ℝ) := fun j ↦ by
            exact_mod_cast (Finset.mem_Icc.mp (hb j)).1
          have hbig : x / (n : ℝ) < (b j₀ : ℝ) := by
            have hlt : ⌊x / (n : ℝ)⌋₊ < b j₀ := by
              by_contra hle; push Not at hle
              exact hj₀ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hb j₀)).1, hle⟩)
            exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hlt)
          have hprod_ge : (b j₀ : ℝ) ≤ ∏ j, (b j : ℝ) := by
            rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ (b j : ℝ)) (Finset.mem_univ j₀)]
            have h1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase j₀, (b j : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr
                (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp (hb j)).1)
            nlinarith [hge1 j₀]
          rw [ite_eq_right (not_le.mpr ((div_lt_iff₀' hn_pos).mp (hbig.trans_le hprod_ge)))]
      rw [hsplit]
      have hstep :
          (m.factorial : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m ≤
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ *
            ∑ b ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊),
              if (∏ j, (b j : ℝ)) ≤ x / (n : ℝ) then ∏ j, (b j : ℝ)⁻¹ else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hxn : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr <|
          (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
        have hih := ih hm hxn
        rw [div_eq_inv_mul] at hih
        calc (m.factorial : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m)
            = (n : ℝ)⁻¹ * ((m.factorial : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hih (inv_nonneg.mpr hn_pos.le)
      refine le_trans ?_ hstep
      have hint_eq : ∫ t in (1 : ℝ)..x, t⁻¹ * (Real.log (x / t)) ^ m =
          (Real.log x) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        let G : ℝ → ℝ := fun t ↦ -(Real.log (x / t)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
        have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
            HasDerivAt G (t⁻¹ * (Real.log (x / t)) ^ m) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hx] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hdiv : HasDerivAt (fun u : ℝ ↦ x / u) (-x / t ^ 2) t := by
            have := (hasDerivAt_inv ht0).const_mul x
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
              this.congr_deriv (by ring : x * -(t ^ 2)⁻¹ = -x / t ^ 2)
          have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (x / u)) (-t⁻¹) t := by
            have hne : x / t ≠ 0 := div_ne_zero (by linarith) ht0
            exact ((Real.hasDerivAt_log hne).comp t hdiv).congr_deriv
              (by field_simp [ht0, (show x ≠ 0 by linarith)])
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          exact ((hlog.pow (m + 1)).neg.div_const ((m + 1 : ℕ) : ℝ)).congr_deriv
            (by simp only [Nat.add_sub_cancel]; field_simp [hm1])
        have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ * (Real.log (x / t)) ^ m) (Set.uIcc 1 x) := by
          rw [Set.uIcc_of_le hx]
          intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          exact ((continuousAt_inv₀ ht0).mul
            ((Real.continuousAt_log (div_ne_zero (by linarith) ht0)).comp
              (continuousAt_const.div continuousAt_id ht0) |>.pow m)).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        simp [G, div_self (by linarith : x ≠ 0)]; ring
      have hint_le_sum :
          ∫ t in (1 : ℝ)..x, t⁻¹ * (Real.log (x / t)) ^ m ≤
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m := by
        have hsub : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ∫ t in (n : ℝ)..min ((n + 1 : ℕ) : ℝ) x, t⁻¹ * (Real.log (x / t)) ^ m ≤
              (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m := fun n hn ↦ by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
          have hb_lo : (n : ℝ) ≤ min ((n + 1 : ℕ) : ℝ) x :=
            le_min (by exact_mod_cast Nat.le_succ n) hnx
          have hb_hi : min ((n + 1 : ℕ) : ℝ) x ≤ (n : ℝ) + 1 :=
            (min_le_left _ _).trans (by push_cast; rfl)
          have hcont_n : ContinuousOn (fun t : ℝ ↦ t⁻¹ * (Real.log (x / t)) ^ m)
              (Set.Icc (n : ℝ) (min ((n + 1 : ℕ) : ℝ) x)) := fun t ht ↦ by
            have ht0 : t ≠ 0 := by linarith [hn1, ht.1]
            exact ((continuousAt_inv₀ ht0).mul
              ((Real.continuousAt_log (div_ne_zero (by linarith) ht0)).comp
                (continuousAt_const.div continuousAt_id ht0) |>.pow m)).continuousWithinAt
          have hmono : ∀ t ∈ Set.Icc (n : ℝ) (min ((n + 1 : ℕ) : ℝ) x),
              t⁻¹ * (Real.log (x / t)) ^ m ≤ (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m := fun t ht ↦ by
            have ht_pos : 0 < t := by linarith [hn1, ht.1]
            have htx : t ≤ x := ht.2.trans (min_le_right _ _)
            have hlog_nn : 0 ≤ Real.log (x / t) :=
              Real.log_nonneg ((one_le_div ht_pos).mpr htx)
            have hlog_le : Real.log (x / t) ≤ Real.log (x / (n : ℝ)) :=
              Real.log_le_log (div_pos (by linarith) ht_pos)
                (div_le_div_of_nonneg_left (by linarith) (by linarith) ht.1)
            exact mul_le_mul (inv_anti₀ (by linarith) ht.1)
              (pow_le_pow_left₀ hlog_nn hlog_le m) (pow_nonneg hlog_nn m) (by positivity)
          calc ∫ t in (n : ℝ)..min ((n + 1 : ℕ) : ℝ) x, t⁻¹ * (Real.log (x / t)) ^ m
              ≤ ∫ _t in (n : ℝ)..min ((n + 1 : ℕ) : ℝ) x,
                  (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m :=
                intervalIntegral.integral_mono_on hb_lo
                  (hcont_n.intervalIntegrable_of_Icc hb_lo) intervalIntegrable_const hmono
            _ = (min ((n + 1 : ℕ) : ℝ) x - (n : ℝ)) *
                  ((n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ 1 * ((n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (mul_nonneg (by positivity)
                    (pow_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hnx)) m))
            _ = (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m := one_mul _
        have hsum_int : ∀ j : ℕ, 1 ≤ j → j ≤ ⌊x⌋₊ →
            ∫ t in (1 : ℝ)..min ((j + 1 : ℕ) : ℝ) x, t⁻¹ * (Real.log (x / t)) ^ m =
              ∑ n ∈ Finset.Icc 1 j,
                ∫ t in (n : ℝ)..min ((n + 1 : ℕ) : ℝ) x, t⁻¹ * (Real.log (x / t)) ^ m := by
          intro j hj hjx
          induction j with
          | zero => omega
          | succ t iht =>
            cases t with
            | zero => simp; norm_num
            | succ s =>
              have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
              have hsx : s + 1 ≤ ⌊x⌋₊ := Nat.le_of_succ_le hjx
              have hle_sx : ((s + 2 : ℕ) : ℝ) ≤ x :=
                (Nat.le_floor_iff (by linarith)).mp hjx
              have hmin_eq : min ((s + 1 + 1 : ℕ) : ℝ) x = ((s + 2 : ℕ) : ℝ) :=
                min_eq_left (by exact_mod_cast hle_sx)
              rw [show Finset.Icc 1 (s + 2) = insert (s + 2) (Finset.Icc 1 (s + 1)) by
                  ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp), add_comm, ← iht hs1 hsx, hmin_eq]
              have hcont_all : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ≤ x →
                  IntervalIntegrable (fun u : ℝ ↦ u⁻¹ * (Real.log (x / u)) ^ m)
                    MeasureTheory.volume a b := fun ha hab hbx ↦
                ContinuousOn.intervalIntegrable_of_Icc hab fun u hu ↦ by
                  have hu0 : u ≠ 0 := by linarith [ha, hu.1]
                  exact ((continuousAt_inv₀ hu0).mul
                    ((Real.continuousAt_log (div_ne_zero (by linarith) hu0)).comp
                      (continuousAt_const.div continuousAt_id hu0) |>.pow m)).continuousWithinAt
              have hint1 := hcont_all (a := 1) (b := ((s + 2 : ℕ) : ℝ))
                le_rfl (by push_cast; linarith) hle_sx
              have hint2 := hcont_all (a := ((s + 2 : ℕ) : ℝ)) (b := min ((s + 2 + 1 : ℕ) : ℝ) x)
                (by push_cast; linarith) (le_min (by push_cast; linarith) hle_sx)
                (min_le_right _ _)
              have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
              rw [show (1 : ℕ) + (s + 2) = s + 2 + 1 by omega]; exact hadj.symm.trans (add_comm _ _)
        have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
        have htop : min ((⌊x⌋₊ + 1 : ℕ) : ℝ) x = x :=
          min_eq_right (by push_cast; exact (Nat.lt_floor_add_one x).le)
        calc ∫ t in (1 : ℝ)..x, t⁻¹ * (Real.log (x / t)) ^ m
            = ∫ t in (1 : ℝ)..min ((⌊x⌋₊ + 1 : ℕ) : ℝ) x, t⁻¹ * (Real.log (x / t)) ^ m := by
                rw [htop]
          _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                ∫ t in (n : ℝ)..min ((n + 1 : ℕ) : ℝ) x, t⁻¹ * (Real.log (x / t)) ^ m :=
              hsum_int ⌊x⌋₊ hfl1 le_rfl
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ * (Real.log (x / (n : ℝ))) ^ m :=
              Finset.sum_le_sum hsub
      rw [show ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring]
      calc (Real.log x) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
          = (m.factorial : ℝ)⁻¹ * ((Real.log x) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by ring
        _ = (m.factorial : ℝ)⁻¹ * ∫ t in (1 : ℝ)..x, t⁻¹ * (Real.log (x / t)) ^ m := by
            rw [hint_eq]
        _ ≤ _ := mul_le_mul_of_nonneg_left hint_le_sum (by positivity)

/-- For `k` integer linear forms and any prime `p`, if `ρ(p) < p` then `ρ(p) ≤ k`. -/
theorem linearFormSolutionCount_le_of_lt {k : ℕ} (a b : Fin k → ℤ) {p : ℕ} (hp : p.Prime)
    (hlt : linearFormSolutionCount k a b p < p) :
    linearFormSolutionCount k a b p ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [linearFormSolutionCount_eq_card_zmod] at hlt ⊢
  have hsub :
      (Finset.univ.filter fun x : ZMod p ↦ ∏ i : Fin k, ((a i : ZMod p) * x + (b i : ZMod p)) = 0) ⊆
      Finset.univ.biUnion fun i : Fin k ↦
        Finset.univ.filter fun x : ZMod p ↦ (a i : ZMod p) * x + (b i : ZMod p) = 0 := by
    intro x hx
    rcases Finset.prod_eq_zero_iff.mp (Finset.mem_filter.mp hx).2 with ⟨i, _, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ ?_).trans (by simp)
  by_cases hai : (a i : ZMod p) = 0
  · by_cases hbi : (b i : ZMod p) = 0
    · exfalso
      have hcard_all : (Finset.univ.filter fun x : ZMod p ↦
          ∏ j : Fin k, ((a j : ZMod p) * x + (b j : ZMod p)) = 0).card = p := by
        have : (Finset.univ.filter fun x : ZMod p ↦
            ∏ j : Fin k, ((a j : ZMod p) * x + (b j : ZMod p)) = 0) = Finset.univ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hai, hbi])
        rw [this, Finset.card_univ, ZMod.card]
      omega
    · have : (Finset.univ.filter fun x : ZMod p ↦ (a i : ZMod p) * x + (b i : ZMod p) = 0) = ∅ := by
        ext x; simp [hai, hbi]
      rw [this, Finset.card_empty]; exact Nat.zero_le 1
  · refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact mul_left_cancel₀ hai (by linear_combination hx₁ - hx₂)

/-- For a prime `p` not dividing any `a_i` or determinant `a_i b_j - a_j b_i` (`i ≠ j`),
`∏_{i=1}^k (a_i x + b_i)` has exactly `k` distinct roots in `ZMod p`. -/
theorem linearFormSolutionCount_eq_of_not_dvd {k : ℕ} (a b : Fin k → ℤ) {p : ℕ} (hp : p.Prime)
    (ha : ∀ i, ¬ (p : ℤ) ∣ a i)
    (hdet : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (a i * b j - a j * b i)) :
    linearFormSolutionCount k a b p = k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  let r : Fin k → ZMod p := fun i ↦ -(b i : ZMod p) * (a i : ZMod p)⁻¹
  have ha0 : ∀ i, (a i : ZMod p) ≠ 0 := fun i h ↦
    ha i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hroot : ∀ i, (a i : ZMod p) * r i + (b i : ZMod p) = 0 := fun i ↦ by
    dsimp only [r]
    rw [← mul_assoc, mul_comm (a i : ZMod p) (-(b i : ZMod p)), mul_assoc,
      mul_inv_cancel₀ (ha0 i), mul_one, neg_add_cancel]
  have hinj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    have hmul : (a i : ZMod p) * (b j : ZMod p) - (a j : ZMod p) * (b i : ZMod p) = 0 := by
      have h1 : (b i : ZMod p) = -(a i : ZMod p) * r i := by linear_combination hroot i
      have h2 : (b j : ZMod p) = -(a j : ZMod p) * r j := by linear_combination hroot j
      rw [h1, h2, hij]; ring
    exact hdet i j hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hmul))
  have hset :
      (Finset.univ.filter fun x : ZMod p ↦ ∏ i : Fin k, ((a i : ZMod p) * x + (b i : ZMod p)) = 0) =
      Finset.univ.image r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      rcases Finset.prod_eq_zero_iff.mp hx with ⟨i, _, hi⟩
      refine ⟨i, mul_left_cancel₀ (ha0 i) ?_⟩
      linear_combination hroot i - hi
    · rintro ⟨i, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hroot i)
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def kDivisorCount (k m : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k ↦ m.divisors).filter fun a ↦ ∏ i, a i = m).card

private lemma kDivisorCount_mul_of_coprime {k m n : ℕ} (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hcop : m.Coprime n) :
    kDivisorCount k (m * n) = kDivisorCount k m * kDivisorCount k n := by
  classical
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [kDivisorCount, kDivisorCount, kDivisorCount, ← Finset.card_product]
  refine Finset.card_bij
    (fun a _ ↦ (fun i ↦ Nat.gcd (a i) m, fun i ↦ Nat.gcd (a i) n))
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · rcases Finset.mem_filter.mp ha with ⟨_, hprod⟩
    have hsplit : ∀ i, a i = Nat.gcd (a i) m * Nat.gcd (a i) n := fun i ↦
      have hd : a i ∣ m * n := hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      (gcd_mul_gcd_of_dvd_mul_coprime (ne_zero_of_dvd_ne_zero hmn0 hd) hm0 hn0 hcop hd).symm
    have hmn_eq : (∏ i, Nat.gcd (a i) m) * (∏ i, Nat.gcd (a i) n) = m * n := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun i _ ↦ hsplit i, hprod]
    have hpm : ∏ i, Nat.gcd (a i) m = m := by
      refine Nat.dvd_antisymm ?_ ?_
      · have h1 : (∏ i, Nat.gcd (a i) m) ∣ m * n := hmn_eq ▸ dvd_mul_right _ _
        exact (Nat.coprime_prod_left_iff.mpr fun i _ ↦
          hcop.coprime_dvd_left (Nat.gcd_dvd_right (a i) m)).dvd_of_dvd_mul_right h1
      · have h2 : m ∣ (∏ i, Nat.gcd (a i) m) * (∏ i, Nat.gcd (a i) n) :=
          hmn_eq.symm ▸ dvd_mul_right m n
        exact (Nat.coprime_prod_right_iff.mpr fun i _ ↦
          hcop.coprime_dvd_right (Nat.gcd_dvd_right (a i) n)).dvd_of_dvd_mul_right h2
    have hpn : ∏ i, Nat.gcd (a i) n = n := mul_left_cancel₀ hm0 (by rwa [hpm] at hmn_eq)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm0⟩, hpm⟩,
       Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn0⟩, hpn⟩⟩
  · rcases Finset.mem_filter.mp ha₁ with ⟨_, hp1⟩
    rcases Finset.mem_filter.mp ha₂ with ⟨_, hp2⟩
    funext i
    rw [Prod.mk.injEq] at heq
    have hd1 : a₁ i ∣ m * n := hp1 ▸ Finset.dvd_prod_of_mem a₁ (Finset.mem_univ i)
    have hd2 : a₂ i ∣ m * n := hp2 ▸ Finset.dvd_prod_of_mem a₂ (Finset.mem_univ i)
    calc a₁ i = Nat.gcd (a₁ i) m * Nat.gcd (a₁ i) n :=
          (gcd_mul_gcd_of_dvd_mul_coprime (ne_zero_of_dvd_ne_zero hmn0 hd1) hm0 hn0 hcop hd1).symm
      _ = Nat.gcd (a₂ i) m * Nat.gcd (a₂ i) n := by
          rw [congrFun heq.1 i, congrFun heq.2 i]
      _ = a₂ i :=
          gcd_mul_gcd_of_dvd_mul_coprime (ne_zero_of_dvd_ne_zero hmn0 hd2) hm0 hn0 hcop hd2
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hmem1, hprod1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hmem2, hprod2⟩
    have h1d : ∀ i, p.1 i ∣ m := fun i ↦ Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hmem1 i)
    have h2d : ∀ i, p.2 i ∣ n := fun i ↦ Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hmem2 i)
    refine ⟨fun i ↦ p.1 i * p.2 i,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Nat.mem_divisors.mpr ⟨mul_dvd_mul (h1d i) (h2d i), hmn0⟩,
        by rw [Finset.prod_mul_distrib, hprod1, hprod2]⟩, ?_⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right _ _) (h1d i))
      exact ((hcop.coprime_dvd_right (h2d i)).coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left _ _)
    · dsimp only
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_left _ _) (h2d i))
      exact ((hcop.symm.coprime_dvd_right (h1d i)).coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_left
        (Nat.gcd_dvd_left _ _)

private lemma kDivisorCount_prime_mul_le {k p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    kDivisorCount k (p * m) ≤ k * kDivisorCount k m := by
  classical
  rw [kDivisorCount, kDivisorCount]
  let S := (Finset.univ : Finset (Fin k)) ×ˢ
    ((Fintype.piFinset fun _ : Fin k ↦ m.divisors).filter fun b ↦ ∏ i, b i = m)
  have hcard : S.card = k *
      ((Fintype.piFinset fun _ : Fin k ↦ m.divisors).filter fun b ↦ ∏ i, b i = m).card := by
    simp [S]
  rw [← hcard]
  have hsub :
      (Fintype.piFinset fun _ : Fin k ↦ (p * m).divisors).filter (fun a ↦ ∏ i, a i = p * m) ⊆
      S.image fun q ↦ Function.update q.2 q.1 (p * q.2 q.1) := fun a ha ↦ by
    rcases Finset.mem_filter.mp ha with ⟨_, hprod⟩
    rcases (hp.prime.dvd_finsetProd_iff a).mp (hprod ▸ dvd_mul_right p m) with ⟨i₀, _, hi₀⟩
    let b : Fin k → ℕ := Function.update a i₀ (a i₀ / p)
    have hpb : a = Function.update b i₀ (p * b i₀) := funext fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [b, Nat.mul_div_cancel' hi₀]
      · simp [b, hi]
    have hprodb : ∏ i, b i = m := by
      have h1 : p * ∏ i, b i = ∏ i, a i := by
        conv_rhs => rw [hpb]
        rw [← Finset.prod_erase_mul Finset.univ (Function.update b i₀ (p * b i₀)) (Finset.mem_univ i₀),
          ← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ i₀), Function.update_self]
        have heq_erase : ∏ x ∈ Finset.univ.erase i₀, Function.update b i₀ (p * b i₀) x =
            ∏ x ∈ Finset.univ.erase i₀, b x :=
          Finset.prod_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [heq_erase]; ring
      exact mul_left_cancel₀ hp.ne_zero (h1.trans hprod)
    exact Finset.mem_image.mpr ⟨(i₀, b), Finset.mem_product.mpr ⟨Finset.mem_univ i₀,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Nat.mem_divisors.mpr ⟨hprodb ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ i), hm⟩,
        hprodb⟩⟩, hpb.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma kDivisorCount_sqfree_mul_le {k L w : ℕ} (hL : Squarefree L) (hw : w ≠ 0) :
    kDivisorCount k (L * w) ≤ k ^ ω L * kDivisorCount k w := by
  classical
  have hmain : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      kDivisorCount k ((∏ q ∈ S, q) * w) ≤ k ^ S.card * kDivisorCount k w := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p T hpT ih =>
      have hp : p.Prime := hS p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpT, mul_assoc, Finset.card_insert_of_notMem hpT, pow_succ']
      have hTw : (∏ q ∈ T, q) * w ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q hq).ne_zero) hw
      calc kDivisorCount k (p * ((∏ q ∈ T, q) * w))
          ≤ k * kDivisorCount k ((∏ q ∈ T, q) * w) := kDivisorCount_prime_mul_le hp hTw
        _ ≤ k * (k ^ T.card * kDivisorCount k w) := Nat.mul_le_mul_left k (ih hT)
        _ = k * k ^ T.card * kDivisorCount k w := by ring
  have h := hmain L.primeFactors (fun q hq ↦ Nat.prime_of_mem_primeFactors hq)
  rw [Nat.prod_primeFactors_of_squarefree hL, card_primeFactors_eq_omega] at h
  exact h

private lemma sum_inv_primeFactors_subset_le_prod {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (M : ℕ) :
    ∑ u ∈ (Finset.Icc 1 M).filter (fun u : ℕ ↦ u.primeFactors ⊆ S), (u : ℝ)⁻¹ ≤
      ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun u : ℕ ↦ u.primeFactors ⊆ ∅) ⊆ {1} := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huM, hpf⟩
      have hu1 : u ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp huM).1
      have : u.primeFactors = ∅ := Finset.subset_empty.mp hpf
      rw [Nat.primeFactors_eq_empty] at this
      exact Finset.mem_singleton.mpr (this.resolve_left hu1)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans (by simp)
  | @insert p T hpT ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hsub : (Finset.Icc 1 M).filter (fun u : ℕ ↦ u.primeFactors ⊆ insert p T) ⊆
        ((Finset.range (M + 1)) ×ˢ ((Finset.Icc 1 M).filter (fun v : ℕ ↦ v.primeFactors ⊆ T))).image
          (fun x ↦ p ^ x.1 * x.2) := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huM, hpf⟩
      rcases Finset.mem_Icc.mp huM with ⟨hu1, hu_le⟩
      let e := u.factorization p
      let v := u / p ^ e
      have hpe_dvd : p ^ e ∣ u := Nat.ordProj_dvd u p
      have hmul : p ^ e * v = u := Nat.mul_div_cancel' hpe_dvd
      have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at hmul; omega
      have he_le : e < M + 1 := by
        have h1 : e < p ^ e := Nat.lt_pow_self hp.one_lt
        have h2 : p ^ e ≤ u := Nat.le_of_dvd hu1 hpe_dvd
        omega
      have hv_pf : v.primeFactors ⊆ T := fun q hq ↦ by
        have hq' := Nat.mem_primeFactors.mp hq
        have hqu : q ∣ u := hq'.2.1.trans (hmul ▸ dvd_mul_left v (p ^ e))
        rcases Finset.mem_insert.mp (hpf (Nat.mem_primeFactors.mpr ⟨hq'.1, hqu, by omega⟩)) with
          rfl | hqT
        · exfalso
          have hpow : q ^ (e + 1) ∣ u := by
            rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (q ^ e) hq'.2.1
          exact Nat.pow_succ_factorization_not_dvd (Nat.pos_iff_ne_zero.mp hu1) hp hpow
        · exact hqT
      exact Finset.mem_image.mpr ⟨(e, v), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr he_le, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hv_pos, (Nat.div_le_self u (p ^ e)).trans hu_le⟩, hv_pf⟩⟩, hmul⟩
    have hgeom : ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hp1
      rw [geom_sum_eq hp1.ne,
        show (((p : ℝ)⁻¹) ^ (M + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - ((p : ℝ)⁻¹) ^ (M + 1)) / (1 - (p : ℝ)⁻¹) by
          field_simp [hpos.ne', (show (p : ℝ)⁻¹ - 1 ≠ 0 by linarith)]; ring, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) (by linarith [pow_nonneg (show 0 ≤ (p : ℝ)⁻¹ by positivity) (M + 1)])
    rw [Finset.prod_insert hpT]
    calc ∑ u ∈ (Finset.Icc 1 M).filter (fun u : ℕ ↦ u.primeFactors ⊆ insert p T), (u : ℝ)⁻¹
        ≤ ∑ u ∈ ((Finset.range (M + 1)) ×ˢ
            ((Finset.Icc 1 M).filter (fun v : ℕ ↦ v.primeFactors ⊆ T))).image
            (fun x : ℕ × ℕ ↦ p ^ x.1 * x.2), (u : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ x ∈ (Finset.range (M + 1)) ×ˢ
            ((Finset.Icc 1 M).filter (fun v : ℕ ↦ v.primeFactors ⊆ T)),
            ((p ^ x.1 * x.2 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_image_le_of_nonneg (f := fun u : ℕ ↦ (u : ℝ)⁻¹) fun _ _ ↦ by positivity
      _ = (∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e) *
            ∑ v ∈ (Finset.Icc 1 M).filter (fun v : ℕ ↦ v.primeFactors ⊆ T), (v : ℝ)⁻¹ := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by push_cast; rw [mul_inv, inv_pow]
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * ∏ q ∈ T, (1 - (q : ℝ)⁻¹)⁻¹ :=
          mul_le_mul hgeom (ih hT M)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (inv_nonneg.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).le)

private lemma sum_kDivisorCount_div_primeFactors_subset_le {k : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (M : ℕ) :
    ∑ u ∈ (Finset.Icc 1 M).filter (fun u : ℕ ↦ u.primeFactors ⊆ S),
        (kDivisorCount k u : ℝ) / (u : ℝ) ≤
      ∏ q ∈ S, ((1 - (q : ℝ)⁻¹)⁻¹) ^ k := by
  classical
  let U := (Finset.Icc 1 M).filter (fun u : ℕ ↦ u.primeFactors ⊆ S)
  calc ∑ u ∈ U, (kDivisorCount k u : ℝ) / (u : ℝ)
      = ∑ u ∈ U, ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
          if ∏ i, a i = u then (u : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨huM, hupf⟩
        rcases Finset.mem_Icc.mp huM with ⟨hu1, hu_le⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        congr 1; congr 1; rw [kDivisorCount]; congr 1; ext a
        simp only [Finset.mem_filter, Fintype.mem_piFinset, U, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hprod⟩ ↦ ⟨fun i ↦ by
            have hdvd : a i ∣ u := hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hu1, (Nat.le_of_dvd hu1 hdvd).trans hu_le⟩,
              fun q hq ↦ hupf (Nat.mem_primeFactors.mpr
                ⟨(Nat.mem_primeFactors.mp hq).1, (Nat.mem_primeFactors.mp hq).2.1.trans hdvd,
                  by omega⟩)⟩, hprod⟩,
          fun ⟨_, hprod⟩ ↦ ⟨fun i ↦ ⟨hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i), by omega⟩,
            hprod⟩⟩
    _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
          if ∏ i, a i ∈ U then ∏ i, (a i : ℝ)⁻¹ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hmem : ∏ i, a i ∈ U
        · simp_rw [eq_comm (a := ∏ i, a i)]
          rw [ite_eq_left hmem, Finset.sum_ite_eq_of_mem' U (∏ i, a i) _ hmem, Nat.cast_prod,
            ← Finset.prod_inv_distrib]
        · rw [ite_eq_right hmem]
          exact Finset.sum_eq_zero fun u hu ↦ by
            by_cases h : ∏ i, a i = u
            · exact (hmem (h ▸ hu)).elim
            · rw [ite_eq_right h]
    _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ U), ∏ i, (a i : ℝ)⁻¹ :=
        Finset.sum_le_sum fun a _ ↦ by
          by_cases hmem : ∏ i, a i ∈ U
          · rw [ite_eq_left hmem]
          · rw [ite_eq_right hmem]; exact Finset.prod_nonneg fun _ _ ↦ by positivity
    _ = (∑ u ∈ U, (u : ℝ)⁻¹) ^ k := by
        rw [← Finset.prod_univ_sum (t := fun _ : Fin k ↦ U) (f := fun _ u ↦ (u : ℝ)⁻¹),
          Finset.prod_const, Finset.card_fin]
    _ ≤ (∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹) ^ k :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (sum_inv_primeFactors_subset_le_prod hS M) k
    _ = ∏ q ∈ S, ((1 - (q : ℝ)⁻¹)⁻¹) ^ k := (Finset.prod_pow _ _ _).symm

/-- General Selberg $\Lambda^2$ upper bound for arbitrary `k ≥ 1` admissible integer linear forms
`L_i(n) = a_i n + b_i` on `[1, ⌊y⌋₊]` (Halberstam–Richert Theorem 5.7), with the exact truncated
Hardy–Littlewood singular series factor `∏_{p ∣ E} (1 - ρ(p)/p) / (1 - 1/p)^k`. -/
theorem linearFormsPrimeCount_le_of_cutoff {k : ℕ} (hk : 1 ≤ k) (a b : Fin k → ℤ)
    (ha : ∀ i, a i ≠ 0)
    (hadm : ∀ p : ℕ, p.Prime → linearFormSolutionCount k a b p < p)
    {E z : ℕ} (hE : 1 ≤ E) (hEz : E < z)
    (hE_small : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ E)
    (hE_a : ∀ i, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a i → p ∣ E)
    (hE_det : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a i * b j - a j * b i) → p ∣ E)
    {y : ℝ} (hy : 0 ≤ y) :
    (linearFormsPrimeCount k a b y : ℝ) ≤
      (k.factorial : ℝ) *
        (∏ p ∈ E.primeFactors,
          (1 - (linearFormSolutionCount k a b p : ℝ) / p) / (1 - (p : ℝ)⁻¹) ^ k) *
        (y / (Real.log ((z : ℝ) / E)) ^ k) +
      (k : ℝ) * (z : ℝ) + (z : ℝ) ^ 2 * (1 + 2 * Real.log (z : ℝ)) ^ (3 * k) := by
  classical
  let E_set := E.primeFactors.filter fun p ↦ 0 < linearFormSolutionCount k a b p
  let P_set := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ E
  let E' := ∏ p ∈ E_set, p
  let P' := ∏ p ∈ P_set, p
  let P := E' * P'
  have hE_ne0 : E ≠ 0 := by omega
  have hE_set_prime : ∀ p ∈ E_set, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hP_set_prime : ∀ p ∈ P_set, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hdisj : Disjoint E_set P_set := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    (Finset.mem_filter.mp hp2).2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp1).1)
  have hP_prod : P = ∏ p ∈ E_set ∪ P_set, p := (Finset.prod_union hdisj).symm
  have hP_sq : Squarefree P := by
    rw [hP_prod]
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        ((Finset.mem_union.mp hp).elim (hE_set_prime p) (hP_set_prime p))
        ((Finset.mem_union.mp hq).elim (hE_set_prime q) (hP_set_prime q))).mpr hne))
      fun p hp ↦ ((Finset.mem_union.mp hp).elim (hE_set_prime p) (hP_set_prime p)).squarefree
  have hE'_sq : Squarefree E' := hP_sq.squarefree_of_dvd (dvd_mul_right E' P')
  have hP'_sq : Squarefree P' := hP_sq.squarefree_of_dvd (dvd_mul_left P' E')
  have hcop_EP : E'.Coprime P' := (Nat.squarefree_mul_iff.mp hP_sq).1
  have hp_mem_P_iff : ∀ p : ℕ, p.Prime → (p ∣ P ↔ p ∈ E_set ∪ P_set) := fun p hp ↦ by
    rw [hP_prod]
    exact ⟨fun h ↦ by
        rcases (hp.prime.dvd_finsetProd_iff id).mp h with ⟨q, hq, hpq⟩
        exact (((Finset.mem_union.mp hq).elim (hE_set_prime q) (hP_set_prime q)).dvd_iff_eq
          hp.ne_one).mp hpq |>.symm ▸ hq,
      fun h ↦ Finset.dvd_prod_of_mem id h⟩
  have hp_rho_P' : ∀ p : ℕ, p.Prime → p ∣ P' → linearFormSolutionCount k a b p = k := by
    intro p hp hpP'
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP' with ⟨q, hq, hpq⟩
    have hnotE : ¬ p ∣ E := ((hP_set_prime q hq).dvd_iff_eq hp.ne_one |>.mp hpq).symm ▸
      (Finset.mem_filter.mp hq).2.2
    exact linearFormSolutionCount_eq_of_not_dvd a b hp
      (fun i hd ↦ hnotE (hE_a i p hp hd))
      (fun i j hij hd ↦ hnotE (hE_det i j hij p hp hd))
  have hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount k a b p := fun p hp hpP ↦ by
    rcases Finset.mem_union.mp ((hp_mem_P_iff p hp).mp hpP) with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · rw [hp_rho_P' p hp (Finset.dvd_prod_of_mem id h2)]; omega
  have hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount k a b p < p := fun p hp _ ↦ hadm p hp
  let s := linearFormsBoundingSieve k a b y P hP_sq hpos hlt
  have hs_prod : s.prodPrimes = P := linearFormsBoundingSieve_prodPrimes k a b y P hP_sq hpos hlt
  have hE'_le_E : E' ≤ E := Nat.le_of_dvd hE <|
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd E)
  -- Step 1: Lower bound on `selbergSum s z`.
  have hg_P' : ∀ p : ℕ, p.Prime → p ∣ P' →
      (k : ℝ) / (p : ℝ) * ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤ s.selbergTerms p := fun p hp hpP' ↦ by
    have hnotE : ¬ p ∣ E := by
      rcases (hp.prime.dvd_finsetProd_iff id).mp hpP' with ⟨q, hq, hpq⟩
      exact ((hP_set_prime q hq).dvd_iff_eq hp.ne_one |>.mp hpq).symm ▸
        (Finset.mem_filter.mp hq).2.2
    have hpk : k < p := by by_contra hle; push Not at hle; exact hnotE (hE_small p hp hle)
    have hnu : s.nu p = (k : ℝ) / (p : ℝ) := by
      rw [linearFormsBoundingSieve_nu_apply k a b y P hP_sq hpos hlt hp.ne_zero,
        hp_rho_P' p hp hpP']
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpk0 : (p : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpk.ne')
    have hg : s.selbergTerms p = (k : ℝ) / ((p : ℝ) - k) := by
      rw [BoundingSieve.selbergTerms_apply, hp.primeFactors, Finset.prod_singleton, hnu]
      field_simp [hp_pos.ne', hpk0]
    rw [hg, inv_pow]
    have hbern : 1 - (k : ℝ) / (p : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ k := by
      have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(p : ℝ)⁻¹ by linarith) k
      simpa [sub_eq_add_neg, div_eq_mul_inv, mul_comm] using this
    have hsub_pos : 0 < 1 - (k : ℝ) / (p : ℝ) :=
      sub_pos.mpr ((div_lt_one hp_pos).mpr (by exact_mod_cast hpk))
    calc (k : ℝ) / (p : ℝ) * ((1 - (p : ℝ)⁻¹) ^ k)⁻¹
        ≤ (k : ℝ) / (p : ℝ) * (1 - (k : ℝ) / (p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hsub_pos hbern) (by positivity)
      _ = (k : ℝ) / ((p : ℝ) - k) := by field_simp [hp_pos.ne', hpk0]
  have hP'_sum_lb :
      (Real.log ((z : ℝ) / E)) ^ k / (k.factorial : ℝ) ≤
        (∏ p ∈ E.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ k) *
          ∑ l ∈ P'.divisors.filter (fun l ↦ l ≤ z / E), s.selbergTerms l := by
    let M := z / E
    have hM : 1 ≤ M := Nat.div_pos hEz.le hE
    have hE_posR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
    have hzE_real : (1 : ℝ) ≤ (z : ℝ) / E := (one_le_div hE_posR).mpr (by exact_mod_cast hEz.le)
    have hfl_eq : ⌊(z : ℝ) / E⌋₊ = M := Nat.floor_eq_iff (by linarith) |>.mpr
      ⟨(le_div_iff₀ hE_posR).mpr (by exact_mod_cast Nat.div_mul_le_self z E),
       (div_lt_iff₀ hE_posR).mpr (by
        have : z < (M + 1) * E := by
          simpa [M, mul_comm] using Nat.lt_mul_div_succ z hE
        exact_mod_cast this)⟩
    have hharm := log_pow_div_factorial_le_sum_pi_inv_prod hk hzE_real
    rw [hfl_eq] at hharm
    have hstep1 :
        (∑ v ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 M),
          if (∏ i, (v i : ℝ)) ≤ (z : ℝ) / E then ∏ i, (v i : ℝ)⁻¹ else 0) ≤
        ∑ m ∈ Finset.Icc 1 M, (kDivisorCount k m : ℝ) / (m : ℝ) := by
      have hrew :
          (∑ m ∈ Finset.Icc 1 M, (kDivisorCount k m : ℝ) / (m : ℝ)) =
          ∑ v ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 M),
            ∑ m ∈ Finset.Icc 1 M, if ∏ i, v i = m then (m : ℝ)⁻¹ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        congr 1; congr 1; rw [kDivisorCount]; congr 1; ext v
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hp⟩ ↦ ⟨fun i ↦ by
            have hd := hp ▸ Finset.dvd_prod_of_mem v (Finset.mem_univ i)
            exact ⟨Nat.pos_of_dvd_of_pos hd hm1, (Nat.le_of_dvd hm1 hd).trans hmM⟩, hp⟩,
          fun ⟨_, hp⟩ ↦ ⟨fun i ↦ ⟨hp ▸ Finset.dvd_prod_of_mem v (Finset.mem_univ i), by omega⟩, hp⟩⟩
      rw [hrew]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      by_cases hle : (∏ i, (v i : ℝ)) ≤ (z : ℝ) / E
      · have hprod_le : ∏ i, v i ≤ M := by
          rw [← hfl_eq]
          refine (Nat.le_floor_iff (by linarith)).mpr ?_
          simpa [Nat.cast_prod] using hle
        have hprod_pos : 1 ≤ ∏ i, v i :=
          Finset.one_le_prod fun i _ ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)).1
        simp_rw [eq_comm (a := ∏ i, v i)]
        rw [ite_eq_left hle, Finset.sum_ite_eq_of_mem' (Finset.Icc 1 M) (∏ i, v i) _
          (Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩), Nat.cast_prod, ← Finset.prod_inv_distrib]
      · rw [ite_eq_right hle]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    let U_E := (Finset.Icc 1 M).filter fun u : ℕ ↦ u.primeFactors ⊆ E.primeFactors
    have hfactor : ∀ m ∈ Finset.Icc 1 M,
        ∃ u ∈ U_E, ∃ L ∈ P'.divisors.filter (fun l ↦ l ≤ M),
        ∃ w ∈ (Finset.Icc 1 M).filter (fun w : ℕ ↦ w.primeFactors ⊆ L.primeFactors),
          m = u * (L * w) := fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
      have hm0 : m ≠ 0 := by omega
      let L := ∏ p ∈ m.primeFactors \ E.primeFactors, p
      let u := ∏ p ∈ m.primeFactors ∩ E.primeFactors, p ^ m.factorization p
      let w := ∏ p ∈ m.primeFactors \ E.primeFactors, p ^ (m.factorization p - 1)
      have hm_fac : m = u * (L * w) := by
        have h1 : L * w = ∏ p ∈ m.primeFactors \ E.primeFactors, p ^ m.factorization p := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hpm := (Finset.mem_sdiff.mp hp).1
          have hpos_e : 1 ≤ m.factorization p := Nat.pos_of_ne_zero <|
            (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm) hm0
              (Nat.dvd_of_mem_primeFactors hpm)).ne'
          conv_rhs => rw [show m.factorization p = 1 + (m.factorization p - 1) by omega,
            pow_add, pow_one]
        rw [h1, mul_comm u _, ← Finset.prod_union (disjoint_sdiff_inter m.primeFactors E.primeFactors),
          Finset.sdiff_union_inter m.primeFactors E.primeFactors]
        have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
          have := Nat.prod_factorization_pow_eq_self hm0
          rw [Finsupp.prod, Nat.support_factorization] at this
          exact this
        exact hself.symm
      have hu_dvd : u ∣ m := hm_fac ▸ dvd_mul_right u _
      have hL_dvd : L ∣ m := hm_fac ▸ (dvd_mul_right L w).trans (dvd_mul_left _ u)
      have hw_dvd : w ∣ m := hm_fac ▸ (dvd_mul_left w L).trans (dvd_mul_left _ u)
      have hu_mem : u ∈ U_E := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hu_dvd hm1, (Nat.le_of_dvd hm1 hu_dvd).trans hmM⟩, fun q hq ↦ by
          have hq' := Nat.mem_primeFactors.mp hq
          rcases (hq'.1.prime.dvd_finsetProd_iff _).mp hq'.2.1 with ⟨r, hr, hqr⟩
          have hr' := Finset.mem_inter.mp hr
          exact (((Nat.prime_of_mem_primeFactors hr'.1).dvd_iff_eq hq'.1.ne_one).mp
            (hq'.1.dvd_of_dvd_pow hqr)).symm ▸ hr'.2⟩
      have hL_mem : L ∈ P'.divisors.filter (fun l ↦ l ≤ M) := by
        have hL_sub : m.primeFactors \ E.primeFactors ⊆ P_set := fun p hp ↦ by
          rcases Finset.mem_sdiff.mp hp with ⟨hpm, hpE⟩
          have hp' := Nat.prime_of_mem_primeFactors hpm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.one_le,
            (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans
              (hmM.trans (Nat.div_le_self z E))⟩,
            hp', fun hd ↦ hpE (Nat.mem_primeFactors.mpr ⟨hp', hd, hE_ne0⟩)⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Finset.prod_dvd_prod_of_subset _ _ id hL_sub, hP'_sq.ne_zero⟩,
          (Nat.le_of_dvd hm1 hL_dvd).trans hmM⟩
      have hw_mem : w ∈ (Finset.Icc 1 M).filter (fun w : ℕ ↦ w.primeFactors ⊆ L.primeFactors) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos hw_dvd hm1, (Nat.le_of_dvd hm1 hw_dvd).trans hmM⟩, fun q hq ↦ by
            have hq' := Nat.mem_primeFactors.mp hq
            rcases (hq'.1.prime.dvd_finsetProd_iff _).mp hq'.2.1 with ⟨r, hr, hqr⟩
            have heq := ((Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).dvd_iff_eq
              hq'.1.ne_one).mp (hq'.1.dvd_of_dvd_pow hqr)
            exact Nat.mem_primeFactors.mpr ⟨hq'.1, heq.symm ▸ Finset.dvd_prod_of_mem id hr,
              (Nat.pos_of_dvd_of_pos hL_dvd hm1).ne'⟩⟩
      exact ⟨u, hu_mem, L, hL_mem, w, hw_mem, hm_fac⟩
    let T_set := (U_E ×ˢ (P'.divisors.filter (fun l ↦ l ≤ M))).sigma fun p ↦
      (Finset.Icc 1 M).filter (fun w : ℕ ↦ w.primeFactors ⊆ p.2.primeFactors)
    have hstep2 :
        ∑ m ∈ Finset.Icc 1 M, (kDivisorCount k m : ℝ) / (m : ℝ) ≤
          (∑ u ∈ U_E, (kDivisorCount k u : ℝ) / (u : ℝ)) *
            ∑ L ∈ P'.divisors.filter (fun l ↦ l ≤ M), s.selbergTerms L := by
      have hterm : ∀ m ∈ Finset.Icc 1 M, (kDivisorCount k m : ℝ) / (m : ℝ) ≤
          ∑ t ∈ T_set, if t.1.1 * (t.1.2 * t.2) = m then
            ((kDivisorCount k t.1.1 : ℝ) / (t.1.1 : ℝ)) *
              ((k : ℝ) ^ ω t.1.2 / (t.1.2 : ℝ)) *
              ((kDivisorCount k t.2 : ℝ) / (t.2 : ℝ)) else 0 := fun m hm ↦ by
        rcases hfactor m hm with ⟨u, hu, L, hL, w, hw, heq⟩
        let t₀ : Σ p : ℕ × ℕ, ℕ := ⟨(u, L), w⟩
        have ht₀ : t₀ ∈ T_set := Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hu, hL⟩, hw⟩
        have hu0 : u ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
        have hL0 : L ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hL).1).ne'
        have hw0 : w ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
        have hdisj_uL : Disjoint u.primeFactors L.primeFactors :=
          Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
            have hpE := (Finset.mem_filter.mp hu).2 hp1
            have hpL := Nat.mem_primeFactors.mp hp2
            rcases (hpL.1.prime.dvd_finsetProd_iff id).mp
              (hpL.2.1.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hL).1)) with ⟨r, hr, hpr⟩
            have hre := ((hP_set_prime r hr).dvd_iff_eq hpL.1.ne_one).mp hpr
            exact (Finset.mem_filter.mp (hre.symm ▸ hr)).2.2 (Nat.dvd_of_mem_primeFactors hpE)
        have hcop_uL : u.Coprime L := coprime_of_disjoint_primeFactors hu0 hL0 hdisj_uL
        have hcop_uw : u.Coprime w := coprime_of_disjoint_primeFactors hu0 hw0
          (hdisj_uL.mono_right (Finset.mem_filter.mp hw).2)
        have hL_sq : Squarefree L := hP'_sq.squarefree_of_dvd
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hL).1)
        have htau : kDivisorCount k m ≤ kDivisorCount k u * (k ^ ω L * kDivisorCount k w) := by
          rw [heq, kDivisorCount_mul_of_coprime hu0 (mul_ne_zero hL0 hw0) (hcop_uL.mul_right hcop_uw)]
          exact Nat.mul_le_mul_left _ (kDivisorCount_sqfree_mul_le hL_sq hw0)
        have hval : (kDivisorCount k m : ℝ) / (m : ℝ) ≤
            ((kDivisorCount k u : ℝ) / (u : ℝ)) * ((k : ℝ) ^ ω L / (L : ℝ)) *
              ((kDivisorCount k w : ℝ) / (w : ℝ)) := by
          have htauR : (kDivisorCount k m : ℝ) ≤
              (kDivisorCount k u : ℝ) * ((k : ℝ) ^ ω L * (kDivisorCount k w : ℝ)) := by
            exact_mod_cast htau
          have hmR : (m : ℝ) = (u : ℝ) * ((L : ℝ) * (w : ℝ)) := by exact_mod_cast heq
          rw [hmR]
          calc (kDivisorCount k m : ℝ) / ((u : ℝ) * ((L : ℝ) * (w : ℝ)))
              ≤ ((kDivisorCount k u : ℝ) * ((k : ℝ) ^ ω L * (kDivisorCount k w : ℝ))) /
                  ((u : ℝ) * ((L : ℝ) * (w : ℝ))) :=
                div_le_div_of_nonneg_right htauR (by positivity)
            _ = _ := by ring
        calc (kDivisorCount k m : ℝ) / (m : ℝ)
            ≤ ((kDivisorCount k u : ℝ) / (u : ℝ)) * ((k : ℝ) ^ ω L / (L : ℝ)) *
                ((kDivisorCount k w : ℝ) / (w : ℝ)) := hval
          _ = if t₀.1.1 * (t₀.1.2 * t₀.2) = m then
                ((kDivisorCount k t₀.1.1 : ℝ) / (t₀.1.1 : ℝ)) *
                  ((k : ℝ) ^ ω t₀.1.2 / (t₀.1.2 : ℝ)) *
                  ((kDivisorCount k t₀.2 : ℝ) / (t₀.2 : ℝ)) else 0 := by simp [t₀, heq.symm]
          _ ≤ _ := Finset.single_le_sum (f := fun t ↦
            if t.1.1 * (t.1.2 * t.2) = m then
              ((kDivisorCount k t.1.1 : ℝ) / (t.1.1 : ℝ)) *
                ((k : ℝ) ^ ω t.1.2 / (t.1.2 : ℝ)) *
                ((kDivisorCount k t.2 : ℝ) / (t.2 : ℝ)) else 0) (fun _ _ ↦ by
            split_ifs
            · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            · exact le_rfl) ht₀
      calc ∑ m ∈ Finset.Icc 1 M, (kDivisorCount k m : ℝ) / (m : ℝ)
          ≤ ∑ t ∈ T_set, ∑ m ∈ Finset.Icc 1 M,
              if t.1.1 * (t.1.2 * t.2) = m then
                ((kDivisorCount k t.1.1 : ℝ) / (t.1.1 : ℝ)) *
                  ((k : ℝ) ^ ω t.1.2 / (t.1.2 : ℝ)) *
                  ((kDivisorCount k t.2 : ℝ) / (t.2 : ℝ)) else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_le_sum hterm
        _ ≤ ∑ t ∈ T_set, ((kDivisorCount k t.1.1 : ℝ) / (t.1.1 : ℝ)) *
              ((k : ℝ) ^ ω t.1.2 / (t.1.2 : ℝ)) * ((kDivisorCount k t.2 : ℝ) / (t.2 : ℝ)) :=
            Finset.sum_le_sum fun t _ ↦ by
              simp_rw [eq_comm (a := t.1.1 * (t.1.2 * t.2))]
              by_cases hm : t.1.1 * (t.1.2 * t.2) ∈ Finset.Icc 1 M
              · rw [Finset.sum_ite_eq_of_mem' _ _ _ hm]
              · rw [Finset.sum_ite_eq', ite_eq_right hm]; positivity
        _ = (∑ u ∈ U_E, (kDivisorCount k u : ℝ) / (u : ℝ)) *
              ∑ L ∈ P'.divisors.filter (fun l ↦ l ≤ M),
                ((k : ℝ) ^ ω L / (L : ℝ)) *
                  ∑ w ∈ (Finset.Icc 1 M).filter (fun w : ℕ ↦ w.primeFactors ⊆ L.primeFactors),
                    (kDivisorCount k w : ℝ) / (w : ℝ) := by
            rw [Finset.sum_sigma, Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun L _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ ↦ by ring
        _ ≤ (∑ u ∈ U_E, (kDivisorCount k u : ℝ) / (u : ℝ)) *
              ∑ L ∈ P'.divisors.filter (fun l ↦ l ≤ M), s.selbergTerms L := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L hL ↦ ?_)
              (Finset.sum_nonneg fun _ _ ↦ by positivity)
            have hL_dvd : L ∣ P' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hL).1
            have hL_sq : Squarefree L := hP'_sq.squarefree_of_dvd hL_dvd
            have hw_ub := sum_kDivisorCount_div_primeFactors_subset_le (k := k) (S := L.primeFactors)
              (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) M
            have hg_L : ((k : ℝ) ^ ω L / (L : ℝ)) *
                ∏ p ∈ L.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤ s.selbergTerms L := by
              have hω : (k : ℝ) ^ ω L = ∏ _p ∈ L.primeFactors, (k : ℝ) := by
                rw [Finset.prod_const, card_primeFactors_eq_omega]
              have hL_eq : (L : ℝ) = ∏ p ∈ L.primeFactors, (p : ℝ) := by
                rw [← Nat.cast_prod]
                exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hL_sq).symm
              have hs_eq : s.selbergTerms L = ∏ p ∈ L.primeFactors, s.selbergTerms p := by
                conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hL_sq]
                exact s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors L L.primeFactors subset_rfl
              rw [hω, hL_eq, hs_eq, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
              refine (show ∀ T : Finset ℕ, T ⊆ L.primeFactors →
                  ∏ p ∈ T, (k : ℝ) / (p : ℝ) * ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤
                    ∏ p ∈ T, s.selbergTerms p from fun T ↦ by
                induction T using Finset.induction_on with
                | empty => intro _; simp
                | @insert p T hpT ih =>
                  intro hsub
                  rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
                  have hp := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p T))
                  have hnn_p : 0 ≤ (k : ℝ) / (p : ℝ) * ((1 - (p : ℝ)⁻¹)⁻¹) ^ k :=
                    mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr
                      (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).le) k)
                  have hnn_T : 0 ≤ ∏ q ∈ T, (k : ℝ) / (q : ℝ) * ((1 - (q : ℝ)⁻¹)⁻¹) ^ k :=
                    Finset.prod_nonneg fun q hq ↦
                      mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr
                        (sub_pos.mpr (inv_lt_one_of_one_lt₀
                          (by exact_mod_cast (Nat.prime_of_mem_primeFactors
                            (hsub (Finset.mem_insert_of_mem hq))).one_lt))).le) k)
                  exact mul_le_mul (hg_P' p hp ((Nat.dvd_of_mem_primeFactors
                    (hsub (Finset.mem_insert_self p T))).trans hL_dvd))
                    (ih fun q hq ↦ hsub (Finset.mem_insert_of_mem hq)) hnn_T
                    (s.selbergTerms_pos (((Nat.dvd_of_mem_primeFactors
                      (hsub (Finset.mem_insert_self p T))).trans hL_dvd).trans
                      (hs_prod ▸ dvd_mul_left P' E'))).le) L.primeFactors subset_rfl
            exact (mul_le_mul_of_nonneg_left hw_ub (by positivity)).trans hg_L
    exact hharm.trans (hstep1.trans (hstep2.trans
      (mul_le_mul_of_nonneg_right
        (sum_kDivisorCount_div_primeFactors_subset_le (k := k) (S := E.primeFactors)
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) M)
        (Finset.sum_nonneg fun L hL ↦
          (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hL).1).trans (hs_prod ▸ dvd_mul_left P' E'))).le))))
  have hE'_sum : ∑ r ∈ E'.divisors, s.selbergTerms r =
      ∏ p ∈ E.primeFactors, (1 - (linearFormSolutionCount k a b p : ℝ) / p)⁻¹ := by
    have h1 : ∑ r ∈ E'.divisors, s.selbergTerms r = ∏ p ∈ E_set, (1 + s.selbergTerms p) := by
      have hsf := Nat.sum_divisors_filter_squarefree hE'_sq.ne_zero (f := fun r ↦ s.selbergTerms r)
      rw [Finset.filter_true_of_mem fun r hr ↦
        hE'_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)] at hsf
      rw [Finset.prod_one_add, hsf]
      have hnorm : (UniqueFactorizationMonoid.normalizedFactors E').toFinset = E_set := by
        rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
        ext p; simp only [Nat.mem_primeFactors]
        exact ⟨fun ⟨hp, hd, _⟩ ↦ by
            rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hq, hpq⟩
            exact (((hE_set_prime q hq).dvd_iff_eq hp.ne_one).mp hpq).symm ▸ hq,
          fun hp ↦ ⟨hE_set_prime p hp, Finset.dvd_prod_of_mem id hp, hE'_sq.ne_zero⟩⟩
      rw [hnorm]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_powerset] at ht
      have ht_prod_eq : t.val.prod = ∏ p ∈ t, p := by rw [Finset.prod_eq_multiset_prod]; simp
      have hsq_t : Squarefree t.val.prod :=
        hE'_sq.squarefree_of_dvd (ht_prod_eq ▸ Finset.prod_dvd_prod_of_subset _ _ id ht)
      have ht_pf : (t.val.prod).primeFactors = t :=
        ht_prod_eq ▸ Nat.primeFactors_prod fun p hp ↦ hE_set_prime p (ht hp)
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_t, ht_pf]
      exact s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors t.val.prod t (by rw [ht_pf])
    rw [h1]
    have hE_eq : ∏ p ∈ E_set, (1 + s.selbergTerms p) =
        ∏ p ∈ E_set, (1 - (linearFormSolutionCount k a b p : ℝ) / p)⁻¹ :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hp' := hE_set_prime p hp
        have hnu : s.nu p = (linearFormSolutionCount k a b p : ℝ) / p :=
          linearFormsBoundingSieve_nu_apply k a b y P hP_sq hpos hlt hp'.ne_zero
        have hltp : (linearFormSolutionCount k a b p : ℝ) / p < 1 :=
          (div_lt_one (by exact_mod_cast hp'.pos)).mpr (by exact_mod_cast hadm p hp')
        rw [BoundingSieve.selbergTerms_apply, hp'.primeFactors, Finset.prod_singleton, hnu]
        field_simp [(sub_pos.mpr hltp).ne']; ring
    rw [hE_eq]
    refine Finset.prod_subset (Finset.filter_subset _ E.primeFactors) fun p hp hnot ↦ ?_
    have hzero : linearFormSolutionCount k a b p = 0 := by
      simp only [E_set, Finset.mem_filter, hp, true_and, not_lt, Nat.le_zero] at hnot
      exact hnot
    simp [hzero]
  have hselberg_lb :
      (Real.log ((z : ℝ) / E)) ^ k / (k.factorial : ℝ) ≤
        (∏ p ∈ E.primeFactors,
          (1 - (linearFormSolutionCount k a b p : ℝ) / p) / (1 - (p : ℝ)⁻¹) ^ k) *
          selbergSum s z := by
    have hprod_split :
        (∑ r ∈ E'.divisors, s.selbergTerms r) *
          ∑ l ∈ P'.divisors.filter (fun l ↦ l ≤ z / E), s.selbergTerms l ≤ selbergSum s z := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', selbergSum]
      have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
          ↑(E'.divisors ×ˢ (P'.divisors.filter (fun l ↦ l ≤ z / E))) := fun x hx y hy hxy ↦ by
        dsimp only at hxy
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
        have hgx : x.1 = E'.gcd (x.1 * x.2) := by
          rw [(hcop_EP.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1)).symm.gcd_mul_right_cancel_right,
            Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hx1)]
        have hgy : y.1 = E'.gcd (y.1 * y.2) := by
          rw [(hcop_EP.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy2).1)).symm.gcd_mul_right_cancel_right,
            Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hy1)]
        have hx1_eq : x.1 = y.1 := by rw [hgx, hgy, hxy]
        exact Prod.ext hx1_eq (mul_left_cancel₀ (Nat.pos_of_mem_divisors hx1).ne' (hx1_eq ▸ hxy))
      rw [Finset.sum_congr rfl fun x hx ↦ (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        ((hcop_EP.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1))).symm,
        ← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m hm _ ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
      rcases Finset.mem_image.mp hm with ⟨⟨r, l⟩, hrl, rfl⟩
      rcases Finset.mem_product.mp hrl with ⟨hr, hl⟩
      have hr_le : r ≤ E := (Nat.le_of_dvd (Nat.pos_of_ne_zero hE'_sq.ne_zero)
        (Nat.dvd_of_mem_divisors hr)).trans hE'_le_E
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hs_prod ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hr)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1), hs_prod ▸ hP_sq.ne_zero⟩,
        (Nat.mul_le_mul hr_le (Finset.mem_filter.mp hl).2).trans (Nat.mul_div_le z E)⟩
    have hinv_prod :
        (∏ p ∈ E.primeFactors,
          (1 - (linearFormSolutionCount k a b p : ℝ) / p) / (1 - (p : ℝ)⁻¹) ^ k) =
        (∏ p ∈ E.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ k) *
          (∑ r ∈ E'.divisors, s.selbergTerms r)⁻¹ := by
      rw [hE'_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [inv_inv, inv_pow, div_eq_mul_inv, mul_comm]
    have hE'_sum_pos : 0 < ∑ r ∈ E'.divisors, s.selbergTerms r := by
      rw [hE'_sum]
      exact Finset.prod_pos fun p hp ↦ inv_pos.mpr (sub_pos.mpr
        ((div_lt_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)).mpr
          (by exact_mod_cast hadm p (Nat.prime_of_mem_primeFactors hp))))
    rw [hinv_prod]
    calc (Real.log ((z : ℝ) / E)) ^ k / (k.factorial : ℝ)
        ≤ (∏ p ∈ E.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ k) *
            ∑ l ∈ P'.divisors.filter (fun l ↦ l ≤ z / E), s.selbergTerms l := hP'_sum_lb
      _ = (∏ p ∈ E.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ k) *
            (∑ r ∈ E'.divisors, s.selbergTerms r)⁻¹ *
            ((∑ r ∈ E'.divisors, s.selbergTerms r) *
              ∑ l ∈ P'.divisors.filter (fun l ↦ l ≤ z / E), s.selbergTerms l) := by
          field_simp [hE'_sum_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod_split
          (mul_nonneg (Finset.prod_nonneg fun p hp ↦
            pow_nonneg (inv_nonneg.mpr (sub_pos.mpr
              (inv_lt_one_of_one_lt₀
                (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt))).le) k)
            (inv_nonneg.mpr hE'_sum_pos.le))
  -- Step 2: Combine sifting reduction, main term, and `3^ω * k^ω = (3k)^ω` remainder.
  have hz1 : 1 ≤ z := by omega
  have hlog_pos : 0 < Real.log ((z : ℝ) / E) :=
    Real.log_pos ((one_lt_div (by exact_mod_cast hE)).mpr (by exact_mod_cast hEz))
  have hS_pos : 0 < selbergSum s z := zero_lt_one.trans_le (one_le_selbergSum s hz1)
  have hsifted : (linearFormsSiftedCount k a b y P : ℝ) ≤
      y / selbergSum s z + (z : ℝ) ^ 2 * (1 + 2 * Real.log (z : ℝ)) ^ (3 * k) := by
    have hrem : ∀ d, d ∣ s.prodPrimes → d ≤ z ^ 2 → |s.rem d| ≤ (1 : ℝ) * (k : ℝ) ^ ω d := by
      intro d hdP _
      rw [hs_prod] at hdP
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero hP_sq.ne_zero)
      have h1 := abs_linearFormsBoundingSieve_rem_le k a b y P hP_sq hpos hlt hd1
      have hsq_d : Squarefree d := hP_sq.squarefree_of_dvd hdP
      have hrho_le : linearFormSolutionCount k a b d ≤ k ^ ω d := by
        have hmul : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
            linearFormSolutionCount k a b (∏ p ∈ S, p) =
              ∏ p ∈ S, linearFormSolutionCount k a b p := fun S hS ↦ by
          induction S using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.prod_empty]
            simp [linearFormSolutionCount]
          | @insert p T hpT ih =>
            have hp := hS p (Finset.mem_insert_self p T)
            have hT := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
            have hcop : p.Coprime (∏ q ∈ T, q) :=
              Nat.coprime_prod_right_iff.mpr fun q hq ↦
                (Nat.coprime_primes hp (hT q hq)).mpr fun h ↦ hpT (h ▸ hq)
            rw [Finset.prod_insert hpT, Finset.prod_insert hpT,
              linearFormSolutionCount_mul_of_coprime k a b hcop, ih hT]
        rw [← Nat.prod_primeFactors_of_squarefree hsq_d,
          hmul d.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp]
        calc ∏ p ∈ d.primeFactors, linearFormSolutionCount k a b p
            ≤ ∏ _p ∈ d.primeFactors, k := Finset.prod_le_prod fun p hp ↦
              linearFormSolutionCount_le_of_lt a b (Nat.prime_of_mem_primeFactors hp)
                (hadm p (Nat.prime_of_mem_primeFactors hp))
          _ = k ^ ω (∏ p ∈ d.primeFactors, p) := by
              rw [Finset.prod_const, Nat.prod_primeFactors_of_squarefree hsq_d,
                card_primeFactors_eq_omega]
      have hrho_leR : (linearFormSolutionCount k a b d : ℝ) ≤ (k : ℝ) ^ ω d := by
        exact_mod_cast hrho_le
      linarith
    have h := siftedSum_le_div_selbergSum_add_of_rem_le s hz1 zero_le_one hrem
    rw [linearFormsBoundingSieve_siftedSum, linearFormsBoundingSieve_totalMass,
      max_eq_left hy, one_mul] at h
    exact h
  have hcount : (linearFormsPrimeCount k a b y : ℝ) ≤
      (k : ℝ) * (z : ℝ) + linearFormsSiftedCount k a b y P := by
    let Q := ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, p
    have hP_le_z : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ z := fun p hp hpQ ↦ by
      rcases (hp.prime.dvd_finsetProd_iff id).mp hpQ with ⟨q, hq, hpq⟩
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
        ((((Finset.mem_filter.mp hq).2.dvd_iff_eq hp.ne_one).mp hpq).symm ▸ hq)).1).2
    have hsift_eq_Q : linearFormsSiftedCount k a b y Q = linearFormsSiftedCount k a b y P := by
      rw [linearFormsSiftedCount, linearFormsSiftedCount]
      congr 1; ext n; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      constructor
      · intro h
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp_prod : p ∣ (∏ i, (a i * ↑n + b i)).natAbs := hpd.trans (Nat.gcd_dvd_left _ _)
        have hp_z : p ≤ z := by
          rcases Finset.mem_union.mp ((hp_mem_P_iff p hp).mp (hpd.trans (Nat.gcd_dvd_right _ _)))
            with h1 | h2
          · exact (Nat.le_of_dvd hE (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)).trans
              hEz.le
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2
        have hp_Q : p ∣ Q := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_z⟩, hp⟩)
        exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hp_prod hp_Q)
      · intro h
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp_prod : p ∣ (∏ i, (a i * ↑n + b i)).natAbs := hpd.trans (Nat.gcd_dvd_left _ _)
        have hp_z : p ≤ z := hP_le_z p hp (hpd.trans (Nat.gcd_dvd_right _ _))
        have hpos_p : 0 < linearFormSolutionCount k a b p := by
          rw [linearFormSolutionCount]
          refine Finset.card_pos.mpr ⟨n % p, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt n hp.pos), ?_⟩⟩
          rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h0 : ((∏ i, (a i * ↑n + b i) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hp_prod)
          simpa using h0
        have hp_P : p ∣ P := by
          rw [hp_mem_P_iff p hp]
          by_cases hpE : p ∣ E
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hp, hpE, hE_ne0⟩, hpos_p⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_z⟩, hp, hpE⟩)
        exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hp_prod hp_P)
    have hred := linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le k (b := b) ha y hP_le_z
    rw [hsift_eq_Q] at hred
    exact_mod_cast hred
  have hmain : y / selbergSum s z ≤
      (k.factorial : ℝ) *
        (∏ p ∈ E.primeFactors,
          (1 - (linearFormSolutionCount k a b p : ℝ) / p) / (1 - (p : ℝ)⁻¹) ^ k) *
        (y / (Real.log ((z : ℝ) / E)) ^ k) := by
    have hL_pos : 0 < (Real.log ((z : ℝ) / E)) ^ k := pow_pos hlog_pos k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hS_pos]
    calc y = (k.factorial : ℝ) * (y / (Real.log ((z : ℝ) / E)) ^ k) *
            ((Real.log ((z : ℝ) / E)) ^ k / (k.factorial : ℝ)) := by
            field_simp [hL_pos.ne', hfac_pos.ne']
      _ ≤ (k.factorial : ℝ) * (y / (Real.log ((z : ℝ) / E)) ^ k) *
            ((∏ p ∈ E.primeFactors,
              (1 - (linearFormSolutionCount k a b p : ℝ) / p) / (1 - (p : ℝ)⁻¹) ^ k) *
              selbergSum s z) :=
          mul_le_mul_of_nonneg_left hselberg_lb (by positivity)
      _ = _ := by ring
  linarith

end TruthMines.Core.NumberTheory.Sieve
