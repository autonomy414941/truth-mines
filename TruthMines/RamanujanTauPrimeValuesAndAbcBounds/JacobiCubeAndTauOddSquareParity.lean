import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Jacobi's Triangular Cube Identity and the Odd-Square Parity Theorem for Ramanujan's `τ(n)`

This module constructs Ramanujan's discriminant modular form Fourier coefficients `ramanujanTau`
directly from the canonical finite `q`-product truncations of `Δ(q) = q ∏_{m ≥ 1} (1 - q^m)^{24}`
in `ℤ[X]`, proves Jacobi's triangular cube product identity
`∏_{m ≥ 1} (1 - q^m)^3 = ∑_{j ≥ 0} (-1)^j (2j + 1) q^{j(j + 1)/2}` in pure polynomial algebra over
`ℤ[X]` via Cauchy's `q`-binomial theorem and integral-domain `q`-factorial cancellation, and
deduces unconditionally (`Proposition 6` of Angdinata, Chen, Ono et al., `arXiv:2603.29970v3`, and
Xiong, `arXiv:2311.12073v4`):
`Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2`.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Polynomial

namespace TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Elementary triangular-number helpers -/

private lemma tri_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  rcases m with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma two_mul_tri_add (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
  rcases Nat.even_or_odd j with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have : (u + u) * (u + u + 1) = 2 * (u * (u + u + 1)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  · have : (2 * u + 1) * (2 * u + 1 + 1) = 2 * ((2 * u + 1) * (u + 1)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]

private lemma sum_range_id_eq_tri (N : ℕ) :
    ∑ i ∈ Finset.range N, i = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, ← tri_succ N]

/-- Shifted triangular exponent `(k - N)(k - N + 1) / 2` evaluated in `ℕ` for all `k, N : ℕ`. -/
def triShift (N k : ℕ) : ℕ :=
  if N ≤ k then (k - N) * (k - N + 1) / 2 else (N - k) * (N - k - 1) / 2

private lemma cauchy_shift_exp_eq {N k : ℕ} (hk : k ≤ 2 * N) :
    (2 * N - k) * (2 * N - k - 1) / 2 + N * k =
      (N * N + N * (N - 1) / 2) + triShift N k := by
  have h2even : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    intro m
    rcases m with _ | t
    · simp
    · simp only [Nat.add_sub_cancel]
      simpa [mul_comm] using two_mul_tri_add t
  have hdouble :
      2 * ((2 * N - k) * (2 * N - k - 1) / 2 + N * k) =
        2 * ((N * N + N * (N - 1) / 2) + triShift N k) := by
    unfold triShift
    by_cases hNk : N ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hNk h]
      rw [Nat.mul_add, h2even (2 * N - k), Nat.mul_add, Nat.mul_add, h2even N,
        two_mul_tri_add (k - N)]
      rcases N with _ | M
      · simp at hk; subst hk; simp
      · by_cases hk2 : k = 2 * (M + 1)
        · subst hk2; rw [show 2 * (M + 1) - (M + 1) = M + 1 by omega]; simp; ring
        · have h1 : 2 * (M + 1) - k - 1 = 2 * M + 1 - k := by omega
          have h2 : M + 1 - 1 = M := by omega
          rw [h1, h2]
          zify [hk, hNk, (by omega : k ≤ 2 * M + 1)]
          ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hNk]
      rw [Nat.mul_add, h2even (2 * N - k), Nat.mul_add, Nat.mul_add, h2even N, h2even (N - k)]
      have hlt : k < N := lt_of_not_ge hNk
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have h1 : 2 * (M + 1) - k - 1 = 2 * M + 1 - k := by omega
      have h2 : M + 1 - 1 = M := by omega
      have h3 : M + 1 - k - 1 = M - k := by omega
      rw [h1, h2, h3]
      zify [hk, (by omega : k ≤ 2 * M + 1), (by omega : k ≤ M + 1), (by omega : k ≤ M)]
      ring
  omega

/-! ## `q`-factorials and Gaussian `q`-binomial polynomials over `ℤ[X]` -/

/-- Finite `q`-factorial `∏_{i = 1}^m (1 - X^i)` in `ℤ[X]`. -/
noncomputable def qFactorialPoly (m : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.Icc 1 m, (1 - (X : ℤ[X]) ^ i)

lemma qFactorialPoly_zero : qFactorialPoly 0 = 1 := by
  simp [qFactorialPoly]

lemma qFactorialPoly_succ (m : ℕ) :
    qFactorialPoly (m + 1) = qFactorialPoly m * (1 - (X : ℤ[X]) ^ (m + 1)) := by
  unfold qFactorialPoly
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.prod_insert hnot, mul_comm]

lemma one_sub_X_pow_ne_zero {i : ℕ} (hi : 1 ≤ i) : (1 - (X : ℤ[X]) ^ i) ≠ 0 := by
  intro h
  have hc := congrArg (fun P : ℤ[X] ↦ P.coeff 0) h
  have hi0 : ¬ ((0 : ℕ) = i) := by omega
  simp [coeff_X_pow, hi0] at hc

lemma qFactorialPoly_ne_zero (m : ℕ) : qFactorialPoly m ≠ 0 := by
  induction m with
  | zero => rw [qFactorialPoly_zero]; exact one_ne_zero
  | succ m ih =>
    rw [qFactorialPoly_succ]
    exact mul_ne_zero ih (one_sub_X_pow_ne_zero (by omega))

/-- Gaussian `q`-binomial polynomial `[n choose k]_X` in `ℤ[X]`. -/
noncomputable def qBinomPoly : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (X : ℤ[X]) ^ (k + 1) * qBinomPoly n (k + 1) + qBinomPoly n k

lemma qBinomPoly_zero_right (n : ℕ) : qBinomPoly n 0 = 1 := by
  cases n <;> rfl

lemma qBinomPoly_of_gt {n k : ℕ} (h : n < k) : qBinomPoly n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rfl
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [qBinomPoly]
    rw [ih (by omega), ih (by omega), mul_zero, add_zero]

lemma qBinomPoly_self (n : ℕ) : qBinomPoly n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinomPoly, qBinomPoly_of_gt (Nat.lt_succ_self n), mul_zero, zero_add, ih]

/-- Denominator-free `q`-factorial characterization `[n choose k]_X · (q; q)_k (q; q)_{n-k} = (q; q)_n`. -/
theorem qFactorialPoly_mul_qBinomPoly {n k : ℕ} (hk : k ≤ n) :
    qFactorialPoly k * qFactorialPoly (n - k) * qBinomPoly n k = qFactorialPoly n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qFactorialPoly_zero, qBinomPoly]
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hkpos
    · subst h0
      simp [qFactorialPoly_zero, qBinomPoly_zero_right]
    · rcases eq_or_lt_of_le hk with rfl | hklt
      · simp [qFactorialPoly_zero, qBinomPoly_self]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hjn : j + 1 ≤ n := by omega
        have hsub : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
        simp only [qBinomPoly]
        rw [mul_add]
        have hterm1 :
            qFactorialPoly (j + 1) * qFactorialPoly (n + 1 - (j + 1)) *
                ((X : ℤ[X]) ^ (j + 1) * qBinomPoly n (j + 1)) =
              (X : ℤ[X]) ^ (j + 1) * (1 - (X : ℤ[X]) ^ (n - j)) *
                (qFactorialPoly (j + 1) * qFactorialPoly (n - (j + 1)) * qBinomPoly n (j + 1)) := by
          rw [hsub, qFactorialPoly_succ (n - (j + 1)), ← hsub2]
          ring
        have hterm2 :
            qFactorialPoly (j + 1) * qFactorialPoly (n + 1 - (j + 1)) * qBinomPoly n j =
              (1 - (X : ℤ[X]) ^ (j + 1)) *
                (qFactorialPoly j * qFactorialPoly (n - j) * qBinomPoly n j) := by
          rw [qFactorialPoly_succ j, show n + 1 - (j + 1) = n - j by omega]
          ring
        rw [hterm1, hterm2, ih hjn, ih (by omega : j ≤ n), qFactorialPoly_succ n]
        have hexp : (j + 1) + (n - j) = n + 1 := by omega
        calc
          (X : ℤ[X]) ^ (j + 1) * (1 - (X : ℤ[X]) ^ (n - j)) * qFactorialPoly n +
              (1 - (X : ℤ[X]) ^ (j + 1)) * qFactorialPoly n
              = (1 - (X : ℤ[X]) ^ (j + 1) * (X : ℤ[X]) ^ (n - j)) * qFactorialPoly n := by ring
          _ = qFactorialPoly n * (1 - (X : ℤ[X]) ^ (n + 1)) := by
              rw [← pow_add, hexp, mul_comm]

lemma qBinomPoly_symm {n k : ℕ} (hk : k ≤ n) :
    qBinomPoly n (n - k) = qBinomPoly n k := by
  have h1 := qFactorialPoly_mul_qBinomPoly (n := n) (k := n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h1
  have h2 := qFactorialPoly_mul_qBinomPoly hk
  have hnz : qFactorialPoly k * qFactorialPoly (n - k) ≠ 0 :=
    mul_ne_zero (qFactorialPoly_ne_zero k) (qFactorialPoly_ne_zero (n - k))
  apply mul_left_cancel₀ hnz
  calc
    qFactorialPoly k * qFactorialPoly (n - k) * qBinomPoly n (n - k)
        = qFactorialPoly (n - k) * qFactorialPoly k * qBinomPoly n (n - k) := by ring
    _ = qFactorialPoly n := h1
    _ = qFactorialPoly k * qFactorialPoly (n - k) * qBinomPoly n k := h2.symm

/-! ## Modular `X^M`-congruences for `q`-factorial products -/

private lemma prod_one_sub_X_pow_mod (s : Finset ℕ) (f : ℕ → ℕ) (M : ℕ)
    (hf : ∀ a ∈ s, M ≤ f a) :
    (X : ℤ[X]) ^ M ∣ ((∏ a ∈ s, (1 - (X : ℤ[X]) ^ (f a))) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : M ≤ f a := hf a (Finset.mem_insert_self a t)
    have iht : (X : ℤ[X]) ^ M ∣ ((∏ b ∈ t, (1 - (X : ℤ[X]) ^ (f b))) - 1) :=
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    set P : ℤ[X] := ∏ b ∈ t, (1 - (X : ℤ[X]) ^ (f b))
    have hdecomp : (1 - (X : ℤ[X]) ^ (f a)) * P - 1 =
        (1 - (X : ℤ[X]) ^ (f a)) * (P - 1) - (X : ℤ[X]) ^ (f a) := by ring
    rw [hdecomp]
    refine dvd_sub (dvd_mul_of_dvd_right iht _) ?_
    exact pow_dvd_pow (X : ℤ[X]) hfa

private lemma qFactorialPoly_split {a b : ℕ} (hab : a ≤ b) :
    qFactorialPoly b = qFactorialPoly a * ∏ i ∈ Finset.Icc (a + 1) b, (1 - (X : ℤ[X]) ^ i) := by
  unfold qFactorialPoly
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hunion, Finset.prod_union hdisj]

/-- Key `q`-binomial stabilization: `(q; q)_N [2N choose N + j]_q ≡ 1 (mod X^{N - j + 1})`. -/
lemma pow_dvd_qFactorialPoly_mul_central_qBinom {N j : ℕ} (hj : j ≤ N) :
    (X : ℤ[X]) ^ (N - j + 1) ∣ (qFactorialPoly N * qBinomPoly (2 * N) (N + j) - 1) := by
  have hmain := qFactorialPoly_mul_qBinomPoly (n := 2 * N) (k := N + j) (by omega)
  rw [show 2 * N - (N + j) = N - j by omega] at hmain
  have hsplit2N := qFactorialPoly_split (a := N + j) (b := 2 * N) (by omega)
  have hcancel :
      qFactorialPoly (N - j) * qBinomPoly (2 * N) (N + j) =
        ∏ i ∈ Finset.Icc (N + j + 1) (2 * N), (1 - (X : ℤ[X]) ^ i) := by
    apply mul_left_cancel₀ (qFactorialPoly_ne_zero (N + j))
    calc
      qFactorialPoly (N + j) * (qFactorialPoly (N - j) * qBinomPoly (2 * N) (N + j))
          = qFactorialPoly (N + j) * qFactorialPoly (N - j) * qBinomPoly (2 * N) (N + j) := by
              ring
      _ = qFactorialPoly (2 * N) := hmain
      _ = qFactorialPoly (N + j) *
            ∏ i ∈ Finset.Icc (N + j + 1) (2 * N), (1 - (X : ℤ[X]) ^ i) := hsplit2N
  have hsplitN := qFactorialPoly_split (a := N - j) (b := N) (by omega)
  have hprod :
      qFactorialPoly N * qBinomPoly (2 * N) (N + j) =
        (∏ m ∈ Finset.Icc (N - j + 1) N, (1 - (X : ℤ[X]) ^ m)) *
          (∏ i ∈ Finset.Icc (N + j + 1) (2 * N), (1 - (X : ℤ[X]) ^ i)) := by
    calc
      qFactorialPoly N * qBinomPoly (2 * N) (N + j)
          = (∏ m ∈ Finset.Icc (N - j + 1) N, (1 - (X : ℤ[X]) ^ m)) *
              (qFactorialPoly (N - j) * qBinomPoly (2 * N) (N + j)) := by
            rw [hsplitN]; ring
      _ = (∏ m ∈ Finset.Icc (N - j + 1) N, (1 - (X : ℤ[X]) ^ m)) *
            (∏ i ∈ Finset.Icc (N + j + 1) (2 * N), (1 - (X : ℤ[X]) ^ i)) := by
            rw [hcancel]
  rw [hprod]
  set P1 : ℤ[X] := ∏ m ∈ Finset.Icc (N - j + 1) N, (1 - (X : ℤ[X]) ^ m)
  set P2 : ℤ[X] := ∏ i ∈ Finset.Icc (N + j + 1) (2 * N), (1 - (X : ℤ[X]) ^ i)
  have h1 : (X : ℤ[X]) ^ (N - j + 1) ∣ (P1 - 1) :=
    prod_one_sub_X_pow_mod _ (fun x ↦ x) (N - j + 1) (fun a ha ↦ (Finset.mem_Icc.mp ha).1)
  have h2 : (X : ℤ[X]) ^ (N - j + 1) ∣ (P2 - 1) :=
    prod_one_sub_X_pow_mod _ (fun x ↦ x) (N - j + 1) (fun a ha ↦ by
      have hmem := (Finset.mem_Icc.mp ha).1
      omega)
  have hrel : P1 * P2 - 1 = P1 * (P2 - 1) + (P1 - 1) := by ring
  rw [hrel]
  exact dvd_add (dvd_mul_of_dvd_right h2 P1) h1

/-! ## Cauchy's `q`-binomial theorem and finite Jacobi triple product in `(ℤ[X])[X]` -/

/-- Cauchy's `q`-binomial theorem in `(ℤ[X])[X]`:
`∏_{i=0}^{n-1} (Y - C(q^i)) = ∑_{k=0}^n (-1)^{n-k} q^{(n-k)(n-k-1)/2} [n choose k]_q Y^k`. -/
theorem cauchy_qBinom_prod (n : ℕ) :
    ∏ i ∈ Finset.range n, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ i)) =
      ∑ k ∈ Finset.range (n + 1),
        C (((-1 : ℤ[X]) ^ (n - k)) * ((X : ℤ[X]) ^ ((n - k) * (n - k - 1) / 2)) *
          qBinomPoly n k) * (X : (ℤ[X])[X]) ^ k := by
  induction n with
  | zero =>
    simp [qBinomPoly]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            C (((-1 : ℤ[X]) ^ (n - k)) * ((X : ℤ[X]) ^ ((n - k) * (n - k - 1) / 2)) *
              qBinomPoly n k) * (X : (ℤ[X])[X]) ^ k *
              ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ n)) =
          (∑ k ∈ Finset.range (n + 1),
            C (((-1 : ℤ[X]) ^ (n - k)) * ((X : ℤ[X]) ^ ((n - k) * (n - k - 1) / 2)) *
              qBinomPoly n k) * (X : (ℤ[X])[X]) ^ (k + 1)) -
          (∑ k ∈ Finset.range (n + 1),
            C (((-1 : ℤ[X]) ^ (n - k)) * ((X : ℤ[X]) ^ ((n - k) * (n - k - 1) / 2 + n)) *
              qBinomPoly n k) * (X : (ℤ[X])[X]) ^ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add (X : ℤ[X]) ((n - k) * (n - k - 1) / 2) n]
      simp only [map_mul]
      ring
    rw [hsplit]
    rw [Finset.sum_range_succ _ n]
    have htop1 :
        C (((-1 : ℤ[X]) ^ (n - n)) * ((X : ℤ[X]) ^ ((n - n) * (n - n - 1) / 2)) *
          qBinomPoly n n) * (X : (ℤ[X])[X]) ^ (n + 1) =
        C (((-1 : ℤ[X]) ^ (n + 1 - (n + 1))) *
          ((X : ℤ[X]) ^ ((n + 1 - (n + 1)) * (n + 1 - (n + 1) - 1) / 2)) *
          qBinomPoly (n + 1) (n + 1)) * (X : (ℤ[X])[X]) ^ (n + 1) := by
      simp [qBinomPoly_self]
    rw [htop1]
    rw [Finset.sum_range_succ' (fun k ↦
      C (((-1 : ℤ[X]) ^ (n - k)) * ((X : ℤ[X]) ^ ((n - k) * (n - k - 1) / 2 + n)) *
        qBinomPoly n k) * (X : (ℤ[X])[X]) ^ k) n]
    have hbot :
        - (C (((-1 : ℤ[X]) ^ (n - 0)) * ((X : ℤ[X]) ^ ((n - 0) * (n - 0 - 1) / 2 + n)) *
            qBinomPoly n 0) * (X : (ℤ[X])[X]) ^ 0) =
        C (((-1 : ℤ[X]) ^ (n + 1 - 0)) *
          ((X : ℤ[X]) ^ ((n + 1 - 0) * (n + 1 - 0 - 1) / 2)) *
          qBinomPoly (n + 1) 0) * (X : (ℤ[X])[X]) ^ 0 := by
      have htri := (tri_succ n).symm
      simp only [Nat.sub_zero, Nat.add_sub_cancel, htri, qBinomPoly_zero_right, pow_zero, mul_one,
        pow_succ (-1 : ℤ[X]) n, map_mul, map_neg, map_one]
      ring
    have hmid :
        (∑ j ∈ Finset.range n,
          C (((-1 : ℤ[X]) ^ (n - j)) * ((X : ℤ[X]) ^ ((n - j) * (n - j - 1) / 2)) *
            qBinomPoly n j) * (X : (ℤ[X])[X]) ^ (j + 1)) -
        (∑ j ∈ Finset.range n,
          C (((-1 : ℤ[X]) ^ (n - (j + 1))) *
            ((X : ℤ[X]) ^ ((n - (j + 1)) * (n - (j + 1) - 1) / 2 + n)) *
            qBinomPoly n (j + 1)) * (X : (ℤ[X])[X]) ^ (j + 1)) =
        ∑ j ∈ Finset.range n,
          C (((-1 : ℤ[X]) ^ (n + 1 - (j + 1))) *
            ((X : ℤ[X]) ^ ((n + 1 - (j + 1)) * (n + 1 - (j + 1) - 1) / 2)) *
            qBinomPoly (n + 1) (j + 1)) * (X : (ℤ[X])[X]) ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have hsub1 : n + 1 - (j + 1) = n - j := by omega
      have hsign : (-1 : ℤ[X]) ^ (n - (j + 1)) = - ((-1 : ℤ[X]) ^ (n - j)) := by
        have : n - j = (n - (j + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      have hexp : (n - (j + 1)) * (n - (j + 1) - 1) / 2 + n =
          (n - j) * (n - j - 1) / 2 + (j + 1) := by
        set m : ℕ := n - (j + 1)
        have hnj : n - j = m + 1 := by omega
        have hn_eq : n = m + (j + 1) := by omega
        rw [hnj, Nat.add_sub_cancel, tri_succ m]
        omega
      rw [hsub1, hsign, hexp, pow_add (X : ℤ[X]) ((n - j) * (n - j - 1) / 2) (j + 1)]
      simp only [qBinomPoly, map_add, map_mul, map_neg]
      ring
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    calc
      (∑ x ∈ Finset.range n,
          C (((-1 : ℤ[X]) ^ (n - x)) * ((X : ℤ[X]) ^ ((n - x) * (n - x - 1) / 2)) *
            qBinomPoly n x) * (X : (ℤ[X])[X]) ^ (x + 1)) +
          C (((-1 : ℤ[X]) ^ (n + 1 - (n + 1))) *
            ((X : ℤ[X]) ^ ((n + 1 - (n + 1)) * (n + 1 - (n + 1) - 1) / 2)) *
            qBinomPoly (n + 1) (n + 1)) * (X : (ℤ[X])[X]) ^ (n + 1) -
        ((∑ k ∈ Finset.range n,
            C (((-1 : ℤ[X]) ^ (n - (k + 1))) *
              ((X : ℤ[X]) ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2 + n)) *
              qBinomPoly n (k + 1)) * (X : (ℤ[X])[X]) ^ (k + 1)) +
          C (((-1 : ℤ[X]) ^ (n - 0)) * ((X : ℤ[X]) ^ ((n - 0) * (n - 0 - 1) / 2 + n)) *
            qBinomPoly n 0) * (X : (ℤ[X])[X]) ^ 0)
        = ((∑ x ∈ Finset.range n,
            C (((-1 : ℤ[X]) ^ (n - x)) * ((X : ℤ[X]) ^ ((n - x) * (n - x - 1) / 2)) *
              qBinomPoly n x) * (X : (ℤ[X])[X]) ^ (x + 1)) -
          (∑ k ∈ Finset.range n,
            C (((-1 : ℤ[X]) ^ (n - (k + 1))) *
              ((X : ℤ[X]) ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2 + n)) *
              qBinomPoly n (k + 1)) * (X : (ℤ[X])[X]) ^ (k + 1))) +
          C (((-1 : ℤ[X]) ^ (n + 1 - (n + 1))) *
            ((X : ℤ[X]) ^ ((n + 1 - (n + 1)) * (n + 1 - (n + 1) - 1) / 2)) *
            qBinomPoly (n + 1) (n + 1)) * (X : (ℤ[X])[X]) ^ (n + 1) +
          (- (C (((-1 : ℤ[X]) ^ (n - 0)) * ((X : ℤ[X]) ^ ((n - 0) * (n - 0 - 1) / 2 + n)) *
            qBinomPoly n 0) * (X : (ℤ[X])[X]) ^ 0)) := by ring
      _ = _ := by rw [hmid, hbot]

/-- Finite Jacobi Triple Product in `(ℤ[X])[X]`:
`(∏_{m=0}^{N-1} (1 - q^{m+1} Y)) (∏_{j=0}^{N-1} (Y - q^j)) =
  ∑_{k=0}^{2N} (-1)^{k + N} q^{triShift N k} [2N choose k]_q Y^k`. -/
theorem finite_jacobi_triple_prod (N : ℕ) :
    (∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]))) *
        (∏ j ∈ Finset.range N, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ j))) =
      ∑ k ∈ Finset.range (2 * N + 1),
        C (((-1 : ℤ[X]) ^ (k + N)) * ((X : ℤ[X]) ^ (triShift N k)) *
          qBinomPoly (2 * N) k) * (X : (ℤ[X])[X]) ^ k := by
  have hcauchy := congrArg
    (fun P : (ℤ[X])[X] ↦ P.comp (C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X])))
    (cauchy_qBinom_prod (2 * N))
  simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.sub_comp,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp] at hcauchy
  have hlhs :
      ∏ i ∈ Finset.range (2 * N),
          (C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ i)) =
        C (((-1 : ℤ[X]) ^ N) * ((X : ℤ[X]) ^ (N * N + N * (N - 1) / 2))) *
          ((∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]))) *
            (∏ j ∈ Finset.range N, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ j)))) := by
    rw [show 2 * N = N + N by ring, Finset.prod_range_add]
    have hfirst :
        ∏ i ∈ Finset.range N,
            (C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ i)) =
          C (((-1 : ℤ[X]) ^ N) * ((X : ℤ[X]) ^ (N * (N - 1) / 2))) *
            ∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X])) := by
      rw [← Finset.prod_range_reflect (fun i ↦
        C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ i)) N]
      have hfactor :
          ∀ m ∈ Finset.range N,
            C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (N - 1 - m)) =
              C (- ((X : ℤ[X]) ^ (N - 1 - m))) *
                (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X])) := by
        intro m hm
        have hmlt : m < N := Finset.mem_range.mp hm
        have hexp : (N - 1 - m) + (m + 1) = N := by omega
        calc
          C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (N - 1 - m))
              = C ((X : ℤ[X]) ^ (N - 1 - m) * (X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]) -
                  C ((X : ℤ[X]) ^ (N - 1 - m)) := by rw [← pow_add, hexp]
          _ = C (- ((X : ℤ[X]) ^ (N - 1 - m))) *
                (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X])) := by
              simp only [map_mul, map_neg]; ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_range_reflect (fun i ↦ C (- ((X : ℤ[X]) ^ i))) N]
      have hconst :
          ∏ x ∈ Finset.range N, (C (- ((X : ℤ[X]) ^ x)) : (ℤ[X])[X]) =
            C (∏ x ∈ Finset.range N, ((-1 : ℤ[X]) * (X : ℤ[X]) ^ x)) := by
        have hneg_eq : ∀ x : ℕ, (C (- ((X : ℤ[X]) ^ x)) : (ℤ[X])[X]) =
            C ((-1 : ℤ[X]) * (X : ℤ[X]) ^ x) := fun x ↦ congrArg C (by ring)
        simp_rw [hneg_eq, ← map_prod]
      rw [hconst, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum, sum_range_id_eq_tri]
    have hsecond :
        ∏ j ∈ Finset.range N,
            (C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (N + j))) =
          C ((X : ℤ[X]) ^ (N * N)) *
            ∏ j ∈ Finset.range N, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ j)) := by
      have hfactor :
          ∀ j ∈ Finset.range N,
            C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (N + j)) =
              C ((X : ℤ[X]) ^ N) * ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ j)) := by
        intro j _
        rw [pow_add (X : ℤ[X]) N j, map_mul]
        ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow, ← pow_mul]
    rw [hfirst, hsecond]
    rw [pow_add (X : ℤ[X]) (N * N) (N * (N - 1) / 2)]
    simp only [map_mul]
    ring
  have hrhs :
      ∑ k ∈ Finset.range (2 * N + 1),
          C (((-1 : ℤ[X]) ^ (2 * N - k)) * ((X : ℤ[X]) ^ ((2 * N - k) * (2 * N - k - 1) / 2)) *
            qBinomPoly (2 * N) k) *
            (C ((X : ℤ[X]) ^ N) * (X : (ℤ[X])[X])) ^ k =
        C (((-1 : ℤ[X]) ^ N) * ((X : ℤ[X]) ^ (N * N + N * (N - 1) / 2))) *
          ∑ k ∈ Finset.range (2 * N + 1),
            C (((-1 : ℤ[X]) ^ (k + N)) * ((X : ℤ[X]) ^ (triShift N k)) *
              qBinomPoly (2 * N) k) * (X : (ℤ[X])[X]) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, ← map_pow, ← pow_mul]
    have hexp := cauchy_shift_exp_eq hkle
    have hsign : (-1 : ℤ[X]) ^ (2 * N - k) = (-1 : ℤ[X]) ^ N * (-1 : ℤ[X]) ^ (k + N) := by
      have hparity : (-1 : ℤ[X]) ^ (2 * N - k) * (-1 : ℤ[X]) ^ (2 * k) =
          (-1 : ℤ[X]) ^ N * (-1 : ℤ[X]) ^ (k + N) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have h1 : (-1 : ℤ[X]) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [h1, mul_one] at hparity
      exact hparity
    calc
      C (((-1 : ℤ[X]) ^ (2 * N - k)) * ((X : ℤ[X]) ^ ((2 * N - k) * (2 * N - k - 1) / 2)) *
          qBinomPoly (2 * N) k) *
          (C ((X : ℤ[X]) ^ (N * k)) * (X : (ℤ[X])[X]) ^ k)
        = C (((-1 : ℤ[X]) ^ (2 * N - k)) *
            ((X : ℤ[X]) ^ ((2 * N - k) * (2 * N - k - 1) / 2 + N * k)) *
            qBinomPoly (2 * N) k) * (X : (ℤ[X])[X]) ^ k := by
            rw [pow_add]; simp only [map_mul]; ring
      _ = C (((-1 : ℤ[X]) ^ N) * ((X : ℤ[X]) ^ (N * N + N * (N - 1) / 2))) *
            (C (((-1 : ℤ[X]) ^ (k + N)) * ((X : ℤ[X]) ^ (triShift N k)) *
              qBinomPoly (2 * N) k) * (X : (ℤ[X])[X]) ^ k) := by
            have hC_split :
                (C (((-1 : ℤ[X]) ^ (2 * N - k)) *
                  ((X : ℤ[X]) ^ ((2 * N - k) * (2 * N - k - 1) / 2 + N * k)) *
                  qBinomPoly (2 * N) k) : (ℤ[X])[X]) =
                C (((-1 : ℤ[X]) ^ N) * ((X : ℤ[X]) ^ (N * N + N * (N - 1) / 2))) *
                  C (((-1 : ℤ[X]) ^ (k + N)) * ((X : ℤ[X]) ^ (triShift N k)) *
                    qBinomPoly (2 * N) k) := by
              rw [hexp, hsign, pow_add (X : ℤ[X]), ← map_mul]
              exact congrArg C (by ring)
            rw [hC_split, mul_assoc]
  rw [hlhs, hrhs] at hcauchy
  have hbase_nz : ((-1 : ℤ[X]) ^ N) * ((X : ℤ[X]) ^ (N * N + N * (N - 1) / 2)) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ Polynomial.X_ne_zero)
    rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [show t + t = 2 * t by ring, pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  have hC_nz : (C (((-1 : ℤ[X]) ^ N) *
      ((X : ℤ[X]) ^ (N * N + N * (N - 1) / 2))) : (ℤ[X])[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hbase_nz
  exact mul_left_cancel₀ hC_nz hcauchy

/-! ## Jacobi's triangular cube identity via formal differentiation at `Y = 1` -/

private lemma eval_one_prod_one_sub_X_pow (N : ℕ) :
    (∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]))).eval 1 =
      qFactorialPoly N := by
  induction N with
  | zero => simp [qFactorialPoly_zero]
  | succ N ih =>
    rw [Finset.prod_range_succ, eval_mul, ih, qFactorialPoly_succ]
    simp

private lemma eval_one_prod_X_sub_X_pow (M : ℕ) :
    (∏ j ∈ Finset.range M, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (j + 1)))).eval 1 =
      qFactorialPoly M := by
  induction M with
  | zero => simp [qFactorialPoly_zero]
  | succ M ih =>
    rw [Finset.prod_range_succ, eval_mul, ih, qFactorialPoly_succ]
    simp

private lemma deriv_eval_one_sum (s : Finset ℕ) (g : ℕ → ℤ[X]) :
    (Polynomial.derivative (∑ k ∈ s, C (g k) * (X : (ℤ[X])[X]) ^ k)).eval 1 =
      ∑ k ∈ s, (k : ℤ[X]) * g k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, eval_add, ih,
      Polynomial.derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow,
      mul_one, mul_comm]

/-- **Jacobi's Finite Triangular Cube Congruence in `ℤ[X]`**:
For every `N : ℕ`, `X^N` divides
`∏_{m = 1}^N (1 - X^m)^3 - ∑_{j = 0}^{N - 1} (-1)^j (2j + 1) X^{j(j + 1)/2}`. -/
theorem jacobi_cube_mod_X_pow (N : ℕ) :
    (X : ℤ[X]) ^ N ∣
      ((∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 3) -
        ∑ j ∈ Finset.range N,
          C (((-1 : ℤ) ^ j) * (2 * (j : ℤ) + 1)) * (X : ℤ[X]) ^ (j * (j + 1) / 2)) := by
  rcases N with _ | M
  · simp
  · set N : ℕ := M + 1
    have htriple := congrArg (fun P : (ℤ[X])[X] ↦ (Polynomial.derivative P).eval 1)
      (finite_jacobi_triple_prod N)
    have hlhs_peel :
        (∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]))) *
          (∏ j ∈ Finset.range N, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ j))) =
        ((X : (ℤ[X])[X]) - 1) *
          ((∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]))) *
            (∏ j ∈ Finset.range M, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (j + 1))))) := by
      rw [show N = M + 1 from rfl, Finset.prod_range_succ' (fun j ↦
        (X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ j)) M]
      simp only [pow_zero, map_one]
      ring
    rw [hlhs_peel] at htriple
    set G : (ℤ[X])[X] :=
      (∏ m ∈ Finset.range N, (1 - C ((X : ℤ[X]) ^ (m + 1)) * (X : (ℤ[X])[X]))) *
        (∏ j ∈ Finset.range M, ((X : (ℤ[X])[X]) - C ((X : ℤ[X]) ^ (j + 1))))
    have hderiv_lhs :
        (Polynomial.derivative (((X : (ℤ[X])[X]) - 1) * G)).eval 1 =
          qFactorialPoly N * qFactorialPoly M := by
      have hdstep :
          Polynomial.derivative (((X : (ℤ[X])[X]) - 1) * G) =
            G + ((X : (ℤ[X])[X]) - 1) * Polynomial.derivative G := by
        rw [Polynomial.derivative_mul]
        simp
      have hz : (((X : (ℤ[X])[X]) - 1) * Polynomial.derivative G).eval 1 = 0 := by simp
      rw [hdstep, eval_add, hz, add_zero]
      dsimp [G]
      rw [eval_mul, eval_one_prod_one_sub_X_pow N, eval_one_prod_X_sub_X_pow M]
    rw [hderiv_lhs, deriv_eval_one_sum] at htriple
    have hmul := congrArg (fun F : ℤ[X] ↦ (1 - (X : ℤ[X]) ^ N) * qFactorialPoly N * F) htriple
    have hcube :
        (1 - (X : ℤ[X]) ^ N) * qFactorialPoly N * (qFactorialPoly N * qFactorialPoly M) =
          ∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 3 := by
      have hsucc : qFactorialPoly N = qFactorialPoly M * (1 - (X : ℤ[X]) ^ N) :=
        qFactorialPoly_succ M
      have h3 : (1 - (X : ℤ[X]) ^ N) * qFactorialPoly N * (qFactorialPoly N * qFactorialPoly M) =
          (qFactorialPoly N) ^ 3 := by
        calc
          (1 - (X : ℤ[X]) ^ N) * qFactorialPoly N * (qFactorialPoly N * qFactorialPoly M)
              = qFactorialPoly N * qFactorialPoly N *
                  (qFactorialPoly M * (1 - (X : ℤ[X]) ^ N)) := by ring
          _ = (qFactorialPoly N) ^ 3 := by rw [← hsucc]; ring
      rw [h3]
      unfold qFactorialPoly
      rw [Finset.prod_pow]
    rw [hcube] at hmul
    set S_raw : ℤ[X] :=
      qFactorialPoly N *
        ∑ k ∈ Finset.range (2 * N + 1),
          (k : ℤ[X]) * (((-1 : ℤ[X]) ^ (k + N)) * ((X : ℤ[X]) ^ (triShift N k)) *
            qBinomPoly (2 * N) k)
    set T_jac : ℤ[X] :=
      ∑ j ∈ Finset.range N,
        C (((-1 : ℤ) ^ j) * (2 * (j : ℤ) + 1)) * (X : ℤ[X]) ^ (j * (j + 1) / 2)
    have hmul' : (∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 3) =
        (1 - (X : ℤ[X]) ^ N) * S_raw := by
      rw [hmul]; dsimp [S_raw]; ring
    have hS_mod : (X : ℤ[X]) ^ N ∣ (S_raw - T_jac) := by
      dsimp [S_raw]
      rw [Finset.mul_sum, Finset.sum_range_succ _ (2 * N)]
      rw [show 2 * N = N + N by ring, Finset.sum_range_add]
      rw [← Finset.sum_range_reflect (fun k ↦
        qFactorialPoly N * ((k : ℤ[X]) * (((-1 : ℤ[X]) ^ (k + N)) *
          ((X : ℤ[X]) ^ (triShift N k)) * qBinomPoly (N + N) k))) N]
      have htop_dvd :
          (X : ℤ[X]) ^ N ∣
            qFactorialPoly N * (((N + N : ℕ) : ℤ[X]) *
              (((-1 : ℤ[X]) ^ ((N + N) + N)) * ((X : ℤ[X]) ^ (triShift N (N + N))) *
                qBinomPoly (N + N) (N + N))) := by
        have htri_ge : N ≤ triShift N (N + N) := by
          unfold triShift
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : N ≤ N + N) h]
          rw [show N + N - N = N by omega]
          have : 2 * N ≤ 2 * (N * (N + 1) / 2) := by
            rw [two_mul_tri_add N]
            have hN1 : 1 ≤ N := by omega
            nlinarith
          omega
        have hdvdX : (X : ℤ[X]) ^ N ∣ (X : ℤ[X]) ^ (triShift N (N + N)) :=
          pow_dvd_pow (X : ℤ[X]) htri_ge
        rcases hdvdX with ⟨R, hR⟩
        refine ⟨qFactorialPoly N * (((N + N : ℕ) : ℤ[X]) *
          (((-1 : ℤ[X]) ^ ((N + N) + N)) * R * qBinomPoly (N + N) (N + N))), ?_⟩
        rw [hR]; ring
      have hpair_dvd :
          (X : ℤ[X]) ^ N ∣
            ((∑ j ∈ Finset.range N,
                qFactorialPoly N * (((N - 1 - j : ℕ) : ℤ[X]) *
                  (((-1 : ℤ[X]) ^ ((N - 1 - j) + N)) *
                    ((X : ℤ[X]) ^ (triShift N (N - 1 - j))) *
                    qBinomPoly (N + N) (N - 1 - j)))) +
              (∑ j ∈ Finset.range N,
                qFactorialPoly N * (((N + j : ℕ) : ℤ[X]) *
                  (((-1 : ℤ[X]) ^ ((N + j) + N)) *
                    ((X : ℤ[X]) ^ (triShift N (N + j))) *
                    qBinomPoly (N + N) (N + j)))) - T_jac) := by
        dsimp [T_jac]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        have hts1 : triShift N (N - 1 - j) = j * (j + 1) / 2 := by
          unfold triShift
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (N ≤ N - 1 - j))]
          have hsub1 : N - (N - 1 - j) = j + 1 := by omega
          rw [hsub1, Nat.add_sub_cancel, mul_comm]
        have hts2 : triShift N (N + j) = j * (j + 1) / 2 := by
          unfold triShift
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : N ≤ N + j) h]
          rw [show N + j - N = j by omega]
        have hsymm : qBinomPoly (N + N) (N - 1 - j) = qBinomPoly (2 * N) (N + (j + 1)) := by
          rw [show N + N = 2 * N by ring, ← qBinomPoly_symm (by omega : N - 1 - j ≤ 2 * N)]
          congr 1; omega
        have hsign1 : (-1 : ℤ[X]) ^ ((N - 1 - j) + N) = - ((-1 : ℤ[X]) ^ j) := by
          have hpar : (-1 : ℤ[X]) ^ ((N - 1 - j) + N) * (-1 : ℤ[X]) ^ (2 * j + 1) =
              (-1 : ℤ[X]) ^ j := by
            rw [← pow_add]
            have : ((N - 1 - j) + N) + (2 * j + 1) = 2 * N + j := by omega
            rw [this, pow_add, pow_mul]; norm_num
          have hodd1 : (-1 : ℤ[X]) ^ (2 * j + 1) = -1 := by
            rw [pow_add, pow_mul]; norm_num
          rw [hodd1] at hpar
          calc
            (-1 : ℤ[X]) ^ ((N - 1 - j) + N) =
                (-1 : ℤ[X]) ^ ((N - 1 - j) + N) * (-1) * (-1) := by ring
            _ = - ((-1 : ℤ[X]) ^ j) := by rw [hpar]; ring
        have hsign2 : (-1 : ℤ[X]) ^ ((N + j) + N) = (-1 : ℤ[X]) ^ j := by
          have : (N + j) + N = 2 * N + j := by omega
          rw [this, pow_add, pow_mul]; norm_num
        rw [hts1, hts2, hsymm, show N + N = 2 * N by ring, hsign1, hsign2]
        have hdvd_a := pow_dvd_qFactorialPoly_mul_central_qBinom (N := N) (j := j + 1) (by omega)
        have hdvd_b := pow_dvd_qFactorialPoly_mul_central_qBinom (N := N) (j := j) (by omega)
        have hge_a : N ≤ j * (j + 1) / 2 + (N - (j + 1) + 1) := by
          have h2 : 2 * N ≤ 2 * (j * (j + 1) / 2 + (N - (j + 1) + 1)) := by
            rw [Nat.mul_add 2 (j * (j + 1) / 2) (N - (j + 1) + 1), two_mul_tri_add j]
            have hsub : N - (j + 1) + 1 = N - j := by omega
            rw [hsub]
            have : 2 * j ≤ j * (j + 1) := by
              rcases j with _ | u
              · simp
              · nlinarith
            omega
          omega
        have hge_b : N ≤ j * (j + 1) / 2 + (N - j + 1) := by omega
        set Qa : ℤ[X] := qFactorialPoly N * qBinomPoly (2 * N) (N + (j + 1))
        set Qb : ℤ[X] := qFactorialPoly N * qBinomPoly (2 * N) (N + j)
        have hXa : (X : ℤ[X]) ^ N ∣ (X : ℤ[X]) ^ (j * (j + 1) / 2) * (Qa - 1) := by
          refine dvd_trans (pow_dvd_pow (X : ℤ[X]) hge_a) ?_
          rw [pow_add]
          exact mul_dvd_mul_left _ hdvd_a
        have hXb : (X : ℤ[X]) ^ N ∣ (X : ℤ[X]) ^ (j * (j + 1) / 2) * (Qb - 1) := by
          refine dvd_trans (pow_dvd_pow (X : ℤ[X]) hge_b) ?_
          rw [pow_add]
          exact mul_dvd_mul_left _ hdvd_b
        have hC_cast :
            (((N + j : ℕ) : ℤ[X]) - ((N - 1 - j : ℕ) : ℤ[X])) * (-1 : ℤ[X]) ^ j =
              C (((-1 : ℤ) ^ j) * (2 * (j : ℤ) + 1)) := by
          have h1 : ((N + j : ℕ) : ℤ[X]) = C ((N + j : ℕ) : ℤ) :=
            (Polynomial.C_eq_natCast (N + j)).symm
          have h2 : ((N - 1 - j : ℕ) : ℤ[X]) = C ((N - 1 - j : ℕ) : ℤ) :=
            (Polynomial.C_eq_natCast (N - 1 - j)).symm
          have h3 : (-1 : ℤ[X]) ^ j = C ((-1 : ℤ) ^ j) := by
            simp
          rw [h1, h2, h3, ← map_sub, ← map_mul]
          congr 1
          have hdiff : ((N + j : ℕ) : ℤ) - ((N - 1 - j : ℕ) : ℤ) = 2 * (j : ℤ) + 1 := by
            omega
          rw [hdiff]
          ring
        have hid :
            qFactorialPoly N * (((N - 1 - j : ℕ) : ℤ[X]) *
                (- (-1 : ℤ[X]) ^ j * (X : ℤ[X]) ^ (j * (j + 1) / 2) *
                  qBinomPoly (2 * N) (N + (j + 1)))) +
              qFactorialPoly N * (((N + j : ℕ) : ℤ[X]) *
                ((-1 : ℤ[X]) ^ j * (X : ℤ[X]) ^ (j * (j + 1) / 2) *
                  qBinomPoly (2 * N) (N + j))) -
              C (((-1 : ℤ) ^ j) * (2 * (j : ℤ) + 1)) * (X : ℤ[X]) ^ (j * (j + 1) / 2) =
            (((N + j : ℕ) : ℤ[X]) * (-1 : ℤ[X]) ^ j) *
                ((X : ℤ[X]) ^ (j * (j + 1) / 2) * (Qb - 1)) -
              (((N - 1 - j : ℕ) : ℤ[X]) * (-1 : ℤ[X]) ^ j) *
                ((X : ℤ[X]) ^ (j * (j + 1) / 2) * (Qa - 1)) := by
          rw [← hC_cast]
          dsimp [Qa, Qb]
          ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hXb _) (dvd_mul_of_dvd_right hXa _)
      have hsum_eq :
          (∑ x ∈ Finset.range N,
              qFactorialPoly N * (((N - 1 - x : ℕ) : ℤ[X]) *
                (((-1 : ℤ[X]) ^ ((N - 1 - x) + N)) *
                  ((X : ℤ[X]) ^ (triShift N (N - 1 - x))) *
                  qBinomPoly (N + N) (N - 1 - x))) +
            ∑ x ∈ Finset.range N,
              qFactorialPoly N * (((N + x : ℕ) : ℤ[X]) *
                (((-1 : ℤ[X]) ^ ((N + x) + N)) *
                  ((X : ℤ[X]) ^ (triShift N (N + x))) *
                  qBinomPoly (N + N) (N + x)))) +
            qFactorialPoly N * (((N + N : ℕ) : ℤ[X]) *
              (((-1 : ℤ[X]) ^ ((N + N) + N)) * ((X : ℤ[X]) ^ (triShift N (N + N))) *
                qBinomPoly (N + N) (N + N))) - T_jac =
          ((∑ x ∈ Finset.range N,
              qFactorialPoly N * (((N - 1 - x : ℕ) : ℤ[X]) *
                (((-1 : ℤ[X]) ^ ((N - 1 - x) + N)) *
                  ((X : ℤ[X]) ^ (triShift N (N - 1 - x))) *
                  qBinomPoly (N + N) (N - 1 - x))) +
            ∑ x ∈ Finset.range N,
              qFactorialPoly N * (((N + x : ℕ) : ℤ[X]) *
                (((-1 : ℤ[X]) ^ ((N + x) + N)) *
                  ((X : ℤ[X]) ^ (triShift N (N + x))) *
                  qBinomPoly (N + N) (N + x)))) - T_jac) +
            qFactorialPoly N * (((N + N : ℕ) : ℤ[X]) *
              (((-1 : ℤ[X]) ^ ((N + N) + N)) * ((X : ℤ[X]) ^ (triShift N (N + N))) *
                qBinomPoly (N + N) (N + N))) := by ring
      rw [hsum_eq]
      exact dvd_add hpair_dvd htop_dvd
    rw [hmul']
    have hfin : (1 - (X : ℤ[X]) ^ N) * S_raw - T_jac =
        (1 - (X : ℤ[X]) ^ N) * (S_raw - T_jac) - (X : ℤ[X]) ^ N * T_jac := by ring
    rw [hfin]
    exact dvd_sub (dvd_mul_of_dvd_right hS_mod _) (dvd_mul_right _ _)

/-! ## Ramanujan's `τ(n)` and the unconditional Odd-Square Parity Theorem -/

/-- Canonical finite `q`-product definition of Ramanujan's `τ(n)` (`Δ(q) = q ∏_{m ≥ 1} (1 - q^m)^{24}`). -/
noncomputable def ramanujanTau (n : ℕ) : ℤ :=
  ((X : ℤ[X]) * ∏ m ∈ Finset.Icc 1 n, (1 - (X : ℤ[X]) ^ m) ^ 24).coeff n

lemma coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommSemiring R] {P : R[X]} {M n : ℕ}
    (h : n < M) (hdvd : (X : R[X]) ^ M ∣ P) : P.coeff n = 0 := by
  rcases hdvd with ⟨Q, rfl⟩
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)

/-- Truncating `Δ(q) = q ∏_{m ≥ 1} (1 - q^m)^{24}` at any `N ≥ n` yields `ramanujanTau n`. -/
theorem ramanujanTau_eq_coeff_trunc {n N : ℕ} (hN : n ≤ N) :
    ((X : ℤ[X]) * ∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 24).coeff n =
      ramanujanTau n := by
  unfold ramanujanTau
  have hunion : Finset.Icc 1 N = Finset.Icc 1 n ∪ Finset.Icc (n + 1) N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hunion, Finset.prod_union hdisj]
  set P_low : ℤ[X] := ∏ m ∈ Finset.Icc 1 n, (1 - (X : ℤ[X]) ^ m) ^ 24
  set P_high : ℤ[X] := ∏ m ∈ Finset.Icc (n + 1) N, (1 - (X : ℤ[X]) ^ m) ^ 24
  have hpow24 : ∀ {M a : ℕ}, M ≤ a → (X : ℤ[X]) ^ M ∣ ((1 - (X : ℤ[X]) ^ a) ^ 24 - 1) := by
    intro M a hMa
    have hd1 : ((1 - (X : ℤ[X]) ^ a) - 1) ∣ ((1 - (X : ℤ[X]) ^ a) ^ 24 - 1 ^ 24) :=
      sub_dvd_pow_sub_pow (1 - (X : ℤ[X]) ^ a) 1 24
    simp only [one_pow, sub_sub_cancel_left, neg_dvd] at hd1
    exact dvd_trans (pow_dvd_pow (X : ℤ[X]) hMa) hd1
  have hprod24 : ∀ (s : Finset ℕ), (∀ a ∈ s, n + 1 ≤ a) →
      (X : ℤ[X]) ^ (n + 1) ∣ ((∏ a ∈ s, (1 - (X : ℤ[X]) ^ a) ^ 24) - 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := hpow24 (hs a (Finset.mem_insert_self a t))
      have h2 := ih (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
      set Pt : ℤ[X] := ∏ b ∈ t, (1 - (X : ℤ[X]) ^ b) ^ 24
      have hrel : (1 - (X : ℤ[X]) ^ a) ^ 24 * Pt - 1 =
          (1 - (X : ℤ[X]) ^ a) ^ 24 * (Pt - 1) + ((1 - (X : ℤ[X]) ^ a) ^ 24 - 1) := by ring
      rw [hrel]
      exact dvd_add (dvd_mul_of_dvd_right h2 _) h1
  have hhigh : (X : ℤ[X]) ^ (n + 1) ∣ (P_high - 1) :=
    hprod24 (Finset.Icc (n + 1) N) (fun a ha ↦ (Finset.mem_Icc.mp ha).1)
  have hdiff : (X : ℤ[X]) ^ (n + 1) ∣ ((X : ℤ[X]) * (P_low * P_high) - (X : ℤ[X]) * P_low) := by
    have : (X : ℤ[X]) * (P_low * P_high) - (X : ℤ[X]) * P_low =
        ((X : ℤ[X]) * P_low) * (P_high - 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hhigh _
  have hc0 := coeff_eq_zero_of_X_pow_dvd (Nat.lt_succ_self n) hdiff
  rw [coeff_sub] at hc0
  exact sub_eq_zero.mp hc0

theorem ramanujanTau_zero : ramanujanTau 0 = 0 := by
  simp [ramanujanTau]

theorem ramanujanTau_one : ramanujanTau 1 = 1 := by
  unfold ramanujanTau
  have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  rw [hIcc, Finset.prod_singleton, pow_one]
  have hdvd : (X : ℤ[X]) ^ 2 ∣
      ((X : ℤ[X]) * (1 - (X : ℤ[X])) ^ 24 - ((X : ℤ[X]) - C 24 * (X : ℤ[X]) ^ 2)) := by
    have h1 : (X : ℤ[X]) ∣ ((1 - (X : ℤ[X])) ^ 24 - 1) := by
      have hd := sub_dvd_pow_sub_pow (1 - (X : ℤ[X])) 1 24
      simpa using hd
    rcases h1 with ⟨Q, hQ⟩
    refine ⟨Q + C 24, ?_⟩
    calc
      (X : ℤ[X]) * (1 - (X : ℤ[X])) ^ 24 - ((X : ℤ[X]) - C 24 * (X : ℤ[X]) ^ 2)
          = (X : ℤ[X]) * ((1 - (X : ℤ[X])) ^ 24 - 1) + C 24 * (X : ℤ[X]) ^ 2 := by ring
      _ = (X : ℤ[X]) ^ 2 * (Q + C 24) := by rw [hQ]; ring
  have hc0 := coeff_eq_zero_of_X_pow_dvd (by omega : 1 < 2) hdvd
  rw [coeff_sub, coeff_sub, coeff_X_one, coeff_C_mul, coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, sub_zero] at hc0
  exact sub_eq_zero.mp hc0

/-! ## Frobenius characteristic-two reduction and `Odd (ramanujanTau n) ↔ IsOddSquare n` -/

private lemma zmod_two_poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  have hcast : (2 : (ZMod 2)[X]) = ((2 : ℕ) : (ZMod 2)[X]) := rfl
  rw [hcast, ← Polynomial.C_eq_natCast]
  have hz : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [hz, map_zero]

private lemma zmod_two_poly_neg_eq_self (Q : (ZMod 2)[X]) : -Q = Q := by
  calc
    -Q = -Q + 2 * Q := by rw [zmod_two_poly_two_eq_zero, zero_mul, add_zero]
    _ = Q := by ring

private lemma zmod_two_one_sub_sq (Q : (ZMod 2)[X]) : (1 - Q) ^ 2 = 1 - Q ^ 2 := by
  calc
    (1 - Q) ^ 2 = 1 - 2 * Q + Q ^ 2 := by ring
    _ = 1 + Q ^ 2 := by rw [zmod_two_poly_two_eq_zero, zero_mul, sub_zero]
    _ = 1 - (- (Q ^ 2)) := by ring
    _ = 1 - Q ^ 2 := by rw [zmod_two_poly_neg_eq_self]

private lemma zmod_two_one_sub_pow_twentyFour (Q : (ZMod 2)[X]) :
    (1 - Q) ^ 24 = (1 - Q ^ 8) ^ 3 := by
  have h4 : (1 - Q) ^ 4 = 1 - Q ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, zmod_two_one_sub_sq,
      zmod_two_one_sub_sq, ← pow_mul]
  have h8 : (1 - Q) ^ 8 = 1 - Q ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, h4, zmod_two_one_sub_sq, ← pow_mul]
  rw [show (24 : ℕ) = 8 * 3 from rfl, pow_mul, h8]

private lemma coeff_sum_X_pow_zmod_two (N n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range N, ((X : (ZMod 2)[X]) ^ (f j))).coeff n =
      ∑ j ∈ Finset.range N, (if n = f j then (1 : ZMod 2) else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, coeff_add, ih, coeff_X_pow]

private lemma int_odd_iff_cast_zmod_two_eq_one (z : ℤ) :
    Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  · intro hz
    rcases Int.even_or_odd z with ⟨t, rfl⟩ | hodd
    · exfalso
      have h0 : ((t + t : ℤ) : ZMod 2) = 0 := by
        have : (t + t : ℤ) = 2 * t := by ring
        rw [this]
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [h0] at hz
      exact zero_ne_one hz
    · exact hodd

/-- **Unconditional Odd-Square Parity Theorem for Ramanujan's `τ(n)`**
(`Proposition 6` of Angdinata, Chen, Ono et al., `arXiv:2603.29970v3`, and Xiong,
`arXiv:2311.12073v4`, proved purely algebraically on canonical `ramanujanTau`):
`ramanujanTau n` is odd if and only if `n = (2k + 1)^2` for some `k : ℕ`. -/
theorem odd_ramanujanTau_iff_exists_odd_sq (n : ℕ) :
    Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2 := by
  rw [int_odd_iff_cast_zmod_two_eq_one]
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  set N : ℕ := n + 1
  have htrunc := ramanujanTau_eq_coeff_trunc (n := n) (N := N) (by omega)
  have hcast_tau :
      (ramanujanTau n : ZMod 2) =
        (((X : (ZMod 2)[X]) *
          ∏ m ∈ Finset.Icc 1 N, (1 - (X : (ZMod 2)[X]) ^ m) ^ 24).coeff n) := by
    rw [← htrunc]
    have hmap :
        (((X : ℤ[X]) * ∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 24).map φ).coeff n =
          φ (((X : ℤ[X]) * ∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 24).coeff n) :=
      Polynomial.coeff_map φ n
    simpa [φ, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] using hmap.symm
  rw [hcast_tau]
  set Y8 : (ZMod 2)[X] := (X : (ZMod 2)[X]) ^ 8
  have hY8_eq : Y8 = (X : (ZMod 2)[X]) ^ 8 := rfl
  have hprod_frob :
      ∏ m ∈ Finset.Icc 1 N, (1 - (X : (ZMod 2)[X]) ^ m) ^ 24 =
        (∏ m ∈ Finset.Icc 1 N, (1 - (X : (ZMod 2)[X]) ^ m) ^ 3).comp Y8 := by
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [zmod_two_one_sub_pow_twentyFour ((X : (ZMod 2)[X]) ^ m)]
    simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    rw [hY8_eq, ← pow_mul, ← pow_mul, mul_comm m 8]
  rw [hprod_frob]
  rcases jacobi_cube_mod_X_pow N with ⟨Q, hQ⟩
  have hQ_map := congrArg (fun P : ℤ[X] ↦ (P.map φ).comp Y8) hQ
  set P_cube : (ZMod 2)[X] :=
    (∏ m ∈ Finset.Icc 1 N, (1 - (X : (ZMod 2)[X]) ^ m) ^ 3).comp Y8
  have hlhs_map :
      (((∏ m ∈ Finset.Icc 1 N, (1 - (X : ℤ[X]) ^ m) ^ 3) -
          ∑ j ∈ Finset.range N,
            C (((-1 : ℤ) ^ j) * (2 * (j : ℤ) + 1)) * (X : ℤ[X]) ^ (j * (j + 1) / 2)).map φ).comp Y8 =
      P_cube - ∑ j ∈ Finset.range N, ((X : (ZMod 2)[X]) ^ (8 * (j * (j + 1) / 2))) := by
    dsimp [P_cube]
    simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
      Polynomial.sub_comp, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hodd_c : φ (((-1 : ℤ) ^ j) * (2 * (j : ℤ) + 1)) = 1 := by
      have h1 : (φ (-1) : ZMod 2) = 1 := rfl
      have h2 : φ (2 * (j : ℤ) + 1) = 1 := by
        simp only [φ, eq_intCast]
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rw [map_mul, map_pow, h1, one_pow, h2, one_mul]
    rw [hodd_c, map_one, one_mul, hY8_eq, ← pow_mul]
  set Q_comp : (ZMod 2)[X] := (Q.map φ).comp Y8
  have hrhs_map :
      (((X : ℤ[X]) ^ N * Q).map φ).comp Y8 = ((X : (ZMod 2)[X]) ^ (8 * N)) * Q_comp := by
    dsimp [Q_comp]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hY8_eq, ← pow_mul]
  rw [hlhs_map, hrhs_map] at hQ_map
  have hsum_sq :
      (X : (ZMod 2)[X]) *
          (∑ j ∈ Finset.range N, ((X : (ZMod 2)[X]) ^ (8 * (j * (j + 1) / 2)))) =
        ∑ j ∈ Finset.range N, ((X : (ZMod 2)[X]) ^ ((2 * j + 1) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp8 : 1 + 8 * (j * (j + 1) / 2) = (2 * j + 1) ^ 2 := by
      have := two_mul_tri_add j
      have h4 : 8 * (j * (j + 1) / 2) = 4 * (2 * (j * (j + 1) / 2)) := by ring
      rw [h4, this]
      ring
    rw [← hexp8, pow_add, pow_one]
  set S_odd : (ZMod 2)[X] := ∑ j ∈ Finset.range N, ((X : (ZMod 2)[X]) ^ ((2 * j + 1) ^ 2))
  have hmulX :
      (X : (ZMod 2)[X]) * P_cube - S_odd = ((X : (ZMod 2)[X]) ^ (8 * N + 1)) * Q_comp := by
    rw [← hsum_sq, ← mul_sub, hQ_map, ← mul_assoc, ← pow_succ']
  have hdvd_diff :
      (X : (ZMod 2)[X]) ^ (8 * N + 1) ∣ ((X : (ZMod 2)[X]) * P_cube - S_odd) :=
    ⟨Q_comp, hmulX⟩
  have hc_zero := coeff_eq_zero_of_X_pow_dvd (by dsimp [N]; omega : n < 8 * N + 1) hdvd_diff
  rw [coeff_sub] at hc_zero
  have hc_eq : ((X : (ZMod 2)[X]) * P_cube).coeff n = S_odd.coeff n :=
    sub_eq_zero.mp hc_zero
  change ((X : (ZMod 2)[X]) * P_cube).coeff n = 1 ↔ _
  rw [hc_eq]
  dsimp [S_odd]
  rw [coeff_sum_X_pow_zmod_two]
  constructor
  · intro hsum1
    by_contra hno
    have hall0 :
        ∑ j ∈ Finset.range N, (if n = (2 * j + 1) ^ 2 then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨j, h⟩ hno
    rw [hall0] at hsum1
    exact zero_ne_one hsum1
  · rintro ⟨k, hk⟩
    have hkN : k ∈ Finset.range N := by
      rw [Finset.mem_range]
      dsimp [N]
      nlinarith
    rw [Finset.sum_eq_single k]
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
    · intro j _ hjk
      refine ite_eq_right_iff.mpr fun hnj ↦ ?_
      exfalso
      apply hjk
      have heq : (2 * j + 1) ^ 2 = (2 * k + 1) ^ 2 := hnj.symm.trans hk
      nlinarith
    · intro hknot
      exact absurd hkN hknot

end TruthMines.RamanujanTauPrimeValuesAndAbcBounds
