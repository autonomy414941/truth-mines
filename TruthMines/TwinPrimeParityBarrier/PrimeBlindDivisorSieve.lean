module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.TwinPrimeParityBarrier.Defs

/-!
# Prime-Blind Sampled Divisor Sieve Weights, Exact Prime Erasure, and Unconditional CRT Evaluation

To rule out prime-peeking existential degeneracies (where a weight `A : ℕ → ℝ` could be chosen
post-hoc to concentrate on translates already known to contain two primes), multidimensional
sieve weights must be fixed *before* observing prime locations as linear combinations of coordinate
divisibility indicators `∀ i : Fin k, d i ∣ (n + h i)` supported on divisor scales `d i ≤ R < N`
coprime to a presieving wheel `W`.

This module proves three unconditional foundational theorems for prime-blind divisor-summed sieve
weights on the canonical wheel progression `wheelWindow W b₀ N = [N, 2N) ∩ (b₀ mod W)`:

1. **Exact Prime-Shift Erasure (`tupleDivisorSum_eq_erasedDivisorSum_of_prime`)**:
   Whenever `d i₀ ≤ R < n + h i₀` for all `d ∈ 𝒟` and `n + h i₀` is prime, the only surviving
   divisor at coordinate `i₀` is `d i₀ = 1`, so `tupleDivisorSum` collapses identically to the
   `(k - 1)`-coordinate marginal `erasedDivisorSum` on `erasedSupport i₀ 𝒟` without inspecting
   primality of `n + h i₀`.
2. **Unconditional Ordinary CRT Progression Evaluation
   (`abs_wheelWindow_dvd_card_sub_main_le_one`,
    `abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le`)**:
   Without assuming pairwise coprimality across coordinates `m i` and `m j`, proves that on
   `wheelWindow W b₀ N` every tuple divisibility condition `∀ i, m i ∣ (n + h i)` (`gcd(W, m i) = 1`)
   either vanishes identically (`crtResidues = ∅`) or defines a unique residue class modulo
   `W * tupleLcm m`, yielding the exact prime-free bilinear main term `N * ordinaryBilinearForm`
   with remainder bounded unconditionally by `(∑ |λ₁|) * (∑ |λ₂|)`.
3. **Erased Prime-Shift Discrepancy Decomposition
   (`abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le`)**:
   Expresses prime-weighted divisor correlations on `wheelWindow W b₀ N` in terms of the prime-free
   erased variational form `primeErasedBilinearForm` plus explicit arithmetic-progression
   discrepancies `primeSliceDiscrepancy`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Arithmetic Progression Counting on `[A, A + N)` within Error `≤ 1` -/

/-- Integers `n ∈ [A, A + N)` congruent to `r` modulo `M`. -/
def apWindow (M r A N : ℕ) : Finset ℕ :=
  (Finset.Ico A (A + N)).filter (fun n => n % M = r % M)

/-- Canonical wheel window `{n ∈ [N, 2N) | n ≡ b₀ (mod W)}` (`N + N = 2N`). -/
def wheelWindow (W b₀ N : ℕ) : Finset ℕ :=
  apWindow W b₀ N N

private lemma card_range_filter_mod_bounds {M r₀ N : ℕ} (hM : 1 ≤ M) (hr₀ : r₀ < M) :
    N / M ≤ ((Finset.range N).filter (fun k => k % M = r₀)).card ∧
    ((Finset.range N).filter (fun k => k % M = r₀)).card ≤ N / M + 1 := by
  have hM0 : 0 < M := hM
  have hinj : Function.Injective (fun q : ℕ => M * q + r₀) := by
    intro q₁ q₂ hq
    dsimp at hq
    exact Nat.eq_of_mul_eq_mul_left hM0 (Nat.add_right_cancel hq)
  by_cases hlt : r₀ < N % M
  · have heq : (Finset.range N).filter (fun k => k % M = r₀) =
        (Finset.range (N / M + 1)).image (fun q => M * q + r₀) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hkN, hkr⟩
        refine ⟨k / M, ?_, ?_⟩
        · have hdiv_le : k / M ≤ N / M := Nat.div_le_div_right (le_of_lt hkN)
          omega
        · have hdiv := Nat.div_add_mod k M
          omega
      · rintro ⟨q, hq, rfl⟩
        have hq_le : q ≤ N / M := by omega
        have hmul : M * q ≤ M * (N / M) := Nat.mul_le_mul_left M hq_le
        have hdivN := Nat.div_add_mod N M
        refine ⟨by omega, ?_⟩
        rw [Nat.add_comm (M * q) r₀, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀]
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  · have hge_mod : N % M ≤ r₀ := by omega
    have heq : (Finset.range N).filter (fun k => k % M = r₀) =
        (Finset.range (N / M)).image (fun q => M * q + r₀) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hkN, hkr⟩
        refine ⟨k / M, ?_, ?_⟩
        · have hdiv_le : k / M ≤ N / M := Nat.div_le_div_right (le_of_lt hkN)
          have hne_div : k / M ≠ N / M := by
            intro heq_div
            have hdiv := Nat.div_add_mod k M
            have hdivN := Nat.div_add_mod N M
            rw [heq_div, hkr] at hdiv
            omega
          omega
        · have hdiv := Nat.div_add_mod k M
          omega
      · rintro ⟨q, hq, rfl⟩
        have hq1 : q + 1 ≤ N / M := by omega
        have hmul : M * (q + 1) ≤ M * (N / M) := Nat.mul_le_mul_left M hq1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have hdivN := Nat.div_add_mod N M
        refine ⟨by omega, ?_⟩
        rw [Nat.add_comm (M * q) r₀, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀]
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega

/-- Every interval `[A, A + N)` of length `N` contains `N / M` or `N / M + 1` elements of any
residue class modulo `M ≥ 1`, hence differs from `(N : ℝ) / M` by at most `1`. -/
theorem abs_apWindow_card_sub_div_le_one {M : ℕ} (hM : 1 ≤ M) (r A N : ℕ) :
    |((apWindow M r A N).card : ℝ) - (N : ℝ) / (M : ℝ)| ≤ 1 := by
  let r₀ : ℕ := (r % M + (M - A % M)) % M
  have hr₀_lt : r₀ < M := Nat.mod_lt _ hM
  have hbij : apWindow M r A N =
      ((Finset.range N).filter (fun k => k % M = r₀)).image (fun k => A + k) := by
    ext n
    simp only [apWindow, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hAn, hnN⟩, hmod⟩
      refine ⟨n - A, ⟨by omega, ?_⟩, by omega⟩
      have hn_eq : A + (n - A) = n := by omega
      have hA_mod : A % M < M := Nat.mod_lt A hM
      have hsumM : (A + (M - A % M)) % M = 0 := by
        have hdivA := Nat.div_add_mod A M
        have hrew : A + (M - A % M) = M * (A / M) + M := by omega
        rw [hrew, ← Nat.mul_succ, Nat.mul_mod_right]
      have h1 : ((A + (n - A)) + (M - A % M)) % M = r₀ := by
        dsimp [r₀]
        rw [hn_eq, Nat.add_mod n, hmod, Nat.add_mod_mod]
      have h2 : ((A + (n - A)) + (M - A % M)) % M = (n - A) % M := by
        have hassoc : (A + (n - A)) + (M - A % M) = (A + (M - A % M)) + (n - A) := by omega
        rw [hassoc, Nat.add_mod, hsumM, zero_add, Nat.mod_mod]
      have hnm : n - A < N := by omega
      have _ := hnm
      rw [← h2, h1]
    · rintro ⟨k, ⟨hkN, hkmod⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hA_mod : A % M < M := Nat.mod_lt A hM
      have hr_mod : r % M < M := Nat.mod_lt r hM
      rw [Nat.add_mod A k M, hkmod]
      dsimp [r₀]
      rw [Nat.add_mod_mod]
      have hassoc : A % M + (r % M + (M - A % M)) = M + r % M := by omega
      rw [hassoc, Nat.add_mod_left, Nat.mod_eq_of_lt hr_mod]
  rw [hbij, Finset.card_image_of_injective _ (add_right_injective A)]
  rcases card_range_filter_mod_bounds hM hr₀_lt with ⟨hlo, hhi⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdivN := Nat.div_add_mod N M
  have hmod_lt : N % M < M := Nat.mod_lt N hM
  have hdiv_cast : (M : ℝ) * ((N / M : ℕ) : ℝ) + ((N % M : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast hdivN
  have hmod_cast_lt : ((N % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hmod_lt
  have hmod_nn : (0 : ℝ) ≤ ((N % M : ℕ) : ℝ) := Nat.cast_nonneg _
  have hu_le_v : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    linarith
  have hv_lt_u1 : (N : ℝ) / (M : ℝ) < ((N / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hM_pos]
    linarith
  have hc_lo : ((N / M : ℕ) : ℝ) ≤ (((Finset.range N).filter (fun k => k % M = r₀)).card : ℝ) := by
    exact_mod_cast hlo
  have hc_hi : (((Finset.range N).filter (fun k => k % M = r₀)).card : ℝ) ≤
      ((N / M : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 2: Tuple LCM, CRT Compatibility without Pairwise Coprimality, and Exact Prime Erasure -/

/-- Least common multiple across a list of natural numbers. -/
def listLcm : List ℕ → ℕ
  | [] => 1
  | x :: xs => Nat.lcm x (listLcm xs)

private lemma dvd_listLcm_of_mem : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ∣ listLcm L
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.dvd_lcm_left x (listLcm ys)
    · exact dvd_trans (dvd_listLcm_of_mem hmem) (Nat.dvd_lcm_right y (listLcm ys))

private lemma listLcm_dvd : ∀ {L : List ℕ} {q : ℕ}, (∀ x ∈ L, x ∣ q) → listLcm L ∣ q
  | [], _, _ => one_dvd _
  | y :: _ys, _q, h =>
    Nat.lcm_dvd (h y List.mem_cons_self)
      (listLcm_dvd fun x hx => h x (List.mem_cons_of_mem y hx))

private lemma listLcm_pos : ∀ {L : List ℕ}, (∀ x ∈ L, 1 ≤ x) → 1 ≤ listLcm L
  | [], _ => le_refl 1
  | y :: ys, h => by
    have hy : y ≠ 0 := by have := h y List.mem_cons_self; omega
    have hys : listLcm ys ≠ 0 := by
      have := listLcm_pos fun x hx => h x (List.mem_cons_of_mem y hx)
      omega
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hy hys)

private lemma coprime_lcm_right {W a b : ℕ} (ha : Nat.Coprime W a) (hb : Nat.Coprime W b) :
    Nat.Coprime W (Nat.lcm a b) :=
  (ha.mul_right hb).coprime_dvd_right (Nat.lcm_dvd_mul a b)

private lemma coprime_listLcm (W : ℕ) :
    ∀ {L : List ℕ}, (∀ x ∈ L, Nat.Coprime W x) → Nat.Coprime W (listLcm L)
  | [], _ => Nat.coprime_one_right W
  | y :: _ys, h =>
    coprime_lcm_right (h y List.mem_cons_self)
      (coprime_listLcm W fun x hx => h x (List.mem_cons_of_mem y hx))

/-- Combined least common multiple `lcm_{i : Fin k} (m i)` of a `k`-coordinate modulus tuple. -/
def tupleLcm {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  listLcm (List.ofFn m)

lemma dvd_tupleLcm {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : m i ∣ tupleLcm m :=
  dvd_listLcm_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)

lemma tupleLcm_dvd {k : ℕ} (m : Fin k → ℕ) {q : ℕ} (h : ∀ i : Fin k, m i ∣ q) :
    tupleLcm m ∣ q :=
  listLcm_dvd fun _ hx => by
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact h i

private lemma prime_dvd_listLcm {p : ℕ} (hp : Nat.Prime p) :
    ∀ {L : List ℕ}, p ∣ listLcm L → ∃ x ∈ L, p ∣ x
  | [], h => absurd h hp.not_dvd_one
  | y :: ys, h => by
    rcases hp.dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul y (listLcm ys))) with hy | hys
    · exact ⟨y, List.mem_cons_self, hy⟩
    · rcases prime_dvd_listLcm hp hys with ⟨x, hx, hpx⟩
      exact ⟨x, List.mem_cons_of_mem y hx, hpx⟩

lemma prime_dvd_tupleLcm {k p : ℕ} (hp : Nat.Prime p) (m : Fin k → ℕ)
    (h : p ∣ tupleLcm m) : ∃ i : Fin k, p ∣ m i := by
  rcases prime_dvd_listLcm hp h with ⟨x, hx, hpx⟩
  rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
  exact ⟨i, hpx⟩

lemma tupleLcm_pos {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) : 1 ≤ tupleLcm m :=
  listLcm_pos fun _ hx => by
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact hm i

lemma coprime_tupleLcm {k : ℕ} (W : ℕ) (m : Fin k → ℕ)
    (hc : ∀ i : Fin k, Nat.Coprime W (m i)) : Nat.Coprime W (tupleLcm m) :=
  coprime_listLcm W fun _ hx => by
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact hc i

/-- Prime-blind multidimensional divisor-summed sieve weight
`A(𝒟, λ; n) = ∑_{d ∈ 𝒟, ∀ i, d i ∣ n + h i} λ(d)`. -/
def tupleDivisorSum {k : ℕ} (h : Fin k → ℕ) (𝒟 : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ 𝒟, if (∀ i : Fin k, d i ∣ (n + h i)) then lam d else 0

/-- Support subset of divisor tuples whose `i₀`-th coordinate is `1` (prime-erased face). -/
def erasedSupport {k : ℕ} (i₀ : Fin k) (𝒟 : Finset (Fin k → ℕ)) : Finset (Fin k → ℕ) :=
  𝒟.filter (fun d => d i₀ = 1)

/-- `(k - 1)`-coordinate erased divisor sum at site `i₀`, inspecting ONLY coordinates `i ≠ i₀`. -/
def erasedDivisorSum {k : ℕ} (h : Fin k → ℕ) (i₀ : Fin k) (𝒟 : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ erasedSupport i₀ 𝒟, if (∀ i : Fin k, i ≠ i₀ → d i ∣ (n + h i)) then lam d else 0

/-- **Exact Prime-Shift Erasure Identity**:
If `d i₀ ≤ R` for all `d ∈ 𝒟` and `n + h i₀ > R` is prime, then `d i₀ ∣ (n + h i₀)` forces
`d i₀ = 1`, so `tupleDivisorSum` collapses identically to `erasedDivisorSum` (which never inspects
`n + h i₀`). -/
theorem tupleDivisorSum_eq_erasedDivisorSum_of_prime {k : ℕ} (h : Fin k → ℕ) (i₀ : Fin k)
    (𝒟 : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) {R n : ℕ}
    (hR : ∀ d ∈ 𝒟, d i₀ ≤ R) (hgt : R < n + h i₀) (hp : Nat.Prime (n + h i₀)) :
    tupleDivisorSum h 𝒟 lam n = erasedDivisorSum h i₀ 𝒟 lam n := by
  unfold tupleDivisorSum erasedDivisorSum erasedSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases hd1 : d i₀ = 1
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true hd1))]
    by_cases hother : ∀ i : Fin k, i ≠ i₀ → d i ∣ (n + h i)
    · have hall : ∀ i : Fin k, d i ∣ (n + h i) := fun i => by
        by_cases hi : i = i₀
        · subst hi; rw [hd1]; exact one_dvd _
        · exact hother i hi
      rw [(ite_eq_left_of_eq_true _ _ (eq_true hall)), (ite_eq_left_of_eq_true _ _ (eq_true hother))]
    · have hnall : ¬ (∀ i : Fin k, d i ∣ (n + h i)) := fun hall =>
        hother (fun i _ => hall i)
      rw [(ite_eq_right_of_eq_false _ _ (eq_false hnall)), (ite_eq_right_of_eq_false _ _ (eq_false hother))]
  · rw [(ite_eq_right_of_eq_false _ _ (eq_false hd1))]
    have hnall : ¬ (∀ i : Fin k, d i ∣ (n + h i)) := by
      intro hall
      rcases (Nat.dvd_prime hp).mp (hall i₀) with h1 | heq
      · exact hd1 h1
      · have := hR d hd
        omega
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnall))]

/-! ### Part 3: Unconditional CRT Ordinary Bilinear Form & Prime-Side Discrepancy Identity -/

/-- Compatible CRT residue classes `r < W * tupleLcm m` satisfying `r ≡ b₀ (mod W)` and
`∀ i, m i ∣ (r + h i)`. -/
def crtResidues {k : ℕ} (W b₀ : ℕ) (h m : Fin k → ℕ) : Finset ℕ :=
  (Finset.range (W * tupleLcm m)).filter
    (fun r => r % W = b₀ % W ∧ ∀ i : Fin k, m i ∣ (r + h i))

/-- Without assuming pairwise coprimality across `m i`, whenever each `m i` is coprime to `W`,
there is **at most one** compatible CRT residue class modulo `W * tupleLcm m`. -/
lemma card_crtResidues_le_one {k : ℕ} (W b₀ : ℕ) (h m : Fin k → ℕ)
    (hcop : ∀ i : Fin k, Nat.Coprime W (m i)) :
    (crtResidues W b₀ h m).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
  simp only [crtResidues, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
  have hWL_cop : Nat.Coprime W (tupleLcm m) := coprime_tupleLcm W m hcop
  suffices hsym : ∀ a b : ℕ, a ≤ b → a < W * tupleLcm m → b < W * tupleLcm m →
      a % W = b₀ % W → b % W = b₀ % W →
      (∀ i, m i ∣ (a + h i)) → (∀ i, m i ∣ (b + h i)) → a = b by
    rcases le_total r₁ r₂ with hle | hle
    · exact hsym r₁ r₂ hle hr₁.1 hr₂.1 hr₁.2.1 hr₂.2.1 hr₁.2.2 hr₂.2.2
    · exact (hsym r₂ r₁ hle hr₂.1 hr₁.1 hr₂.2.1 hr₁.2.1 hr₂.2.2 hr₁.2.2).symm
  intro a b hab _ hb_lt haW hbW hadvd hbdvd
  have hWdvd : W ∣ (b - a) := by
    have hda := Nat.div_add_mod a W
    have hdb := Nat.div_add_mod b W
    have hq_le : a / W ≤ b / W := Nat.div_le_div_right hab
    refine ⟨b / W - a / W, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hLdvd : tupleLcm m ∣ (b - a) := by
    refine tupleLcm_dvd m fun i => ?_
    have hsub : (b + h i) - (a + h i) = b - a := by omega
    rw [← hsub]
    exact Nat.dvd_sub (hbdvd i) (hadvd i)
  have hmul_dvd : W * tupleLcm m ∣ (b - a) := hWL_cop.mul_dvd_of_dvd_of_dvd hWdvd hLdvd
  have hdiff_lt : b - a < W * tupleLcm m := by omega
  have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hmul_dvd hdiff_lt
  omega

/-- Prime-free arithmetic CRT density of `∀ i, m i ∣ (n + h i)` inside `n ≡ b₀ (mod W)`. -/
noncomputable def ordinaryCrtDensity {k : ℕ} (W b₀ : ℕ) (h m : Fin k → ℕ) : ℝ :=
  if (crtResidues W b₀ h m).Nonempty then 1 / ((W * tupleLcm m : ℕ) : ℝ) else 0

lemma wheelWindow_filter_dvd_eq_empty_of_not_nonempty {k : ℕ} {W : ℕ} (hW : 1 ≤ W)
    (b₀ N : ℕ) (h m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i)
    (hemp : ¬ (crtResidues W b₀ h m).Nonempty) :
    (wheelWindow W b₀ N).filter (fun n => ∀ i : Fin k, m i ∣ (n + h i)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  simp only [wheelWindow, apWindow, Finset.mem_filter] at hn
  let M := W * tupleLcm m
  have hM : 1 ≤ M := Nat.mul_pos hW (tupleLcm_pos m hm)
  let r := n % M
  have hr_mem : r ∈ crtResidues W b₀ h m := by
    simp only [crtResidues, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt n hM, ?_, fun i => ?_⟩
    · rw [Nat.mod_mod_of_dvd n (dvd_mul_right W (tupleLcm m))]
      exact hn.1.2
    · have hmiM : m i ∣ M := dvd_trans (dvd_tupleLcm m i) (dvd_mul_left (tupleLcm m) W)
      have hsplit : M * (n / M) + (r + h i) = n + h i := by
        dsimp [r]
        have := Nat.div_add_mod n M
        omega
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiM (n / M))).mp (hsplit ▸ hn.2 i)
  exact hemp ⟨r, hr_mem⟩

lemma wheelWindow_filter_dvd_eq_apWindow_of_mem {k : ℕ} {W : ℕ} (hW : 1 ≤ W)
    (b₀ N : ℕ) (h m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i)
    (hcop : ∀ i : Fin k, Nat.Coprime W (m i))
    {r₀ : ℕ} (hr₀ : r₀ ∈ crtResidues W b₀ h m) :
    (wheelWindow W b₀ N).filter (fun n => ∀ i : Fin k, m i ∣ (n + h i)) =
      apWindow (W * tupleLcm m) r₀ N N := by
  have hcard1 := card_crtResidues_le_one W b₀ h m hcop
  let M := W * tupleLcm m
  have hM : 1 ≤ M := Nat.mul_pos hW (tupleLcm_pos m hm)
  have hr₀_prop := Finset.mem_filter.mp hr₀
  have hr₀_lt : r₀ < M := Finset.mem_range.mp hr₀_prop.1
  ext n
  simp only [wheelWindow, apWindow, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hnIco, hnW⟩, hndvd⟩
    refine ⟨hnIco, ?_⟩
    let r := n % M
    have hr_mem : r ∈ crtResidues W b₀ h m := by
      simp only [crtResidues, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt n hM, ?_, fun i => ?_⟩
      · rw [Nat.mod_mod_of_dvd n (dvd_mul_right W (tupleLcm m))]
        exact hnW
      · have hmiM : m i ∣ M := dvd_trans (dvd_tupleLcm m i) (dvd_mul_left (tupleLcm m) W)
        have hsplit : M * (n / M) + (r + h i) = n + h i := by
          dsimp [r]
          have := Nat.div_add_mod n M
          omega
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiM (n / M))).mp (hsplit ▸ hndvd i)
    have hrr₀ : r = r₀ := Finset.card_le_one.mp hcard1 r hr_mem r₀ hr₀
    rw [Nat.mod_eq_of_lt hr₀_lt]
    exact hrr₀
  · rintro ⟨hnIco, hnM⟩
    rw [Nat.mod_eq_of_lt hr₀_lt] at hnM
    refine ⟨⟨hnIco, ?_⟩, fun i => ?_⟩
    · rw [← Nat.mod_mod_of_dvd n (dvd_mul_right W (tupleLcm m)), hnM]
      exact hr₀_prop.2.1
    · have hmiM : m i ∣ M := dvd_trans (dvd_tupleLcm m i) (dvd_mul_left (tupleLcm m) W)
      have hsplit : n + h i = M * (n / M) + (r₀ + h i) := by
        have hdiv := Nat.div_add_mod n M
        have hmodM : n % M = r₀ := hnM
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hmiM (n / M)) (hr₀_prop.2.2 i)

/-- **Unconditional Single-Modulus-Tuple Wheel Count Bound**:
On `wheelWindow W b₀ N`, the number of integers satisfying `∀ i, m i ∣ (n + h i)` differs from
`N * ordinaryCrtDensity W b₀ h m` by **at most `1`**. -/
theorem abs_wheelWindow_dvd_card_sub_main_le_one {k : ℕ} {W : ℕ} (hW : 1 ≤ W)
    (b₀ N : ℕ) (h m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i)
    (hcop : ∀ i : Fin k, Nat.Coprime W (m i)) :
    |(((wheelWindow W b₀ N).filter (fun n => ∀ i : Fin k, m i ∣ (n + h i))).card : ℝ) -
      (N : ℝ) * ordinaryCrtDensity W b₀ h m| ≤ 1 := by
  unfold ordinaryCrtDensity
  by_cases hne : (crtResidues W b₀ h m).Nonempty
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true hne))]
    rcases hne with ⟨r₀, hr₀⟩
    rw [wheelWindow_filter_dvd_eq_apWindow_of_mem hW b₀ N h m hm hcop hr₀, mul_one_div]
    have hM : 1 ≤ W * tupleLcm m := Nat.mul_pos hW (tupleLcm_pos m hm)
    exact abs_apWindow_card_sub_div_le_one hM r₀ N N
  · rw [(ite_eq_right_of_eq_false _ _ (eq_false hne)), mul_zero, sub_zero,
      wheelWindow_filter_dvd_eq_empty_of_not_nonempty hW b₀ N h m hm hne]
    norm_num

/-- Prime-free ordinary arithmetic bilinear form `Q_ord(𝒟₁, λ₁; 𝒟₂, λ₂)` independent of `N` and
of prime locations. -/
noncomputable def ordinaryBilinearForm {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ)
    (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) (lam₁ lam₂ : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂,
    lam₁ d₁ * lam₂ d₂ * ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i))

/-- **Unconditional Ordinary Bilinear Evaluation Theorem**:
For any two prime-blind divisor-summed sieve weights `(𝒟₁, λ₁)` and `(𝒟₂, λ₂)` with positive
divisors coprime to `W`, their correlation over `wheelWindow W b₀ N` equals
`N * ordinaryBilinearForm` within explicit finite remainder `(∑ |λ₁|) * (∑ |λ₂|)`. -/
theorem abs_sum_wheelWindow_mul_tupleDivisorSum_sub_ordinaryBilinearForm_le
    {k : ℕ} {W : ℕ} (hW : 1 ≤ W) (b₀ N : ℕ) (h : Fin k → ℕ)
    (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) (lam₁ lam₂ : (Fin k → ℕ) → ℝ)
    (hd₁_pos : ∀ d ∈ 𝒟₁, ∀ i : Fin k, 1 ≤ d i)
    (hd₂_pos : ∀ d ∈ 𝒟₂, ∀ i : Fin k, 1 ≤ d i)
    (hd₁_cop : ∀ d ∈ 𝒟₁, ∀ i : Fin k, Nat.Coprime W (d i))
    (hd₂_cop : ∀ d ∈ 𝒟₂, ∀ i : Fin k, Nat.Coprime W (d i)) :
    |(∑ n ∈ wheelWindow W b₀ N,
        tupleDivisorSum h 𝒟₁ lam₁ n * tupleDivisorSum h 𝒟₂ lam₂ n) -
      (N : ℝ) * ordinaryBilinearForm W b₀ h 𝒟₁ 𝒟₂ lam₁ lam₂| ≤
      (∑ d₁ ∈ 𝒟₁, |lam₁ d₁|) * (∑ d₂ ∈ 𝒟₂, |lam₂ d₂|) := by
  have hexp : (∑ n ∈ wheelWindow W b₀ N,
        tupleDivisorSum h 𝒟₁ lam₁ n * tupleDivisorSum h 𝒟₂ lam₂ n) =
      ∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂,
        lam₁ d₁ * lam₂ d₂ *
          (((wheelWindow W b₀ N).filter
            (fun n => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) := by
    unfold tupleDivisorSum
    calc
      (∑ n ∈ wheelWindow W b₀ N,
          (∑ d₁ ∈ 𝒟₁, if (∀ i, d₁ i ∣ (n + h i)) then lam₁ d₁ else 0) *
          (∑ d₂ ∈ 𝒟₂, if (∀ i, d₂ i ∣ (n + h i)) then lam₂ d₂ else 0))
          = ∑ n ∈ wheelWindow W b₀ N, ∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂,
              (if (∀ i, d₁ i ∣ (n + h i)) then lam₁ d₁ else 0) *
              (if (∀ i, d₂ i ∣ (n + h i)) then lam₂ d₂ else 0) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      _ = ∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂, ∑ n ∈ wheelWindow W b₀ N,
            (if (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) then lam₁ d₁ * lam₂ d₂ else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun n _ => ?_
            by_cases h1 : ∀ i, d₁ i ∣ (n + h i)
            · rw [(ite_eq_left_of_eq_true _ _ (eq_true h1))]
              by_cases h2 : ∀ i, d₂ i ∣ (n + h i)
              · have hl : ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i) := fun i =>
                  Nat.lcm_dvd (h1 i) (h2 i)
                rw [(ite_eq_left_of_eq_true _ _ (eq_true h2)), (ite_eq_left_of_eq_true _ _ (eq_true hl))]
              · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := fun hl =>
                  h2 fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hl i)
                rw [(ite_eq_right_of_eq_false _ _ (eq_false h2)), (ite_eq_right_of_eq_false _ _ (eq_false hnl)), mul_zero]
            · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := fun hl =>
                h1 fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hl i)
              rw [(ite_eq_right_of_eq_false _ _ (eq_false h1)), (ite_eq_right_of_eq_false _ _ (eq_false hnl)), zero_mul]
      _ = ∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂,
            lam₁ d₁ * lam₂ d₂ *
              (((wheelWindow W b₀ N).filter
                (fun n => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  unfold ordinaryBilinearForm
  rw [Finset.mul_sum]
  have hdiff : (∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂,
        lam₁ d₁ * lam₂ d₂ *
          (((wheelWindow W b₀ N).filter
            (fun n => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ)) -
      (∑ d₁ ∈ 𝒟₁, (N : ℝ) * ∑ d₂ ∈ 𝒟₂,
        lam₁ d₁ * lam₂ d₂ * ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i))) =
      ∑ d₁ ∈ 𝒟₁, ∑ d₂ ∈ 𝒟₂,
        (lam₁ d₁ * lam₂ d₂) *
          ((((wheelWindow W b₀ N).filter
            (fun n => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) -
            (N : ℝ) * ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hdiff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
  rw [abs_mul, abs_mul]
  have hm_pos : ∀ i : Fin k, 1 ≤ Nat.lcm (d₁ i) (d₂ i) := fun i => by
    have h1 := hd₁_pos d₁ hd₁ i
    have h2 := hd₂_pos d₂ hd₂ i
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hm_cop : ∀ i : Fin k, Nat.Coprime W (Nat.lcm (d₁ i) (d₂ i)) := fun i =>
    coprime_lcm_right (hd₁_cop d₁ hd₁ i) (hd₂_cop d₂ hd₂ i)
  have herr := abs_wheelWindow_dvd_card_sub_main_le_one hW b₀ N h
    (fun i => Nat.lcm (d₁ i) (d₂ i)) hm_pos hm_cop
  calc
    |lam₁ d₁| * |lam₂ d₂| *
        |(((wheelWindow W b₀ N).filter
          (fun n => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) -
          (N : ℝ) * ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i))|
        ≤ |lam₁ d₁| * |lam₂ d₂| * 1 :=
      mul_le_mul_of_nonneg_left herr (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |lam₁ d₁| * |lam₂ d₂| := mul_one _

/-- Count of translates `n ∈ wheelWindow W b₀ N` for which `n + h i₀` is prime. -/
def wheelPrimeCount {k : ℕ} (W b₀ N : ℕ) (h : Fin k → ℕ) (i₀ : Fin k) : ℕ :=
  ((wheelWindow W b₀ N).filter (fun n => Nat.Prime (n + h i₀))).card

/-- Unit-coprime CRT residue classes `r ∈ crtResidues W b₀ h m` for which `r + h i₀` is coprime to
the combined progression modulus `W * tupleLcm m` (necessary for primes `n + h i₀ > W * tupleLcm m`
to exist in the progression). -/
def unitCrtResidues {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (i₀ : Fin k) (m : Fin k → ℕ) :
    Finset ℕ :=
  (crtResidues W b₀ h m).filter (fun r => Nat.Coprime (r + h i₀) (W * tupleLcm m))

lemma card_unitCrtResidues_le_one {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (m : Fin k → ℕ) (hcop : ∀ i : Fin k, Nat.Coprime W (m i)) :
    (unitCrtResidues W b₀ h i₀ m).card ≤ 1 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_crtResidues_le_one W b₀ h m hcop)

/-- Prime-free totient density `φ(W) / φ(W * tupleLcm m)` on unit-coprime erased CRT classes at
shift `i₀` (vanishing whenever no compatible residue class has `gcd(r + h i₀, W * tupleLcm m) = 1`). -/
noncomputable def primeErasedDensity {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (m : Fin k → ℕ) : ℝ :=
  if (unitCrtResidues W b₀ h i₀ m).Nonempty then
    (Nat.totient W : ℝ) / (Nat.totient (W * tupleLcm m) : ℝ)
  else 0

/-- Explicit prime-in-arithmetic-progression discrepancy on `wheelWindow W b₀ N` for shift `i₀`
and modulus tuple `m`. -/
noncomputable def primeSliceDiscrepancy {k : ℕ} (W b₀ N : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (m : Fin k → ℕ) : ℝ :=
  |(((wheelWindow W b₀ N).filter
      (fun n => Nat.Prime (n + h i₀) ∧ ∀ i : Fin k, m i ∣ (n + h i))).card : ℝ) -
    (wheelPrimeCount W b₀ N h i₀ : ℝ) * primeErasedDensity W b₀ h i₀ m|

/-- **Non-Unit CRT Progression Prime & Discrepancy Vanishing**:
Whenever `W * tupleLcm m < N` and `unitCrtResidues W b₀ h i₀ m` is empty (e.g. `W = 1`,
`h = (0, 2)`, `i₀ = 0`, `m = (1, 2)`, where every `n` with `2 ∣ n + 2` is even), the progression
contains **zero** prime shifts `n + h i₀` in `wheelWindow W b₀ N` and `primeSliceDiscrepancy` is
identically `0` rather than absorbing an `O(wheelPrimeCount)` main term. -/
theorem primeSliceDiscrepancy_eq_zero_of_not_unitCrtResidues
    {k : ℕ} {W : ℕ} (hW : 1 ≤ W) (b₀ N : ℕ) (h : Fin k → ℕ) (i₀ : Fin k) (m : Fin k → ℕ)
    (hm : ∀ i : Fin k, 1 ≤ m i)
    (hMN : W * tupleLcm m < N)
    (hemp : ¬ (unitCrtResidues W b₀ h i₀ m).Nonempty) :
    ((wheelWindow W b₀ N).filter
        (fun n => Nat.Prime (n + h i₀) ∧ ∀ i : Fin k, m i ∣ (n + h i))) = ∅ ∧
      primeSliceDiscrepancy W b₀ N h i₀ m = 0 := by
  have hfilter_emp : ((wheelWindow W b₀ N).filter
      (fun n => Nat.Prime (n + h i₀) ∧ ∀ i : Fin k, m i ∣ (n + h i))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [wheelWindow, apWindow, Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨⟨hNn, _⟩, hnW⟩, hp, hndvd⟩
    let M := W * tupleLcm m
    have hM : 1 ≤ M := Nat.mul_pos hW (tupleLcm_pos m hm)
    let r := n % M
    have hr_crt : r ∈ crtResidues W b₀ h m := by
      simp only [crtResidues, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt n hM, ?_, fun i => ?_⟩
      · rw [Nat.mod_mod_of_dvd n (dvd_mul_right W (tupleLcm m))]
        exact hnW
      · have hmiM : m i ∣ M := dvd_trans (dvd_tupleLcm m i) (dvd_mul_left (tupleLcm m) W)
        have hsplit : M * (n / M) + (r + h i) = n + h i := by
          dsimp [r]; have := Nat.div_add_mod n M; omega
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiM (n / M))).mp (hsplit ▸ hndvd i)
    have hcop_n : Nat.Coprime (n + h i₀) M := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hle := Nat.le_of_dvd hM hdvd
      omega
    have hcop_r : Nat.Coprime (r + h i₀) M := by
      refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
      have hg_r : Nat.gcd (r + h i₀) M ∣ r + h i₀ := Nat.gcd_dvd_left _ _
      have hg_M : Nat.gcd (r + h i₀) M ∣ M := Nat.gcd_dvd_right _ _
      have hsplit : n + h i₀ = M * (n / M) + (r + h i₀) := by
        dsimp [r]; have := Nat.div_add_mod n M; omega
      have hg_n : Nat.gcd (r + h i₀) M ∣ n + h i₀ := by
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_left hg_M (n / M)) hg_r
      rw [← Nat.coprime_iff_gcd_eq_one.mp hcop_n]
      exact Nat.dvd_gcd hg_n hg_M
    exact hemp ⟨r, Finset.mem_filter.mpr ⟨hr_crt, hcop_r⟩⟩
  refine ⟨hfilter_emp, ?_⟩
  unfold primeSliceDiscrepancy primeErasedDensity
  rw [hfilter_emp, (ite_eq_right_of_eq_false _ _ (eq_false hemp))]
  simp

/-- **Automatic Unit-CRT Coprimality for Admissible Wheels & Above-Diameter Divisor Primes**:
If `(W, b₀)` is an admissible wheel for an injective tuple `h` of diameter `≤ g`
(`∀ i, Coprime W (b₀ + h i)`), `m i₀ = 1`, and every prime factor of `m j` (`j ≠ i₀`) exceeds `g`,
then every compatible CRT residue class automatically satisfies `Coprime (r + h i₀) (W * tupleLcm m)`. -/
theorem unitCrtResidues_eq_crtResidues_of_admissible_gt_diam
    {k g : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (hinj : Function.Injective h)
    (hdiam : ∀ i : Fin k, h i ≤ g)
    (hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (i₀ : Fin k) (m : Fin k → ℕ) (hm1 : m i₀ = 1)
    (hgt : ∀ j : Fin k, j ≠ i₀ → ∀ p : ℕ, Nat.Prime p → p ∣ m j → g < p) :
    unitCrtResidues W b₀ h i₀ m = crtResidues W b₀ h m := by
  ext r
  simp only [unitCrtResidues, Finset.mem_filter, and_iff_left_iff_imp]
  intro hr
  simp only [crtResidues, Finset.mem_filter, Finset.mem_range] at hr
  rcases hr with ⟨_, hrW, hrdvd⟩
  refine Nat.Coprime.mul_right ?_ ?_
  · refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hg_r : Nat.gcd (r + h i₀) W ∣ r + h i₀ := Nat.gcd_dvd_left _ _
    have hg_W : Nat.gcd (r + h i₀) W ∣ W := Nat.gcd_dvd_right _ _
    have hrel : W * (r / W) + (b₀ + h i₀) = W * (b₀ / W) + (r + h i₀) := by
      have hdr := Nat.div_add_mod r W
      have hdb := Nat.div_add_mod b₀ W
      omega
    have hg_b : Nat.gcd (r + h i₀) W ∣ b₀ + h i₀ := by
      refine (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_W (r / W))).mp ?_
      rw [hrel]
      exact dvd_add (dvd_mul_of_dvd_left hg_W (b₀ / W)) hg_r
    rw [← Nat.coprime_iff_gcd_eq_one.mp (hadm i₀)]
    exact Nat.dvd_gcd hg_W hg_b
  · by_contra hnc
    rw [Nat.coprime_iff_gcd_eq_one] at hnc
    let d := Nat.gcd (r + h i₀) (tupleLcm m)
    have hp : Nat.Prime d.minFac := Nat.minFac_prime hnc
    have hp_r : d.minFac ∣ r + h i₀ := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_left _ _)
    have hp_L : d.minFac ∣ tupleLcm m := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_right _ _)
    rcases prime_dvd_tupleLcm hp m hp_L with ⟨j, hp_mj⟩
    by_cases hj : j = i₀
    · subst hj
      rw [hm1] at hp_mj
      exact hp.not_dvd_one hp_mj
    · have hgp : g < d.minFac := hgt j hj d.minFac hp hp_mj
      have hp_rj : d.minFac ∣ r + h j := dvd_trans hp_mj (hrdvd j)
      have hne_h : h j ≠ h i₀ := fun heq => hj (hinj heq)
      rcases lt_or_gt_of_ne hne_h with hlt | hgt_h
      · have hsub : (r + h i₀) - (r + h j) = h i₀ - h j := by omega
        have hdvd_diff : d.minFac ∣ h i₀ - h j := hsub ▸ Nat.dvd_sub hp_r hp_rj
        have hle := Nat.le_of_dvd (by omega) hdvd_diff
        have hhi := hdiam i₀
        omega
      · have hsub : (r + h j) - (r + h i₀) = h j - h i₀ := by omega
        have hdvd_diff : d.minFac ∣ h j - h i₀ := hsub ▸ Nat.dvd_sub hp_rj hp_r
        have hle := Nat.le_of_dvd (by omega) hdvd_diff
        have hhj := hdiam j
        omega

/-- Prime-free erased variational bilinear form at shift `i₀`, independent of `N` and of prime
locations. -/
noncomputable def primeErasedBilinearForm {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) (lam₁ lam₂ : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
    lam₁ d₁ * lam₂ d₂ * primeErasedDensity W b₀ h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i))

/-- **Prime-Shift Erased Bilinear Discrepancy Bound**:
Whenever `R < N` and all divisors at coordinate `i₀` satisfy `d i₀ ≤ R`, exact prime erasure
reduces the prime-weighted bilinear divisor sum on `wheelWindow W b₀ N` to
`wheelPrimeCount * primeErasedBilinearForm` up to the explicit prime-in-AP discrepancy sum over
`erasedSupport i₀ 𝒟₁ × erasedSupport i₀ 𝒟₂`. -/
theorem abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le
    {k : ℕ} (W b₀ N R : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (𝒟₁ 𝒟₂ : Finset (Fin k → ℕ)) (lam₁ lam₂ : (Fin k → ℕ) → ℝ)
    (hRN : R < N)
    (hR₁ : ∀ d ∈ 𝒟₁, d i₀ ≤ R) (hR₂ : ∀ d ∈ 𝒟₂, d i₀ ≤ R) :
    |(∑ n ∈ (wheelWindow W b₀ N).filter (fun n => Nat.Prime (n + h i₀)),
        tupleDivisorSum h 𝒟₁ lam₁ n * tupleDivisorSum h 𝒟₂ lam₂ n) -
      (wheelPrimeCount W b₀ N h i₀ : ℝ) *
        primeErasedBilinearForm W b₀ h i₀ 𝒟₁ 𝒟₂ lam₁ lam₂| ≤
      ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
        |lam₁ d₁| * |lam₂ d₂| *
          primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)) := by
  let Pset := (wheelWindow W b₀ N).filter (fun n => Nat.Prime (n + h i₀))
  have hexp : (∑ n ∈ Pset, tupleDivisorSum h 𝒟₁ lam₁ n * tupleDivisorSum h 𝒟₂ lam₂ n) =
      ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
        lam₁ d₁ * lam₂ d₂ *
          (((wheelWindow W b₀ N).filter
            (fun n => Nat.Prime (n + h i₀) ∧
              ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) := by
    calc
      (∑ n ∈ Pset, tupleDivisorSum h 𝒟₁ lam₁ n * tupleDivisorSum h 𝒟₂ lam₂ n)
          = ∑ n ∈ Pset,
              erasedDivisorSum h i₀ 𝒟₁ lam₁ n * erasedDivisorSum h i₀ 𝒟₂ lam₂ n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hmem := Finset.mem_filter.mp hn
            have hn_ge : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem.1).1).1
            have hgt : R < n + h i₀ := by omega
            rw [tupleDivisorSum_eq_erasedDivisorSum_of_prime h i₀ 𝒟₁ lam₁ hR₁ hgt hmem.2,
              tupleDivisorSum_eq_erasedDivisorSum_of_prime h i₀ 𝒟₂ lam₂ hR₂ hgt hmem.2]
      _ = ∑ n ∈ Pset, ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
            (if (∀ i, i ≠ i₀ → d₁ i ∣ (n + h i)) then lam₁ d₁ else 0) *
            (if (∀ i, i ≠ i₀ → d₂ i ∣ (n + h i)) then lam₂ d₂ else 0) := by
            unfold erasedDivisorSum
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      _ = ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂, ∑ n ∈ Pset,
            (if (∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))
              then lam₁ d₁ * lam₂ d₂ else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ hd₂ => Finset.sum_congr rfl fun n _ => ?_
            have hd₁1 : d₁ i₀ = 1 := (Finset.mem_filter.mp hd₁).2
            have hd₂1 : d₂ i₀ = 1 := (Finset.mem_filter.mp hd₂).2
            have hlcm1 : Nat.lcm (d₁ i₀) (d₂ i₀) = 1 := by simp [hd₁1, hd₂1]
            have hiff : ((∀ i, i ≠ i₀ → d₁ i ∣ (n + h i)) ∧
                (∀ i, i ≠ i₀ → d₂ i ∣ (n + h i))) ↔
                (∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := by
              constructor
              · rintro ⟨h1, h2⟩ i
                by_cases hi : i = i₀
                · subst hi; rw [hlcm1]; exact one_dvd _
                · exact Nat.lcm_dvd (h1 i hi) (h2 i hi)
              · intro hl
                exact ⟨fun i _ => dvd_trans (Nat.dvd_lcm_left _ _) (hl i),
                  fun i _ => dvd_trans (Nat.dvd_lcm_right _ _) (hl i)⟩
            by_cases h1 : ∀ i, i ≠ i₀ → d₁ i ∣ (n + h i)
            · rw [(ite_eq_left_of_eq_true _ _ (eq_true h1))]
              by_cases h2 : ∀ i, i ≠ i₀ → d₂ i ∣ (n + h i)
              · have hl := hiff.mp ⟨h1, h2⟩
                rw [(ite_eq_left_of_eq_true _ _ (eq_true h2)), (ite_eq_left_of_eq_true _ _ (eq_true hl))]
              · have hnl : ¬ (∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := fun hl =>
                  h2 (hiff.mpr hl).2
                rw [(ite_eq_right_of_eq_false _ _ (eq_false h2)), (ite_eq_right_of_eq_false _ _ (eq_false hnl)), mul_zero]
            · have hnl : ¬ (∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i)) := fun hl =>
                h1 (hiff.mpr hl).1
              rw [(ite_eq_right_of_eq_false _ _ (eq_false h1)), (ite_eq_right_of_eq_false _ _ (eq_false hnl)), zero_mul]
      _ = ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
            lam₁ d₁ * lam₂ d₂ *
              (((wheelWindow W b₀ N).filter
                (fun n => Nat.Prime (n + h i₀) ∧
                  ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2
            dsimp [Pset]
            rw [Finset.filter_filter]
  rw [hexp]
  unfold primeErasedBilinearForm
  rw [Finset.mul_sum]
  have hdiff : (∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
        lam₁ d₁ * lam₂ d₂ *
          (((wheelWindow W b₀ N).filter
            (fun n => Nat.Prime (n + h i₀) ∧
              ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ)) -
      (∑ d₁ ∈ erasedSupport i₀ 𝒟₁, (wheelPrimeCount W b₀ N h i₀ : ℝ) *
        ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
          lam₁ d₁ * lam₂ d₂ * primeErasedDensity W b₀ h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i))) =
      ∑ d₁ ∈ erasedSupport i₀ 𝒟₁, ∑ d₂ ∈ erasedSupport i₀ 𝒟₂,
        (lam₁ d₁ * lam₂ d₂) *
          ((((wheelWindow W b₀ N).filter
            (fun n => Nat.Prime (n + h i₀) ∧
              ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (n + h i))).card : ℝ) -
            (wheelPrimeCount W b₀ N h i₀ : ℝ) *
              primeErasedDensity W b₀ h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ => ?_)
  rw [abs_mul, abs_mul]
  rfl

end TruthMines.TwinPrimeParityBarrier
