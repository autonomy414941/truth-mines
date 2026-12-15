import TruthMines.UnconditionalPrimeGaps.UnconditionalBoundedPrimeGaps

/-!
# Two-Array Bilinear Prime Sieve and Zero-Mask Sum-of-Squares Sieve Majorant

Extends the unconditional Maynard–Tao multidimensional sieve (`UnconditionalBoundedPrimeGaps.lean`)
to asymmetric two-array prime weights `2 F_n(n) U_n(n) - U_n(n)^2` with divisor cutoffs
`Z_F = R^α` and `Z_U = R^β` satisfying `0 < β ≤ α ≤ 15 / 8` and `α + β ≤ 2`, together with the
general three-array `(F_n, U_n, V_n)` zero-mask sum-of-squares majorant
`D_n(n) = (F_n(n) - V_n(n)(F_n(n) - U_n(n)))^2 + (V_n(n) F_n(n))^2`.

Because `W₀ ⌊Z_F⌋₊ ⌊Z_U⌋₊ ≤ W₀ R^{α + β} ≤ W₀ R^2`, the bilinear prime sum `S₂` remains
unconditionally governed by the `p_bad`-excised Bombieri–Vinogradov theorem
(`unconditional_divisor_weighted_thetaAP_bv`), while allowing `Z_F = R^α` to exceed `R` (`α > 1`)
in the ordinary divisor sum `S₁`.

## Main Results
- `probedMajorantWeight_sub_primeSieveWeight` & `exists_multiPrime_translate_of_probed_sieve_gt`:
  pointwise sum-of-squares domination `max 0 (2 F U - U^2) ≤ (F - V(F - U))^2 + (V F)^2` and
  multi-prime pigeonhole bridge valid even where `2 F_n(n) U_n(n) - U_n(n)^2 < 0`.
- `selberg_S2_quadratic_upper_bound`: upper bound matching `selberg_S2_quadratic_lower_bound` to
  `O_k(1 / w₀)`, giving a two-sided `O_k(1 / w₀)` diagonalization of the `1 / φ(lcm)` quadratic form.
- `twoArray_prime_sum_asymptotic_ge`: complete unconditional Bombieri–Vinogradov + Selberg +
  simplex-lattice asymptotic lower bound for the two-array prime sum (reused both for `V_n = 0` at
  `K = 50` and for probed `V_n ≠ 0` at `K = 49`).
- `unconditional_dhl_of_twoArray_coordPoly_rayleigh`: unconditional `DHL (k + 1) (m_target + 1)`
  from any coordinate polynomial pair `(F, U)` on `(α Δ_{k+1}, β Δ_{k+1})` whose two-array
  Rayleigh quotient strictly exceeds `4 * m_target`.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter MeasureTheory TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Zero-Mask Three-Array Sum-of-Squares Majorant and Pigeonhole Bridge -/

/-- Asymmetric two-array prime detection weight `H_n(n) = 2 F_n(n) U_n(n) - U_n(n)^2`. -/
def primeSieveWeight (F_n U_n : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * F_n n * U_n n - (U_n n) ^ 2

/-- Un-tilted zero-mask three-array sum-of-squares majorant
`D_n(n) = (F_n(n) - V_n(n) (F_n(n) - U_n(n)))^2 + (V_n(n) F_n(n))^2 ≥ 0`. -/
def probedMajorantWeight (F_n U_n V_n : ℕ → ℝ) (n : ℕ) : ℝ :=
  (F_n n - V_n n * (F_n n - U_n n)) ^ 2 + (V_n n * F_n n) ^ 2

lemma probedMajorantWeight_nonneg (F_n U_n V_n : ℕ → ℝ) (n : ℕ) :
    0 ≤ probedMajorantWeight F_n U_n V_n n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact sum-of-squares identity `D_n - H_n = ((F_n - U_n) - V_n F_n)^2 + (V_n (F_n - U_n))^2`. -/
lemma probedMajorantWeight_sub_primeSieveWeight (F_n U_n V_n : ℕ → ℝ) (n : ℕ) :
    probedMajorantWeight F_n U_n V_n n - primeSieveWeight F_n U_n n =
      ((F_n n - U_n n) - V_n n * F_n n) ^ 2 + (V_n n * (F_n n - U_n n)) ^ 2 := by
  unfold probedMajorantWeight primeSieveWeight
  ring

lemma max_zero_primeSieveWeight_le (F_n U_n V_n : ℕ → ℝ) (n : ℕ) :
    max 0 (primeSieveWeight F_n U_n n) ≤ probedMajorantWeight F_n U_n V_n n := by
  refine max_le (probedMajorantWeight_nonneg F_n U_n V_n n) ?_
  have hdiff := probedMajorantWeight_sub_primeSieveWeight F_n U_n V_n n
  have hnn : 0 ≤ ((F_n n - U_n n) - V_n n * F_n n) ^ 2 + (V_n n * (F_n n - U_n n)) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

lemma probedMajorantWeight_zero_probe (F_n U_n : ℕ → ℝ) (n : ℕ) :
    probedMajorantWeight F_n U_n (fun _ => 0) n = (F_n n) ^ 2 := by
  unfold probedMajorantWeight
  ring

/-- **Three-Array Zero-Mask Pigeonhole Bridge**:
If the `primeLog`-weighted sum of `primeSieveWeight F_n U_n` strictly exceeds
`m_target * log (3 X)` times the sum of `probedMajorantWeight F_n U_n V_n` over
`n ∈ (X, 2X]` with `n ≡ v₀ [MOD W₀]`, then at least one `n ∈ (X, 2X]` produces at least
`m_target + 1` primes among `n + h_vec i`. -/
theorem exists_multiPrime_translate_of_probed_sieve_gt
    {k m_target W₀ v₀ X : ℕ} (hX : 1 ≤ X)
    {F_n U_n V_n : ℕ → ℝ}
    {h_vec : Fin (k + 1) → ℕ} (hhX : ∀ i : Fin (k + 1), h_vec i ≤ X)
    (hgt :
      (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) *
        (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
          probedMajorantWeight F_n U_n V_n n) <
      ∑ m : Fin (k + 1),
        ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
          primeLog (n + h_vec m) * primeSieveWeight F_n U_n n) :
    ∃ n ∈ Finset.Ioc X (2 * X),
      m_target + 1 ≤ (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i))).card := by
  by_contra hnone
  push Not at hnone
  let N_set := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀])
  have hlog3X_nn : 0 ≤ Real.log ((3 * X : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * X))
  have hper_n :
      ∀ n ∈ N_set,
        (∑ m : Fin (k + 1), primeLog (n + h_vec m)) * primeSieveWeight F_n U_n n ≤
          ((m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ)) * probedMajorantWeight F_n U_n V_n n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIoc, _⟩
    have hn_le : n ≤ 2 * X := (Finset.mem_Ioc.mp hIoc).2
    have hcard_le :
        (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i))).card ≤ m_target :=
      Nat.lt_succ_iff.mp (hnone n hIoc)
    have hsum_nn : 0 ≤ ∑ m : Fin (k + 1), primeLog (n + h_vec m) :=
      Finset.sum_nonneg (fun m _ => primeLog_nonneg _)
    have hsum_pl : (∑ m : Fin (k + 1), primeLog (n + h_vec m)) ≤
        (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) := by
      have hfilter : (∑ m : Fin (k + 1), primeLog (n + h_vec m)) =
          ∑ m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
            primeLog (n + h_vec m) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        unfold primeLog; split_ifs <;> rfl
      rw [hfilter]
      calc (∑ m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
              primeLog (n + h_vec m))
          ≤ ∑ _m ∈ Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i)),
              Real.log ((3 * X : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun m _ => primeLog_le_log (by have := hhX m; omega) (by omega))
        _ = ((Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_vec i))).card : ℝ) *
              Real.log ((3 * X : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlog3X_nn
    calc (∑ m : Fin (k + 1), primeLog (n + h_vec m)) * primeSieveWeight F_n U_n n
        ≤ (∑ m : Fin (k + 1), primeLog (n + h_vec m)) * max 0 (primeSieveWeight F_n U_n n) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) hsum_nn
      _ ≤ ((m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ)) * probedMajorantWeight F_n U_n V_n n :=
          mul_le_mul hsum_pl (max_zero_primeSieveWeight_le F_n U_n V_n n)
            (le_max_left 0 _) (mul_nonneg (Nat.cast_nonneg _) hlog3X_nn)
  have hsum_le :
      (∑ m : Fin (k + 1), ∑ n ∈ N_set, primeLog (n + h_vec m) * primeSieveWeight F_n U_n n) ≤
      (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) *
        ∑ n ∈ N_set, probedMajorantWeight F_n U_n V_n n := by
    calc (∑ m : Fin (k + 1), ∑ n ∈ N_set, primeLog (n + h_vec m) * primeSieveWeight F_n U_n n)
        = ∑ n ∈ N_set, (∑ m : Fin (k + 1), primeLog (n + h_vec m)) * primeSieveWeight F_n U_n n := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun n _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ n ∈ N_set,
            ((m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ)) * probedMajorantWeight F_n U_n V_n n :=
          Finset.sum_le_sum hper_n
      _ = (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) *
            ∑ n ∈ N_set, probedMajorantWeight F_n U_n V_n n := by
          rw [Finset.mul_sum]
  linarith

/-! ## Section 2: `thirtySecondRoot` Sublinear Progression-Error Dominance and Cutoff Extension -/

/-- `x^{1/32}` constructed purely via nested `fourthRoot` and `Real.sqrt` (zero `Real.rpow`). -/
noncomputable def thirtySecondRoot (x : ℝ) : ℝ :=
  fourthRoot (Real.sqrt (fourthRoot x))

lemma thirtySecondRoot_nonneg (x : ℝ) : 0 ≤ thirtySecondRoot x :=
  fourthRoot_nonneg _

lemma thirtySecondRoot_pos {x : ℝ} (hx : 0 < x) : 0 < thirtySecondRoot x :=
  fourthRoot_pos (Real.sqrt_pos.mpr (fourthRoot_pos hx))

lemma thirtySecondRoot_mono {x y : ℝ} (hxy : x ≤ y) :
    thirtySecondRoot x ≤ thirtySecondRoot y :=
  fourthRoot_mono (Real.sqrt_le_sqrt (fourthRoot_mono hxy))

lemma thirtySecondRoot_pow_thirty_two {x : ℝ} (hx : 0 ≤ x) :
    (thirtySecondRoot x) ^ 32 = x := by
  unfold thirtySecondRoot
  have h4 : (fourthRoot (Real.sqrt (fourthRoot x))) ^ 4 = Real.sqrt (fourthRoot x) :=
    fourthRoot_pow_four (Real.sqrt_nonneg _)
  have h8 : (fourthRoot (Real.sqrt (fourthRoot x))) ^ 8 = fourthRoot x := by
    have : (fourthRoot (Real.sqrt (fourthRoot x))) ^ 8 =
        ((fourthRoot (Real.sqrt (fourthRoot x))) ^ 4) ^ 2 := by ring
    rw [this, h4, Real.sq_sqrt (fourthRoot_nonneg x)]
  have h32 : (fourthRoot (Real.sqrt (fourthRoot x))) ^ 32 =
      ((fourthRoot (Real.sqrt (fourthRoot x))) ^ 8) ^ 4 := by ring
  rw [h32, h8, fourthRoot_pow_four hx]

lemma thirtySecondRoot_pow_thirty_two_self {t : ℝ} (ht : 0 ≤ t) :
    thirtySecondRoot (t ^ 32) = t := by
  unfold thirtySecondRoot fourthRoot
  have h1 : t ^ 32 = (t ^ 16) ^ 2 := by ring
  have h2 : t ^ 16 = (t ^ 8) ^ 2 := by ring
  have h3 : t ^ 8 = (t ^ 4) ^ 2 := by ring
  have h4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (pow_nonneg ht 16), h2, Real.sqrt_sq (pow_nonneg ht 8),
    h3, Real.sqrt_sq (pow_nonneg ht 4), h4, Real.sqrt_sq (pow_nonneg ht 2), Real.sqrt_sq ht]

lemma log_pow_le_mul_thirtySecondRoot (e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ e ≤ ((32 ^ e * e.factorial : ℕ) : ℝ) * thirtySecondRoot x := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have h8_ge1 : 1 ≤ Real.sqrt (fourthRoot x) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_fourthRoot hx)
  have h8_pos : 0 < Real.sqrt (fourthRoot x) := lt_of_lt_of_le zero_lt_one h8_ge1
  have h8_pow : (Real.sqrt (fourthRoot x)) ^ 8 = x := by
    have : (Real.sqrt (fourthRoot x)) ^ 8 = ((Real.sqrt (fourthRoot x)) ^ 2) ^ 4 := by ring
    rw [this, Real.sq_sqrt (fourthRoot_nonneg x), fourthRoot_pow_four hx0]
  have hlog8 : Real.log x = 8 * Real.log (Real.sqrt (fourthRoot x)) := by
    conv_lhs => rw [← h8_pow, Real.log_pow]
    norm_num
  rw [hlog8, mul_pow]
  have h1 := log_pow_le_mul_fourthRoot e h8_ge1
  calc (8 : ℝ) ^ e * (Real.log (Real.sqrt (fourthRoot x))) ^ e
      ≤ (8 : ℝ) ^ e * (((4 ^ e * e.factorial : ℕ) : ℝ) * fourthRoot (Real.sqrt (fourthRoot x))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((32 ^ e * e.factorial : ℕ) : ℝ) * thirtySecondRoot x := by
        unfold thirtySecondRoot
        have h32e : (8 : ℝ) ^ e * (4 : ℝ) ^ e = (32 : ℝ) ^ e := by
          rw [← mul_pow]; norm_num
        push_cast
        calc (8 : ℝ) ^ e * ((4 : ℝ) ^ e * (e.factorial : ℝ) * fourthRoot (Real.sqrt (fourthRoot x)))
            = ((8 : ℝ) ^ e * (4 : ℝ) ^ e) * (e.factorial : ℝ) * fourthRoot (Real.sqrt (fourthRoot x)) := by ring
          _ = (32 : ℝ) ^ e * (e.factorial : ℝ) * fourthRoot (Real.sqrt (fourthRoot x)) := by rw [h32e]

/-- Any scale `exp (γ * log R)` with `γ ≤ 15 / 4` and `R ≤ fourthRoot x` (`1 ≤ R`, `1 ≤ x`)
multiplied by `(log x)^e` is bounded by `32^e * e! * (thirtySecondRoot x)^31 = O(x^{31/32})`. -/
lemma exp_mul_log_pow_le_thirtySecondRoot_pow {γ R x : ℝ} (e : ℕ)
    (hx : 1 ≤ x) (hR1 : 1 ≤ R) (hR_le : R ≤ fourthRoot x) (hγ : γ ≤ 15 / 4) :
    Real.exp (γ * Real.log R) * (Real.log x) ^ e ≤
      ((32 ^ e * e.factorial : ℕ) : ℝ) * (thirtySecondRoot x) ^ 31 := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have ht_pos : 0 < thirtySecondRoot x := thirtySecondRoot_pos hx_pos
  have ht8 : (thirtySecondRoot x) ^ 8 = fourthRoot x := by
    have h32 := thirtySecondRoot_pow_thirty_two hx_pos.le
    have hpow4 : ((thirtySecondRoot x) ^ 8) ^ 4 = x := by
      calc ((thirtySecondRoot x) ^ 8) ^ 4 = (thirtySecondRoot x) ^ 32 := by ring
        _ = x := h32
    have h1 := congrArg fourthRoot hpow4
    unfold fourthRoot at h1
    have hsq : ((thirtySecondRoot x) ^ 8) ^ 4 = (((thirtySecondRoot x) ^ 8) ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht_pos.le 8)] at h1
    exact h1
  have hlogR_le : Real.log R ≤ 8 * Real.log (thirtySecondRoot x) := by
    have h1 : Real.log R ≤ Real.log (fourthRoot x) := Real.log_le_log hR_pos hR_le
    rw [← ht8, Real.log_pow] at h1
    norm_num at h1 ⊢
    exact h1
  have hexp_le : Real.exp (γ * Real.log R) ≤ (thirtySecondRoot x) ^ 30 := by
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    have ht_ge1 : 1 ≤ thirtySecondRoot x := by
      have : thirtySecondRoot 1 ≤ thirtySecondRoot x := thirtySecondRoot_mono hx
      have h1 : thirtySecondRoot 1 = 1 := by
        unfold thirtySecondRoot; simp [fourthRoot_one]
      rwa [h1] at this
    have hmul1 : γ * Real.log R ≤ (15 / 4 : ℝ) * (8 * Real.log (thirtySecondRoot x)) :=
      calc γ * Real.log R ≤ (15 / 4 : ℝ) * Real.log R :=
            mul_le_mul_of_nonneg_right hγ hlogR_nn
        _ ≤ (15 / 4 : ℝ) * (8 * Real.log (thirtySecondRoot x)) :=
            mul_le_mul_of_nonneg_left hlogR_le (by norm_num)
    have h30 : (15 / 4 : ℝ) * (8 * Real.log (thirtySecondRoot x)) =
        Real.log ((thirtySecondRoot x) ^ 30) := by
      rw [Real.log_pow]; ring
    rw [h30] at hmul1
    calc Real.exp (γ * Real.log R)
        ≤ Real.exp (Real.log ((thirtySecondRoot x) ^ 30)) := Real.exp_le_exp.mpr hmul1
      _ = (thirtySecondRoot x) ^ 30 := Real.exp_log (pow_pos ht_pos 30)
  calc Real.exp (γ * Real.log R) * (Real.log x) ^ e
      ≤ (thirtySecondRoot x) ^ 30 * (((32 ^ e * e.factorial : ℕ) : ℝ) * thirtySecondRoot x) :=
        mul_le_mul hexp_le (log_pow_le_mul_thirtySecondRoot e hx)
          (pow_nonneg (Real.log_nonneg hx) e) (pow_nonneg ht_pos.le 30)
    _ = ((32 ^ e * e.factorial : ℕ) : ℝ) * (thirtySecondRoot x) ^ 31 := by
        have : (thirtySecondRoot x) ^ 30 * thirtySecondRoot x = (thirtySecondRoot x) ^ 31 := by
          ring
        linarith

/-- Truncation of a divisor profile `y` to `coupledSimplex n W Z_U`. -/
noncomputable def truncCoupled {n : ℕ} (W : ℕ) (Z_U : ℝ) (y : (Fin n → ℕ) → ℝ)
    (u : Fin n → ℕ) : ℝ :=
  open Classical in
  if u ∈ coupledSimplex n W Z_U then y u else 0

lemma coupledSimplex_mono {n W : ℕ} {Z₁ Z₂ : ℝ} (hZ₁ : 0 ≤ Z₁) (h12 : Z₁ ≤ Z₂) :
    coupledSimplex n W Z₁ ⊆ coupledSimplex n W Z₂ := by
  intro r hr
  have hZ₂ : 0 ≤ Z₂ := le_trans hZ₁ h12
  rcases (mem_coupledSimplex hZ₁).mp hr with ⟨hc, hp, hpw⟩
  exact (mem_coupledSimplex hZ₂).mpr ⟨hc, le_trans hp h12, hpw⟩

lemma decoupledSimplex_mono {n W : ℕ} {Z₁ Z₂ : ℝ} (hZ₁ : 0 ≤ Z₁) (h12 : Z₁ ≤ Z₂) :
    decoupledSimplex n W Z₁ ⊆ decoupledSimplex n W Z₂ := by
  intro r hr
  have hZ₂ : 0 ≤ Z₂ := le_trans hZ₁ h12
  rcases (mem_decoupledSimplex hZ₁).mp hr with ⟨hc, hp⟩
  exact (mem_decoupledSimplex hZ₂).mpr ⟨hc, le_trans hp h12⟩

lemma selbergWeight_sub {n W : ℕ} {Z : ℝ} (y₁ y₂ : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    selbergWeight W Z (fun u => y₁ u - y₂ u) d =
      selbergWeight W Z y₁ d - selbergWeight W Z y₂ d := by
  classical
  unfold selbergWeight
  split_ifs with hd
  · simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, mul_sub]
  · ring

lemma coupledFiberSum_sub {k W : ℕ} {Z : ℝ} (y₁ y₂ : (Fin (k + 1) → ℕ) → ℝ)
    (m : Fin (k + 1)) (v : Fin k → ℕ) :
    coupledFiberSum W Z (fun u => y₁ u - y₂ u) m v =
      coupledFiberSum W Z y₁ m v - coupledFiberSum W Z y₂ m v := by
  unfold coupledFiberSum
  simp_rw [sub_div]
  exact Finset.sum_sub_distrib _ _

/-- Extending the cutoff from `Z_U` to `Z_F ≥ Z_U` leaves `selbergWeight` invariant on
`truncCoupled W Z_U y`. -/
lemma selbergWeight_truncCoupled_eq {n W : ℕ} {Z_U Z_F : ℝ}
    (hZU : 0 ≤ Z_U) (hZF : Z_U ≤ Z_F) (y : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    selbergWeight W Z_F (truncCoupled W Z_U y) d = selbergWeight W Z_U y d := by
  classical
  have hsub := coupledSimplex_mono (n := n) (W := W) hZU hZF
  unfold selbergWeight truncCoupled
  by_cases hdU : d ∈ coupledSimplex n W Z_U
  · have hdF : d ∈ coupledSimplex n W Z_F := hsub hdU
    simp only [hdF, hdU, ↓reduceIte]
    congr 1
    have hrw :
        (∑ u ∈ (coupledSimplex n W Z_F).filter (fun u => ∀ i : Fin n, d i ∣ u i),
          (if u ∈ coupledSimplex n W Z_U then y u else 0) / ∏ i : Fin n, ((u i).totient : ℝ)) =
        ∑ u ∈ ((coupledSimplex n W Z_F).filter (fun u => ∀ i : Fin n, d i ∣ u i)).filter
            (· ∈ coupledSimplex n W Z_U),
          (y u / ∏ i : Fin n, ((u i).totient : ℝ)) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs <;> simp
    rw [hrw]
    have hset :
        ((coupledSimplex n W Z_F).filter (fun u => ∀ i : Fin n, d i ∣ u i)).filter
          (· ∈ coupledSimplex n W Z_U) =
        (coupledSimplex n W Z_U).filter (fun u => ∀ i : Fin n, d i ∣ u i) := by
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨_, hdvd⟩, huU⟩ => ⟨huU, hdvd⟩,
        fun ⟨huU, hdvd⟩ => ⟨⟨hsub huU, hdvd⟩, huU⟩⟩
    rw [hset]
  · simp only [hdU, ↓reduceIte]
    split_ifs with hdF
    · convert mul_zero _
      refine Finset.sum_eq_zero (fun u hu => ?_)
      rcases Finset.mem_filter.mp hu with ⟨_, hdvd⟩
      have hu_not : u ∉ coupledSimplex n W Z_U := fun huU =>
        hdU (mem_coupledSimplex_of_dvd hZU huU hdvd)
      simp [hu_not]
    · rfl

lemma coupledFiberSum_truncCoupled_eq {k W : ℕ} {Z_U Z_F : ℝ}
    (hZU : 0 ≤ Z_U) (hZF : Z_U ≤ Z_F) (y : (Fin (k + 1) → ℕ) → ℝ)
    (m : Fin (k + 1)) {v : Fin k → ℕ} (hvF : v ∈ coupledSimplex k W Z_F) :
    coupledFiberSum W Z_F (truncCoupled W Z_U y) m v =
      open Classical in
      if v ∈ coupledSimplex k W Z_U then coupledFiberSum W Z_U y m v else 0 := by
  classical
  have hZF0 : 0 ≤ Z_F := le_trans hZU hZF
  rcases (mem_coupledSimplex hZF0).mp hvF with ⟨hv_c, _, hv_pw⟩
  have hP_pos : (0 : ℝ) < ((∏ j : Fin k, v j : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun j _ => (hv_c j).1)
  have hmem_ins :
      ∀ uₘ ∈ (sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
          (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j)),
        ((m.insertNth uₘ v : Fin (k + 1) → ℕ) ∈ coupledSimplex (k + 1) W Z_U) ↔
          uₘ ≤ ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊ := by
    intro uₘ huₘ
    rcases Finset.mem_filter.mp huₘ with ⟨huₘ_icc, huₘ_cop⟩
    rcases mem_sqFreeCoprimeIcc.mp huₘ_icc with ⟨huₘ1, _, huₘ_sq, huₘ_W⟩
    rw [mem_coupledSimplex hZU]
    have hprod_ins : (∏ l : Fin (k + 1), (m.insertNth uₘ v : Fin (k + 1) → ℕ) l) =
        uₘ * ∏ j : Fin k, v j := by
      rw [Fin.prod_univ_succAbove _ m]
      simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hcoords : ∀ l : Fin (k + 1),
        1 ≤ (m.insertNth uₘ v : Fin (k + 1) → ℕ) l ∧
        Squarefree ((m.insertNth uₘ v : Fin (k + 1) → ℕ) l) ∧
        Nat.Coprime ((m.insertNth uₘ v : Fin (k + 1) → ℕ) l) W := by
      intro l
      refine m.succAboveCases ?_ ?_ l
      · simpa [Fin.insertNth_apply_same] using ⟨huₘ1, huₘ_sq, huₘ_W⟩
      · intro j; simpa [Fin.insertNth_apply_succAbove] using hv_c j
    have hpwise : Pairwise (fun l₁ l₂ : Fin (k + 1) =>
        Nat.Coprime ((m.insertNth uₘ v : Fin (k + 1) → ℕ) l₁)
          ((m.insertNth uₘ v : Fin (k + 1) → ℕ) l₂)) := by
      intro l₁ l₂
      refine m.succAboveCases ?_ (fun j₁ => ?_) l₁
      · refine m.succAboveCases (fun hl => absurd rfl hl) (fun j₂ _ => ?_) l₂
        simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using huₘ_cop j₂
      · refine m.succAboveCases (fun _ => ?_) (fun j₂ hl => ?_) l₂
        · simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using (huₘ_cop j₁).symm
        · have hj : j₁ ≠ j₂ := fun heq => hl (heq ▸ rfl)
          simpa [Fin.insertNth_apply_succAbove] using hv_pw hj
    rw [hprod_ins, Nat.cast_mul, Nat.le_floor_iff (div_nonneg hZU hP_pos.le), le_div_iff₀ hP_pos]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨hcoords, hp, hpwise⟩⟩
  unfold coupledFiberSum truncCoupled
  by_cases hvU : v ∈ coupledSimplex k W Z_U
  · simp only [hvU, ↓reduceIte]
    have hfl_le : ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊ ≤
        ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right hZF hP_pos.le)
    have hrw :
        (∑ uₘ ∈ (sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
            (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j)),
          (if (m.insertNth uₘ v : Fin (k + 1) → ℕ) ∈ coupledSimplex (k + 1) W Z_U then
            y (m.insertNth uₘ v) else 0) / (uₘ.totient : ℝ)) =
        ∑ uₘ ∈ ((sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
            (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j))).filter
            (fun uₘ => uₘ ≤ ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊),
          (y (m.insertNth uₘ v) / (uₘ.totient : ℝ)) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun uₘ huₘ => ?_)
      by_cases hcond : (m.insertNth uₘ v : Fin (k + 1) → ℕ) ∈ coupledSimplex (k + 1) W Z_U
      · have hle : uₘ ≤ ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊ := (hmem_ins uₘ huₘ).mp hcond
        simp only [hcond, hle, ↓reduceIte]
      · have hnotle : ¬ (uₘ ≤ ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊) :=
          fun hle => hcond ((hmem_ins uₘ huₘ).mpr hle)
        simp only [hcond, hnotle, ↓reduceIte, zero_div]
    rw [hrw]
    have hset :
        ((sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
          (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j))).filter
          (fun uₘ => uₘ ≤ ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊) =
        (sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
          (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j)) := by
      ext uₘ
      simp only [Finset.mem_filter, mem_sqFreeCoprimeIcc]
      exact ⟨fun ⟨⟨⟨h1, _, hsq, hW⟩, hcop⟩, hleU⟩ => ⟨⟨h1, hleU, hsq, hW⟩, hcop⟩,
        fun ⟨⟨h1, hleU, hsq, hW⟩, hcop⟩ => ⟨⟨⟨h1, le_trans hleU hfl_le, hsq, hW⟩, hcop⟩, hleU⟩⟩
    rw [hset]
  · simp only [hvU, ↓reduceIte]
    refine Finset.sum_eq_zero (fun uₘ huₘ => ?_)
    have hnot : (m.insertNth uₘ v : Fin (k + 1) → ℕ) ∉ coupledSimplex (k + 1) W Z_U := by
      intro hins
      apply hvU
      rw [mem_coupledSimplex hZU] at hins ⊢
      rcases hins with ⟨_, hprod_le, _⟩
      refine ⟨hv_c, ?_, hv_pw⟩
      have huₘ1 : 1 ≤ uₘ := (mem_sqFreeCoprimeIcc.mp (Finset.mem_filter.mp huₘ).1).1
      have hle_p : ∏ j : Fin k, v j ≤ ∏ l : Fin (k + 1), (m.insertNth uₘ v : Fin (k + 1) → ℕ) l := by
        rw [Fin.prod_univ_succAbove _ m]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact Nat.le_mul_of_pos_left _ huₘ1
      exact le_trans (by exact_mod_cast hle_p) hprod_le
    simp [hnot]

/-! ## Section 3: Two-Sided `S₂^{(m)}` Quadratic & Two-Array Bilinear Selberg Diagonalization -/

private lemma finset_prod_le_prod_two {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    exact mul_le_mul hag
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans ha0 hag)

private lemma totient_eq_prod_pf_of_sqfree {r : ℕ} (hsq : Squarefree r) :
    r.totient = ∏ p ∈ r.primeFactors, p.totient := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∏ p ∈ S, p).totient = ∏ p ∈ S, p.totient from
    this r.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro S hS
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right (fun q hq =>
        hp.coprime_iff_not_dvd.mpr (fun hd =>
          hpT (((hT q hq).dvd_iff_eq hp.ne_one).mp hd ▸ hq)))
    rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, ih hT]

private lemma phi2_mul_id_le_totient_sq {r : ℕ} (hsq : Squarefree r) :
    phi2 r * (r : ℝ) ≤ ((r.totient : ℝ) ^ 2) := by
  have hr_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  have hr_cast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) :=
    (congrArg (Nat.cast (R := ℝ)) hr_eq.symm).trans (Nat.cast_prod _ _)
  have htot_cast : ((r.totient : ℝ) ^ 2) = ∏ p ∈ r.primeFactors, ((p.totient : ℝ) ^ 2) := by
    rw [totient_eq_prod_pf_of_sqfree hsq, Nat.cast_prod, Finset.prod_pow]
  unfold phi2
  rw [hr_cast, htot_cast, ← Finset.prod_mul_distrib]
  refine finset_prod_le_prod_two (fun p hp => ?_) (fun p hp => ?_)
  · have hp_pr := Nat.prime_of_mem_primeFactors hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    exact mul_nonneg (by linarith) (Nat.cast_nonneg p)
  · have hp_pr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hdiff : ((p : ℝ) - 1) ^ 2 - ((p : ℝ) - 2) * (p : ℝ) = 1 := by ring
    linarith

private lemma inv_totient_le_phi2_mul_sq_div_totient_pow_four
    {W w₀ r N : ℕ} (hw₀3 : 3 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    (hr : r ∈ sqFreeCoprimeIcc W N) :
    (1 : ℝ) / (r.totient : ℝ) ≤ phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4) := by
  rcases mem_sqFreeCoprimeIcc.mp hr with ⟨_, _, hsq, hcopW⟩
  have hr_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  have hr_cast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) :=
    (congrArg (Nat.cast (R := ℝ)) hr_eq.symm).trans (Nat.cast_prod _ _)
  have htot_cast : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, (p.totient : ℝ) := by
    rw [totient_eq_prod_pf_of_sqfree hsq, Nat.cast_prod]
  unfold phi2
  have h1div : (1 : ℝ) / ∏ p ∈ r.primeFactors, (p.totient : ℝ) =
      ∏ p ∈ r.primeFactors, ((1 : ℝ) / (p.totient : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hr_cast, htot_cast, h1div,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine finset_prod_le_prod_two (fun _ _ => by positivity) (fun p hp => ?_)
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_gt : w₀ < p := by
    by_contra hle; push Not at hle
    exact hp_pr.not_dvd_one
      (hcopW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_wheel p hp_pr hle))
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by
    have : 4 ≤ p := by omega
    exact_mod_cast this
  rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlhs : (1 : ℝ) / ((p : ℝ) - 1) = (((p : ℝ) - 1) ^ 3) / (((p : ℝ) - 1) ^ 4) := by
    field_simp [hp1_pos.ne']
  rw [hlhs]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp1_pos.le 4)
  have hdiff : (((p : ℝ) - 2) * (p : ℝ) ^ 2) - (((p : ℝ) - 1) ^ 3) =
      (p : ℝ) * ((p : ℝ) - 3) + 1 := by ring
  nlinarith

private lemma sum_phi2_sub_inv_totient_le
    {W w₀ : ℕ} (hw₀4 : 4 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ r ∈ sqFreeCoprimeIcc W N,
      (phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4) - (1 : ℝ) / (r.totient : ℝ))) ≤
    (4 / (w₀ : ℝ)) * (∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ)) := by
  classical
  let S := sqFreeCoprimeIcc W N
  have hpt : ∀ r ∈ S,
      phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4) - (1 : ℝ) / (r.totient : ℝ) ≤
        ∑ d ∈ S.erase 1,
          if d ∣ r then
            ((1 : ℝ) / (((d.totient : ℝ) ^ 2))) * ((1 : ℝ) / (((r / d).totient : ℝ)))
          else 0 := by
    intro r hr
    rcases mem_sqFreeCoprimeIcc.mp hr with ⟨hr1, hrN, hsq, hcopW⟩
    have hrtot_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
    have h1 : phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4) ≤
        ((1 : ℝ) / (r.totient : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right (phi2_mul_id_le_totient_sq hsq)
        (div_nonneg (Nat.cast_nonneg r) (pow_nonneg hrtot_pos.le 4))
      calc phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4)
          = (phi2 r * (r : ℝ)) * ((r : ℝ) / ((r.totient : ℝ) ^ 4)) := by ring
        _ ≤ ((r.totient : ℝ) ^ 2) * ((r : ℝ) / ((r.totient : ℝ) ^ 4)) := hmul
        _ = ((1 : ℝ) / (r.totient : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) := by
            field_simp [hrtot_pos.ne']
    rw [← sum_divisors_totient_inv_eq_div_totient hr1 hsq] at h1
    have h1_mem : (1 : ℕ) ∈ r.divisors := Nat.one_mem_divisors.mpr (by omega)
    rw [← Finset.add_sum_erase r.divisors _ h1_mem] at h1
    simp only [Nat.totient_one, Nat.cast_one, div_one, mul_add, mul_one, Finset.mul_sum] at h1
    have hsub_le :
        phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4) - (1 : ℝ) / (r.totient : ℝ) ≤
        ∑ d ∈ r.divisors.erase 1, ((1 : ℝ) / (r.totient : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
      linarith
    refine hsub_le.trans (le_of_eq ?_)
    rw [← Finset.sum_filter]
    have hset : r.divisors.erase 1 = (S.erase 1).filter (· ∣ r) := by
      ext d
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, S, mem_sqFreeCoprimeIcc]
      constructor
      · rintro ⟨hne1, hdvd, _⟩
        exact ⟨⟨hne1, Nat.pos_of_dvd_of_pos hdvd hr1, le_trans (Nat.le_of_dvd hr1 hdvd) hrN,
          hsq.squarefree_of_dvd hdvd, hcopW.coprime_dvd_left hdvd⟩, hdvd⟩
      · rintro ⟨⟨hne1, _⟩, hdvd⟩
        exact ⟨hne1, hdvd, by omega⟩
    rw [hset]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdvd : d ∣ r := (Finset.mem_filter.mp hd).2
    have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdvd
    have hcop_dr : Nat.Coprime d (r / d) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
    have htot_r : (r.totient : ℝ) = (d.totient : ℝ) * ((r / d).totient : ℝ) := by
      conv_lhs => rw [← hmul]
      rw [Nat.totient_mul hcop_dr, Nat.cast_mul]
    rw [htot_r]
    ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hper_d :
      ∀ d ∈ S.erase 1,
        (∑ r ∈ S,
          if d ∣ r then
            ((1 : ℝ) / (((d.totient : ℝ) ^ 2))) * ((1 : ℝ) / (((r / d).totient : ℝ)))
          else 0) ≤
        ((1 : ℝ) / (((d.totient : ℝ) ^ 2))) * (∑ b ∈ S, (1 : ℝ) / (b.totient : ℝ)) := by
    intro d _
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinj : Set.InjOn (fun r : ℕ => r / d) ↑(S.filter (d ∣ ·)) := by
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    rw [← Finset.sum_image (f := fun b : ℕ => (1 : ℝ) / (b.totient : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨r, hr_f, rfl⟩
    rcases Finset.mem_filter.mp hr_f with ⟨hrS, hdvd⟩
    rcases mem_sqFreeCoprimeIcc.mp hrS with ⟨hr1, hrN, hsq, hcopW⟩
    have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdvd
    have hdiv_dvd : (r / d) ∣ r := ⟨d, by rw [mul_comm, hmul]⟩
    exact mem_sqFreeCoprimeIcc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv_dvd hr1,
      le_trans (Nat.div_le_self _ _) hrN, hsq.squarefree_of_dvd hdiv_dvd,
      hcopW.coprime_dvd_left hdiv_dvd⟩
  refine (Finset.sum_le_sum hper_d).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => by positivity))
  -- Identify `∑ d ∈ S.erase 1, 1 / φ(d)^2` with `sum_tuple_inv_totient_sq_ne_one_le (ι := Fin 1)`.
  have h1d := sum_tuple_inv_totient_sq_ne_one_le (ι := Fin 1)
    (by omega : 2 ≤ w₀) (by simp; omega : 4 * Fintype.card (Fin 1) ≤ w₀) hW_wheel N
  have hbij :
      (∑ d ∈ S.erase 1, (1 : ℝ) / ((d.totient : ℝ) ^ 2)) =
      ∑ s ∈ (Fintype.piFinset (fun _ : Fin 1 => S)).filter (fun s => ∃ i : Fin 1, s i ≠ 1),
        ∏ i : Fin 1, ((1 : ℝ) / (((s i).totient : ℝ) ^ 2)) := by
    refine Finset.sum_bij (fun (d : ℕ) _ (_ : Fin 1) => d) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_erase.mp hd with ⟨hne1, hdS⟩
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hdS), ⟨0, hne1⟩⟩
    · intro d₁ _ d₂ _ heq
      exact congrFun heq 0
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_pi, ⟨i, hne⟩⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      refine ⟨s 0, Finset.mem_erase.mpr ⟨hne, (Fintype.mem_piFinset.mp hs_pi) 0⟩, ?_⟩
      ext j; rw [Subsingleton.elim j 0]
    · intro d _
      simp
  rw [hbij]
  simpa using h1d

private lemma sum_phi2_mul_sq_div_totient_pow_four_le_two
    {W w₀ : ℕ} (hw₀4 : 4 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ r ∈ sqFreeCoprimeIcc W N, phi2 r * ((r : ℝ) ^ 2) / ((r.totient : ℝ) ^ 4)) ≤
      2 * ∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ) := by
  have hsub := sum_phi2_sub_inv_totient_le hw₀4 hW_wheel N
  rw [Finset.sum_sub_distrib] at hsub
  have h4w : 4 / (w₀ : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hw₀4
  have hS_nn : 0 ≤ ∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hmul : (4 / (w₀ : ℝ)) * (∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ)) ≤
      1 * (∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ)) :=
    mul_le_mul_of_nonneg_right h4w hS_nn
  linarith

private lemma sum_sq_div_totient_pow_four_le_exp
    {W w₀ : ℕ} (hw₀4 : 4 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) ≤
      Real.exp (4 / (w₀ : ℝ)) := by
  classical
  let P := (Finset.Icc (w₀ + 1) N).filter Nat.Prime
  have hpt : ∀ a ∈ sqFreeCoprimeIcc W N,
      ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4) ≤
        ∏ p ∈ a.primeFactors, (2 / ((p.totient : ℝ) ^ 2)) := by
    intro a ha
    rcases mem_sqFreeCoprimeIcc.mp ha with ⟨_, _, hsq, hcopW⟩
    have ha_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
    have ha_cast : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) :=
      (congrArg (Nat.cast (R := ℝ)) ha_eq.symm).trans (Nat.cast_prod _ _)
    have htot_cast : (a.totient : ℝ) = ∏ p ∈ a.primeFactors, (p.totient : ℝ) := by
      rw [totient_eq_prod_pf_of_sqfree hsq, Nat.cast_prod]
    rw [ha_cast, htot_cast, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine finset_prod_le_prod_two (fun _ _ => by positivity) (fun p hp => ?_)
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_gt : w₀ < p := by
      by_contra hle; push Not at hle
      exact hp_pr.not_dvd_one
        (hcopW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_wheel p hp_pr hle))
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by
      have : 5 ≤ p := by omega
      exact_mod_cast this
    rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hrhs : (2 : ℝ) / (((p : ℝ) - 1) ^ 2) =
        (2 * (((p : ℝ) - 1) ^ 2)) / (((p : ℝ) - 1) ^ 4) := by
      field_simp [hp1_pos.ne']
    rw [hrhs]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp1_pos.le 4)
    have hdiff : 2 * (((p : ℝ) - 1) ^ 2) - (p : ℝ) ^ 2 = ((p : ℝ) - 2) ^ 2 - 2 := by ring
    nlinarith
  have hinj_pf : Set.InjOn Nat.primeFactors ↑(sqFreeCoprimeIcc W N) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hsq1 := (mem_sqFreeCoprimeIcc.mp (Finset.mem_coe.mp ha₁)).2.2.1
    have hsq2 := (mem_sqFreeCoprimeIcc.mp (Finset.mem_coe.mp ha₂)).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree hsq1,
      ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  have hmaps_pf : ∀ a ∈ sqFreeCoprimeIcc W N, a.primeFactors ∈ P.powerset := by
    intro a ha
    rcases mem_sqFreeCoprimeIcc.mp ha with ⟨ha1, haN, _, hcopW⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_gt : w₀ < p := by
      by_contra hle; push Not at hle
      exact hp_pr.not_dvd_one (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (hW_wheel p hp_pr hle))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans (Nat.le_of_dvd ha1 hp_dvd) haN⟩, hp_pr⟩
  calc (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4))
      ≤ ∑ a ∈ sqFreeCoprimeIcc W N, ∏ p ∈ a.primeFactors, (2 / ((p.totient : ℝ) ^ 2)) :=
        Finset.sum_le_sum hpt
    _ = ∑ T ∈ (sqFreeCoprimeIcc W N).image Nat.primeFactors,
          ∏ p ∈ T, (2 / ((p.totient : ℝ) ^ 2)) :=
        (Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (2 / ((p.totient : ℝ) ^ 2))) hinj_pf).symm
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, (2 / ((p.totient : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps_pf)
          (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p ∈ P, (1 + 2 / ((p.totient : ℝ) ^ 2)) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp (2 / ((p.totient : ℝ) ^ 2)) :=
        finset_prod_le_prod_two (fun _ _ => by positivity)
          (fun p _ => by linarith [Real.add_one_le_exp (2 / ((p.totient : ℝ) ^ 2))])
    _ = Real.exp (∑ p ∈ P, (2 / ((p.totient : ℝ) ^ 2))) := (Real.exp_sum P _).symm
    _ ≤ Real.exp (4 / (w₀ : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h2 : (∑ p ∈ P, (2 / ((p.totient : ℝ) ^ 2))) =
            2 * ∑ p ∈ P, ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h2]
        have hp_le : (∑ p ∈ P, ((1 : ℝ) / ((p.totient : ℝ) ^ 2))) ≤ 2 / (w₀ : ℝ) := by
          simpa only [P] using sum_primes_gt_inv_totient_sq_le (by omega : 2 ≤ w₀) N
        calc 2 * ∑ p ∈ P, ((1 : ℝ) / ((p.totient : ℝ) ^ 2))
            ≤ 2 * (2 / (w₀ : ℝ)) := mul_le_mul_of_nonneg_left hp_le (by norm_num)
          _ = 4 / (w₀ : ℝ) := by ring

private lemma sum_offDiag_sq_div_totient_pow_four_ne_one_le
    {k W w₀ : ℕ} (hw₀4 : 4 ≤ w₀) (hw₀_card : 8 * Fintype.card (OffDiag k) ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ s ∈ (Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W N)).filter
        (fun s => ∃ p : OffDiag k, s p ≠ 1),
      ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) ≤
      (8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have hemp : sqFreeCoprimeIcc W 0 = ∅ := by
      ext r; simp only [mem_sqFreeCoprimeIcc, Finset.notMem_empty, iff_false]; omega
    rcases isEmpty_or_nonempty (OffDiag k) with _ | _
    · have hf : ((Fintype.piFinset (fun _ : OffDiag k => (∅ : Finset ℕ))).filter
          (fun s : OffDiag k → ℕ => ∃ p : OffDiag k, s p ≠ 1)) = ∅ := by
        ext s; simp [IsEmpty.exists_iff]
      rw [hemp, hf, Finset.sum_empty]; positivity
    · have hpi_emp : Fintype.piFinset (fun _ : OffDiag k => (∅ : Finset ℕ)) = ∅ := by
        ext s; simp
      rw [hemp, hpi_emp, Finset.filter_empty, Finset.sum_empty]; positivity
  · let s₁ : OffDiag k → ℕ := fun _ => 1
    have hs₁_mem : s₁ ∈ Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W N) :=
      Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hN1)
    have hfilter_eq :
        (Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W N)).filter
          (fun s => ∃ p : OffDiag k, s p ≠ 1) =
        (Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W N)).erase s₁ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hmem, p, hne⟩; exact ⟨fun heq => hne (congrFun heq p), hmem⟩
      · rintro ⟨hne, hmem⟩
        refine ⟨hmem, ?_⟩
        by_contra hall; push Not at hall; exact hne (funext hall)
    rw [hfilter_eq]
    have hadd := Finset.add_sum_erase
      (Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W N))
      (fun s : OffDiag k → ℕ => ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4)))
      hs₁_mem
    have hs₁_val : (∏ p : OffDiag k, (((s₁ p : ℝ) ^ 2) / (((s₁ p).totient : ℝ) ^ 4))) = 1 := by
      simp [s₁]
    rw [hs₁_val] at hadd
    have htotal :
        (∑ s ∈ Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W N),
          ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) ≤
        Real.exp ((4 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) := by
      rw [← Finset.prod_univ_sum (fun _ : OffDiag k => sqFreeCoprimeIcc W N)
        (fun _ a => ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4))]
      simp only [Finset.prod_const, Finset.card_univ]
      calc (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) ^
              Fintype.card (OffDiag k)
          ≤ (Real.exp (4 / (w₀ : ℝ))) ^ Fintype.card (OffDiag k) :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
              (sum_sq_div_totient_pow_four_le_exp hw₀4 hW_wheel N) _
        _ = Real.exp ((Fintype.card (OffDiag k) : ℝ) * (4 / (w₀ : ℝ))) :=
            (Real.exp_nat_mul (4 / (w₀ : ℝ)) (Fintype.card (OffDiag k))).symm
        _ = Real.exp ((4 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) := by ring_nf
    have hx0 : 0 ≤ (4 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ) := by positivity
    have hx_half : (4 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hcard_le : (8 : ℝ) * (Fintype.card (OffDiag k) : ℝ) ≤ (w₀ : ℝ) := by
        exact_mod_cast hw₀_card
      linarith
    have hexp_bound := exp_sub_one_le_two_mul hx0 hx_half
    have h8 : 2 * ((4 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) =
        (8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ) := by ring
    linarith

private lemma prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {x y : ι → ℝ}
    (hy0 : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i) :
    (∏ i ∈ s, x i) - (∏ i ∈ s, y i) ≤
      ∑ i₀ ∈ s, (x i₀ - y i₀) * (∏ i ∈ s.erase i₀, x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a T haT ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    have ha_mem : a ∈ Finset.cons a T haT := Finset.mem_cons_self a T
    have hya0 : 0 ≤ y a := hy0 a ha_mem
    have hyax : y a ≤ x a := hyx a ha_mem
    have hxa0 : 0 ≤ x a := le_trans hya0 hyax
    have hT_y0 : ∀ i ∈ T, 0 ≤ y i := fun i hi => hy0 i (Finset.mem_cons_of_mem hi)
    have hT_yx : ∀ i ∈ T, y i ≤ x i := fun i hi => hyx i (Finset.mem_cons_of_mem hi)
    have hT_x0 : ∀ i ∈ T, 0 ≤ x i := fun i hi => le_trans (hT_y0 i hi) (hT_yx i hi)
    have herase_a : (Finset.cons a T haT).erase a = T := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun hj => ⟨fun h => haT (h ▸ hj), Or.inr hj⟩⟩
    rw [herase_a]
    have hdiff_id :
        x a * (∏ i ∈ T, x i) - y a * (∏ i ∈ T, y i) =
        (x a - y a) * (∏ i ∈ T, x i) + y a * ((∏ i ∈ T, x i) - (∏ i ∈ T, y i)) := by ring
    rw [hdiff_id]
    refine add_le_add le_rfl ?_
    have hprod_le : (∏ i ∈ T, y i) ≤ ∏ i ∈ T, x i :=
      finset_prod_le_prod_two hT_y0 hT_yx
    calc y a * ((∏ i ∈ T, x i) - (∏ i ∈ T, y i))
        ≤ x a * ((∏ i ∈ T, x i) - (∏ i ∈ T, y i)) :=
          mul_le_mul_of_nonneg_right hyax (sub_nonneg.mpr hprod_le)
      _ ≤ x a * ∑ i₀ ∈ T, (x i₀ - y i₀) * (∏ i ∈ T.erase i₀, x i) :=
          mul_le_mul_of_nonneg_left (ih hT_y0 hT_yx) hxa0
      _ = ∑ i₀ ∈ T, (x i₀ - y i₀) * (∏ i ∈ (Finset.cons a T haT).erase i₀, x i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i₀ hi₀ => ?_)
          have hne : i₀ ≠ a := fun h => haT (h ▸ hi₀)
          have her : (Finset.cons a T haT).erase i₀ = insert a (T.erase i₀) := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_cons, Finset.mem_insert]
            constructor
            · rintro ⟨hji, rfl | hjT⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hji, hjT⟩
            · rintro (rfl | ⟨hji, hjT⟩)
              · exact ⟨hne.symm, Or.inl rfl⟩
              · exact ⟨hji, Or.inr hjT⟩
          have ha_not : a ∉ T.erase i₀ := fun h => haT (Finset.mem_of_mem_erase h)
          rw [her, Finset.prod_insert ha_not]
          ring

/-- **`S₂^{(m)}` Quadratic Form Diagonalization Upper Bound**:
Upper-bounds the `1 / φ(lcm)` Selberg quadratic form on `{d_m = 1, e_m = 1}` by the coupled
squared marginal-fiber sum plus the matching `O_k(1 / w₀) * M_F^2 * S_{1d}^{k + 2}` error. -/
theorem selberg_S2_quadratic_upper_bound {k W w₀ : ℕ}
    (hw₀8 : 8 ≤ w₀) (hw₀_k : 8 * (k * k + k) ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {Z : ℝ} (hZ : 1 ≤ Z) {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) W Z, |y u| ≤ M_F) (m : Fin (k + 1)) :
    (∑ d' ∈ coupledSimplex k W Z,
      ∑ e' ∈ coupledSimplex k W Z,
        open Classical in
        if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) /
            ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
        else 0) ≤
    (∑ v ∈ coupledSimplex k W Z,
      (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
        (coupledFiberSum W Z y m v) ^ 2) +
      ((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 *
        (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (k + 2)) := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  have hw₀2 : 2 ≤ w₀ := by omega
  have hw₀3 : 3 ≤ w₀ := by omega
  have hw₀4 : 4 ≤ w₀ := by omega
  have hw₀_4k : 4 * k ≤ w₀ := by omega
  let S_set := sqFreeCoprimeIcc W ⌊Z⌋₊
  let S_1d : ℝ := ∑ t ∈ S_set, (1 : ℝ) / (t.totient : ℝ)
  have hS_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  let α : (Fin k → ℕ) → ℝ := fun d' =>
    selbergWeight W Z y (m.insertNth 1 d') / ∏ j : Fin k, ((d' j).totient : ℝ)
  have hdiv_eq_eta : ∀ u' : Fin k → ℕ, coupledDivSum W Z α u' = etaWeight W Z y m u' :=
    fun _ => rfl
  have hrhs_eq :
      (∑ d' ∈ coupledSimplex k W Z,
        ∑ e' ∈ coupledSimplex k W Z,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
      ∑ d' ∈ coupledSimplex k W Z,
        ∑ e' ∈ coupledSimplex k W Z,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            α d' * α e' * ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j)
          else 0 := by
    refine Finset.sum_congr rfl (fun d' hd' => Finset.sum_congr rfl (fun e' he' => ?_))
    rcases (mem_coupledSimplex hZ0).mp hd' with ⟨hd'_c, _, _⟩
    rcases (mem_coupledSimplex hZ0).mp he' with ⟨he'_c, _, _⟩
    split_ifs with hcop
    · dsimp [α]
      have hlcm :
          (1 : ℝ) / (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)) =
          (1 / ((∏ j : Fin k, ((d' j).totient : ℝ)) * (∏ j : Fin k, ((e' j).totient : ℝ)))) *
            ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) := by
        calc (1 : ℝ) / (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ))
            = ∏ j : Fin k, ((1 : ℝ) / ((Nat.lcm (d' j) (e' j)).totient : ℝ)) := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one]
          _ = ∏ j : Fin k, ((1 / (((d' j).totient : ℝ) * ((e' j).totient : ℝ))) *
                ∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) :=
                Finset.prod_congr rfl (fun j _ =>
                  inv_totient_lcm_eq_sum_divisors_gcd_phi2 (hd'_c j).2.1 (he'_c j).2.1)
          _ = (∏ j : Fin k, (1 / (((d' j).totient : ℝ) * ((e' j).totient : ℝ)))) *
                ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) :=
                Finset.prod_mul_distrib
          _ = (1 / ((∏ j : Fin k, ((d' j).totient : ℝ)) * (∏ j : Fin k, ((e' j).totient : ℝ)))) *
                ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib]
      calc (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) /
              (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ))
          = (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) *
              ((1 : ℝ) / ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)) :=
                (mul_one_div _ _).symm
        _ = (selbergWeight W Z y (m.insertNth 1 d') / ∏ j : Fin k, ((d' j).totient : ℝ)) *
              (selbergWeight W Z y (m.insertNth 1 e') / ∏ j : Fin k, ((e' j).totient : ℝ)) *
              ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) := by
            rw [hlcm]; ring
    · rfl
  rw [hrhs_eq, coupled_offDiag_bilinear_eq hZ α phi2]
  simp_rw [hdiv_eq_eta]
  let S_box := Fintype.piFinset (fun _ : OffDiag k => S_set)
  let V_box := Fintype.piFinset (fun _ : Fin k => S_set)
  let s₁ : OffDiag k → ℕ := fun _ => 1
  have hZ_fl1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
  have hs₁_mem : s₁ ∈ S_box :=
    Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hZ_fl1)
  rw [← Finset.add_sum_erase S_box _ hs₁_mem]
  have hphi2_nonneg : ∀ a ∈ S_set, 0 ≤ phi2 a := by
    intro a _
    unfold phi2
    refine Finset.prod_nonneg (fun p hp => ?_)
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  let X_fn : ℕ → ℝ := fun a => phi2 a * ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)
  let Y_fn : ℕ → ℝ := fun a => (1 : ℝ) / (a.totient : ℝ)
  have hphi2_sum_le : (∑ v ∈ V_box, ∏ j : Fin k, X_fn (v j)) ≤ (2 * S_1d) ^ k := by
    rw [← Finset.prod_univ_sum (fun _ : Fin k => S_set) (fun _ a => X_fn a)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg (fun a ha =>
        div_nonneg (mul_nonneg (hphi2_nonneg a ha) (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)))
      (sum_phi2_mul_sq_div_totient_pow_four_le_two hw₀4 hW_wheel ⌊Z⌋₊) k
  have hprod_diff_sum_le :
      (∑ v ∈ V_box, ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j)))) ≤
        ((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · have hpt_diff : ∀ v ∈ V_box,
          (∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j)) ≤
            ∑ j₀ : Fin k,
              ∏ j : Fin k, (if j = j₀ then X_fn (v j) - Y_fn (v j) else X_fn (v j)) := by
        intro v hv
        have hv_pi := Fintype.mem_piFinset.mp hv
        refine (prod_sub_prod_le_sum Finset.univ
          (fun j _ => by positivity)
          (fun j _ => inv_totient_le_phi2_mul_sq_div_totient_pow_four hw₀3 hW_wheel (hv_pi j))).trans_eq ?_
        refine Finset.sum_congr rfl (fun j₀ _ => ?_)
        have h1 : (∏ j : Fin k, (if j = j₀ then X_fn (v j) - Y_fn (v j) else X_fn (v j))) =
            (if j₀ = j₀ then X_fn (v j₀) - Y_fn (v j₀) else X_fn (v j₀)) *
              ∏ j ∈ Finset.univ.erase j₀,
                (if j = j₀ then X_fn (v j) - Y_fn (v j) else X_fn (v j)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
        rw [h1]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [hne]; rfl
      refine (Finset.sum_le_sum hpt_diff).trans ?_
      rw [Finset.sum_comm]
      have hper_j₀ : ∀ j₀ : Fin k,
          (∑ v ∈ V_box,
            ∏ j : Fin k, (if j = j₀ then X_fn (v j) - Y_fn (v j) else X_fn (v j))) ≤
          ((4 * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k := by
        intro j₀
        rw [← Finset.prod_univ_sum (fun _ : Fin k => S_set)
          (fun j a => if j = j₀ then X_fn a - Y_fn a else X_fn a)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have her_eq :
            (∏ j ∈ Finset.univ.erase j₀,
              ∑ a ∈ S_set, (if j = j₀ then X_fn a - Y_fn a else X_fn a)) =
            (∑ a ∈ S_set, X_fn a) ^ (k - 1) := by
          have hc : ∀ j ∈ Finset.univ.erase j₀,
              (∑ a ∈ S_set, (if j = j₀ then X_fn a - Y_fn a else X_fn a)) = ∑ a ∈ S_set, X_fn a := by
            intro j hj
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [hne]
          rw [Finset.prod_congr rfl hc, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        simp only [↓reduceIte, her_eq]
        have hsum_diff := sum_phi2_sub_inv_totient_le hw₀4 hW_wheel ⌊Z⌋₊
        have hsum_X := sum_phi2_mul_sq_div_totient_pow_four_le_two hw₀4 hW_wheel ⌊Z⌋₊
        have hX_nn : 0 ≤ ∑ a ∈ S_set, X_fn a :=
          Finset.sum_nonneg (fun a ha =>
            div_nonneg (mul_nonneg (hphi2_nonneg a ha) (sq_nonneg _))
              (pow_nonneg (Nat.cast_nonneg _) 4))
        have hdiff_nn : 0 ≤ ∑ a ∈ S_set, (X_fn a - Y_fn a) :=
          Finset.sum_nonneg (fun a ha => sub_nonneg.mpr
            (inv_totient_le_phi2_mul_sq_div_totient_pow_four hw₀3 hW_wheel ha))
        have h2pow_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le k 1)
        calc (∑ a ∈ S_set, (X_fn a - Y_fn a)) * (∑ a ∈ S_set, X_fn a) ^ (k - 1)
            ≤ ((4 / (w₀ : ℝ)) * S_1d) * (2 * S_1d) ^ (k - 1) :=
              mul_le_mul hsum_diff (pow_le_pow_left₀ hX_nn hsum_X (k - 1))
                (pow_nonneg hX_nn _) (by positivity)
          _ = (4 / (w₀ : ℝ)) * (2 : ℝ) ^ (k - 1) * (S_1d * S_1d ^ (k - 1)) := by
              rw [mul_pow]; ring
          _ = (4 / (w₀ : ℝ)) * (2 : ℝ) ^ (k - 1) * S_1d ^ k := by
              have hk_eq : S_1d * S_1d ^ (k - 1) = S_1d ^ k := by
                rw [← pow_succ', Nat.sub_add_cancel hk1]
              rw [hk_eq]
          _ ≤ (4 / (w₀ : ℝ)) * (2 : ℝ) ^ k * S_1d ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2pow_le (by positivity))
                (pow_nonneg hS_nn k)
          _ = ((4 * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k := by ring
      calc (∑ j₀ : Fin k,
              ∑ v ∈ V_box,
                ∏ j : Fin k, (if j = j₀ then X_fn (v j) - Y_fn (v j) else X_fn (v j)))
          ≤ ∑ _j₀ : Fin k, (((4 * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k) :=
            Finset.sum_le_sum (fun j₀ _ => hper_j₀ j₀)
        _ = ((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  -- Step 1: Upper-bound the `s = 1` term.
  have hs₁_upper :
      (∏ p : OffDiag k, ((ArithmeticFunction.moebius (s₁ p) : ℤ) : ℝ)) *
        ∑ v ∈ V_box.filter (fun v => CompatRS v s₁),
          (∏ j : Fin k, phi2 (v j)) *
            etaWeight W Z y m (fun j => v j * rowProd s₁ j) *
            etaWeight W Z y m (fun j => v j * colProd s₁ j) ≤
      (∑ v ∈ coupledSimplex k W Z,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z y m v) ^ 2) +
        (((16 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) := by
    have hmu1 : (∏ p : OffDiag k, ((ArithmeticFunction.moebius (s₁ p) : ℤ) : ℝ)) = 1 := by
      simp [s₁]
    have hrow1 : ∀ j : Fin k, rowProd s₁ j = 1 := fun j => by simp [rowProd, s₁]
    have hcol1 : ∀ j : Fin k, colProd s₁ j = 1 := fun j => by simp [colProd, s₁]
    have hcompat1 : ∀ v : Fin k → ℕ, CompatRS v s₁ := fun _ =>
      ⟨fun _ _ _ => Nat.coprime_one_left _, fun _ _ => Nat.coprime_one_right _⟩
    rw [hmu1, one_mul, Finset.filter_true_of_mem (fun v _ => hcompat1 v)]
    have hrw_v : ∀ v ∈ V_box,
        (∏ j : Fin k, phi2 (v j)) *
          etaWeight W Z y m (fun j => v j * rowProd s₁ j) *
          etaWeight W Z y m (fun j => v j * colProd s₁ j) =
        if v ∈ coupledSimplex k W Z then
          (∏ j : Fin k, phi2 (v j)) * (etaWeight W Z y m v) ^ 2
        else 0 := by
      intro v _
      simp only [hrow1, hcol1, mul_one]
      split_ifs with hvm
      · ring
      · rw [(etaWeight_approx hw₀2 hw₀_4k hW_wheel hZ hMF hy m v).1 hvm]
        ring
    rw [Finset.sum_congr rfl hrw_v, ← Finset.sum_filter]
    have hset : V_box.filter (· ∈ coupledSimplex k W Z) = coupledSimplex k W Z := by
      ext v
      simp only [Finset.mem_filter, V_box]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, h⟩⟩
    rw [hset]
    have hmoeb_sq : ∀ {a : ℕ}, Squarefree a → ((ArithmeticFunction.moebius a : ℤ) : ℝ) ^ 2 = 1 := by
      intro a hsq
      have ha_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
      rw [← ha_eq]
      suffices ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
          ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ) ^ 2 = 1 from
        this a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp
      | cons p T hpT ih =>
        have hp : Nat.Prime p := hS p (Finset.mem_cons_self p T)
        have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (Finset.mem_cons_of_mem hr)
        have hcop : Nat.Coprime p (∏ r ∈ T, r) :=
          Nat.Coprime.prod_right (fun r hr =>
            hp.coprime_iff_not_dvd.mpr (fun hd =>
              hpT (((hT r hr).dvd_iff_eq hp.ne_one).mp hd ▸ hr)))
        have hmul_m := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        have hmul_r : ((ArithmeticFunction.moebius (p * ∏ r ∈ T, r) : ℤ) : ℝ) =
            ((ArithmeticFunction.moebius p : ℤ) : ℝ) *
              ((ArithmeticFunction.moebius (∏ r ∈ T, r) : ℤ) : ℝ) := by exact_mod_cast hmul_m
        rw [Finset.prod_cons, hmul_r, mul_pow, ArithmeticFunction.moebius_apply_prime hp, ih hT]
        norm_num
    have hpt_upper : ∀ v ∈ coupledSimplex k W Z,
        (∏ j : Fin k, phi2 (v j)) * (etaWeight W Z y m v) ^ 2 ≤
          (∏ j : Fin k, Y_fn (v j)) * (coupledFiberSum W Z y m v) ^ 2 +
            M_F ^ 2 * S_1d ^ 2 * ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j))) +
            ((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 * (∏ j : Fin k, X_fn (v j)) := by
      intro v hv
      have hv_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      rw [Fintype.mem_piFinset] at hv_pi
      rcases (mem_coupledSimplex hZ0).mp hv with ⟨hv_c, _, _⟩
      let A_v : ℝ := (∏ j : Fin k,
        (((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) / (((v j).totient : ℝ) ^ 2)) *
        coupledFiberSum W Z y m v
      let E_v : ℝ := etaWeight W Z y m v - A_v
      have hsq_le : (etaWeight W Z y m v) ^ 2 ≤ A_v ^ 2 + 2 * |A_v| * |E_v| + |E_v| ^ 2 := by
        have hid : (etaWeight W Z y m v) ^ 2 = A_v ^ 2 + 2 * (A_v * E_v) + E_v ^ 2 := by
          dsimp [E_v]; ring
        have habs : A_v * E_v ≤ |A_v| * |E_v| := by
          rw [← abs_mul]; exact le_abs_self _
        rw [sq_abs]
        linarith
      have hphi2_prod_nn : 0 ≤ ∏ j : Fin k, phi2 (v j) :=
        Finset.prod_nonneg (fun j _ => hphi2_nonneg (v j) (hv_pi j))
      have hA_sq_eq :
          (∏ j : Fin k, phi2 (v j)) * A_v ^ 2 =
            (∏ j : Fin k, X_fn (v j)) * (coupledFiberSum W Z y m v) ^ 2 := by
        dsimp [A_v, X_fn]
        have hmu_sq :
            (∏ j : Fin k,
              ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
                (((v j).totient : ℝ) ^ 2))) ^ 2 =
            ∏ j : Fin k, (((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [div_pow, mul_pow, hmoeb_sq (hv_c j).2.1, one_mul, ← pow_mul]
        rw [mul_pow, hmu_sq, ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl (fun _ _ => by ring)
      have hX_ge_Y : (∏ j : Fin k, Y_fn (v j)) ≤ ∏ j : Fin k, X_fn (v j) :=
        finset_prod_le_prod_two (fun _ _ => by positivity)
          (fun j _ => inv_totient_le_phi2_mul_sq_div_totient_pow_four hw₀3 hW_wheel (hv_pi j))
      have hfib_sq : (coupledFiberSum W Z y m v) ^ 2 ≤ M_F ^ 2 * S_1d ^ 2 := by
        have h1 := abs_coupledFiberSum_le hZ hMF hy m hv
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs, mul_pow] at h2
      have hA_split :
          (∏ j : Fin k, phi2 (v j)) * A_v ^ 2 ≤
            (∏ j : Fin k, Y_fn (v j)) * (coupledFiberSum W Z y m v) ^ 2 +
              M_F ^ 2 * S_1d ^ 2 * ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j))) := by
        rw [hA_sq_eq]
        have hid :
            (∏ j : Fin k, X_fn (v j)) * (coupledFiberSum W Z y m v) ^ 2 =
            (∏ j : Fin k, Y_fn (v j)) * (coupledFiberSum W Z y m v) ^ 2 +
              (coupledFiberSum W Z y m v) ^ 2 *
                ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j))) := by ring
        rw [hid]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hfib_sq (sub_nonneg.mpr hX_ge_Y))
      have hA_abs : |A_v| ≤
          (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) * (M_F * S_1d) := by
        dsimp [A_v]
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul ?_ (abs_coupledFiberSum_le hZ hMF hy m hv) (abs_nonneg _)
          (Finset.prod_nonneg (fun _ _ => by positivity))
        refine finset_prod_le_prod_two (fun _ _ => abs_nonneg _) (fun j _ => ?_)
        have hmoeb_le : |((ArithmeticFunction.moebius (v j) : ℤ) : ℝ)| ≤ 1 := by
          have hs1 : |((ArithmeticFunction.moebius (v j) : ℤ) : ℝ)| ^ 2 = 1 := by
            rw [sq_abs]; exact hmoeb_sq (hv_c j).2.1
          nlinarith [abs_nonneg ((ArithmeticFunction.moebius (v j) : ℤ) : ℝ)]
        rw [abs_div, abs_mul, abs_of_nonneg (a := (v j : ℝ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := ((v j).totient : ℝ) ^ 2) (sq_nonneg _)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (Nat.cast_nonneg _) hmoeb_le) (sq_nonneg _)
      have hE_abs : |E_v| ≤
          (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d) :=
        (etaWeight_approx hw₀2 hw₀_4k hW_wheel hZ hMF hy m v).2 hv
      have hprod_comb :
          (∏ j : Fin k, phi2 (v j)) *
            (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) =
          ∏ j : Fin k, X_fn (v j) := by
        dsimp [X_fn]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun _ _ => by ring)
      have h4kw_le1 : (4 * (k : ℝ)) / (w₀ : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hw₀_4k
      have hE_sq_le : |E_v| ^ 2 ≤
          ((4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
            (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hE_abs 2
        have h4kw_sq : ((4 * (k : ℝ)) / (w₀ : ℝ)) ^ 2 ≤ (4 * (k : ℝ)) / (w₀ : ℝ) := by
          calc ((4 * (k : ℝ)) / (w₀ : ℝ)) ^ 2
              = ((4 * (k : ℝ)) / (w₀ : ℝ)) * ((4 * (k : ℝ)) / (w₀ : ℝ)) := sq _
            _ ≤ ((4 * (k : ℝ)) / (w₀ : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left h4kw_le1 (by positivity)
            _ = (4 * (k : ℝ)) / (w₀ : ℝ) := mul_one _
        calc |E_v| ^ 2
            ≤ ((4 * (k : ℝ)) / (w₀ : ℝ)) ^ 2 *
                (M_F ^ 2 * S_1d ^ 2 *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) := by
              linarith [h1]
          _ ≤ ((4 * (k : ℝ)) / (w₀ : ℝ)) *
                (M_F ^ 2 * S_1d ^ 2 *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) :=
              mul_le_mul_of_nonneg_right h4kw_sq
                (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                  (Finset.prod_nonneg (fun _ _ => by positivity)))
                  (Finset.prod_nonneg (fun _ _ => by positivity)))
          _ = ((4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
                (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) := by ring
      have hAE_and_E2 :
          (∏ j : Fin k, phi2 (v j)) * (2 * |A_v| * |E_v| + |E_v| ^ 2) ≤
            ((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 * (∏ j : Fin k, X_fn (v j)) := by
        have hmul_AE : 2 * |A_v| * |E_v| ≤
            ((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) := by
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hA_abs (by norm_num : (0 : ℝ) ≤ 2))
            hE_abs (abs_nonneg _)
            (mul_nonneg (by norm_num)
              (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (mul_nonneg hMF hS_nn)))).trans_eq ?_
          ring
        have hsum12 : 2 * |A_v| * |E_v| + |E_v| ^ 2 ≤
            ((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) :=
          (add_le_add hmul_AE hE_sq_le).trans_eq (by ring)
        calc (∏ j : Fin k, phi2 (v j)) * (2 * |A_v| * |E_v| + |E_v| ^ 2)
            ≤ (∏ j : Fin k, phi2 (v j)) *
                (((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) :=
              mul_le_mul_of_nonneg_left hsum12 hphi2_prod_nn
          _ = ((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
                ((∏ j : Fin k, phi2 (v j)) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) := by ring
          _ = ((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 * (∏ j : Fin k, X_fn (v j)) := by
              rw [hprod_comb]
      have hstep := mul_le_mul_of_nonneg_left hsq_le hphi2_prod_nn
      linarith
    have hsub_V : coupledSimplex k W Z ⊆ V_box := fun v hv =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    have hsum_diff_C :
        (∑ v ∈ coupledSimplex k W Z,
          M_F ^ 2 * S_1d ^ 2 * ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j)))) ≤
        ((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
      rw [← Finset.mul_sum]
      have h1 :
          (∑ v ∈ coupledSimplex k W Z,
            ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j)))) ≤
          ((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_V (fun v hv _ =>
          sub_nonneg.mpr (finset_prod_le_prod_two (fun _ _ => by positivity)
            (fun j _ => inv_totient_le_phi2_mul_sq_div_totient_pow_four hw₀3 hW_wheel
              ((Fintype.mem_piFinset.mp hv) j))))).trans hprod_diff_sum_le
      calc (M_F ^ 2 * S_1d ^ 2) *
            (∑ v ∈ coupledSimplex k W Z,
              ((∏ j : Fin k, X_fn (v j)) - (∏ j : Fin k, Y_fn (v j))))
          ≤ (M_F ^ 2 * S_1d ^ 2) * (((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * S_1d ^ k) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = ((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
            rw [pow_add]; ring
    have hsum_12 :
        (∑ v ∈ coupledSimplex k W Z,
          ((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 * (∏ j : Fin k, X_fn (v j))) ≤
        ((12 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
      rw [← Finset.mul_sum]
      have h1 : (∑ v ∈ coupledSimplex k W Z, ∏ j : Fin k, X_fn (v j)) ≤ (2 * S_1d) ^ k :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_V (fun v hv _ =>
          Finset.prod_nonneg (fun j _ =>
            div_nonneg (mul_nonneg (hphi2_nonneg (v j) ((Fintype.mem_piFinset.mp hv) j))
              (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)))).trans hphi2_sum_le
      calc (((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2) *
            (∑ v ∈ coupledSimplex k W Z, ∏ j : Fin k, X_fn (v j))
          ≤ (((12 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2) * (2 * S_1d) ^ k :=
            mul_le_mul_of_nonneg_left h1
              (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
        _ = ((12 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
            rw [mul_pow, pow_add]; ring
    have hsum_pt := Finset.sum_le_sum hpt_upper
    simp_rw [Finset.sum_add_distrib] at hsum_pt
    have h16 :
        (((4 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) +
          (((12 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) =
        (((16 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) := by ring
    linarith
  -- Step 2: Bound the `s ≠ 1` error terms in absolute value.
  have hs_ne1_upper :
      |∑ s ∈ S_box.erase s₁,
        (∏ p : OffDiag k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
        ∑ v ∈ V_box.filter (fun v => CompatRS v s),
          (∏ j : Fin k, phi2 (v j)) *
            etaWeight W Z y m (fun j => v j * rowProd s j) *
            etaWeight W Z y m (fun j => v j * colProd s j)| ≤
      (((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) := by
    have herase_eq : S_box.erase s₁ = S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hmem⟩
        refine ⟨hmem, ?_⟩
        by_contra hall; push Not at hall; exact hne (funext hall)
      · rintro ⟨hmem, p, hne⟩
        exact ⟨fun heq => hne (congrFun heq p), hmem⟩
    rw [herase_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_s :
        ∀ s ∈ S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1),
          |(∏ p : OffDiag k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
            ∑ v ∈ V_box.filter (fun v => CompatRS v s),
              (∏ j : Fin k, phi2 (v j)) *
                etaWeight W Z y m (fun j => v j * rowProd s j) *
                etaWeight W Z y m (fun j => v j * colProd s j)| ≤
          (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
      intro s _
      rw [abs_mul, Finset.abs_prod]
      have hmu_le1 : (∏ p : OffDiag k, |((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)|) ≤ 1 := by
        refine (finset_prod_le_prod_two (fun _ _ => abs_nonneg _) (fun p _ => ?_)).trans_eq
          Finset.prod_const_one
        simpa using norm_moebius_le_one (s p)
      have hv_bound :
          |∑ v ∈ V_box.filter (fun v => CompatRS v s),
            (∏ j : Fin k, phi2 (v j)) *
              etaWeight W Z y m (fun j => v j * rowProd s j) *
              etaWeight W Z y m (fun j => v j * colProd s j)| ≤
          (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_v :
            ∀ v ∈ V_box.filter (fun v => CompatRS v s),
              |(∏ j : Fin k, phi2 (v j)) *
                etaWeight W Z y m (fun j => v j * rowProd s j) *
                etaWeight W Z y m (fun j => v j * colProd s j)| ≤
              ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * S_1d ^ 2)) *
                ∏ j : Fin k, X_fn (v j) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hv_box, hpw_s, hcop_vs⟩
          have hv_pi := Fintype.mem_piFinset.mp hv_box
          have hphi_nn : 0 ≤ ∏ j : Fin k, phi2 (v j) :=
            Finset.prod_nonneg (fun j _ => hphi2_nonneg (v j) (hv_pi j))
          rw [abs_mul, abs_mul, abs_of_nonneg hphi_nn]
          have hetaA := abs_etaWeight_le hw₀2 hw₀_4k hW_wheel hZ hMF hy m
            (fun j => v j * rowProd s j)
          have hetaB := abs_etaWeight_le hw₀2 hw₀_4k hW_wheel hZ hMF hy m
            (fun j => v j * colProd s j)
          have hprodA :
              (∏ j : Fin k, ((((v j * rowProd s j : ℕ) : ℝ)) /
                ((((v j * rowProd s j).totient : ℝ) ^ 2)))) =
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) := by
            have h1 : ∀ j : Fin k,
                ((((v j * rowProd s j : ℕ) : ℝ)) / ((((v j * rowProd s j).totient : ℝ) ^ 2))) =
                ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) *
                  ((rowProd s j : ℝ) / (((rowProd s j).totient : ℝ) ^ 2)) := by
              intro j
              have hc : Nat.Coprime (v j) (rowProd s j) :=
                Nat.Coprime.prod_right (fun p _ => hcop_vs j p)
              rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]; ring
            have hrow : (∏ j : Fin k, ((rowProd s j : ℝ) / (((rowProd s j).totient : ℝ) ^ 2))) =
                ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)) := by
              rw [Finset.prod_div_distrib, prod_rowProd_eq s, Finset.prod_pow,
                totient_prod_rowProd_eq hpw_s, ← Finset.prod_pow, ← Finset.prod_div_distrib]
            rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, hrow]
          have hprodB :
              (∏ j : Fin k, ((((v j * colProd s j : ℕ) : ℝ)) /
                ((((v j * colProd s j).totient : ℝ) ^ 2)))) =
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) := by
            have h1 : ∀ j : Fin k,
                ((((v j * colProd s j : ℕ) : ℝ)) / ((((v j * colProd s j).totient : ℝ) ^ 2))) =
                ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) *
                  ((colProd s j : ℝ) / (((colProd s j).totient : ℝ) ^ 2)) := by
              intro j
              have hc : Nat.Coprime (v j) (colProd s j) :=
                Nat.Coprime.prod_right (fun p _ => hcop_vs j p)
              rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]; ring
            have hcol : (∏ j : Fin k, ((colProd s j : ℝ) / (((colProd s j).totient : ℝ) ^ 2))) =
                ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)) := by
              rw [Finset.prod_div_distrib, prod_colProd_eq s, Finset.prod_pow,
                totient_prod_colProd_eq hpw_s, ← Finset.prod_pow, ← Finset.prod_div_distrib]
            rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, hcol]
          rw [hprodA] at hetaA
          rw [hprodB] at hetaB
          have hmul_AB := mul_le_mul hetaA hetaB (abs_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMF) hS_nn)
              (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
                (Finset.prod_nonneg (fun _ _ => by positivity))))
          have hcomb_v :
              (∏ j : Fin k, phi2 (v j)) *
                (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) =
              ∏ j : Fin k, X_fn (v j) := by
            dsimp [X_fn]
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun _ _ => by ring)
          have hcomb_s :
              (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) *
                (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) =
              ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun _ _ => by ring)
          calc (∏ j : Fin k, phi2 (v j)) *
                |etaWeight W Z y m (fun j => v j * rowProd s j)| *
                |etaWeight W Z y m (fun j => v j * colProd s j)|
              = (∏ j : Fin k, phi2 (v j)) *
                  (|etaWeight W Z y m (fun j => v j * rowProd s j)| *
                    |etaWeight W Z y m (fun j => v j * colProd s j)|) := by ring
            _ ≤ (∏ j : Fin k, phi2 (v j)) *
                  ((2 * M_F * S_1d *
                    ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                      ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)))) *
                  (2 * M_F * S_1d *
                    ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                      ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))))) :=
                mul_le_mul_of_nonneg_left hmul_AB hphi_nn
            _ = (((∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) *
                    (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)))) *
                  (4 * M_F ^ 2 * S_1d ^ 2)) *
                  ((∏ j : Fin k, phi2 (v j)) *
                    (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                    (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) := by ring
            _ = ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                  (4 * M_F ^ 2 * S_1d ^ 2)) *
                  ∏ j : Fin k, X_fn (v j) := by rw [hcomb_s, hcomb_v]
        calc (∑ v ∈ V_box.filter (fun v => CompatRS v s),
                |(∏ j : Fin k, phi2 (v j)) *
                  etaWeight W Z y m (fun j => v j * rowProd s j) *
                  etaWeight W Z y m (fun j => v j * colProd s j)|)
            ≤ ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * S_1d ^ 2)) *
                ∑ v ∈ V_box, ∏ j : Fin k, X_fn (v j) := by
              refine (Finset.sum_le_sum hper_v).trans ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun v hv _ => Finset.prod_nonneg (fun j _ =>
                    div_nonneg (mul_nonneg (hphi2_nonneg (v j) ((Fintype.mem_piFinset.mp hv) j))
                      (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4))))
                (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
                  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
          _ ≤ ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * S_1d ^ 2)) * (2 * S_1d) ^ k :=
              mul_le_mul_of_nonneg_left hphi2_sum_le
                (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
                  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
          _ = (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
              rw [mul_pow, pow_add]; ring
      calc (∏ p : OffDiag k, |((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)|) *
            |∑ v ∈ V_box.filter (fun v => CompatRS v s),
              (∏ j : Fin k, phi2 (v j)) *
                etaWeight W Z y m (fun j => v j * rowProd s j) *
                etaWeight W Z y m (fun j => v j * colProd s j)|
          ≤ 1 * ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
              (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2))) :=
            mul_le_mul hmu_le1 hv_bound (abs_nonneg _) zero_le_one
        _ = (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
              (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := one_mul _
    calc (∑ s ∈ S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1),
            |(∏ p : OffDiag k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
              ∑ v ∈ V_box.filter (fun v => CompatRS v s),
                (∏ j : Fin k, phi2 (v j)) *
                  etaWeight W Z y m (fun j => v j * rowProd s j) *
                  etaWeight W Z y m (fun j => v j * colProd s j)|)
        ≤ (∑ s ∈ S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1),
            ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hper_s
      _ ≤ ((8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
          have hw₀_card : 8 * Fintype.card (OffDiag k) ≤ w₀ :=
            le_trans (Nat.mul_le_mul_left 8 (card_offDiag_le k)) (by omega)
          have htail := sum_offDiag_sq_div_totient_pow_four_ne_one_le hw₀4 hw₀_card hW_wheel ⌊Z⌋₊
          exact mul_le_mul_of_nonneg_right htail
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity))
              (pow_nonneg hS_nn _))
      _ ≤ ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
          have hc : (Fintype.card (OffDiag k) : ℝ) ≤ (k : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast card_offDiag_le k
          have hdiv : (8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ) ≤
              (8 * (k : ℝ) ^ 2) / (w₀ : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg w₀)
          calc ((8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) *
                (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2))
              ≤ ((8 * (k : ℝ) ^ 2) / (w₀ : ℝ)) *
                  (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) :=
                mul_le_mul_of_nonneg_right hdiv
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity))
                    (pow_nonneg hS_nn _))
            _ = ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by ring
  have hpos_le := (le_abs_self _).trans hs_ne1_upper
  have hcoeff_le :
      ((16 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) + ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) ≤
        (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg w₀)
    rw [pow_add 2 k 5]
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  have herr_total :
      (((16 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) +
        (((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) ≤
      (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
    calc (((16 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) +
          (((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))
        = (((16 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) + ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ))) *
            (M_F ^ 2 * S_1d ^ (k + 2)) := by ring
      _ ≤ (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * (M_F ^ 2 * S_1d ^ (k + 2)) :=
          mul_le_mul_of_nonneg_right hcoeff_le
            (mul_nonneg (sq_nonneg _) (pow_nonneg hS_nn _))
      _ = (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) :=
          by ring
  linarith

/-! ## Section 4: Two-Sided Bilinear `S₂^{(m)}` Formula and Two-Array Per-`m` Lower Bound -/

private lemma coprime_of_modEq_pos_two {x y m : ℕ} (hm : 1 ≤ m) (hmod : x ≡ y [MOD m])
    (hcop : Nat.Coprime y m) : Nat.Coprime x m := by
  have : NeZero m := ⟨by omega⟩
  have hz : (x : ZMod m) = (y : ZMod m) := (ZMod.natCast_eq_natCast_iff x y m).mpr hmod
  have hu : IsUnit (y : ZMod m) := (ZMod.isUnit_iff_coprime y m).mpr hcop
  rw [← hz] at hu
  exact (ZMod.isUnit_iff_coprime x m).mp hu

private lemma coprime_lcm_left_two {a b c : ℕ} (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) :
    Nat.Coprime (Nat.lcm a b) c :=
  (ha.mul_left hb).coprime_dvd_left (Nat.lcm_dvd_mul a b)

private lemma coprime_lcm_right_two {c a b : ℕ} (ha : Nat.Coprime c a) (hb : Nat.Coprime c b) :
    Nat.Coprime c (Nat.lcm a b) :=
  (ha.mul_right hb).coprime_dvd_right (Nat.lcm_dvd_mul a b)

/-- Bilinear `primeLog`-weighted sieve correlation between two sieve factors with cutoffs
`(Z₁, y₁)` and `(Z₂, y₂)`. -/
noncomputable def sieveS2Bilinear {k : ℕ} (W₀ v₀ W' : ℕ)
    (Z₁ : ℝ) (y₁ : (Fin (k + 1) → ℕ) → ℝ)
    (Z₂ : ℝ) (y₂ : (Fin (k + 1) → ℕ) → ℝ)
    (h_vec : Fin (k + 1) → ℕ) (X : ℕ) (m : Fin (k + 1)) : ℝ :=
  ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
    primeLog (n + h_vec m) *
      (sieveFactor W' Z₁ y₁ h_vec n * sieveFactor W' Z₂ y₂ h_vec n)

lemma sum_primeLog_mul_primeSieveWeight_eq {k : ℕ} (W₀ v₀ W' : ℕ)
    (Z_F : ℝ) (y_F : (Fin (k + 1) → ℕ) → ℝ)
    (Z_U : ℝ) (y_U : (Fin (k + 1) → ℕ) → ℝ)
    (h_vec : Fin (k + 1) → ℕ) (X : ℕ) (m : Fin (k + 1)) :
    (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
      primeLog (n + h_vec m) *
        primeSieveWeight (sieveFactor W' Z_F y_F h_vec) (sieveFactor W' Z_U y_U h_vec) n) =
    2 * sieveS2Bilinear W₀ v₀ W' Z_F y_F Z_U y_U h_vec X m -
      sieveS2Bilinear W₀ v₀ W' Z_U y_U Z_U y_U h_vec X m := by
  unfold sieveS2Bilinear primeSieveWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun _ _ => by ring)

private lemma sieveFactor_eq_sum_removeNth_of_prime {k W' X : ℕ} {Z : ℝ}
    (hZ0 : 0 ≤ Z) (hZX : Z < (X : ℝ))
    (y : (Fin (k + 1) → ℕ) → ℝ) (h_vec : Fin (k + 1) → ℕ) (m : Fin (k + 1))
    {n : ℕ} (hn_gt : X < n) (hpr : Nat.Prime (n + h_vec m)) :
    sieveFactor W' Z y h_vec n =
      ∑ d' ∈ (coupledSimplex k W' Z).filter
          (fun d' => ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)),
        selbergWeight W' Z y (m.insertNth 1 d') := by
  unfold sieveFactor
  have hdm1 : ∀ d ∈ coupledSimplex (k + 1) W' Z, d m ∣ n + h_vec m → d m = 1 := by
    intro d hd_m hdiv_m
    rcases (mem_coupledSimplex hZ0).mp hd_m with ⟨hdc, hdp, _⟩
    have hdm_le_prod : d m ≤ ∏ l : Fin (k + 1), d l :=
      prod_ge_coord_of_pos (fun l => (hdc l).1) m
    have hdm_lt : d m < n + h_vec m := by
      have h1 : (d m : ℝ) ≤ Z := le_trans (by exact_mod_cast hdm_le_prod) hdp
      have h2 : Z < ((n + h_vec m : ℕ) : ℝ) := by
        have : (X : ℝ) < ((n + h_vec m : ℕ) : ℝ) := by exact_mod_cast (by omega : X < n + h_vec m)
        linarith
      exact_mod_cast lt_of_le_of_lt h1 h2
    rcases hpr.eq_one_or_self_of_dvd (d m) hdiv_m with h1 | hself
    · exact h1
    · omega
  refine Finset.sum_bij (fun d _ => m.removeNth d) ?_ ?_ ?_ ?_
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_dvd⟩
    rcases (mem_coupledSimplex hZ0).mp hd_mem with ⟨hd_c, hd_prod, hd_pw⟩
    have hle_prod : ∏ j : Fin k, m.removeNth d j ≤ ∏ l : Fin (k + 1), d l := by
      rw [Fin.prod_univ_succAbove d m]
      exact Nat.le_mul_of_pos_left _ (hd_c m).1
    refine Finset.mem_filter.mpr ⟨(mem_coupledSimplex hZ0).mpr
      ⟨fun j => hd_c (m.succAbove j), le_trans (by exact_mod_cast hle_prod) hd_prod,
        fun j₁ j₂ hj => hd_pw (by
          intro heq; apply hj
          have := congrArg (m.insertNth j₁ id) heq
          simpa only [Fin.insertNth_apply_succAbove, id_eq] using this)⟩,
      fun j => hd_dvd (m.succAbove j)⟩
  · intro d₁ hd₁ d₂ hd₂ hrem_eq
    rcases Finset.mem_filter.mp hd₁ with ⟨hd₁_mem, hd₁_dvd⟩
    rcases Finset.mem_filter.mp hd₂ with ⟨hd₂_mem, hd₂_dvd⟩
    have heq_m : d₁ m = d₂ m := by
      rw [hdm1 d₁ hd₁_mem (hd₁_dvd m), hdm1 d₂ hd₂_mem (hd₂_dvd m)]
    rw [← m.insertNth_self_removeNth d₁, ← m.insertNth_self_removeNth d₂, heq_m, hrem_eq]
  · intro d' hd'
    rcases Finset.mem_filter.mp hd' with ⟨hd'_mem, hd'_dvd⟩
    refine ⟨m.insertNth 1 d', ?_, ?_⟩
    · refine Finset.mem_filter.mpr
        ⟨(insertNth_one_mem_coupledSimplex_iff hZ0 m d').mpr hd'_mem, fun l => ?_⟩
      refine m.succAboveCases ?_ ?_ l
      · simp [Fin.insertNth_apply_same]
      · intro j; simpa [Fin.insertNth_apply_succAbove] using hd'_dvd j
    · ext j; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_dvd⟩
    have hins : (m.insertNth 1 (m.removeNth d) : Fin (k + 1) → ℕ) = d :=
      (congrArg (fun x => m.insertNth x (m.removeNth d)) (hdm1 d hd_mem (hd_dvd m)).symm).trans
        (m.insertNth_self_removeNth d)
    rw [hins]

/-- **Two-Sided Bilinear `S₂^{(m)}` Formula with `p_bad`-Excised Bombieri–Vinogradov Error**:
Evaluates `sieveS2Bilinear` for arbitrary cutoffs `1 ≤ Z₁, Z₂ < X` with combined modulus
`Q = W₀ * (⌊Z₁⌋₊ * ⌊Z₂⌋₊)`. -/
theorem abs_sieveS2Bilinear_sub_main_le {k w₀ W₀ v₀ p_bad X : ℕ}
    (hX1 : 1 ≤ X) (hW₀1 : 1 ≤ W₀)
    (hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀)
    (hp_bad : Nat.Prime p_bad) (hp_copW₀ : Nat.Coprime W₀ p_bad)
    {h_vec : Fin (k + 1) → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin (k + 1), h_vec i ≤ w₀)
    (hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_vec i) W₀)
    {Z₁ Z₂ : ℝ} (hZ₁ : 1 ≤ Z₁) (hZ₁X : Z₁ < (X : ℝ))
    (hZ₂ : 1 ≤ Z₂) (hZ₂X : Z₂ < (X : ℝ))
    {y₁ y₂ : (Fin (k + 1) → ℕ) → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hy₁ : ∀ u ∈ coupledSimplex (k + 1) (W₀ * p_bad) Z₁, |y₁ u| ≤ M₁)
    (hy₂ : ∀ u ∈ coupledSimplex (k + 1) (W₀ * p_bad) Z₂, |y₂ u| ≤ M₂)
    (m : Fin (k + 1)) :
    let W' := W₀ * p_bad
    let Q := W₀ * (⌊Z₁⌋₊ * ⌊Z₂⌋₊)
    let S_1 := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z₁⌋₊, (1 : ℝ) / (t.totient : ℝ)
    let S_2 := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z₂⌋₊, (1 : ℝ) / (t.totient : ℝ)
    |sieveS2Bilinear W₀ v₀ W' Z₁ y₁ Z₂ y₂ h_vec X m -
      ((X : ℝ) / (W₀.totient : ℝ)) *
        (∑ d' ∈ coupledSimplex k W' Z₁,
          ∑ e' ∈ coupledSimplex k W' Z₂,
            open Classical in
            if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
              (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') *
                selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) /
                ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
            else 0)| ≤
    (M₁ * M₂ * S_1 ^ (k + 2) * S_2 ^ (k + 2)) *
      ((∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
          (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_vec m) q)) +
       (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
          (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_vec m) q))) := by
  classical
  intro W' Q S_1 S_2
  have hZ₁0 : 0 ≤ Z₁ := by linarith
  have hZ₂0 : 0 ≤ Z₂ := by linarith
  let N_set := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀])
  let C₁' := coupledSimplex k W' Z₁
  let C₂' := coupledSimplex k W' Z₂
  have hfactor_prime :
      ∀ n ∈ N_set,
        primeLog (n + h_vec m) *
          (sieveFactor W' Z₁ y₁ h_vec n * sieveFactor W' Z₂ y₂ h_vec n) =
        primeLog (n + h_vec m) *
          ((∑ d' ∈ C₁'.filter (fun d' => ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)),
              selbergWeight W' Z₁ y₁ (m.insertNth 1 d')) *
           (∑ e' ∈ C₂'.filter (fun e' => ∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j)),
              selbergWeight W' Z₂ y₂ (m.insertNth 1 e'))) := by
    intro n hn
    have hn_gt : X < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    by_cases hpr : Nat.Prime (n + h_vec m)
    · rw [sieveFactor_eq_sum_removeNth_of_prime hZ₁0 hZ₁X y₁ h_vec m hn_gt hpr,
        sieveFactor_eq_sum_removeNth_of_prime hZ₂0 hZ₂X y₂ h_vec m hn_gt hpr]
    · unfold primeLog
      simp [hpr]
  have hexpand :
      sieveS2Bilinear W₀ v₀ W' Z₁ y₁ Z₂ y₂ h_vec X m =
      ∑ d' ∈ C₁', ∑ e' ∈ C₂',
        (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') * selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) *
          (∑ n ∈ N_set.filter (fun n =>
              (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))),
            primeLog (n + h_vec m)) := by
    unfold sieveS2Bilinear
    rw [Finset.sum_congr rfl hfactor_prime]
    have hper_n : ∀ n ∈ N_set,
        primeLog (n + h_vec m) *
          ((∑ d' ∈ C₁'.filter (fun d' => ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)),
              selbergWeight W' Z₁ y₁ (m.insertNth 1 d')) *
           (∑ e' ∈ C₂'.filter (fun e' => ∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j)),
              selbergWeight W' Z₂ y₂ (m.insertNth 1 e'))) =
        ∑ d' ∈ C₁', ∑ e' ∈ C₂',
          if (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j)) then
            (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') *
              selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) *
              primeLog (n + h_vec m)
          else 0 := by
      intro n _
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      by_cases hd' : ∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j) <;>
        by_cases he' : ∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j) <;>
        simp [hd', he', mul_comm]
    rw [Finset.sum_congr rfl hper_n, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d' _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hexpand]
  let q_of : (Fin k → ℕ) × (Fin k → ℕ) → ℕ :=
    fun de => W₀ * ∏ j : Fin k, Nat.lcm (de.1 j) (de.2 j)
  let S_Q := (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q))
  have hS₁_nn : 0 ≤ S_1 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS₂_nn : 0 ≤ S_2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hlam₁ : ∀ d' : Fin k → ℕ,
      |selbergWeight W' Z₁ y₁ (m.insertNth 1 d')| ≤ M₁ * S_1 ^ (k + 2) :=
    fun d' => abs_selbergWeight_le hZ₁ hM₁ hy₁ (m.insertNth 1 d')
  have hlam₂ : ∀ e' : Fin k → ℕ,
      |selbergWeight W' Z₂ y₂ (m.insertNth 1 e')| ≤ M₂ * S_2 ^ (k + 2) :=
    fun e' => abs_selbergWeight_le hZ₂ hM₂ hy₂ (m.insertNth 1 e')
  have hper_de :
      ∀ d' ∈ C₁', ∀ e' ∈ C₂',
        |(selbergWeight W' Z₁ y₁ (m.insertNth 1 d') * selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) *
          (∑ n ∈ N_set.filter (fun n =>
              (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))),
            primeLog (n + h_vec m)) -
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') *
              selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0)| ≤
        (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (M₁ * M₂ * S_1 ^ (k + 2) * S_2 ^ (k + 2)) *
            (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of (d', e')) +
              maxThetaAPDiscrepancy (X + h_vec m) (q_of (d', e')))
        else 0) := by
    intro d' hd' e' he'
    rcases (mem_coupledSimplex hZ₁0).mp hd' with ⟨hd'_c, _, hd'_pw⟩
    rcases (mem_coupledSimplex hZ₂0).mp he' with ⟨he'_c, _, he'_pw⟩
    by_cases hcop : ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
      let l' : Fin k → ℕ := fun j => Nat.lcm (d' j) (e' j)
      have hl'1 : ∀ j : Fin k, 1 ≤ l' j := fun j =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (hd'_c j).1) (Nat.ne_of_gt (he'_c j).1))
      have hl'W : ∀ j : Fin k, Nat.Coprime (l' j) W₀ := fun j =>
        coprime_lcm_left_two
          ((hd'_c j).2.2.coprime_dvd_right (dvd_mul_right W₀ p_bad))
          ((he'_c j).2.2.coprime_dvd_right (dvd_mul_right W₀ p_bad))
      have hpw_l' : Pairwise (fun j₁ j₂ => Nat.Coprime (l' j₁) (l' j₂)) := by
        intro j₁ j₂ hj
        exact coprime_lcm_left_two
          (coprime_lcm_right_two (hd'_pw hj) (hcop ⟨(j₁, j₂), hj⟩))
          (coprime_lcm_right_two (hcop ⟨(j₂, j₁), hj.symm⟩).symm (he'_pw hj))
      obtain ⟨a_CRT, ha_CRT⟩ :=
        crt_wheel_and_tuple v₀ l' (fun j => h_vec (m.succAbove j)) hl'1 hl'W hpw_l'
      have hset_eq : N_set.filter (fun n =>
          (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
          (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))) =
          (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q_of (d', e')]) := by
        ext n
        simp only [N_set, Finset.mem_filter, q_of]
        rw [← ha_CRT n]
        refine ⟨fun ⟨⟨hIoc, hv⟩, hd_n, he_n⟩ =>
            ⟨hIoc, hv, fun j => Nat.lcm_dvd (hd_n j) (he_n j)⟩,
          fun ⟨hIoc, hv, hl_n⟩ =>
            ⟨⟨hIoc, hv⟩,
              fun j => dvd_trans (Nat.dvd_lcm_left _ _) (hl_n j),
              fun j => dvd_trans (Nat.dvd_lcm_right _ _) (hl_n j)⟩⟩
      rw [hset_eq]
      have hq1 : 1 ≤ q_of (d', e') :=
        Nat.mul_pos hW₀1 (Finset.prod_pos (fun j _ => hl'1 j))
      have hcop_res : Nat.Coprime (a_CRT + h_vec m) (q_of (d', e')) := by
        have hc_self := (ha_CRT a_CRT).mpr (Nat.ModEq.refl a_CRT)
        have hcW₀ : Nat.Coprime (a_CRT + h_vec m) W₀ :=
          coprime_of_modEq_pos_two hW₀1 (hc_self.1.add_right (h_vec m)) (hv₀ m)
        have hc_prod : Nat.Coprime (a_CRT + h_vec m) (∏ j : Fin k, l' j) := by
          refine Nat.Coprime.prod_right (fun j _ => ?_)
          have hpw_a := (shifts_coprime_of_wheel_basepoint hW₀1 hW₀_wheel hinj hh_le hv₀ hc_self.1).2
            m (m.succAbove j) (m.ne_succAbove j)
          exact hpw_a.coprime_dvd_right (hc_self.2 j)
        exact hcW₀.mul_right hc_prod
      have htot_q : ((q_of (d', e')).totient : ℝ) =
          (W₀.totient : ℝ) * ∏ j : Fin k, ((l' j).totient : ℝ) := by
        dsimp [q_of]
        have hcop_Wp : Nat.Coprime W₀ (∏ j : Fin k, l' j) :=
          Nat.Coprime.prod_right (fun j _ => (hl'W j).symm)
        have htot_prod : (∏ j : Fin k, l' j).totient = ∏ j : Fin k, (l' j).totient := by
          suffices ∀ (S : Finset (Fin k)),
              (∏ j ∈ S, l' j).totient = ∏ j ∈ S, (l' j).totient from this Finset.univ
          intro S
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a T haT ih =>
            rw [Finset.prod_cons, Finset.prod_cons,
              Nat.totient_mul (Nat.Coprime.prod_right (fun b hb => hpw_l' (by rintro rfl; exact haT hb))),
              ih]
        rw [Nat.totient_mul hcop_Wp, htot_prod, Nat.cast_mul, Nat.cast_prod]
      let W_de := selbergWeight W' Z₁ y₁ (m.insertNth 1 d') *
        selbergWeight W' Z₂ y₂ (m.insertNth 1 e')
      have hmain_eq : W_de * ((X : ℝ) / ((q_of (d', e')).totient : ℝ)) =
          ((X : ℝ) / (W₀.totient : ℝ)) * (W_de / ∏ j : Fin k, ((l' j).totient : ℝ)) := by
        rw [htot_q]; ring
      have hbv_pt := abs_sum_Ioc_primeLog_shift_sub_main_le hX1 hq1 (h_vec m) a_CRT hcop_res
      have hW_abs : |W_de| ≤ M₁ * M₂ * S_1 ^ (k + 2) * S_2 ^ (k + 2) := by
        dsimp [W_de]
        rw [abs_mul]
        calc |selbergWeight W' Z₁ y₁ (m.insertNth 1 d')| *
              |selbergWeight W' Z₂ y₂ (m.insertNth 1 e')|
            ≤ (M₁ * S_1 ^ (k + 2)) * (M₂ * S_2 ^ (k + 2)) :=
              mul_le_mul (hlam₁ d') (hlam₂ e') (abs_nonneg _)
                (mul_nonneg hM₁ (pow_nonneg hS₁_nn _))
          _ = M₁ * M₂ * S_1 ^ (k + 2) * S_2 ^ (k + 2) := by ring
      have hdiff_eq :
          W_de *
            (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q_of (d', e')]),
              primeLog (n + h_vec m)) -
          ((X : ℝ) / (W₀.totient : ℝ)) * (W_de / ∏ j : Fin k, ((l' j).totient : ℝ)) =
          W_de *
            ((∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a_CRT [MOD q_of (d', e')]),
                primeLog (n + h_vec m)) -
              (X : ℝ) / ((q_of (d', e')).totient : ℝ)) := by
        rw [← hmain_eq]; ring
      change |W_de * _ - ((X : ℝ) / (W₀.totient : ℝ)) * (W_de / ∏ j : Fin k, ((l' j).totient : ℝ))| ≤ _
      rw [hdiff_eq, abs_mul]
      exact mul_le_mul hW_abs hbv_pt (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hM₁ hM₂) (pow_nonneg hS₁_nn _)) (pow_nonneg hS₂_nn _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop), mul_zero, sub_zero]
      have hemp : N_set.filter (fun n =>
          (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
          (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))) = ∅ := by
        ext n
        simp only [N_set, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hn_mod⟩, hd_n, he_n⟩
        apply hcop
        intro p
        have hne : m.succAbove p.1.1 ≠ m.succAbove p.1.2 := by
          intro heq; apply p.2
          have := congrArg (m.insertNth p.1.1 id) heq
          simpa only [Fin.insertNth_apply_succAbove, id_eq] using this
        have hpw_n := (shifts_coprime_of_wheel_basepoint hW₀1 hW₀_wheel hinj hh_le hv₀ hn_mod).2
          (m.succAbove p.1.1) (m.succAbove p.1.2) hne
        exact (hpw_n.coprime_dvd_left (hd_n p.1.1)).coprime_dvd_right (he_n p.1.2)
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
  have hpush_sub :
      (∑ d' ∈ C₁', ∑ e' ∈ C₂',
        (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') * selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) *
          (∑ n ∈ N_set.filter (fun n =>
              (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))),
            primeLog (n + h_vec m))) -
      ((X : ℝ) / (W₀.totient : ℝ)) *
        (∑ d' ∈ C₁', ∑ e' ∈ C₂',
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') *
              selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
      ∑ d' ∈ C₁', ∑ e' ∈ C₂',
        ((selbergWeight W' Z₁ y₁ (m.insertNth 1 d') * selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) *
          (∑ n ∈ N_set.filter (fun n =>
              (∀ j : Fin k, d' j ∣ n + h_vec (m.succAbove j)) ∧
              (∀ j : Fin k, e' j ∣ n + h_vec (m.succAbove j))),
            primeLog (n + h_vec m)) -
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W' Z₁ y₁ (m.insertNth 1 d') *
              selbergWeight W' Z₂ y₂ (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hpush_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun d' hd' => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun e' he' => hper_de d' hd' e' he')))).trans ?_
  let P_cross := (C₁' ×ˢ C₂').filter
    (fun de => ∀ p : OffDiag k, Nat.Coprime (de.1 p.1.1) (de.2 p.1.2))
  have hdouble_eq :
      (∑ d' ∈ C₁', ∑ e' ∈ C₂',
        if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (M₁ * M₂ * S_1 ^ (k + 2) * S_2 ^ (k + 2)) *
            (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of (d', e')) +
              maxThetaAPDiscrepancy (X + h_vec m) (q_of (d', e')))
        else 0) =
      (M₁ * M₂ * S_1 ^ (k + 2) * S_2 ^ (k + 2)) *
        ∑ de ∈ P_cross,
          (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of de) +
            maxThetaAPDiscrepancy (X + h_vec m) (q_of de)) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hdouble_eq]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (mul_nonneg hM₁ hM₂) (pow_nonneg hS₁_nn _)) (pow_nonneg hS₂_nn _))
  have hmaps_Q : ∀ de ∈ P_cross, q_of de ∈ S_Q := by
    intro de hde
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hde).1 with ⟨hd', he'⟩
    rcases (mem_coupledSimplex hZ₁0).mp hd' with ⟨hd'_c, hd'_p, _⟩
    rcases (mem_coupledSimplex hZ₂0).mp he' with ⟨he'_c, he'_p, _⟩
    have hq1 : 1 ≤ q_of de :=
      Nat.mul_pos hW₀1 (Finset.prod_pos (fun j _ =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (Nat.ne_of_gt (hd'_c j).1) (Nat.ne_of_gt (he'_c j).1))))
    have hlcm_le : ∏ j : Fin k, Nat.lcm (de.1 j) (de.2 j) ≤ ⌊Z₁⌋₊ * ⌊Z₂⌋₊ := by
      calc ∏ j : Fin k, Nat.lcm (de.1 j) (de.2 j)
          ≤ ∏ j : Fin k, (de.1 j * de.2 j) :=
            Finset.prod_le_prod (fun j _ =>
              Nat.le_of_dvd (Nat.mul_pos (hd'_c j).1 (he'_c j).1) (Nat.lcm_dvd_mul _ _))
        _ = (∏ j : Fin k, de.1 j) * (∏ j : Fin k, de.2 j) := Finset.prod_mul_distrib
        _ ≤ ⌊Z₁⌋₊ * ⌊Z₂⌋₊ := Nat.mul_le_mul (Nat.le_floor hd'_p) (Nat.le_floor he'_p)
    have hnot_pbad : ¬ (p_bad ∣ q_of de) := by
      have hcop_pb : Nat.Coprime p_bad (q_of de) := by
        refine hp_copW₀.symm.mul_right (Nat.Coprime.prod_right (fun j _ => ?_))
        exact coprime_lcm_right_two
          ((hd'_c j).2.2.coprime_dvd_right (dvd_mul_left p_bad W₀)).symm
          ((he'_c j).2.2.coprime_dvd_right (dvd_mul_left p_bad W₀)).symm
      exact hp_bad.coprime_iff_not_dvd.mp hcop_pb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, Nat.mul_le_mul_left W₀ hlcm_le⟩, hnot_pbad⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_Q, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hq_ne0 : q ≠ 0 := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
  have hcongr : (∑ de ∈ P_cross.filter (fun de => q_of de = q),
        (maxThetaAPDiscrepancy (2 * X + h_vec m) (q_of de) +
          maxThetaAPDiscrepancy (X + h_vec m) (q_of de))) =
      ((P_cross.filter (fun de => q_of de = q)).card : ℝ) *
        (maxThetaAPDiscrepancy (2 * X + h_vec m) q + maxThetaAPDiscrepancy (X + h_vec m) q) := by
    rw [Finset.sum_congr rfl (fun de hde => by rw [(Finset.mem_filter.mp hde).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hcongr, ← mul_add]
  have hsub_div : P_cross.filter (fun de => q_of de = q) ⊆
      (Fintype.piFinset (fun _ : Fin k => q.divisors)) ×ˢ
        (Fintype.piFinset (fun _ : Fin k => q.divisors)) := by
    intro de hde
    have hq_eq : q_of de = q := (Finset.mem_filter.mp hde).2
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),
      Fintype.mem_piFinset.mpr (fun j => ?_)⟩
    · refine Nat.mem_divisors.mpr ⟨?_, hq_ne0⟩
      rw [← hq_eq]
      exact dvd_trans (Nat.dvd_lcm_left _ _)
        (dvd_trans (Finset.dvd_prod_of_mem (fun i => Nat.lcm (de.1 i) (de.2 i)) (Finset.mem_univ j))
          (dvd_mul_left _ W₀))
    · refine Nat.mem_divisors.mpr ⟨?_, hq_ne0⟩
      rw [← hq_eq]
      exact dvd_trans (Nat.dvd_lcm_right _ _)
        (dvd_trans (Finset.dvd_prod_of_mem (fun i => Nat.lcm (de.1 i) (de.2 i)) (Finset.mem_univ j))
          (dvd_mul_left _ W₀))
  have hcard_le : (P_cross.filter (fun de => q_of de = q)).card ≤ q.divisors.card ^ (2 * k) := by
    calc (P_cross.filter (fun de => q_of de = q)).card
        ≤ ((Fintype.piFinset (fun _ : Fin k => q.divisors)) ×ˢ
            (Fintype.piFinset (fun _ : Fin k => q.divisors))).card :=
          Finset.card_le_card hsub_div
      _ = q.divisors.card ^ (2 * k) := by
          rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← pow_add, two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
    (add_nonneg (maxThetaAPDiscrepancy_nonneg _ _) (maxThetaAPDiscrepancy_nonneg _ _))

/-- Polarization + two-sided Selberg diagonalization + `O(1 / w₀)` decoupling for the rational
two-array `1 / φ(lcm)` bilinear main term `2 B_{Z_F, Z_U}(y_F, y_U) - B_{Z_U, Z_U}(y_U, y_U)`. -/
theorem selberg_S2_twoArray_main_lower {k W w₀ : ℕ}
    (hw₀8 : 8 ≤ w₀) (hw₀_k : 8 * (k * k + k) ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {Z_U Z_F : ℝ} (hZU : 1 ≤ Z_U) (hZUF : Z_U ≤ Z_F)
    {y_F y_U : (Fin (k + 1) → ℕ) → ℝ} {M_F M_U : ℝ}
    (hMF_pos : 0 < M_F) (hMU_pos : 0 < M_U)
    (hy_F_box : ∀ t : Fin (k + 1) → ℕ, (∀ l, 1 ≤ t l ∧ (t l : ℝ) ≤ Z_F) → |y_F t| ≤ M_F)
    (hy_U_box : ∀ t : Fin (k + 1) → ℕ, (∀ l, 1 ≤ t l ∧ (t l : ℝ) ≤ Z_U) → |y_U t| ≤ M_U)
    (m : Fin (k + 1)) :
    let S_1d_F := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z_F⌋₊, (1 : ℝ) / (t.totient : ℝ)
    (∑ r' ∈ decoupledSimplex k W Z_U,
      (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
        (2 *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
         (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
    (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
        (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2)) ≤
    2 *
      (∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_U,
          open Classical in
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_F (m.insertNth 1 d') *
              selbergWeight W Z_U y_U (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) -
    (∑ d' ∈ coupledSimplex k W Z_U,
      ∑ e' ∈ coupledSimplex k W Z_U,
        open Classical in
        if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (selbergWeight W Z_U y_U (m.insertNth 1 d') *
            selbergWeight W Z_U y_U (m.insertNth 1 e')) /
            ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
        else 0) := by
  classical
  intro S_1d_F
  have hw₀2 : 2 ≤ w₀ := by omega
  have hZU0 : 0 ≤ Z_U := by linarith
  have hZF : 1 ≤ Z_F := le_trans hZU hZUF
  have hZF0 : 0 ≤ Z_F := by linarith
  let y_U_ext := truncCoupled W Z_U y_U
  let y_R := fun u : Fin (k + 1) → ℕ => y_F u - y_U_ext u
  have hy_F_coup : ∀ u ∈ coupledSimplex (k + 1) W Z_F, |y_F u| ≤ M_F := by
    intro u hu
    rcases (mem_coupledSimplex hZF0).mp hu with ⟨huc, hup, _⟩
    exact hy_F_box u (fun l => ⟨(huc l).1,
      le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (huc i).1) l) hup⟩)
  have hy_U_coup : ∀ u ∈ coupledSimplex (k + 1) W Z_U, |y_U u| ≤ M_U := by
    intro u hu
    rcases (mem_coupledSimplex hZU0).mp hu with ⟨huc, hup, _⟩
    exact hy_U_box u (fun l => ⟨(huc l).1,
      le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (huc i).1) l) hup⟩)
  have hy_R_coup : ∀ u ∈ coupledSimplex (k + 1) W Z_F, |y_R u| ≤ M_F + M_U := by
    intro u hu
    dsimp [y_R, y_U_ext, truncCoupled]
    refine (abs_sub _ _).trans (add_le_add (hy_F_coup u hu) ?_)
    split_ifs with huU
    · exact hy_U_coup u huU
    · rw [abs_zero]; exact hMU_pos.le
  -- Step 1: Extend both sums over `coupledSimplex k W Z_U` to `coupledSimplex k W Z_F` via `y_U_ext`.
  have hsub_k := coupledSimplex_mono (n := k) (W := W) hZU0 hZUF
  have hlam_ext_zero : ∀ e' : Fin k → ℕ, e' ∉ coupledSimplex k W Z_U →
      selbergWeight W Z_F y_U_ext (m.insertNth 1 e') = 0 := by
    intro e' he'
    rw [selbergWeight_truncCoupled_eq hZU0 hZUF]
    exact selbergWeight_eq_zero_of_not_mem (fun h => he' ((insertNth_one_mem_coupledSimplex_iff hZU0 m e').mp h))
  have hext_FU :
      (∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_U,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_F (m.insertNth 1 d') *
              selbergWeight W Z_U y_U (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
      ∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_F,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_F (m.insertNth 1 d') *
              selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0 := by
    refine Finset.sum_congr rfl (fun d' _ => ?_)
    have hrw : ∀ e' ∈ coupledSimplex k W Z_U,
        (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (selbergWeight W Z_F y_F (m.insertNth 1 d') *
            selbergWeight W Z_U y_U (m.insertNth 1 e')) /
            ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
        else 0) =
        (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (selbergWeight W Z_F y_F (m.insertNth 1 d') *
            selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
            ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
        else 0) := by
      intro e' _
      rw [selbergWeight_truncCoupled_eq hZU0 hZUF]
    rw [Finset.sum_congr rfl hrw]
    refine Finset.sum_subset hsub_k (fun e' _ he'not => ?_)
    rw [hlam_ext_zero e' he'not]
    simp
  have hext_UU :
      (∑ d' ∈ coupledSimplex k W Z_U,
        ∑ e' ∈ coupledSimplex k W Z_U,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_U y_U (m.insertNth 1 d') *
              selbergWeight W Z_U y_U (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
      ∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_F,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_U_ext (m.insertNth 1 d') *
              selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0 := by
    have hinner : ∀ d' ∈ coupledSimplex k W Z_U,
        (∑ e' ∈ coupledSimplex k W Z_U,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_U y_U (m.insertNth 1 d') *
              selbergWeight W Z_U y_U (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
        ∑ e' ∈ coupledSimplex k W Z_F,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_U_ext (m.insertNth 1 d') *
              selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0 := by
      intro d' _
      have hrw : ∀ e' ∈ coupledSimplex k W Z_U,
          (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_U y_U (m.insertNth 1 d') *
              selbergWeight W Z_U y_U (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
          (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_U_ext (m.insertNth 1 d') *
              selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) := by
        intro e' _
        dsimp only [y_U_ext]
        rw [selbergWeight_truncCoupled_eq hZU0 hZUF, selbergWeight_truncCoupled_eq hZU0 hZUF]
      rw [Finset.sum_congr rfl hrw]
      refine Finset.sum_subset hsub_k (fun e' _ he'not => ?_)
      rw [hlam_ext_zero e' he'not]
      simp
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_subset hsub_k (fun d' _ hd'not => ?_)
    refine Finset.sum_eq_zero (fun e' _ => ?_)
    rw [hlam_ext_zero d' hd'not]
    simp
  rw [hext_FU, hext_UU]
  -- Step 2: Polarize `2 B(F, U_ext) - B(U_ext, U_ext) = B(F, F) - B(F - U_ext, F - U_ext)`.
  let K_kern : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d' e' =>
    if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
      (1 : ℝ) / ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
    else 0
  have hK_symm : ∀ d' e' : Fin k → ℕ, K_kern d' e' = K_kern e' d' := by
    intro d' e'
    dsimp [K_kern]
    have hcop_iff :
        (∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2)) ↔
          (∀ p : OffDiag k, Nat.Coprime (e' p.1.1) (d' p.1.2)) :=
      ⟨fun h p => (h ⟨(p.1.2, p.1.1), p.2.symm⟩).symm,
       fun h p => (h ⟨(p.1.2, p.1.1), p.2.symm⟩).symm⟩
    have hlcm_eq :
        (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)) =
          ∏ j : Fin k, ((Nat.lcm (e' j) (d' j)).totient : ℝ) :=
      Finset.prod_congr rfl (fun j _ => by rw [Nat.lcm_comm])
    by_cases hc : ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2)
    · have hc' := hcop_iff.mp hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc'), hlcm_eq]
    · have hc' : ¬ (∀ p : OffDiag k, Nat.Coprime (e' p.1.1) (d' p.1.2)) :=
        fun h => hc (hcop_iff.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]
  have hpolar :
      2 *
        (∑ d' ∈ coupledSimplex k W Z_F,
          ∑ e' ∈ coupledSimplex k W Z_F,
            if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
              (selbergWeight W Z_F y_F (m.insertNth 1 d') *
                selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
                ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
            else 0) -
      (∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_F,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_U_ext (m.insertNth 1 d') *
              selbergWeight W Z_F y_U_ext (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
      (∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_F,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_F (m.insertNth 1 d') *
              selbergWeight W Z_F y_F (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) -
      (∑ d' ∈ coupledSimplex k W Z_F,
        ∑ e' ∈ coupledSimplex k W Z_F,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z_F y_R (m.insertNth 1 d') *
              selbergWeight W Z_F y_R (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) := by
    let a : (Fin k → ℕ) → ℝ := fun d' => selbergWeight W Z_F y_F (m.insertNth 1 d')
    let b : (Fin k → ℕ) → ℝ := fun d' => selbergWeight W Z_F y_U_ext (m.insertNth 1 d')
    have hrw_K : ∀ (u v : (Fin k → ℕ) → ℝ) (d' e' : Fin k → ℕ),
        (if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (u d' * v e') / ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
        else 0) = u d' * v e' * K_kern d' e' := by
      intro u v d' e'
      dsimp [K_kern]
      split_ifs <;> ring
    let r_fn : (Fin k → ℕ) → ℝ := fun d' => a d' - b d'
    have hrw_F : ∀ d' : Fin k → ℕ, selbergWeight W Z_F y_F (m.insertNth 1 d') = a d' :=
      fun _ => rfl
    have hrw_U : ∀ d' : Fin k → ℕ, selbergWeight W Z_F y_U_ext (m.insertNth 1 d') = b d' :=
      fun _ => rfl
    have hrw_R : ∀ d' : Fin k → ℕ, selbergWeight W Z_F y_R (m.insertNth 1 d') = r_fn d' :=
      fun d' => selbergWeight_sub y_F y_U_ext (m.insertNth 1 d')
    simp_rw [hrw_R, hrw_F, hrw_U, hrw_K]
    dsimp only [r_fn]
    have hcomm_ab :
        (∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F, b d' * a e' * K_kern d' e') =
        ∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F, a d' * b e' * K_kern d' e' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d' _ => Finset.sum_congr rfl (fun e' _ => ?_))
      rw [hK_symm e' d']
      ring
    have hexp_R :
        (∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F,
          (a d' - b d') * (a e' - b e') * K_kern d' e') =
        (∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F, a d' * a e' * K_kern d' e') -
        (∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F, a d' * b e' * K_kern d' e') -
        (∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F, b d' * a e' * K_kern d' e') +
        (∑ d' ∈ coupledSimplex k W Z_F, ∑ e' ∈ coupledSimplex k W Z_F, b d' * b e' * K_kern d' e') := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [hexp_R, hcomm_ab]
    ring
  rw [hpolar]
  -- Step 3: Apply `selberg_S2_quadratic_lower_bound` to `y_F` and `selberg_S2_quadratic_upper_bound` to `y_R`.
  have hlow_F := selberg_S2_quadratic_lower_bound hw₀8 hw₀_k hW_wheel hZF hMF_pos.le hy_F_coup m
  have hup_R := selberg_S2_quadratic_upper_bound hw₀8 hw₀_k hW_wheel hZF
    (add_nonneg hMF_pos.le hMU_pos.le) hy_R_coup m
  have hfib_diff :
      (∑ v ∈ coupledSimplex k W Z_F,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z_F y_F m v) ^ 2) -
      (∑ v ∈ coupledSimplex k W Z_F,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z_F y_R m v) ^ 2) =
      (∑ v ∈ coupledSimplex k W Z_U,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z_F y_F m v) ^ 2) -
      (∑ v ∈ coupledSimplex k W Z_U,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z_F y_F m v - coupledFiberSum W Z_U y_U m v) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hzero_outside :
        ∀ v ∈ coupledSimplex k W Z_F, v ∉ coupledSimplex k W Z_U →
          (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
            (coupledFiberSum W Z_F y_F m v) ^ 2 -
          (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
            (coupledFiberSum W Z_F y_R m v) ^ 2 = 0 := by
      intro v hvF hvU
      have hsub_eq := coupledFiberSum_sub (W := W) (Z := Z_F) y_F y_U_ext m v
      have htr_eq := coupledFiberSum_truncCoupled_eq hZU0 hZUF y_U m hvF
      simp only [hvU, ↓reduceIte] at htr_eq
      change (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z_F y_F m v) ^ 2 -
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z_F (fun u => y_F u - y_U_ext u) m v) ^ 2 = 0
      rw [hsub_eq, htr_eq, sub_zero, sub_self]
    rw [← Finset.sum_subset hsub_k hzero_outside]
    refine Finset.sum_congr rfl (fun v hvU => ?_)
    have hvF : v ∈ coupledSimplex k W Z_F := hsub_k hvU
    have hsub_eq := coupledFiberSum_sub (W := W) (Z := Z_F) y_F y_U_ext m v
    have htr_eq := coupledFiberSum_truncCoupled_eq hZU0 hZUF y_U m hvF
    simp only [hvU, ↓reduceIte] at htr_eq
    change _ = _
    rw [hsub_eq, htr_eq]
  -- Step 4: Decouple both `coupledSimplex k W Z_U` sums via `decoupled_minus_coupled_marginalFiber_sq_le`.
  let f_F : (Fin (k + 1) → ℕ) → ℝ :=
    fun t => if ∀ l : Fin (k + 1), 1 ≤ t l ∧ (t l : ℝ) ≤ Z_F then y_F t else 0
  let f_U : (Fin (k + 1) → ℕ) → ℝ :=
    fun t => if (∀ l : Fin (k + 1), 1 ≤ t l) ∧ ((∏ l : Fin (k + 1), t l : ℕ) : ℝ) ≤ Z_U then
      y_U t else 0
  let f_R : (Fin (k + 1) → ℕ) → ℝ := fun t => f_F t - f_U t
  have hf_F_le : ∀ t : Fin (k + 1) → ℕ, |f_F t| ≤ M_F := by
    intro t; dsimp [f_F]
    split_ifs with ht
    · exact hy_F_box t ht
    · rw [abs_zero]; exact hMF_pos.le
  have hf_U_le : ∀ t : Fin (k + 1) → ℕ, |f_U t| ≤ M_U := by
    intro t; dsimp [f_U]
    split_ifs with ht
    · exact hy_U_box t (fun l => ⟨ht.1 l,
        le_trans (by exact_mod_cast prod_ge_coord_of_pos ht.1 l) ht.2⟩)
    · rw [abs_zero]; exact hMU_pos.le
  have hf_R_le : ∀ t : Fin (k + 1) → ℕ, |f_R t| ≤ M_F + M_U :=
    fun t => (abs_sub _ _).trans (add_le_add (hf_F_le t) (hf_U_le t))
  have hf_F_agree :
      ∀ r' ∈ decoupledSimplex k W Z_U,
        ∀ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
          f_F (m.insertNth rₘ r') = y_F (m.insertNth rₘ r') := by
    intro r' hr' rₘ hrₘ
    rcases (mem_decoupledSimplex hZU0).mp hr' with ⟨hr'_c, hr'_p⟩
    rcases mem_sqFreeCoprimeIcc.mp hrₘ with ⟨hrₘ1, hrₘ_le, _, _⟩
    have hP_ge1 : (1 : ℝ) ≤ ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
      exact_mod_cast Finset.one_le_prod (fun j _ => (hr'_c j).1)
    have hrₘ_ZF : (rₘ : ℝ) ≤ Z_F :=
      le_trans ((Nat.le_floor_iff (div_nonneg hZF0 (le_trans zero_le_one hP_ge1))).mp hrₘ_le)
        (div_le_self hZF0 hP_ge1)
    have hbox : ∀ l : Fin (k + 1),
        1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l ∧
          ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) ≤ Z_F := by
      intro l
      refine m.succAboveCases ?_ ?_ l
      · rw [Fin.insertNth_apply_same]; exact ⟨hrₘ1, hrₘ_ZF⟩
      · intro j
        rw [Fin.insertNth_apply_succAbove]
        exact ⟨(hr'_c j).1,
          le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (hr'_c i).1) j)
            (le_trans hr'_p hZUF)⟩
    dsimp [f_F]; exact ite_eq_left_of_eq_true _ _ (eq_true hbox)
  have hf_U_sum_dec :
      ∀ r' ∈ decoupledSimplex k W Z_U,
        (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
          f_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) =
        ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
          y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ) := by
    intro r' hr'
    rcases (mem_decoupledSimplex hZU0).mp hr' with ⟨hr'_c, _⟩
    have hP_pos : (0 : ℝ) < ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun j _ => (hr'_c j).1)
    have hsub_rm :
        sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊ ⊆
          sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊ :=
      sqFreeCoprimeIcc_mono (Nat.floor_mono (div_le_div_of_nonneg_right hZUF hP_pos.le))
    have hall1 : ∀ rₘ : ℕ, 1 ≤ rₘ → ∀ l : Fin (k + 1),
        1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l := by
      intro rₘ hrₘ1 l
      refine m.succAboveCases ?_ ?_ l
      · simpa [Fin.insertNth_apply_same] using hrₘ1
      · intro j; simpa [Fin.insertNth_apply_succAbove] using (hr'_c j).1
    have hprod_ins : ∀ rₘ : ℕ,
        ((∏ l : Fin (k + 1), (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℕ) : ℝ) =
          (rₘ : ℝ) * ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
      intro rₘ
      rw [Fin.prod_univ_succAbove _ m]
      simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    symm
    refine (Finset.sum_congr rfl (fun rₘ hrₘ => ?_)).trans
      (Finset.sum_subset hsub_rm (fun rₘ hrₘF hrₘU => ?_))
    · rcases mem_sqFreeCoprimeIcc.mp hrₘ with ⟨hrₘ1, hrₘ_le, _, _⟩
      have hle_ZU : ((∏ l : Fin (k + 1), (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℕ) : ℝ) ≤ Z_U := by
        rw [hprod_ins rₘ, ← le_div_iff₀ hP_pos]
        exact (Nat.le_floor_iff (div_nonneg hZU0 hP_pos.le)).mp hrₘ_le
      have hcond : (∀ l, 1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l) ∧
          ((∏ l, (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℕ) : ℝ) ≤ Z_U :=
        ⟨hall1 rₘ hrₘ1, hle_ZU⟩
      dsimp [f_U]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    · rcases mem_sqFreeCoprimeIcc.mp hrₘF with ⟨hrₘ1, _, hsq, hW⟩
      have hnot_le : ¬ (((∏ l, (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℕ) : ℝ) ≤ Z_U) := by
        intro hle
        apply hrₘU
        rw [hprod_ins rₘ, ← le_div_iff₀ hP_pos] at hle
        exact mem_sqFreeCoprimeIcc.mpr
          ⟨hrₘ1, (Nat.le_floor_iff (div_nonneg hZU0 hP_pos.le)).mpr hle, hsq, hW⟩
      dsimp [f_U]
      have hnot : ¬ ((∀ l, 1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l) ∧
          ((∏ l, (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℕ) : ℝ) ≤ Z_U) :=
        fun h => hnot_le h.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_div]
  have hf_U_sum_coup :
      ∀ v ∈ coupledSimplex k W Z_U,
        (∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
            (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (v j)),
          f_U (m.insertNth rₘ v) / (rₘ.totient : ℝ)) =
        coupledFiberSum W Z_U y_U m v := by
    intro v hv
    have hv_dec : v ∈ decoupledSimplex k W Z_U := Finset.filter_subset _ _ hv
    rcases (mem_decoupledSimplex hZU0).mp hv_dec with ⟨hv_c, _⟩
    have hP_pos : (0 : ℝ) < ((∏ j : Fin k, v j : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun j _ => (hv_c j).1)
    have hsub_rm :
        (sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
          (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (v j)) ⊆
        (sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
          (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (v j)) :=
      Finset.filter_subset_filter _
        (sqFreeCoprimeIcc_mono (Nat.floor_mono (div_le_div_of_nonneg_right hZUF hP_pos.le)))
    have hall1 : ∀ rₘ : ℕ, 1 ≤ rₘ → ∀ l : Fin (k + 1),
        1 ≤ (m.insertNth rₘ v : Fin (k + 1) → ℕ) l := by
      intro rₘ hrₘ1 l
      refine m.succAboveCases ?_ ?_ l
      · simpa [Fin.insertNth_apply_same] using hrₘ1
      · intro j; simpa [Fin.insertNth_apply_succAbove] using (hv_c j).1
    have hprod_ins : ∀ rₘ : ℕ,
        ((∏ l : Fin (k + 1), (m.insertNth rₘ v : Fin (k + 1) → ℕ) l : ℕ) : ℝ) =
          (rₘ : ℝ) * ((∏ j : Fin k, v j : ℕ) : ℝ) := by
      intro rₘ
      rw [Fin.prod_univ_succAbove _ m]
      simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    unfold coupledFiberSum
    symm
    refine (Finset.sum_congr rfl (fun rₘ hrₘ => ?_)).trans
      (Finset.sum_subset hsub_rm (fun rₘ hrₘF hrₘU => ?_))
    · rcases mem_sqFreeCoprimeIcc.mp (Finset.mem_filter.mp hrₘ).1 with ⟨hrₘ1, hrₘ_le, _, _⟩
      have hle_ZU : ((∏ l : Fin (k + 1), (m.insertNth rₘ v : Fin (k + 1) → ℕ) l : ℕ) : ℝ) ≤ Z_U := by
        rw [hprod_ins rₘ, ← le_div_iff₀ hP_pos]
        exact (Nat.le_floor_iff (div_nonneg hZU0 hP_pos.le)).mp hrₘ_le
      dsimp [f_U]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hall1 rₘ hrₘ1, hle_ZU⟩)]
    · rcases Finset.mem_filter.mp hrₘF with ⟨hrₘ_icc, hcop_v⟩
      rcases mem_sqFreeCoprimeIcc.mp hrₘ_icc with ⟨hrₘ1, _, hsq, hW⟩
      have hnot_le : ¬ (((∏ l, (m.insertNth rₘ v : Fin (k + 1) → ℕ) l : ℕ) : ℝ) ≤ Z_U) := by
        intro hle
        apply hrₘU
        rw [hprod_ins rₘ, ← le_div_iff₀ hP_pos] at hle
        exact Finset.mem_filter.mpr
          ⟨mem_sqFreeCoprimeIcc.mpr
            ⟨hrₘ1, (Nat.le_floor_iff (div_nonneg hZU0 hP_pos.le)).mpr hle, hsq, hW⟩, hcop_v⟩
      dsimp [f_U]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot_le h.2)), zero_div]
  have hdec_F := decoupled_minus_coupled_marginalFiber_sq_le hw₀2 hW_wheel m hZU hZUF
    hMF_pos.le hf_F_le
  have hdec_R := decoupled_minus_coupled_marginalFiber_sq_le hw₀2 hW_wheel m hZU hZUF
    (add_nonneg hMF_pos.le hMU_pos.le) hf_R_le
  have hdec_F_lhs :
      (∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            f_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) =
      ∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl (fun r' hr' => ?_)
    congr 2
    exact Finset.sum_congr rfl (fun rₘ hrₘ => by rw [hf_F_agree r' hr' rₘ hrₘ])
  have hdec_F_rhs :
      (∑ v ∈ coupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((v j).totient : ℝ)) *
          (∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
              (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (v j)),
            f_F (m.insertNth rₘ v) / (rₘ.totient : ℝ)) ^ 2) =
      ∑ v ∈ coupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((v j).totient : ℝ)) *
          (coupledFiberSum W Z_F y_F m v) ^ 2 := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    unfold coupledFiberSum
    congr 2
    exact Finset.sum_congr rfl (fun rₘ hrₘ => by
      rw [hf_F_agree v (Finset.filter_subset _ _ hv) rₘ (Finset.mem_filter.mp hrₘ).1])
  have hdec_R_lhs :
      (∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            f_R (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) =
      ∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          ((∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
           (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ))) ^ 2 := by
    refine Finset.sum_congr rfl (fun r' hr' => ?_)
    congr 2
    dsimp [f_R]
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, hf_U_sum_dec r' hr']
    congr 1
    exact Finset.sum_congr rfl (fun rₘ hrₘ => by rw [hf_F_agree r' hr' rₘ hrₘ])
  have hdec_R_rhs :
      (∑ v ∈ coupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((v j).totient : ℝ)) *
          (∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
              (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (v j)),
            f_R (m.insertNth rₘ v) / (rₘ.totient : ℝ)) ^ 2) =
      ∑ v ∈ coupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((v j).totient : ℝ)) *
          (coupledFiberSum W Z_F y_F m v - coupledFiberSum W Z_U y_U m v) ^ 2 := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    congr 2
    dsimp [f_R]
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, hf_U_sum_coup v hv]
    congr 1
    unfold coupledFiberSum
    exact Finset.sum_congr rfl (fun rₘ hrₘ => by
      rw [hf_F_agree v (Finset.filter_subset _ _ hv) rₘ (Finset.mem_filter.mp hrₘ).1])
  rw [hdec_F_lhs, hdec_F_rhs] at hdec_F
  rw [hdec_R_lhs, hdec_R_rhs] at hdec_R
  have hdec_F_lo := (le_abs_self _).trans hdec_F
  have hdec_R_hi := neg_le_of_abs_le hdec_R
  have hdec_diff_id :
      (∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
      (∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          ((∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
           (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ))) ^ 2) =
      ∑ r' ∈ decoupledSimplex k W Z_U,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (2 *
            (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
            (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
           (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have herr_ring :
      ((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 2)) +
      ((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * (M_F + M_U) ^ 2 * S_1d_F ^ (k + 2)) +
      ((((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2) * S_1d_F ^ (k + 2)) +
      ((((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2)) =
      (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
          (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2)) := by ring
  linarith [hlow_F, hup_R, hfib_diff, hdec_F_lo, hdec_R_hi, hdec_diff_id, herr_ring]

/-! ## Section 5: 1D + `k`D Lattice-to-Continuum Asymptotics for Two-Array Marginal Integrals -/

/-- `m`-th continuum two-array marginal functional
`∫_{β Δ_k} (2 * marginalFiberIntegral α m F s * marginalFiberIntegral β m U s - (marginalFiberIntegral β m U s)^2) ds`. -/
noncomputable def twoArrayMarginalEnergy {k : ℕ} (α β : ℝ) (m : Fin (k + 1))
    (F U : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∫ s in dilatedSimplex k β,
    (2 * marginalFiberIntegral α m F s * marginalFiberIntegral β m U s -
      (marginalFiberIntegral β m U s) ^ 2)

/-- Total two-array marginal prime numerator `∑_m twoArrayMarginalEnergy α β m F U`. -/
noncomputable def totalTwoArrayMarginalEnergy {k : ℕ} (α β : ℝ)
    (F U : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∑ m : Fin (k + 1), twoArrayMarginalEnergy α β m F U

/-- Uniform `O(1)` 1D lattice-to-integral approximation for the decoupled marginal fiber sum of
any `IsCoordPolynomial (k + 1)` at scale `γ ≥ β > 0` over `r' ∈ decoupledSimplex k W Z_base`. -/
theorem decoupledFiber_coordPoly_approx {k : ℕ} (ω_max : ℕ) (m : Fin (k + 1))
    {β γ : ℝ} (hβ_pos : 0 < β) (hβγ : β ≤ γ)
    {P : (Fin (k + 1) → ℝ) → ℝ} (hP : IsCoordPolynomial (k + 1) P) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ {W : ℕ} {R Z_base Z_top : ℝ},
        1 ≤ W → W.primeFactors.card ≤ ω_max → 1 ≤ Real.log R →
        1 ≤ Z_base → Z_base ≤ Z_top →
        Real.log Z_base = β * Real.log R →
        Real.log Z_top = γ * Real.log R →
        ∀ r' ∈ decoupledSimplex k W Z_base,
          |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              P (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
                (rₘ.totient : ℝ)) -
            (((W.totient : ℝ) / (W : ℝ)) * Real.log R) *
              marginalFiberIntegral γ m P (fun j => Real.log (r' j : ℝ) / Real.log R)| ≤
          C_P := by
  classical
  have hγ_pos : 0 < γ := lt_of_lt_of_le hβ_pos hβγ
  rcases hP.exists_monomial_sum with ⟨S_mon, coeff, hP_eq⟩
  let B_coord : ℝ := max 1 β
  let C_P : ℝ := 1 + ∑ e ∈ S_mon,
    |coeff e| * B_coord ^ (∑ j : Fin k, e (m.succAbove j)) *
      (totientLogErrConst ω_max (e m) * (1 + γ) ^ (e m))
  have hCP_pos : 0 < C_P := by
    have hsum_nn : 0 ≤ ∑ e ∈ S_mon,
        |coeff e| * B_coord ^ (∑ j : Fin k, e (m.succAbove j)) *
          (totientLogErrConst ω_max (e m) * (1 + γ) ^ (e m)) :=
      Finset.sum_nonneg (fun e _ => mul_nonneg
        (mul_nonneg (abs_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_left 1 β)) _))
        (mul_nonneg (totientLogErrConst_pos ω_max (e m)).le (pow_nonneg (by linarith) _)))
    dsimp [C_P]; linarith
  refine ⟨C_P, hCP_pos, ?_⟩
  intro W R Z_base Z_top hW1 hWω hlogR1 hZb1 hZbt hlogZb hlogZt r' hr'
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hlogR1
  have hZb0 : 0 ≤ Z_base := le_trans zero_le_one hZb1
  rcases (mem_decoupledSimplex hZb0).mp hr' with ⟨hr'_c, hr'_p⟩
  let s_r : Fin k → ℝ := fun j => Real.log (r' j : ℝ) / Real.log R
  have hs_nn : ∀ j : Fin k, 0 ≤ s_r j := fun j =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hr'_c j).1)) hlogR_pos.le
  have hs_le_B : ∀ j : Fin k, s_r j ≤ B_coord := by
    intro j
    have hj_le : r' j ≤ ∏ i : Fin k, r' i := prod_ge_coord_of_pos (fun i => (hr'_c i).1) j
    have hlog_le : Real.log (r' j : ℝ) ≤ β * Real.log R := by
      rw [← hlogZb]
      exact Real.log_le_log (by exact_mod_cast (hr'_c j).1)
        (le_trans (by exact_mod_cast hj_le) hr'_p)
    have h1 : s_r j ≤ β := (div_le_iff₀ hlogR_pos).mpr hlog_le
    exact le_trans h1 (le_max_right 1 β)
  let P_nat : ℕ := ∏ j : Fin k, r' j
  have hP1 : 1 ≤ P_nat := Finset.one_le_prod (fun j _ => (hr'_c j).1)
  have hP_pos : (0 : ℝ) < (P_nat : ℝ) := by exact_mod_cast hP1
  have hP_le_Zt : (P_nat : ℝ) ≤ Z_top := le_trans hr'_p hZbt
  let Z_rem : ℝ := Z_top / (P_nat : ℝ)
  have hZrem1 : 1 ≤ Z_rem := (one_le_div hP_pos).mpr hP_le_Zt
  have hZrem_le_Zt : Z_rem ≤ Z_top := div_le_self (le_trans hZb0 hZbt) (by exact_mod_cast hP1)
  have hlogP : Real.log (P_nat : ℝ) = (∑ j : Fin k, s_r j) * Real.log R := by
    dsimp [P_nat, s_r]
    rw [Nat.cast_prod, Real.log_prod (fun j _ => by exact_mod_cast (Nat.pos_of_ne_zero (by have := (hr'_c j).1; omega)).ne'),
      ← Finset.sum_div, div_mul_cancel₀ _ hlogR_pos.ne']
  have hlogZrem : Real.log Z_rem = (γ - ∑ j : Fin k, s_r j) * Real.log R := by
    dsimp [Z_rem]
    rw [Real.log_div (lt_of_lt_of_le zero_lt_one (le_trans hZb1 hZbt)).ne' hP_pos.ne',
      hlogZt, hlogP]
    ring
  -- Express both the discrete fiber sum and `marginalFiberIntegral` as sums over `e ∈ S_mon`.
  have hdisc_sum :
      (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
        P (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
          (rₘ.totient : ℝ)) =
      ∑ e ∈ S_mon,
        coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
          ((1 / (Real.log R) ^ (e m)) *
            ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
              (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) := by
    simp_rw [hP_eq, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun rₘ _ => ?_)
    have hprod_l :
        (∏ l : Fin (k + 1),
          (Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) ^ (e l)) =
        (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
          ((Real.log (rₘ : ℝ)) ^ (e m) / (Real.log R) ^ (e m)) := by
      rw [Fin.prod_univ_succAbove _ m, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      rw [div_pow, mul_comm]
    rw [hprod_l]
    ring
  have hint_sum :
      marginalFiberIntegral γ m P s_r =
      ∑ e ∈ S_mon,
        coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
          ((γ - ∑ j : Fin k, s_r j) ^ (e m + 1) / ((e m : ℝ) + 1)) := by
    have hP_ins : ∀ u : ℝ,
        P (m.insertNth u s_r) =
          ∑ e ∈ S_mon,
            (coeff e * ∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) * u ^ (e m) := by
      intro u
      rw [hP_eq]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Fin.prod_univ_succAbove _ m, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      ring
    unfold marginalFiberIntegral
    simp_rw [hP_ins]
    rw [intervalIntegral.integral_finsetSum (fun e _ =>
      (continuous_const.mul (continuous_pow (e m))).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  change |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊, _) - _| ≤ C_P
  rw [hdisc_sum, hint_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_e :
      ∀ e ∈ S_mon,
        |coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
            ((1 / (Real.log R) ^ (e m)) *
              ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
                (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) -
          (((W.totient : ℝ) / (W : ℝ)) * Real.log R) *
            (coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
              ((γ - ∑ j : Fin k, s_r j) ^ (e m + 1) / ((e m : ℝ) + 1)))| ≤
        |coeff e| * B_coord ^ (∑ j : Fin k, e (m.succAbove j)) *
          (totientLogErrConst ω_max (e m) * (1 + γ) ^ (e m)) := by
    intro e _
    have h1d := sum_totient_inv_log_pow_approx hW1 hWω (e m) hZrem1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊Z_rem⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (Real.log (r : ℝ)) ^ (e m) / (r.totient : ℝ)) =
        ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
          (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ) := rfl
    rw [hconv] at h1d
    have hfactor :
        coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
          ((1 / (Real.log R) ^ (e m)) *
            ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
              (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) -
        (((W.totient : ℝ) / (W : ℝ)) * Real.log R) *
          (coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))) *
            ((γ - ∑ j : Fin k, s_r j) ^ (e m + 1) / ((e m : ℝ) + 1))) =
        (coeff e * (∏ j : Fin k, (s_r j) ^ (e (m.succAbove j)))) *
          ((1 / (Real.log R) ^ (e m)) *
            ((∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
                (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) -
              ((W.totient : ℝ) / (W : ℝ)) *
                ((Real.log Z_rem) ^ (e m + 1) / ((e m : ℝ) + 1)))) := by
      rw [hlogZrem, mul_pow, pow_succ]
      have hne : (Real.log R) ^ (e m) ≠ 0 := (pow_pos hlogR_pos _).ne'
      field_simp [hne]
      ring
    rw [hfactor, abs_mul, abs_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr (pow_pos hlogR_pos (e m)))]
    have hprod_le :
        |∏ j : Fin k, (s_r j) ^ (e (m.succAbove j))| ≤
          B_coord ^ (∑ j : Fin k, e (m.succAbove j)) := by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => pow_nonneg (hs_nn j) _)),
        ← Finset.prod_pow_eq_pow_sum]
      exact finset_prod_le_prod_two (fun j _ => pow_nonneg (hs_nn j) _)
        (fun j _ => pow_le_pow_left₀ (hs_nn j) (hs_le_B j) _)
    have herr_div :
        (1 / (Real.log R) ^ (e m)) *
          |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_rem⌋₊,
              (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) -
            ((W.totient : ℝ) / (W : ℝ)) *
              ((Real.log Z_rem) ^ (e m + 1) / ((e m : ℝ) + 1))| ≤
        totientLogErrConst ω_max (e m) * (1 + γ) ^ (e m) := by
      have h1 := mul_le_mul_of_nonneg_left h1d (one_div_nonneg.mpr (pow_nonneg hlogR_pos.le (e m)))
      refine h1.trans ?_
      have hlogZrem_le : Real.log Z_rem ≤ γ * Real.log R := by
        rw [← hlogZt]
        exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hZrem1) hZrem_le_Zt
      have hrat : (1 + Real.log Z_rem) / Real.log R ≤ 1 + γ := by
        rw [div_le_iff₀ hlogR_pos]
        linarith
      calc (1 / (Real.log R) ^ (e m)) *
              (totientLogErrConst ω_max (e m) * (1 + Real.log Z_rem) ^ (e m))
          = totientLogErrConst ω_max (e m) * ((1 + Real.log Z_rem) / Real.log R) ^ (e m) := by
            rw [div_pow]; ring
        _ ≤ totientLogErrConst ω_max (e m) * (1 + γ) ^ (e m) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀
                (div_nonneg (by linarith [Real.log_nonneg hZrem1]) hlogR_pos.le) hrat _)
              (totientLogErrConst_pos ω_max (e m)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)) herr_div
      (by positivity)
      (mul_nonneg (abs_nonneg _)
        (pow_nonneg (le_trans zero_le_one (le_max_left 1 β)) _))
  refine (Finset.sum_le_sum hper_e).trans ?_
  dsimp [C_P]; linarith

/-- Complete `k`-dimensional lattice-to-continuum approximation for the decoupled two-array
marginal sum over `decoupledSimplex k W Z_U`. -/
theorem twoArray_marginal_lattice_approx {k : ℕ} (hk : 1 ≤ k) (ω_max : ℕ) (m : Fin (k + 1))
    {α β : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U) :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {W : ℕ} {R Z_U Z_F : ℝ},
        1 ≤ W → W.primeFactors.card ≤ ω_max → 1 ≤ Real.log R →
        1 ≤ Z_U → Z_U ≤ Z_F →
        Real.log Z_U = β * Real.log R →
        Real.log Z_F = α * Real.log R →
        |(∑ r' ∈ decoupledSimplex k W Z_U,
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (2 *
                (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) / (rₘ.totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) / (rₘ.totient : ℝ)) -
               (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) / (rₘ.totient : ℝ)) ^ 2)) -
          (((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ (k + 2) *
            twoArrayMarginalEnergy α β m F U| ≤
        C_J * (1 + Real.log R) ^ (k + 1) := by
  classical
  let F_t := marginalFiberIntegral α m F
  let U_t := marginalFiberIntegral β m U
  have hFt : IsCoordPolynomial k F_t := hF.marginalFiberIntegral α m
  have hUt : IsCoordPolynomial k U_t := hU.marginalFiberIntegral β m
  let G_m : (Fin k → ℝ) → ℝ := fun s => 2 * F_t s * U_t s - (U_t s) ^ 2
  have hGm : IsCoordPolynomial k G_m := by
    have hGm_eq : G_m = fun s => 2 * (F_t s * U_t s) - (U_t s) ^ 2 := by
      ext s; dsimp [G_m]; ring
    rw [hGm_eq]
    exact ((hFt.mul hUt).const_mul 2).sub (hUt.pow 2)
  obtain ⟨C_F, hCF_pos, hCF_app⟩ := decoupledFiber_coordPoly_approx ω_max m hβ_pos hβα hF
  obtain ⟨C_U, hCU_pos, hCU_app⟩ := decoupledFiber_coordPoly_approx ω_max m hβ_pos le_rfl hU
  obtain ⟨M_Ft, hMFt_pos, hMFt_box⟩ := hFt.exists_sup_bound_on_box (le_max_left (1 : ℝ) β)
  obtain ⟨M_Ut, hMUt_pos, hMUt_box⟩ := hUt.exists_sup_bound_on_box (le_max_left (1 : ℝ) β)
  obtain ⟨C_Gm, hCGm_pos, hCGm_app⟩ := simplex_lattice_coordPoly_approx hk ω_max hβ_pos hGm
  let C_tot0 := totientLogErrConst ω_max 0
  have hCtot_pos : 0 < C_tot0 := totientLogErrConst_pos ω_max 0
  let C_pt : ℝ := 2 * C_F * (M_Ut + C_U) + 2 * M_Ft * C_U + C_U * (2 * M_Ut + C_U)
  let C_S : ℝ := β + C_tot0 + 1
  let C_J : ℝ := C_pt * C_S ^ k + C_Gm * (1 + β) ^ (k - 1) + 1
  have hCJ_pos : 0 < C_J := by
    have h1 : 0 ≤ C_pt := by positivity
    have h2 : 0 ≤ C_S := by positivity
    dsimp [C_J]; positivity
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro W R Z_U Z_F hW1 hWω hlogR1 hZU1 hZUF hlogZU hlogZF
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hlogR1
  have hZU0 : 0 ≤ Z_U := le_trans zero_le_one hZU1
  let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * Real.log R
  have hW_rat_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hW_rat_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hW1)).mpr (by exact_mod_cast Nat.totient_le W)
  have huW_nn : 0 ≤ u_W := mul_nonneg hW_rat_nn hlogR_pos.le
  have huW_le_logR : u_W ≤ Real.log R :=
    (mul_le_mul_of_nonneg_right hW_rat_le1 hlogR_pos.le).trans_eq (one_mul _)
  have huW_le_1log : u_W ≤ 1 + Real.log R := by linarith
  -- Bound `∑ t ∈ sqFreeCoprimeIcc W ⌊Z_U⌋₊, 1 / φ(t) ≤ C_S * (1 + log R)`.
  have hS_ZU_le :
      (∑ t ∈ sqFreeCoprimeIcc W ⌊Z_U⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤
        C_S * (1 + Real.log R) := by
    have hap := sum_totient_inv_log_pow_approx hW1 hWω 0 hZU1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊Z_U⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) =
        ∑ t ∈ sqFreeCoprimeIcc W ⌊Z_U⌋₊, (1 : ℝ) / (t.totient : ℝ) := by
      dsimp [sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
    rw [hconv] at hap
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
    have hlo := (le_abs_self _).trans hap
    have hmain : ((W.totient : ℝ) / (W : ℝ)) * Real.log Z_U ≤ β * Real.log R := by
      rw [hlogZU]
      exact (mul_le_mul_of_nonneg_right hW_rat_le1 (by positivity)).trans_eq (one_mul _)
    dsimp [C_S]
    have hβ_nn : 0 ≤ β := hβ_pos.le
    nlinarith [hlo, hmain, hlogR1, hCtot_pos]
  -- Pointwise inner-fiber replacement on `r' ∈ decoupledSimplex k W Z_U`.
  have hinner_replace :
      |(∑ r' ∈ decoupledSimplex k W Z_U,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (2 *
              (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                    Real.log R) / (rₘ.totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                    Real.log R) / (rₘ.totient : ℝ)) -
             (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                    Real.log R) / (rₘ.totient : ℝ)) ^ 2)) -
        u_W ^ 2 *
          (∑ r' ∈ decoupledSimplex k W Z_U,
            G_m (fun j => Real.log (r' j : ℝ) / Real.log R) /
              ∏ j : Fin k, ((r' j).totient : ℝ))| ≤
      C_pt * C_S ^ k * (1 + Real.log R) ^ (k + 1) := by
    have hrw_main :
        u_W ^ 2 *
          (∑ r' ∈ decoupledSimplex k W Z_U,
            G_m (fun j => Real.log (r' j : ℝ) / Real.log R) /
              ∏ j : Fin k, ((r' j).totient : ℝ)) =
        ∑ r' ∈ decoupledSimplex k W Z_U,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (2 * (u_W * F_t (fun j => Real.log (r' j : ℝ) / Real.log R)) *
                (u_W * U_t (fun j => Real.log (r' j : ℝ) / Real.log R)) -
              (u_W * U_t (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      dsimp [G_m]
      ring
    rw [hrw_main, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt :
        ∀ r' ∈ decoupledSimplex k W Z_U,
          |(∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (2 *
                (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) / (rₘ.totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) / (rₘ.totient : ℝ)) -
               (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) /
                      Real.log R) / (rₘ.totient : ℝ)) ^ 2) -
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (2 * (u_W * F_t (fun j => Real.log (r' j : ℝ) / Real.log R)) *
                (u_W * U_t (fun j => Real.log (r' j : ℝ) / Real.log R)) -
               (u_W * U_t (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2)| ≤
          (C_pt * (1 + Real.log R)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) := by
      intro r' hr'
      rcases (mem_decoupledSimplex hZU0).mp hr' with ⟨hr'_c, hr'_p⟩
      let s_r : Fin k → ℝ := fun j => Real.log (r' j : ℝ) / Real.log R
      have hs_box : ∀ j : Fin k, 0 ≤ s_r j ∧ s_r j ≤ max 1 β := by
        intro j
        refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast (hr'_c j).1)) hlogR_pos.le, ?_⟩
        have hj_le : r' j ≤ ∏ i : Fin k, r' i := prod_ge_coord_of_pos (fun i => (hr'_c i).1) j
        have hlog_le : Real.log (r' j : ℝ) ≤ β * Real.log R := by
          rw [← hlogZU]
          exact Real.log_le_log (by exact_mod_cast (hr'_c j).1)
            (le_trans (by exact_mod_cast hj_le) hr'_p)
        exact le_trans ((div_le_iff₀ hlogR_pos).mpr hlog_le) (le_max_right 1 β)
      let dF := ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
        F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
          (rₘ.totient : ℝ)
      let dU := ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
        U (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
          (rₘ.totient : ℝ)
      let mF := u_W * F_t s_r
      let mU := u_W * U_t s_r
      have herrF : |dF - mF| ≤ C_F := hCF_app hW1 hWω hlogR1 hZU1 hZUF hlogZU hlogZF r' hr'
      have herrU : |dU - mU| ≤ C_U := hCU_app hW1 hWω hlogR1 hZU1 le_rfl hlogZU hlogZU r' hr'
      have hmF_le : |mF| ≤ M_Ft * (1 + Real.log R) := by
        dsimp [mF]; rw [abs_mul, abs_of_nonneg huW_nn]
        calc u_W * |F_t s_r| ≤ (1 + Real.log R) * M_Ft :=
              mul_le_mul huW_le_1log (hMFt_box s_r hs_box) (abs_nonneg _) (by linarith)
          _ = M_Ft * (1 + Real.log R) := mul_comm _ _
      have hmU_le : |mU| ≤ M_Ut * (1 + Real.log R) := by
        dsimp [mU]; rw [abs_mul, abs_of_nonneg huW_nn]
        calc u_W * |U_t s_r| ≤ (1 + Real.log R) * M_Ut :=
              mul_le_mul huW_le_1log (hMUt_box s_r hs_box) (abs_nonneg _) (by linarith)
          _ = M_Ut * (1 + Real.log R) := mul_comm _ _
      have hdU_le : |dU| ≤ (M_Ut + C_U) * (1 + Real.log R) := by
        have h1 : |dU| ≤ |mU| + |dU - mU| := by
          have : dU = mU + (dU - mU) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        have hCU_1log : C_U ≤ C_U * (1 + Real.log R) :=
          le_mul_of_one_le_right hCU_pos.le (by linarith)
        linarith
      have hdUmU_le : |dU + mU| ≤ (2 * M_Ut + C_U) * (1 + Real.log R) := by
        have h1 : |dU + mU| ≤ |dU| + |mU| := abs_add_le _ _
        linarith
      have halg :
          (2 * dF * dU - dU ^ 2) - (2 * mF * mU - mU ^ 2) =
          2 * (dF - mF) * dU + 2 * mF * (dU - mU) - (dU - mU) * (dU + mU) := by ring
      have hdiff_le : |(2 * dF * dU - dU ^ 2) - (2 * mF * mU - mU ^ 2)| ≤
          C_pt * (1 + Real.log R) := by
        rw [halg]
        have h1 :=
          (abs_sub (2 * (dF - mF) * dU + 2 * mF * (dU - mU)) ((dU - mU) * (dU + mU))).trans
            (add_le_add (abs_add_le (2 * (dF - mF) * dU) (2 * mF * (dU - mU))) le_rfl)
        simp only [abs_mul, Nat.abs_ofNat] at h1
        have hp1 : 2 * |dF - mF| * |dU| ≤ 2 * C_F * ((M_Ut + C_U) * (1 + Real.log R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left herrF (by norm_num)) hdU_le
            (abs_nonneg _) (by positivity)
        have hp2 : 2 * |mF| * |dU - mU| ≤ 2 * (M_Ft * (1 + Real.log R)) * C_U :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmF_le (by norm_num)) herrU
            (abs_nonneg _) (by positivity)
        have hp3 : |dU - mU| * |dU + mU| ≤ C_U * ((2 * M_Ut + C_U) * (1 + Real.log R)) :=
          mul_le_mul herrU hdUmU_le (abs_nonneg _) hCU_pos.le
        dsimp [C_pt]
        linarith
      have hprod_nn : 0 ≤ ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      rw [← mul_sub, abs_mul, abs_of_nonneg hprod_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hdiff_le hprod_nn
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hsum_prod :
        (∑ r' ∈ decoupledSimplex k W Z_U, ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) ≤
        C_S ^ k * (1 + Real.log R) ^ k := by
      have hsub_pi : decoupledSimplex k W Z_U ⊆
          Fintype.piFinset (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z_U⌋₊) :=
        Finset.filter_subset _ _
      calc (∑ r' ∈ decoupledSimplex k W Z_U, ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
          ≤ ∑ r' ∈ Fintype.piFinset (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z_U⌋₊),
              ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi
              (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
        _ = (∑ t ∈ sqFreeCoprimeIcc W ⌊Z_U⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ k := by
            rw [← Finset.prod_univ_sum (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z_U⌋₊)
              (fun _ t => (1 : ℝ) / (t.totient : ℝ))]
            simp [Finset.prod_const, Finset.card_univ]
        _ ≤ (C_S * (1 + Real.log R)) ^ k :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hS_ZU_le k
        _ = C_S ^ k * (1 + Real.log R) ^ k := mul_pow _ _ _
    calc (C_pt * (1 + Real.log R)) *
            (∑ r' ∈ decoupledSimplex k W Z_U, ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
        ≤ (C_pt * (1 + Real.log R)) * (C_S ^ k * (1 + Real.log R) ^ k) :=
          mul_le_mul_of_nonneg_left hsum_prod (by positivity)
      _ = C_pt * C_S ^ k * (1 + Real.log R) ^ (k + 1) := by
          rw [pow_succ']; ring
  -- Outer `k`-dimensional simplex approximation via `simplex_lattice_coordPoly_approx`.
  have houter :
      |u_W ^ 2 *
          (∑ r' ∈ decoupledSimplex k W Z_U,
            G_m (fun j => Real.log (r' j : ℝ) / Real.log R) /
              ∏ j : Fin k, ((r' j).totient : ℝ)) -
        u_W ^ (k + 2) * twoArrayMarginalEnergy α β m F U| ≤
      C_Gm * (1 + β) ^ (k - 1) * (1 + Real.log R) ^ (k + 1) := by
    have hpow_sp : u_W ^ (k + 2) = u_W ^ 2 * u_W ^ k := by rw [← pow_add]; congr 1; ring
    rw [hpow_sp, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u_W)]
    have hc := hCGm_app hW1 hWω hlogR1 hZU1 hlogZU
    unfold twoArrayMarginalEnergy
    have h1 := mul_le_mul_of_nonneg_left hc (sq_nonneg u_W)
    refine h1.trans ?_
    have huW2 : u_W ^ 2 ≤ (1 + Real.log R) ^ 2 := pow_le_pow_left₀ huW_nn huW_le_1log 2
    have h1Z : 1 + Real.log Z_U ≤ (1 + β) * (1 + Real.log R) := by
      rw [hlogZU]; have := hβ_pos.le; nlinarith [hlogR1]
    have hpowZ : (1 + Real.log Z_U) ^ (k - 1) ≤
        (1 + β) ^ (k - 1) * (1 + Real.log R) ^ (k - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hZU1]) h1Z (k - 1)
    calc u_W ^ 2 * (C_Gm * (1 + Real.log Z_U) ^ (k - 1))
        = C_Gm * (u_W ^ 2 * (1 + Real.log Z_U) ^ (k - 1)) := by ring
      _ ≤ C_Gm * ((1 + Real.log R) ^ 2 * ((1 + β) ^ (k - 1) * (1 + Real.log R) ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul huW2 hpowZ (pow_nonneg (by linarith [Real.log_nonneg hZU1]) _)
              (sq_nonneg _))
            hCGm_pos.le
      _ = C_Gm * (1 + β) ^ (k - 1) * ((1 + Real.log R) ^ ((k - 1) + 2)) := by
          rw [pow_add]; ring
      _ = C_Gm * (1 + β) ^ (k - 1) * (1 + Real.log R) ^ (k + 1) := by
          have hk_eq : (k - 1) + 2 = k + 1 := by omega
          rw [hk_eq]
  refine (abs_sub_le _
    (u_W ^ 2 * (∑ r' ∈ decoupledSimplex k W Z_U,
      G_m (fun j => Real.log (r' j : ℝ) / Real.log R) /
        ∏ j : Fin k, ((r' j).totient : ℝ))) _).trans
      ((add_le_add hinner_replace houter).trans ?_)
  have h1log_pos : 0 ≤ (1 + Real.log R) ^ (k + 1) := pow_nonneg (by linarith) _
  dsimp [C_J]
  nlinarith

/-! ## Section 6: Asymptotic Two-Array Prime Sieve Dominance and Unconditional `DHL` Master Theorem -/

/-- `L²` continuum energy of `F` on the dilated simplex `dilatedSimplex n α`. -/
noncomputable def dilatedSimplexEnergy (n : ℕ) (α : ℝ) (F : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ t in dilatedSimplex n α, (F t) ^ 2

private lemma sixteen_mul_mul_le_pow_four_two {B t : ℝ} (hBt : B ≤ t) (ht4 : 4 ≤ t) :
    16 * B * t ≤ t ^ 4 := by
  have ht0 : 0 ≤ t := by linarith
  have h1 : 16 * B ≤ 4 * 4 * t := by linarith
  have h2 : 4 * 4 * t ≤ t * (t * t) := by nlinarith
  calc 16 * B * t ≤ (t * (t * t)) * t := mul_le_mul_of_nonneg_right (h1.trans h2) ht0
    _ = t ^ 4 := by ring

private lemma self_le_pow_four_two {t : ℝ} (ht : 1 ≤ t) : t ≤ t ^ 4 :=
  le_self_pow₀ ht (by omega)

private lemma fourthRoot_pow_four_self_two {t : ℝ} (ht : 0 ≤ t) : fourthRoot (t ^ 4) = t := by
  unfold fourthRoot
  have hsq : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht]

/-- Public sieve dominance comparison: once `S₁` is bounded by `P_main * (I + δ / (16 m))` and
`S₂` is bounded below by `P_main * ((4 m I + (5/8) δ) * log R)` at `R = X^{1/4} / L^{B_Q + 1}`,
strict pigeonhole dominance `m * log(3X) * S₁ < S₂` holds for sufficiently large `L = log X`. -/
lemma twoArray_strict_sieve_dominance
    {m_target B_Q X : ℕ}
    {I_val δ L t_L R P_main S1_val S2_sum : ℝ}
    (hm : 1 ≤ m_target)
    (hI_pos : 0 < I_val) (hδ_pos : 0 < δ)
    (hL_ge1 : 1 ≤ L) (ht_ge4 : 4 ≤ t_L)
    (htL4 : t_L ^ 4 = L)
    (hlogL_le : Real.log L ≤ 4 * t_L)
    (hlog3X_le : Real.log ((3 * X : ℕ) : ℝ) ≤ L + 2)
    (hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L)
    (ht_dom :
      (256 * ((4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ) +
        (4 * (m_target : ℝ) * I_val + δ) * 2 + 1)) / (3 * δ) ≤ t_L)
    (hP_pos : 0 < P_main)
    (hS1_nn : 0 ≤ S1_val)
    (hS1_bound : S1_val ≤ P_main * (I_val + δ / (16 * (m_target : ℝ))))
    (hS2_bound :
      P_main * ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤ S2_sum) :
    (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val < S2_sum := by
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hlhs_le :
      (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val ≤
      P_main * ((4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4)) := by
    have h1 : (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val ≤
        (m_target : ℝ) * (L + 2) * (P_main * (I_val + δ / (16 * (m_target : ℝ)))) := by
      have ha : (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) ≤ (m_target : ℝ) * (L + 2) :=
        mul_le_mul_of_nonneg_left hlog3X_le hm_pos.le
      exact mul_le_mul ha hS1_bound hS1_nn
        (mul_nonneg hm_pos.le (by linarith only [hL_ge1]))
    have h2 : (m_target : ℝ) * (L + 2) * (P_main * (I_val + δ / (16 * (m_target : ℝ)))) =
        P_main * ((4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4)) := by
      field_simp [hm_pos.ne']
      ring
    rwa [h2] at h1
  have hgap :
      (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4) <
      (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R := by
    let C_neg1 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ)
    let C_neg2 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * 2
    let B₂ : ℝ := (256 * (C_neg1 + C_neg2 + 1)) / (3 * δ)
    have hC1_nn : 0 ≤ C_neg1 := by positivity
    have hC2_nn : 0 ≤ C_neg2 := by positivity
    have ht4_ge : 16 * B₂ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four_two ht_dom ht_ge4
    have h1 : (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) *
        (((B_Q + 1 : ℕ) : ℝ) * Real.log L) ≤ C_neg1 * (4 * t_L) := by
      have ha : 4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤ 4 * (m_target : ℝ) * I_val + δ :=
        by linarith only [hδ_pos]
      have hb : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
        mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
      calc (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * (((B_Q + 1 : ℕ) : ℝ) * Real.log L)
          ≤ (4 * (m_target : ℝ) * I_val + δ) * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) :=
            mul_le_mul ha hb
              (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL_ge1))
              (by positivity)
        _ = C_neg1 * (4 * t_L) := by dsimp [C_neg1]; ring
    have h2 : (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * (2 / 4 : ℝ) ≤ C_neg2 := by
      have hmI_pos : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
      change (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * (2 / 4 : ℝ) ≤
        (4 * (m_target : ℝ) * I_val + δ) * 2
      linarith only [hmI_pos, hδ_pos]
    rw [hlogR_eq]
    have hdiff_id :
        (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) *
          (L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L) -
        (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * ((L + 2) / 4) =
        ((3 / 32 : ℝ) * δ) * L -
          (4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * (((B_Q + 1 : ℕ) : ℝ) * Real.log L) -
          (4 * (m_target : ℝ) * I_val + (2 / 8 : ℝ) * δ) * (2 / 4 : ℝ) := by ring
    have hpos_diff : 0 < ((3 / 32 : ℝ) * δ) * L - C_neg1 * (4 * t_L) - C_neg2 := by
      have hL_lower : 128 * (C_neg1 * t_L + C_neg2 * t_L + t_L) ≤ ((3 / 32 : ℝ) * δ) * L := by
        rw [← htL4]
        calc 128 * (C_neg1 * t_L + C_neg2 * t_L + t_L)
            = ((3 / 32 : ℝ) * δ) * (16 * B₂ * t_L) := by
              dsimp [B₂]; field_simp [hδ_pos.ne']; ring
          _ ≤ ((3 / 32 : ℝ) * δ) * t_L ^ 4 :=
              mul_le_mul_of_nonneg_left ht4_ge (by positivity)
      have hc1_eq : C_neg1 * (4 * t_L) = 4 * (C_neg1 * t_L) := by ring
      have hc1_t : 0 ≤ C_neg1 * t_L := mul_nonneg hC1_nn (by linarith only [ht_ge4])
      have hc2_t : C_neg2 ≤ C_neg2 * t_L := le_mul_of_one_le_right hC2_nn (by linarith only [ht_ge4])
      linarith only [hL_lower, hc1_eq, hc1_t, hc2_t, hC2_nn, ht_ge4]
    linarith only [hdiff_id, h1, h2, hpos_diff]
  exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le (mul_lt_mul_of_pos_left hgap hP_pos) hS2_bound)

/-- **Uniform `S₂` Prime-Correlation Thresholds for Arbitrary Two-Array Polynomial Profiles**:
Whenever `0 < β ≤ α`, `α + β ≤ 2`, and `totalTwoArrayMarginalEnergy α β F U = 4 * m_target * I_val + δ`
with `I_val > 0` and `δ > 0`, there exists a wheel threshold `w₀_S2` such that for **every**
`w₀ ≥ w₀_S2` and every Bombieri–Vinogradov exponent `B_Q`, all sufficiently large scales `X`
yield the asymptotic lower bound on the two-array `primeSieveWeight` prime sum (and strict
dominance over any `S₁` majorant bounded by `(X / W₀) * u_W^{k+1} * (I_val + δ / (16 m_target))`).
Directly reusable for both the pure two-array sieve (`V = 0`, `K = 50`) and the three-array
probed sieve (`V ≠ 0`, `K = 49`). -/
theorem twoArray_S2_uniform_thresholds {k m_target : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m_target)
    {α β : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α) (hαβ2 : α + β ≤ 2)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U)
    {h_v : Fin (k + 1) → ℕ} (hinj : Function.Injective h_v)
    {I_val δ : ℝ} (hI_pos : 0 < I_val) (hδ_pos : 0 < δ)
    (hJ_eq_δ : totalTwoArrayMarginalEnergy α β F U = 4 * (m_target : ℝ) * I_val + δ) :
    ∃ w₀_S2 : ℕ,
      8 ≤ w₀_S2 ∧ (∀ i : Fin (k + 1), h_v i ≤ w₀_S2) ∧
      ∀ {w₀ : ℕ}, w₀_S2 ≤ w₀ →
        ∀ {v₀ : ℕ}, (∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) (wheelModulus w₀)) →
          ∀ (B_Q : ℕ),
            ∃ t_L_S2_min : ℝ, 4 ≤ t_L_S2_min ∧
              ∀ {X p_bad : ℕ},
                32 ≤ X → (∀ i : Fin (k + 1), h_v i ≤ X) →
                t_L_S2_min ^ 4 ≤ Real.log (X : ℝ) →
                4 ≤ fourthRoot (X : ℝ) →
                Nat.Prime p_bad → w₀ < p_bad →
                (∀ {Y Q : ℕ}, X ≤ Y → Y ≤ 3 * X → 1 ≤ Q →
                  (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_Q →
                  (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
                    (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy Y q)) ≤
                    (X : ℝ) / (Real.log (X : ℝ)) ^ (3 * k + 10)) →
                let W₀ := wheelModulus w₀
                let W' := W₀ * p_bad
                let L := Real.log (X : ℝ)
                let R := fourthRoot (X : ℝ) / L ^ (B_Q + 1)
                let u_W := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
                let Z_F := Real.exp (α * Real.log R)
                let Z_U := Real.exp (β * Real.log R)
                let y_F : (Fin (k + 1) → ℕ) → ℝ :=
                  fun r => F (fun l => Real.log (r l : ℝ) / Real.log R)
                let y_U : (Fin (k + 1) → ℕ) → ℝ :=
                  fun r => U (fun l => Real.log (r l : ℝ) / Real.log R)
                let S2_sum :=
                  ∑ m : Fin (k + 1),
                    ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
                      primeLog (n + h_v m) *
                        primeSieveWeight (sieveFactor W' Z_F y_F h_v)
                          (sieveFactor W' Z_U y_U h_v) n
                1 ≤ Real.log R ∧ 1 ≤ u_W ∧
                (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
                  ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤ S2_sum ∧
                (∀ {S1_val : ℝ}, 0 ≤ S1_val →
                  S1_val ≤ (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
                    (I_val + δ / (16 * (m_target : ℝ))) →
                  (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val < S2_sum) := by
  classical
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  have hα_le2 : α ≤ 2 := by linarith
  let J_val : ℝ := totalTwoArrayMarginalEnergy α β F U
  have hJ_pos : 0 < J_val := by
    have hmI : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
    change J_val = 4 * (m_target : ℝ) * I_val + δ at hJ_eq_δ
    linarith only [hmI, hδ_pos, hJ_eq_δ]
  obtain ⟨M_F, hMF_pos, hMF_box⟩ := hF.exists_sup_bound_on_box (le_max_left (1 : ℝ) α)
  obtain ⟨M_U, hMU_pos, hMU_box⟩ := hU.exists_sup_bound_on_box (le_max_left (1 : ℝ) β)
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let C₂ : ℝ :=
    ((k + 1 : ℝ) *
      (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)))) *
      (M_F ^ 2 + (M_F + M_U) ^ 2) * (3 : ℝ) ^ (k + 2)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let w₀_S2 : ℕ :=
    max (max 8 h_max)
      (max (8 * (k * k + k))
        (Nat.ceil (max ((8 * C₂) / δ) ((8 * J_val) / δ)) + 1))
  have hw₀_S2_8 : 8 ≤ w₀_S2 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hw₀_S2_pos : (0 : ℝ) < (w₀_S2 : ℝ) := by positivity
  have hw₀_S2_ceil : max ((8 * C₂) / δ) ((8 * J_val) / δ) ≤ (w₀_S2 : ℝ) := by
    have h1 : Nat.ceil (max ((8 * C₂) / δ) ((8 * J_val) / δ)) ≤ w₀_S2 :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨w₀_S2, hw₀_S2_8,
    fun i => le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro w₀ hw₀_ge v₀ hv₀ B_Q
  have hw₀8 : 8 ≤ w₀ := le_trans hw₀_S2_8 hw₀_ge
  have hw₀2 : 2 ≤ w₀ := by omega
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by positivity
  have hh_le_w₀ : ∀ i : Fin (k + 1), h_v i ≤ w₀ := fun i =>
    le_trans (le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _))) hw₀_ge
  have hw₀_k : 8 * (k * k + k) ≤ w₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw₀_ge
  have hC₂_w₀ : C₂ / (w₀ : ℝ) ≤ δ / 8 := by
    have h1 : (8 * C₂) / δ ≤ (w₀ : ℝ) :=
      le_trans (le_trans (le_max_left _ _) hw₀_S2_ceil) (by exact_mod_cast hw₀_ge)
    rw [div_le_div_iff₀ hw₀_pos (by norm_num)]
    have hmul := (div_le_iff₀ hδ_pos).mp h1
    linarith only [hmul]
  have hJ_w₀ : J_val / (w₀ : ℝ) ≤ δ / 8 := by
    have h1 : (8 * J_val) / δ ≤ (w₀ : ℝ) :=
      le_trans (le_trans (le_max_right _ _) hw₀_S2_ceil) (by exact_mod_cast hw₀_ge)
    rw [div_le_div_iff₀ hw₀_pos (by norm_num)]
    have hmul := (div_le_iff₀ hδ_pos).mp h1
    linarith only [hmul]
  let W₀ := wheelModulus w₀
  have hW₀1 : 1 ≤ W₀ := wheelModulus_ge_one w₀
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_tot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
  have hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀ :=
    fun _ hp hle => dvd_wheelModulus_of_prime_le hp hle
  let c_W : ℝ := ((W₀.totient : ℝ) / (W₀ : ℝ)) / 2
  have hc_W_pos : 0 < c_W := by positivity
  let C_tot := totientLogErrConst (w₀ + 1) 0
  have hC_tot_pos : 0 < C_tot := totientLogErrConst_pos (w₀ + 1) 0
  choose C_J hCJ_pos hCJ_bound using fun (m : Fin (k + 1)) =>
    twoArray_marginal_lattice_approx hk (w₀ + 1) m hβ_pos hβα hF hU
  let C_J_sum : ℝ := ∑ m : Fin (k + 1), C_J m
  have hCJ_sum_pos : 0 < C_J_sum := Finset.sum_pos (fun m _ => hCJ_pos m) Finset.univ_nonempty
  let M_bv : ℝ := 4 * M_F * M_U + 2 * M_U ^ 2
  have hMbv_pos : 0 < M_bv := by positivity
  let C_bv_L : ℝ :=
    (16 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4))) / δ
  let C_neg1 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ)
  let C_neg2 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * 2
  let K_logR_min : ℝ :=
    max 2
      (max ((C_tot + 1) / c_W)
        ((16 * C_J_sum * (2 / c_W) ^ (k + 1)) / (δ * c_W)))
  have hK_logR_pos : 2 ≤ K_logR_min := le_max_left _ _
  let t_L_S2_min : ℝ :=
    max 4
      (max (16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min)
        (max ((W₀ : ℝ) + C_bv_L + 4)
          ((256 * (C_neg1 + C_neg2 + 1)) / (3 * δ) + 4)))
  have htL_ge4 : 4 ≤ t_L_S2_min := le_max_left _ _
  refine ⟨t_L_S2_min, htL_ge4, ?_⟩
  intro X p_bad hX32 hh_le_X hL_ge htX_ge4 hp_bad hgt_pbad hBV_X _W₀_let W' L R u_W Z_F Z_U y_F y_U S2_sum
  have hX1 : 1 ≤ X := by omega
  have hL_ge1 : 1 ≤ L := by
    have h256 : (256 : ℝ) ≤ t_L_S2_min ^ 4 := by
      calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
        _ ≤ t_L_S2_min ^ 4 := pow_le_pow_left₀ (by norm_num) htL_ge4 4
    change t_L_S2_min ^ 4 ≤ L at hL_ge
    linarith only [h256, hL_ge]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let t_L := fourthRoot L
  have htL_min_le : t_L_S2_min ≤ t_L := by
    have h1 : fourthRoot (t_L_S2_min ^ 4) ≤ fourthRoot L := fourthRoot_mono hL_ge
    rwa [fourthRoot_pow_four_self_two (le_trans (by norm_num : (0 : ℝ) ≤ 4) htL_ge4)] at h1
  have ht_ge4 : 4 ≤ t_L := le_trans htL_ge4 htL_min_le
  have htL4 : t_L ^ 4 = L := fourthRoot_pow_four hL_pos.le
  have hlogL_le : Real.log L ≤ 4 * t_L := by
    simpa using log_pow_le_mul_fourthRoot 1 hL_ge1
  have hcop_Wp : Nat.Coprime W₀ p_bad := coprime_wheelModulus_of_prime_gt hp_bad hgt_pbad
  have hW'1 : 1 ≤ W' := Nat.mul_pos hW₀1 hp_bad.pos
  have hW'_ω : W'.primeFactors.card ≤ w₀ + 1 := card_primeFactors_wheelModulus_mul_prime_le hp_bad
  have hW'_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W' :=
    fun p hp hle => dvd_mul_of_dvd_left (hW₀_wheel p hp hle) p_bad
  rcases totient_div_excised_wheel hw₀2 hp_bad hgt_pbad with
    ⟨_, hcW_le_W', hW'_le1, hw₀_ratio_le⟩
  change c_W ≤ (W'.totient : ℝ) / (W' : ℝ) at hcW_le_W'
  have hR_pos : 0 < R := div_pos (fourthRoot_pos (by exact_mod_cast hX1)) (pow_pos hL_pos _)
  have hlog_fourthX : Real.log (fourthRoot (X : ℝ)) = L / 4 := by
    have h4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have hlog4 : Real.log ((fourthRoot (X : ℝ)) ^ 4) = 4 * Real.log (fourthRoot (X : ℝ)) := by
      rw [Real.log_pow]; norm_num
    rw [h4] at hlog4
    change L = 4 * Real.log (fourthRoot (X : ℝ)) at hlog4
    linarith only [hlog4]
  have hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L := by
    dsimp [R]
    rw [Real.log_div (fourthRoot_pos (by exact_mod_cast hX1)).ne' (pow_pos hL_pos _).ne',
      hlog_fourthX, Real.log_pow]
  have hlogR_ge_K : K_logR_min ≤ Real.log R := by
    have ht1 : 16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min ≤ t_L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) htL_min_le)
    let B₁ : ℝ := ((B_Q + 1 : ℕ) : ℝ) + K_logR_min
    have hB₁_le : B₁ ≤ t_L := by
      have h0 : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      change ((B_Q + 1 : ℕ) : ℝ) + K_logR_min ≤ t_L
      linarith only [ht1, h0, hK_logR_pos]
    have ht4_ge : 16 * B₁ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four_two hB₁_le ht_ge4
    have h1 : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
      mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
    have hK_t : K_logR_min ≤ K_logR_min * t_L :=
      le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
    have hexp_B : 16 * B₁ * t_L =
        4 * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) + 16 * (K_logR_min * t_L) := by
      dsimp [B₁]; ring
    have hKt_nn : 0 ≤ K_logR_min * t_L :=
      mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (0 : ℝ) ≤ 4) ht_ge4)
    rw [htL4] at ht4_ge
    rw [hlogR_eq]
    linarith only [ht4_ge, h1, hK_t, hexp_B, hKt_nn]
  have hlogR1 : 1 ≤ Real.log R := le_trans (le_trans one_le_two hK_logR_pos) hlogR_ge_K
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hlogR1
  have hR_le_fourthX : R ≤ fourthRoot (X : ℝ) :=
    div_le_self (fourthRoot_nonneg _) (one_le_pow₀ hL_ge1)
  have hlogR_le_L : Real.log R ≤ L := by
    rw [hlogR_eq]
    have hnn : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) * Real.log L :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL_ge1)
    linarith only [hnn, hL_ge1]
  have huW_ge : c_W * K_logR_min ≤ u_W :=
    mul_le_mul hcW_le_W' hlogR_ge_K (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
      (le_trans hc_W_pos.le hcW_le_W')
  have huW_ge_Ctot1 : C_tot + 1 ≤ u_W := by
    have h1 : (C_tot + 1) / c_W ≤ K_logR_min :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hc_W_pos).mp h1
    have hring : K_logR_min * c_W = c_W * K_logR_min := mul_comm _ _
    linarith only [h2, huW_ge, hring]
  have huW_ge1 : 1 ≤ u_W := by linarith only [huW_ge_Ctot1, hC_tot_pos]
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have huW_le_L : u_W ≤ L := by
    have h1 : u_W ≤ Real.log R :=
      (mul_le_mul_of_nonneg_right hW'_le1 hlogR_pos.le).trans_eq (one_mul _)
    exact h1.trans hlogR_le_L
  -- Properties of `Z_U` and `Z_F`.
  have hZU1 : 1 ≤ Z_U := Real.one_le_exp (mul_nonneg hβ_pos.le hlogR_pos.le)
  have hZUF : Z_U ≤ Z_F :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβα hlogR_pos.le)
  have hZF1 : 1 ≤ Z_F := le_trans hZU1 hZUF
  have hlogZU : Real.log Z_U = β * Real.log R := Real.log_exp _
  have hlogZF : Real.log Z_F = α * Real.log R := Real.log_exp _
  have hZF_le_R2 : Z_F ≤ R ^ 2 := by
    have h1 : α * Real.log R ≤ Real.log (R ^ 2) := by
      rw [Real.log_pow]; norm_num
      exact mul_le_mul_of_nonneg_right hα_le2 hlogR_pos.le
    calc Z_F ≤ Real.exp (Real.log (R ^ 2)) := Real.exp_le_exp.mpr h1
      _ = R ^ 2 := Real.exp_log (pow_pos hR_pos 2)
  have hZF_lt_X : Z_F < (X : ℝ) := by
    have hR2_le : R ^ 2 ≤ (fourthRoot (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hR_pos.le hR_le_fourthX 2
    have htX4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have htX_lt : (fourthRoot (X : ℝ)) ^ 2 < (fourthRoot (X : ℝ)) ^ 4 := by
      have htX2 : (16 : ℝ) ≤ (fourthRoot (X : ℝ)) ^ 2 := by nlinarith only [htX_ge4]
      have hsq4 : (fourthRoot (X : ℝ)) ^ 4 = ((fourthRoot (X : ℝ)) ^ 2) ^ 2 := by ring
      rw [hsq4]
      nlinarith only [htX2]
    linarith only [hZF_le_R2, hR2_le, htX_lt, htX4]
  have hZU_lt_X : Z_U < (X : ℝ) := lt_of_le_of_lt hZUF hZF_lt_X
  -- Bound `S_1d_F` and `S_1d_U` by `3 * u_W` and `3 * L`.
  let S_1d_F := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z_F⌋₊, (1 : ℝ) / (t.totient : ℝ)
  let S_1d_U := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z_U⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS1dF_nn : 0 ≤ S_1d_F := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS1dU_nn : 0 ≤ S_1d_U := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS1dF_le_3uW : S_1d_F ≤ 3 * u_W := by
    have hap := sum_totient_inv_log_pow_approx hW'1 hW'_ω 0 hZF1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊Z_F⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W'),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) = S_1d_F := by
      dsimp [S_1d_F, sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
    rw [hconv] at hap
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
    have hlo := (le_abs_self _).trans hap
    have hmain : ((W'.totient : ℝ) / (W' : ℝ)) * Real.log Z_F = α * u_W := by
      rw [hlogZF]; dsimp [u_W]; ring
    rw [hmain] at hlo
    have hαu : α * u_W ≤ 2 * u_W := mul_le_mul_of_nonneg_right hα_le2 huW_pos.le
    linarith only [hlo, hαu, huW_ge_Ctot1]
  have hS1dU_le_F : S_1d_U ≤ S_1d_F :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (sqFreeCoprimeIcc_mono (Nat.floor_mono hZUF))
      (fun _ _ _ => by positivity)
  have hS1dF_le_3L : S_1d_F ≤ 3 * L := hS1dF_le_3uW.trans (by linarith only [huW_le_L])
  have hS1dU_le_3L : S_1d_U ≤ 3 * L := hS1dU_le_F.trans hS1dF_le_3L
  -- Box bounds for `y_F` and `y_U`.
  have hy_F_box : ∀ t : Fin (k + 1) → ℕ,
      (∀ l, 1 ≤ t l ∧ (t l : ℝ) ≤ Z_F) → |y_F t| ≤ M_F := by
    intro t ht
    refine hMF_box _ (fun l => ⟨?_, ?_⟩)
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (ht l).1)) hlogR_pos.le
    · have hlog_le : Real.log (t l : ℝ) ≤ α * Real.log R := by
        rw [← hlogZF]; exact Real.log_le_log (by exact_mod_cast (ht l).1) (ht l).2
      exact le_trans ((div_le_iff₀ hlogR_pos).mpr hlog_le) (le_max_right 1 α)
  have hy_U_box : ∀ t : Fin (k + 1) → ℕ,
      (∀ l, 1 ≤ t l ∧ (t l : ℝ) ≤ Z_U) → |y_U t| ≤ M_U := by
    intro t ht
    refine hMU_box _ (fun l => ⟨?_, ?_⟩)
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (ht l).1)) hlogR_pos.le
    · have hlog_le : Real.log (t l : ℝ) ≤ β * Real.log R := by
        rw [← hlogZU]; exact Real.log_le_log (by exact_mod_cast (ht l).1) (ht l).2
      exact le_trans ((div_le_iff₀ hlogR_pos).mpr hlog_le) (le_max_right 1 β)
  have hy_F_coup : ∀ u ∈ coupledSimplex (k + 1) W' Z_F, |y_F u| ≤ M_F := by
    intro u hu
    rcases (mem_coupledSimplex (le_trans zero_le_one hZF1)).mp hu with ⟨huc, hup, _⟩
    exact hy_F_box u (fun l => ⟨(huc l).1,
      le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (huc i).1) l) hup⟩)
  have hy_U_coup : ∀ u ∈ coupledSimplex (k + 1) W' Z_U, |y_U u| ≤ M_U := by
    intro u hu
    rcases (mem_coupledSimplex (le_trans zero_le_one hZU1)).mp hu with ⟨huc, hup, _⟩
    exact hy_U_box u (fun l => ⟨(huc l).1,
      le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (huc i).1) l) hup⟩)
  -- Bombieri–Vinogradov modulus bounds for `(Z_F, Z_U)` and `(Z_U, Z_U)`.
  have hQ_FU_bv :
      ((W₀ * (⌊Z_F⌋₊ * ⌊Z_U⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / L ^ B_Q := by
    have hfl_FU : ((⌊Z_F⌋₊ * ⌊Z_U⌋₊ : ℕ) : ℝ) ≤ R ^ 2 := by
      rw [Nat.cast_mul]
      have h1 : (⌊Z_F⌋₊ : ℝ) * (⌊Z_U⌋₊ : ℝ) ≤ Z_F * Z_U :=
        mul_le_mul (Nat.floor_le (le_trans zero_le_one hZF1))
          (Nat.floor_le (le_trans zero_le_one hZU1))
          (Nat.cast_nonneg _) (le_trans zero_le_one hZF1)
      have h2 : Z_F * Z_U ≤ R ^ 2 := by
        dsimp [Z_F, Z_U]
        rw [← Real.exp_add, ← add_mul]
        have hexp_le : (α + β) * Real.log R ≤ Real.log (R ^ 2) := by
          rw [Real.log_pow]; norm_num
          exact mul_le_mul_of_nonneg_right hαβ2 hlogR_pos.le
        calc Real.exp ((α + β) * Real.log R)
            ≤ Real.exp (Real.log (R ^ 2)) := Real.exp_le_exp.mpr hexp_le
          _ = R ^ 2 := Real.exp_log (pow_pos hR_pos 2)
      exact h1.trans h2
    have hR2_eq : R ^ 2 = Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2) := by
      dsimp [R]
      rw [div_pow, ← pow_mul]
      have h4_sq : (fourthRoot (X : ℝ)) ^ 2 = Real.sqrt (X : ℝ) := by
        unfold fourthRoot; exact Real.sq_sqrt (Real.sqrt_nonneg _)
      have hexp_mul : (B_Q + 1) * 2 = 2 * B_Q + 2 := by ring
      rw [h4_sq, hexp_mul]
    have hW₀_le_L : (W₀ : ℝ) ≤ L ^ (B_Q + 2) := by
      have hCbv_nn : 0 ≤ C_bv_L := by positivity
      have htW : (W₀ : ℝ) ≤ t_L :=
        le_trans (by linarith only [hCbv_nn] : (W₀ : ℝ) ≤ (W₀ : ℝ) + C_bv_L + 4)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le))
      have ht_le_L : t_L ≤ L := by
        rw [← htL4]; exact self_le_pow_four_two (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
      exact le_trans htW (le_trans ht_le_L (le_self_pow₀ hL_ge1 (by omega)))
    rw [Nat.cast_mul]
    calc (W₀ : ℝ) * ((⌊Z_F⌋₊ * ⌊Z_U⌋₊ : ℕ) : ℝ)
        ≤ (W₀ : ℝ) * (Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2)) := by
          rw [← hR2_eq]; exact mul_le_mul_of_nonneg_left hfl_FU hW₀_pos.le
      _ ≤ L ^ (B_Q + 2) * (Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2)) :=
          mul_le_mul_of_nonneg_right hW₀_le_L (by positivity)
      _ = Real.sqrt (X : ℝ) / L ^ B_Q := by
          have hpow_sp : L ^ (2 * B_Q + 2) = L ^ (B_Q + 2) * L ^ B_Q := by
            rw [← pow_add]; congr 1; ring
          rw [hpow_sp]
          field_simp [(pow_pos hL_pos (B_Q + 2)).ne', (pow_pos hL_pos B_Q).ne']
  have hQ_UU_bv :
      ((W₀ * (⌊Z_U⌋₊ * ⌊Z_U⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / L ^ B_Q := by
    have hle : W₀ * (⌊Z_U⌋₊ * ⌊Z_U⌋₊) ≤ W₀ * (⌊Z_F⌋₊ * ⌊Z_U⌋₊) :=
      Nat.mul_le_mul_left W₀ (Nat.mul_le_mul_right ⌊Z_U⌋₊ (Nat.floor_mono hZUF))
    exact le_trans (by exact_mod_cast hle) hQ_FU_bv
  -- Per-`m` lower bound combining BV evaluation and `selberg_S2_twoArray_main_lower`.
  have hper_m_lower :
      ∀ m : Fin (k + 1),
        ((X : ℝ) / (W₀.totient : ℝ)) *
          ((∑ r' ∈ decoupledSimplex k W' Z_U,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (2 *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                 (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2))) -
        (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) ≤
        ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
          primeLog (n + h_v m) *
            primeSieveWeight (sieveFactor W' Z_F y_F h_v) (sieveFactor W' Z_U y_U h_v) n := by
    intro m
    rw [sum_primeLog_mul_primeSieveWeight_eq]
    have hh_m : h_v m ≤ X := hh_le_X m
    let Q_FU := W₀ * (⌊Z_F⌋₊ * ⌊Z_U⌋₊)
    let Q_UU := W₀ * (⌊Z_U⌋₊ * ⌊Z_U⌋₊)
    have hZU_fl1 : 1 ≤ ⌊Z_U⌋₊ := Nat.le_floor (by exact_mod_cast hZU1)
    have hZF_fl1 : 1 ≤ ⌊Z_F⌋₊ := Nat.le_floor (by exact_mod_cast hZF1)
    have hQFU1 : 1 ≤ Q_FU := Nat.mul_pos hW₀1 (Nat.mul_pos hZF_fl1 hZU_fl1)
    have hQUU1 : 1 ≤ Q_UU := Nat.mul_pos hW₀1 (Nat.mul_pos hZU_fl1 hZU_fl1)
    have hbv_FU := abs_sieveS2Bilinear_sub_main_le hX1 hW₀1 hW₀_wheel hp_bad hcop_Wp
      hinj hh_le_w₀ hv₀ hZF1 hZF_lt_X hZU1 hZU_lt_X hMF_pos.le hMU_pos.le
      hy_F_coup hy_U_coup m
    have hbv_UU := abs_sieveS2Bilinear_sub_main_le hX1 hW₀1 hW₀_wheel hp_bad hcop_Wp
      hinj hh_le_w₀ hv₀ hZU1 hZU_lt_X hZU1 hZU_lt_X hMU_pos.le hMU_pos.le
      hy_U_coup hy_U_coup m
    have hsum_QFU :
        (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
         (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) ≤
        2 * ((X : ℝ) / L ^ (3 * k + 10)) := by
      have h2 := hBV_X (Y := 2 * X + h_v m) (Q := Q_FU) (by omega) (by omega) hQFU1 hQ_FU_bv
      have h1 := hBV_X (Y := X + h_v m) (Q := Q_FU) (by omega) (by omega) hQFU1 hQ_FU_bv
      linarith only [h1, h2]
    have hsum_QUU :
        (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
         (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) ≤
        2 * ((X : ℝ) / L ^ (3 * k + 10)) := by
      have h2 := hBV_X (Y := 2 * X + h_v m) (Q := Q_UU) (by omega) (by omega) hQUU1 hQ_UU_bv
      have h1 := hBV_X (Y := X + h_v m) (Q := Q_UU) (by omega) (by omega) hQUU1 hQ_UU_bv
      linarith only [h1, h2]
    have hpow_SF : S_1d_F ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * L ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dF_nn hS1dF_le_3L (k + 2)
    have hpow_SU : S_1d_U ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * L ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dU_nn hS1dU_le_3L (k + 2)
    have hL_cancel :
        L ^ (k + 2) * L ^ (k + 2) * ((X : ℝ) / L ^ (3 * k + 10)) =
          (X : ℝ) / L ^ (k + 6) := by
      have hsp : L ^ (3 * k + 10) = L ^ (k + 2) * L ^ (k + 2) * L ^ (k + 6) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hsp]
      have hne1 : L ^ (k + 2) ≠ 0 := (pow_pos hL_pos (k + 2)).ne'
      have hne2 : L ^ (k + 6) ≠ 0 := (pow_pos hL_pos (k + 6)).ne'
      field_simp [hne1, hne2]
    have herr_FU :
        |sieveS2Bilinear W₀ v₀ W' Z_F y_F Z_U y_U h_v X m -
          ((X : ℝ) / (W₀.totient : ℝ)) *
            (∑ d' ∈ coupledSimplex k W' Z_F,
              ∑ e' ∈ coupledSimplex k W' Z_U,
                if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                  (selbergWeight W' Z_F y_F (m.insertNth 1 d') *
                    selbergWeight W' Z_U y_U (m.insertNth 1 e')) /
                    ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
                else 0)| ≤
        2 * M_F * M_U * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
      refine hbv_FU.trans ?_
      have hprod_S : S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2) ≤
          (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
        calc S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2)
            ≤ ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) * ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) :=
              mul_le_mul hpow_SF hpow_SU (pow_nonneg hS1dU_nn _) (by positivity)
          _ = ((3 : ℝ) ^ (k + 2) * (3 : ℝ) ^ (k + 2)) * (L ^ (k + 2) * L ^ (k + 2)) := by ring
          _ = (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
              rw [← pow_add]; congr 2; ring
      have hnn_bv : 0 ≤
          (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
          (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) :=
        add_nonneg
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
      calc (M_F * M_U * S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2)) * _
          = (M_F * M_U) * (S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2)) * _ := by ring
        _ ≤ (M_F * M_U) * ((3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2))) *
              (2 * ((X : ℝ) / L ^ (3 * k + 10))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_S (by positivity)) hsum_QFU
              hnn_bv (by positivity)
        _ = 2 * M_F * M_U * (3 : ℝ) ^ (2 * k + 4) *
              (L ^ (k + 2) * L ^ (k + 2) * ((X : ℝ) / L ^ (3 * k + 10))) := by ring
        _ = 2 * M_F * M_U * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
            rw [hL_cancel]
    have herr_UU :
        |sieveS2Bilinear W₀ v₀ W' Z_U y_U Z_U y_U h_v X m -
          ((X : ℝ) / (W₀.totient : ℝ)) *
            (∑ d' ∈ coupledSimplex k W' Z_U,
              ∑ e' ∈ coupledSimplex k W' Z_U,
                if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                  (selbergWeight W' Z_U y_U (m.insertNth 1 d') *
                    selbergWeight W' Z_U y_U (m.insertNth 1 e')) /
                    ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
                else 0)| ≤
        2 * M_U ^ 2 * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
      refine hbv_UU.trans ?_
      have hprod_S : S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2) ≤
          (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
        calc S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2)
            ≤ ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) * ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) :=
              mul_le_mul hpow_SU hpow_SU (pow_nonneg hS1dU_nn _) (by positivity)
          _ = ((3 : ℝ) ^ (k + 2) * (3 : ℝ) ^ (k + 2)) * (L ^ (k + 2) * L ^ (k + 2)) := by ring
          _ = (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
              rw [← pow_add]; congr 2; ring
      have hnn_bv : 0 ≤
          (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
          (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) :=
        add_nonneg
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
      calc (M_U * M_U * S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2)) * _
          = M_U ^ 2 * (S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2)) * _ := by ring
        _ ≤ M_U ^ 2 * ((3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2))) *
              (2 * ((X : ℝ) / L ^ (3 * k + 10))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_S (by positivity)) hsum_QUU
              hnn_bv (by positivity)
        _ = 2 * M_U ^ 2 * (3 : ℝ) ^ (2 * k + 4) *
              (L ^ (k + 2) * L ^ (k + 2) * ((X : ℝ) / L ^ (3 * k + 10))) := by ring
        _ = 2 * M_U ^ 2 * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
            rw [hL_cancel]
    have hmain_lo := selberg_S2_twoArray_main_lower hw₀8 hw₀_k hW'_wheel hZU1 hZUF
      hMF_pos hMU_pos hy_F_box hy_U_box m
    have hXφ_nn : 0 ≤ (X : ℝ) / (W₀.totient : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le
    have hmul_main := mul_le_mul_of_nonneg_left hmain_lo hXφ_nn
    have hlo_FU := (abs_le.mp herr_FU).1
    have hhi_UU := (abs_le.mp herr_UU).2
    have hbv_comb :
        (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) =
        2 * (2 * M_F * M_U * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) +
          (2 * M_U ^ 2 * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) := by
      dsimp [M_bv]; ring
    rw [hbv_comb]
    have hdist_X :
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (2 *
            (∑ d' ∈ coupledSimplex k W' Z_F,
              ∑ e' ∈ coupledSimplex k W' Z_U,
                if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                  (selbergWeight W' Z_F y_F (m.insertNth 1 d') *
                    selbergWeight W' Z_U y_U (m.insertNth 1 e')) /
                    ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
                else 0) -
          (∑ d' ∈ coupledSimplex k W' Z_U,
            ∑ e' ∈ coupledSimplex k W' Z_U,
              if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                (selbergWeight W' Z_U y_U (m.insertNth 1 d') *
                  selbergWeight W' Z_U y_U (m.insertNth 1 e')) /
                  ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
              else 0)) =
        2 * (((X : ℝ) / (W₀.totient : ℝ)) *
          (∑ d' ∈ coupledSimplex k W' Z_F,
            ∑ e' ∈ coupledSimplex k W' Z_U,
              if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                (selbergWeight W' Z_F y_F (m.insertNth 1 d') *
                  selbergWeight W' Z_U y_U (m.insertNth 1 e')) /
                  ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
              else 0)) -
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (∑ d' ∈ coupledSimplex k W' Z_U,
            ∑ e' ∈ coupledSimplex k W' Z_U,
              if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                (selbergWeight W' Z_U y_U (m.insertNth 1 d') *
                  selbergWeight W' Z_U y_U (m.insertNth 1 e')) /
                  ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
              else 0) := by ring
    linarith only [hmul_main, hdist_X, hlo_FU, hhi_UU]
  -- Lattice-to-continuum sum over `m : Fin (k + 1)`.
  have hlat_sum :
      u_W ^ (k + 2) * J_val - C_J_sum * (1 + Real.log R) ^ (k + 1) ≤
      ∑ m : Fin (k + 1),
        ∑ r' ∈ decoupledSimplex k W' Z_U,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (2 *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
             (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) := by
    have hdiff_le :
        u_W ^ (k + 2) * J_val -
          (∑ m : Fin (k + 1),
            ∑ r' ∈ decoupledSimplex k W' Z_U,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (2 *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                 (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) ≤
        C_J_sum * (1 + Real.log R) ^ (k + 1) := by
      have hdiff_eq :
          u_W ^ (k + 2) * J_val -
            (∑ m : Fin (k + 1),
              ∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) =
          ∑ m : Fin (k + 1),
            (u_W ^ (k + 2) * twoArrayMarginalEnergy α β m F U -
              ∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) := by
        dsimp [J_val, totalTwoArrayMarginalEnergy]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hdiff_eq]
      dsimp [C_J_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun m _ => ?_)
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact hCJ_bound m hW'1 hW'_ω hlogR1 hZU1 hZUF hlogZU hlogZF
    linarith only [hdiff_le]
  -- Assemble the summed `S₂` asymptotic lower bound.
  have hw₀_S2_err :
      ((k + 1 : ℕ) : ℝ) *
        (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
            (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2)) ≤
      (δ / 8) * u_W ^ (k + 2) := by
    have hpow : S_1d_F ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * u_W ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dF_nn hS1dF_le_3uW (k + 2)
    calc ((k + 1 : ℕ) : ℝ) *
          (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
              (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2))
        ≤ ((k + 1 : ℕ) : ℝ) *
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * ((3 : ℝ) ^ (k + 2) * u_W ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg _)
      _ = (C₂ / (w₀ : ℝ)) * u_W ^ (k + 2) := by dsimp [C₂]; push_cast; ring
      _ ≤ (δ / 8) * u_W ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hC₂_w₀ (pow_nonneg huW_pos.le _)
  have hlat_S2_err :
      C_J_sum * (1 + Real.log R) ^ (k + 1) ≤ (δ / 16) * u_W ^ (k + 2) := by
    have h1log : 1 + Real.log R ≤ (2 / c_W) * u_W := by
      have h1 : 1 + Real.log R ≤ 2 * Real.log R := by linarith only [hlogR1]
      have h2 : c_W * Real.log R ≤ u_W :=
        mul_le_mul_of_nonneg_right hcW_le_W' hlogR_pos.le
      have h3 : Real.log R ≤ u_W / c_W := (le_div_iff₀ hc_W_pos).mpr (by linarith only [h2])
      calc 1 + Real.log R ≤ 2 * Real.log R := h1
        _ ≤ 2 * (u_W / c_W) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = (2 / c_W) * u_W := by ring
    have hpow : (1 + Real.log R) ^ (k + 1) ≤ (2 / c_W) ^ (k + 1) * u_W ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hlogR1]) h1log (k + 1)
    have huW_CJ : 16 * C_J_sum * (2 / c_W) ^ (k + 1) ≤ δ * u_W := by
      have hK : (16 * C_J_sum * (2 / c_W) ^ (k + 1)) / (δ * c_W) ≤ K_logR_min :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hmul := (div_le_iff₀ (mul_pos hδ_pos hc_W_pos)).mp hK
      have hmul2 : δ * (c_W * K_logR_min) ≤ δ * u_W :=
        mul_le_mul_of_nonneg_left huW_ge hδ_pos.le
      have hring : K_logR_min * (δ * c_W) = δ * (c_W * K_logR_min) := by ring
      linarith only [hmul, hmul2, hring]
    have huW_CJ' : C_J_sum * (2 / c_W) ^ (k + 1) ≤ (δ / 16) * u_W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith only [huW_CJ]
    calc C_J_sum * (1 + Real.log R) ^ (k + 1)
        ≤ C_J_sum * ((2 / c_W) ^ (k + 1) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow hCJ_sum_pos.le
      _ = (C_J_sum * (2 / c_W) ^ (k + 1)) * u_W ^ (k + 1) := by ring
      _ ≤ ((δ / 16) * u_W) * u_W ^ (k + 1) :=
          mul_le_mul_of_nonneg_right huW_CJ' (pow_nonneg huW_pos.le (k + 1))
      _ = (δ / 16) * u_W ^ (k + 2) := by rw [mul_assoc, ← pow_succ']
  have hbv_S2_err :
      ((k + 1 : ℕ) : ℝ) * (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) ≤
      ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) := by
    have hC_bv_le_L : C_bv_L ≤ L := by
      have htC : C_bv_L ≤ t_L :=
        le_trans (by linarith only [hW₀_pos] : C_bv_L ≤ (W₀ : ℝ) + C_bv_L + 4)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le))
      have ht_le_L : t_L ≤ L := by
        rw [← htL4]; exact self_le_pow_four_two (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
      exact le_trans htC ht_le_L
    have hL_pow_ge : L ≤ L ^ (k + 6) := le_self_pow₀ hL_ge1 (by omega)
    have hdiv_L : (X : ℝ) / L ^ (k + 6) ≤ (X : ℝ) / L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) hL_pos hL_pow_ge
    have hmul_L :
        ((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4)) / L ≤
        (δ / 16) / (W₀.totient : ℝ) := by
      rw [div_le_div_iff₀ hL_pos hW₀_tot_pos]
      have hmul' := (div_le_iff₀ hδ_pos).mp hC_bv_le_L
      change 16 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4)) ≤ L * δ at hmul'
      linarith only [hmul']
    have huW_pow1 : (1 : ℝ) ≤ u_W ^ (k + 2) := one_le_pow₀ huW_ge1
    calc ((k + 1 : ℕ) : ℝ) * (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)))
        ≤ ((k + 1 : ℕ) : ℝ) * (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_L (by positivity))
            (Nat.cast_nonneg _)
      _ = (X : ℝ) * (((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4)) / L) := by
          push_cast; ring
      _ ≤ (X : ℝ) * ((δ / 16) / (W₀.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_L (Nat.cast_nonneg X)
      _ = ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * 1) := by ring
      _ ≤ ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huW_pow1 (by positivity))
            (div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le)
  have hS2_mid :
      ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4)) ≤ S2_sum := by
    have hsum_m :=
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1))))
        (fun m _ => hper_m_lower m)
    have hsum_lhs :
        (∑ m : Fin (k + 1),
          (((X : ℝ) / (W₀.totient : ℝ)) *
            ((∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
              (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                  (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2))) -
          (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))))) =
        ((X : ℝ) / (W₀.totient : ℝ)) *
          ((∑ m : Fin (k + 1),
              ∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
            ((k + 1 : ℕ) : ℝ) *
              (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                  (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2))) -
        ((k + 1 : ℕ) : ℝ) *
          (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_lhs] at hsum_m
    have hXφ_nn : 0 ≤ (X : ℝ) / (W₀.totient : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le
    have hinner :
        u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ) ≤
        (∑ m : Fin (k + 1),
          ∑ r' ∈ decoupledSimplex k W' Z_U,
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (2 *
                (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
               (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
          ((k + 1 : ℕ) : ℝ) *
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * (M_F ^ 2 + (M_F + M_U) ^ 2) * S_1d_F ^ (k + 2)) := by
      have hJ_split :
          u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ) =
          u_W ^ (k + 2) * J_val - (δ / 8) * u_W ^ (k + 2) - (δ / 16) * u_W ^ (k + 2) := by ring
      linarith only [hJ_split, hlat_sum, hw₀_S2_err, hlat_S2_err]
    have hmul_in := mul_le_mul_of_nonneg_left hinner hXφ_nn
    calc ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4))
        = ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ)) -
            ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) := by ring
      _ ≤ S2_sum := (sub_le_sub hmul_in hbv_S2_err).trans hsum_m
  have hS2_bound :
      (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
        ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤ S2_sum := by
    have hfactor_W :
        ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4)) =
        (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
          ((((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) *
            (J_val - δ / 4) * Real.log R) := by
      dsimp [u_W]; rw [pow_succ']; field_simp [hW₀_pos.ne', hW₀_tot_pos.ne']
    have hJ_quarter_pos : 0 < J_val - δ / 4 := by
      have hmI_pos : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
      change J_val = 4 * (m_target : ℝ) * I_val + δ at hJ_eq_δ
      linarith only [hmI_pos, hδ_pos, hJ_eq_δ]
    have hw_J :
        4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤
        (((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) * (J_val - δ / 4) := by
      have h1 : (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) ≤
          (((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) * (J_val - δ / 4) :=
        mul_le_mul_of_nonneg_right hw₀_ratio_le hJ_quarter_pos.le
      have h2 : 4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤
          (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) := by
        have hpos_div : 0 ≤ δ / (4 * (w₀ : ℝ)) :=
          div_nonneg hδ_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg w₀))
        have hexp : (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) =
            J_val - δ / 4 - J_val / (w₀ : ℝ) + δ / (4 * (w₀ : ℝ)) := by ring
        rw [hexp]
        change J_val = 4 * (m_target : ℝ) * I_val + δ at hJ_eq_δ
        linarith only [hpos_div, hJ_eq_δ, hJ_w₀]
      exact h2.trans h1
    refine le_trans ?_ hS2_mid
    rw [hfactor_W]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw_J hlogR_pos.le)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg X) hW₀_pos.le) (pow_nonneg huW_pos.le _))
  refine ⟨hlogR1, huW_ge1, hS2_bound, ?_⟩
  intro S1_val hS1_nn hS1_bound
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (2 : ℝ)
      linarith only [h1]
    have := Real.log_le_log (by norm_num) hexp2
    rwa [Real.log_exp] at this
  have hlog3X_le : Real.log ((3 * X : ℕ) : ℝ) ≤ L + 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by exact_mod_cast (by omega : X ≠ 0))]
    change Real.log 3 + L ≤ L + 2
    linarith only [hlog3_le2]
  have ht_dom : (256 * (C_neg1 + C_neg2 + 1)) / (3 * δ) ≤ t_L :=
    le_trans (le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le)
  have hP_pos : 0 < ((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1) :=
    mul_pos (div_pos (by exact_mod_cast hX1) hW₀_pos) (pow_pos huW_pos _)
  exact twoArray_strict_sieve_dominance hm hI_pos hδ_pos hL_ge1 ht_ge4 htL4 hlogL_le
    hlog3X_le hlogR_eq ht_dom hP_pos hS1_nn hS1_bound hS2_bound

/-- **Uniform `S₁` Thresholds on `dilatedSimplex (k + 1) α` (`0 < α ≤ 15 / 8`, `V = 0`)**:
For any polynomial divisor profile `F` truncated at `Z_F = exp (α * log R)` with `0 < α ≤ 15 / 8`
(so `Z_F^2 ≤ R^{15/4} = O(X^{15/16}) = o(X)` via `exp_mul_log_pow_le_thirtySecondRoot_pow`),
the ordinary divisor-squared majorant `sieveS1` is bounded above by
`(X / W₀) * u_W^{k+1} * (dilatedSimplexEnergy (k + 1) α F + δ / (16 m_target))`. -/
theorem sieveS1_dilated_uniform_thresholds {k m_target : ℕ}
    (hm : 1 ≤ m_target)
    {α : ℝ} (hα_pos : 0 < α) (hα_cap : α ≤ 15 / 8)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : IsCoordPolynomial (k + 1) F)
    {h_v : Fin (k + 1) → ℕ} (hinj : Function.Injective h_v)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ w₀_S1 : ℕ,
      8 ≤ w₀_S1 ∧ (∀ i : Fin (k + 1), h_v i ≤ w₀_S1) ∧
      ∀ {w₀ : ℕ}, w₀_S1 ≤ w₀ →
        ∀ {v₀ : ℕ}, (∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) (wheelModulus w₀)) →
          ∀ (B_Q : ℕ),
            ∃ (t_L_S1_min t_X_S1_min : ℝ),
              4 ≤ t_L_S1_min ∧ 4 ≤ t_X_S1_min ∧
              ∀ {X p_bad : ℕ},
                32 ≤ X →
                t_L_S1_min ^ 4 ≤ Real.log (X : ℝ) →
                t_X_S1_min ≤ thirtySecondRoot (X : ℝ) →
                Nat.Prime p_bad → w₀ < p_bad →
                let W₀ := wheelModulus w₀
                let W' := W₀ * p_bad
                let L := Real.log (X : ℝ)
                let R := fourthRoot (X : ℝ) / L ^ (B_Q + 1)
                let u_W := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
                let Z_F := Real.exp (α * Real.log R)
                let y_F : (Fin (k + 1) → ℕ) → ℝ :=
                  fun r => F (fun l => Real.log (r l : ℝ) / Real.log R)
                sieveS1 W₀ v₀ W' Z_F y_F h_v X ≤
                  (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
                    (dilatedSimplexEnergy (k + 1) α F + δ / (16 * (m_target : ℝ))) := by
  classical
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hα_le2 : α ≤ 2 := by linarith
  obtain ⟨M_F, hMF_pos, hMF_box⟩ := hF.exists_sup_bound_on_box (le_max_left (1 : ℝ) α)
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let C₁ : ℝ := (6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 * (3 : ℝ) ^ (k + 1)
  let w₀_S1 : ℕ :=
    max (max 8 h_max)
      (max (4 * ((k + 1) * (k + 1)))
        (Nat.ceil ((32 * (m_target : ℝ) * C₁) / δ) + 1))
  have hw₀_S1_8 : 8 ≤ w₀_S1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hw₀_S1_ceil : (32 * (m_target : ℝ) * C₁) / δ ≤ (w₀_S1 : ℝ) := by
    have h1 : Nat.ceil ((32 * (m_target : ℝ) * C₁) / δ) ≤ w₀_S1 :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨w₀_S1, hw₀_S1_8,
    fun i => le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro w₀ hw₀_ge v₀ hv₀ B_Q
  have hw₀8 : 8 ≤ w₀ := le_trans hw₀_S1_8 hw₀_ge
  have hw₀2 : 2 ≤ w₀ := by omega
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by positivity
  have hh_le_w₀ : ∀ i : Fin (k + 1), h_v i ≤ w₀ := fun i =>
    le_trans (le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _))) hw₀_ge
  have hw₀_4k : 4 * ((k + 1) * (k + 1)) ≤ w₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw₀_ge
  have hC₁_w₀ : C₁ / (w₀ : ℝ) ≤ δ / (32 * (m_target : ℝ)) := by
    have h1 : (32 * (m_target : ℝ) * C₁) / δ ≤ (w₀ : ℝ) :=
      le_trans hw₀_S1_ceil (by exact_mod_cast hw₀_ge)
    rw [div_le_div_iff₀ hw₀_pos (by positivity)]
    have hmul := (div_le_iff₀ hδ_pos).mp h1
    linarith only [hmul]
  let W₀ := wheelModulus w₀
  have hW₀1 : 1 ≤ W₀ := wheelModulus_ge_one w₀
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀ :=
    fun _ hp hle => dvd_wheelModulus_of_prime_le hp hle
  let c_W : ℝ := ((W₀.totient : ℝ) / (W₀ : ℝ)) / 2
  have hc_W_pos : 0 < c_W := by
    have : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
    positivity
  let C_tot := totientLogErrConst (w₀ + 1) 0
  have hC_tot_pos : 0 < C_tot := totientLogErrConst_pos (w₀ + 1) 0
  obtain ⟨C_G, hCG_pos, hCG_approx⟩ :=
    simplex_lattice_coordPoly_approx (n := k + 1) (by omega) (w₀ + 1) hα_pos (hF.pow 2)
  let K_logR_min : ℝ :=
    max 2
      (max ((C_tot + 1) / c_W)
        ((64 * (m_target : ℝ) * C_G * (3 / c_W) ^ k) / (δ * c_W)))
  have hK_logR_pos : 2 ≤ K_logR_min := le_max_left _ _
  let t_L_S1_min : ℝ := max 4 (16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min)
  let E_prog : ℕ := 4 * k + 6
  let C_prog : ℝ :=
    2 * M_F ^ 2 * (15 : ℝ) ^ (2 * k + 2) * (3 : ℝ) ^ (2 * k + 4) *
      (((32 ^ E_prog * E_prog.factorial : ℕ) : ℝ))
  let t_X_S1_min : ℝ := max 4 ((64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) / δ + 1)
  refine ⟨t_L_S1_min, t_X_S1_min, le_max_left _ _, le_max_left _ _, ?_⟩
  intro X p_bad hX32 hL_ge htX_ge hp_bad hgt_pbad _W₀_let W' L R u_W Z_F y_F
  have hX1 : 1 ≤ X := by omega
  have htL_ge4 : 4 ≤ t_L_S1_min := le_max_left _ _
  have hL_ge1 : 1 ≤ L := by
    have h256 : (256 : ℝ) ≤ t_L_S1_min ^ 4 := by
      calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
        _ ≤ t_L_S1_min ^ 4 := pow_le_pow_left₀ (by norm_num) htL_ge4 4
    change t_L_S1_min ^ 4 ≤ L at hL_ge
    linarith only [h256, hL_ge]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let t_L := fourthRoot L
  have htL_min_le : t_L_S1_min ≤ t_L := by
    have h1 : fourthRoot (t_L_S1_min ^ 4) ≤ fourthRoot L := fourthRoot_mono hL_ge
    rwa [fourthRoot_pow_four_self_two (le_trans (by norm_num : (0 : ℝ) ≤ 4) htL_ge4)] at h1
  have ht_ge4 : 4 ≤ t_L := le_trans htL_ge4 htL_min_le
  have htL4 : t_L ^ 4 = L := fourthRoot_pow_four hL_pos.le
  have hlogL_le : Real.log L ≤ 4 * t_L := by
    simpa using log_pow_le_mul_fourthRoot 1 hL_ge1
  have hW'1 : 1 ≤ W' := Nat.mul_pos hW₀1 hp_bad.pos
  have hW'_ω : W'.primeFactors.card ≤ w₀ + 1 := card_primeFactors_wheelModulus_mul_prime_le hp_bad
  have hW'_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W' :=
    fun p hp hle => dvd_mul_of_dvd_left (hW₀_wheel p hp hle) p_bad
  rcases totient_div_excised_wheel hw₀2 hp_bad hgt_pbad with
    ⟨_, hcW_le_W', hW'_le1, _⟩
  change c_W ≤ (W'.totient : ℝ) / (W' : ℝ) at hcW_le_W'
  have hR_pos : 0 < R := div_pos (fourthRoot_pos (by exact_mod_cast hX1)) (pow_pos hL_pos _)
  have hlog_fourthX : Real.log (fourthRoot (X : ℝ)) = L / 4 := by
    have h4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have hlog4 : Real.log ((fourthRoot (X : ℝ)) ^ 4) = 4 * Real.log (fourthRoot (X : ℝ)) := by
      rw [Real.log_pow]; norm_num
    rw [h4] at hlog4
    change L = 4 * Real.log (fourthRoot (X : ℝ)) at hlog4
    linarith only [hlog4]
  have hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L := by
    dsimp [R]
    rw [Real.log_div (fourthRoot_pos (by exact_mod_cast hX1)).ne' (pow_pos hL_pos _).ne',
      hlog_fourthX, Real.log_pow]
  have hlogR_ge_K : K_logR_min ≤ Real.log R := by
    have ht1 : 16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min ≤ t_L :=
      le_trans (le_max_right _ _) htL_min_le
    let B₁ : ℝ := ((B_Q + 1 : ℕ) : ℝ) + K_logR_min
    have hB₁_le : B₁ ≤ t_L := by
      have h0 : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      change ((B_Q + 1 : ℕ) : ℝ) + K_logR_min ≤ t_L
      linarith only [ht1, h0, hK_logR_pos]
    have ht4_ge : 16 * B₁ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four_two hB₁_le ht_ge4
    have h1 : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
      mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
    have hK_t : K_logR_min ≤ K_logR_min * t_L :=
      le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
    have hexp_B : 16 * B₁ * t_L =
        4 * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) + 16 * (K_logR_min * t_L) := by
      dsimp [B₁]; ring
    have hKt_nn : 0 ≤ K_logR_min * t_L :=
      mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (0 : ℝ) ≤ 4) ht_ge4)
    rw [htL4] at ht4_ge
    rw [hlogR_eq]
    linarith only [ht4_ge, h1, hK_t, hexp_B, hKt_nn]
  have hlogR1 : 1 ≤ Real.log R := le_trans (le_trans one_le_two hK_logR_pos) hlogR_ge_K
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hlogR1
  have hR1 : 1 ≤ R := by
    by_contra hlt; push Not at hlt
    have hlog_le0 : Real.log R ≤ 0 := by
      have := Real.log_le_log hR_pos hlt.le
      rwa [Real.log_one] at this
    linarith only [hlogR1, hlog_le0]
  have hR_le_fourthX : R ≤ fourthRoot (X : ℝ) :=
    div_le_self (fourthRoot_nonneg _) (one_le_pow₀ hL_ge1)
  have hlogR_le_L : Real.log R ≤ L := by
    rw [hlogR_eq]
    have hnn : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) * Real.log L :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL_ge1)
    linarith only [hnn, hL_ge1]
  have huW_ge : c_W * K_logR_min ≤ u_W :=
    mul_le_mul hcW_le_W' hlogR_ge_K (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
      (le_trans hc_W_pos.le hcW_le_W')
  have huW_ge_Ctot1 : C_tot + 1 ≤ u_W := by
    have h1 : (C_tot + 1) / c_W ≤ K_logR_min :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hc_W_pos).mp h1
    have hring : K_logR_min * c_W = c_W * K_logR_min := mul_comm _ _
    linarith only [h2, huW_ge, hring]
  have huW_ge1 : 1 ≤ u_W := by linarith only [huW_ge_Ctot1, hC_tot_pos]
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have huW_le_L : u_W ≤ L := by
    have h1 : u_W ≤ Real.log R :=
      (mul_le_mul_of_nonneg_right hW'_le1 hlogR_pos.le).trans_eq (one_mul _)
    exact h1.trans hlogR_le_L
  have hZF1 : 1 ≤ Z_F := Real.one_le_exp (mul_nonneg hα_pos.le hlogR_pos.le)
  have hlogZF : Real.log Z_F = α * Real.log R := Real.log_exp _
  let S_1d_F := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z_F⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS1dF_nn : 0 ≤ S_1d_F := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS1dF_le_3uW : S_1d_F ≤ 3 * u_W := by
    have hap := sum_totient_inv_log_pow_approx hW'1 hW'_ω 0 hZF1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊Z_F⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W'),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) = S_1d_F := by
      dsimp [S_1d_F, sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
    rw [hconv] at hap
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
    have hlo := (le_abs_self _).trans hap
    have hmain : ((W'.totient : ℝ) / (W' : ℝ)) * Real.log Z_F = α * u_W := by
      rw [hlogZF]; dsimp [u_W]; ring
    rw [hmain] at hlo
    have hαu : α * u_W ≤ 2 * u_W := mul_le_mul_of_nonneg_right hα_le2 huW_pos.le
    linarith only [hlo, hαu, huW_ge_Ctot1]
  have hS1dF_le_3L : S_1d_F ≤ 3 * L := hS1dF_le_3uW.trans (by linarith only [huW_le_L])
  have hy_dec : ∀ r ∈ decoupledSimplex (k + 1) W' Z_F, |y_F r| ≤ M_F := by
    intro r hr
    rcases (mem_decoupledSimplex (le_trans zero_le_one hZF1)).mp hr with ⟨hr_c, hr_p⟩
    refine hMF_box _ (fun l => ⟨?_, ?_⟩)
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hr_c l).1)) hlogR_pos.le
    · have hj_le : r l ≤ ∏ i : Fin (k + 1), r i :=
        prod_ge_coord_of_pos (fun i => (hr_c i).1) l
      have hlog_le : Real.log (r l : ℝ) ≤ α * Real.log R := by
        rw [← hlogZF]
        exact Real.log_le_log (by exact_mod_cast (hr_c l).1)
          (le_trans (by exact_mod_cast hj_le) hr_p)
      exact le_trans ((div_le_iff₀ hlogR_pos).mpr hlog_le) (le_max_right 1 α)
  have hy_coup : ∀ u ∈ coupledSimplex (k + 1) W' Z_F, |y_F u| ≤ M_F :=
    fun u hu => hy_dec u (Finset.filter_subset _ _ hu)
  have h1 := sieveS1_upper_bound (X := X) hW₀1 (dvd_mul_right W₀ p_bad) hW₀_wheel
    hinj hh_le_w₀ hv₀ hZF1 hMF_pos.le hy_coup
  have h2 := (le_abs_self _).trans
    (selberg_S1_quadratic_approx (n := k + 1) hw₀2 hw₀_4k hW'_wheel hZF1 hMF_pos.le hy_coup)
  have hy_sq_dec : ∀ r ∈ decoupledSimplex (k + 1) W' Z_F, |(y_F r) ^ 2| ≤ M_F ^ 2 := by
    intro r hr
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hMF_pos]; exact hy_dec r hr)
  have h3' :
      (∑ r ∈ coupledSimplex (k + 1) W' Z_F,
        (y_F r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      (∑ r ∈ decoupledSimplex (k + 1) W' Z_F,
        (y_F r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) +
        ((2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 1) := by
    have hd := decoupled_minus_coupled_le (n := k + 1) hw₀2 hW'_wheel hZF1
      (sq_nonneg M_F) hy_sq_dec
    have hl := (abs_le.mp hd).1
    linarith only [hl]
  have hw₀_S1_err :
      (((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 1)) +
      (((2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 1)) ≤
      (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) := by
    have hpow : S_1d_F ^ (k + 1) ≤ (3 : ℝ) ^ (k + 1) * u_W ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dF_nn hS1dF_le_3uW (k + 1)
    calc (((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 1)) +
          (((2 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 1))
        = ((6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 / (w₀ : ℝ)) * S_1d_F ^ (k + 1) := by
          push_cast; ring
      _ ≤ ((6 * ((k + 1 : ℝ) ^ 2)) * M_F ^ 2 / (w₀ : ℝ)) *
            ((3 : ℝ) ^ (k + 1) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C₁ / (w₀ : ℝ)) * u_W ^ (k + 1) := by dsimp [C₁]; ring
      _ ≤ (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hC₁_w₀ (pow_nonneg huW_pos.le _)
  have hlat_G :
      (∑ r ∈ decoupledSimplex (k + 1) W' Z_F,
        (y_F r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      u_W ^ (k + 1) * dilatedSimplexEnergy (k + 1) α F +
        (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by
    have hap := (le_abs_self _).trans (hCG_approx hW'1 hW'_ω hlogR1 hZF1 hlogZF)
    have h1logZF : 1 + Real.log Z_F ≤ (3 / c_W) * u_W := by
      have h1 : 1 + Real.log Z_F ≤ 3 * Real.log R := by
        rw [hlogZF]
        have hαR : α * Real.log R ≤ 2 * Real.log R :=
          mul_le_mul_of_nonneg_right hα_le2 hlogR_pos.le
        linarith only [hαR, hlogR1]
      have h2 : c_W * Real.log R ≤ u_W :=
        mul_le_mul_of_nonneg_right hcW_le_W' hlogR_pos.le
      have h3 : Real.log R ≤ u_W / c_W := (le_div_iff₀ hc_W_pos).mpr (by linarith only [h2])
      calc 1 + Real.log Z_F ≤ 3 * Real.log R := h1
        _ ≤ 3 * (u_W / c_W) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = (3 / c_W) * u_W := by ring
    have hpow : (1 + Real.log Z_F) ^ k ≤ (3 / c_W) ^ k * u_W ^ k := by
      rw [← mul_pow]
      have hlogZF_nn : 0 ≤ Real.log Z_F := Real.log_nonneg hZF1
      exact pow_le_pow_left₀ (by linarith only [hlogZF_nn]) h1logZF k
    have huW_CG : 64 * (m_target : ℝ) * C_G * (3 / c_W) ^ k ≤ δ * u_W := by
      have hK : (64 * (m_target : ℝ) * C_G * (3 / c_W) ^ k) / (δ * c_W) ≤ K_logR_min :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hmul := (div_le_iff₀ (mul_pos hδ_pos hc_W_pos)).mp hK
      have hmul2 : δ * (c_W * K_logR_min) ≤ δ * u_W :=
        mul_le_mul_of_nonneg_left huW_ge hδ_pos.le
      have hring : K_logR_min * (δ * c_W) = δ * (c_W * K_logR_min) := by ring
      linarith only [hmul, hmul2, hring]
    have huW_CG' : C_G * (3 / c_W) ^ k ≤ (δ / (64 * (m_target : ℝ))) * u_W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [huW_CG]
    have herr_G : C_G * (1 + Real.log Z_F) ^ k ≤
        (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by
      calc C_G * (1 + Real.log Z_F) ^ k
          ≤ C_G * ((3 / c_W) ^ k * u_W ^ k) := mul_le_mul_of_nonneg_left hpow hCG_pos.le
        _ = (C_G * (3 / c_W) ^ k) * u_W ^ k := by ring
        _ ≤ ((δ / (64 * (m_target : ℝ))) * u_W) * u_W ^ k :=
            mul_le_mul_of_nonneg_right huW_CG' (pow_nonneg huW_pos.le k)
        _ = (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
    unfold dilatedSimplexEnergy
    have hap' := sub_le_iff_le_add'.mp hap
    have hconv_int :
        (∫ t in dilatedSimplex (k + 1) α, ((fun x => (F x) ^ 2) t)) =
          ∫ t in dilatedSimplex (k + 1) α, (F t) ^ 2 := rfl
    rw [hconv_int] at hap'
    change (∑ r ∈ decoupledSimplex (k + 1) W' Z_F,
        (y_F r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) ≤
      u_W ^ (k + 1) * (∫ t in dilatedSimplex (k + 1) α, (F t) ^ 2) +
        C_G * (1 + Real.log Z_F) ^ k at hap'
    linarith only [hap', herr_G]
  have hprog_S1 :
      2 * M_F ^ 2 * Z_F ^ 2 * (5 * (1 + Real.log Z_F)) ^ (2 * (k + 1)) * S_1d_F ^ (2 * k + 4) ≤
      ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) := by
    have hZF_sq : Z_F ^ 2 = Real.exp ((2 * α) * Real.log R) := by
      dsimp [Z_F]; rw [sq, ← Real.exp_add]; congr 1; ring
    have h5log : 5 * (1 + Real.log Z_F) ≤ 15 * L := by
      rw [hlogZF]
      have hαR : α * Real.log R ≤ 2 * Real.log R :=
        mul_le_mul_of_nonneg_right hα_le2 hlogR_pos.le
      linarith only [hαR, hlogR1, hlogR_le_L]
    have hp1 : (5 * (1 + Real.log Z_F)) ^ (2 * (k + 1)) ≤
        (15 : ℝ) ^ (2 * k + 2) * L ^ (2 * k + 2) := by
      have hk1 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hk1, ← mul_pow]
      have hlogZF_nn : 0 ≤ Real.log Z_F := Real.log_nonneg hZF1
      exact pow_le_pow_left₀ (by linarith only [hlogZF_nn]) h5log (2 * k + 2)
    have hp2 : S_1d_F ^ (2 * k + 4) ≤ (3 : ℝ) ^ (2 * k + 4) * L ^ (2 * k + 4) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dF_nn hS1dF_le_3L (2 * k + 4)
    have hexp_L : Real.exp ((2 * α) * Real.log R) * L ^ E_prog ≤
        ((32 ^ E_prog * E_prog.factorial : ℕ) : ℝ) * (thirtySecondRoot (X : ℝ)) ^ 31 :=
      exp_mul_log_pow_le_thirtySecondRoot_pow E_prog (by exact_mod_cast hX1) hR1 hR_le_fourthX
        (by linarith only [hα_cap])
    have hprod_le :
        2 * M_F ^ 2 * Z_F ^ 2 * (5 * (1 + Real.log Z_F)) ^ (2 * (k + 1)) * S_1d_F ^ (2 * k + 4) ≤
        C_prog * (thirtySecondRoot (X : ℝ)) ^ 31 := by
      rw [hZF_sq]
      have hb := mul_le_mul_of_nonneg_left hp1
        (mul_nonneg (by positivity : 0 ≤ 2 * M_F ^ 2) (Real.exp_nonneg ((2 * α) * Real.log R)))
      have hc := mul_le_mul hb hp2 (pow_nonneg hS1dF_nn _) (by positivity)
      have hexp_eq : L ^ (2 * k + 2) * L ^ (2 * k + 4) = L ^ E_prog := by
        rw [← pow_add]; congr 1; dsimp [E_prog]; ring
      calc 2 * M_F ^ 2 * Real.exp ((2 * α) * Real.log R) *
              (5 * (1 + Real.log Z_F)) ^ (2 * (k + 1)) * S_1d_F ^ (2 * k + 4)
          ≤ (2 * M_F ^ 2 * (15 : ℝ) ^ (2 * k + 2) * (3 : ℝ) ^ (2 * k + 4)) *
              (Real.exp ((2 * α) * Real.log R) * (L ^ (2 * k + 2) * L ^ (2 * k + 4))) := by
            linarith only [hc]
        _ = (2 * M_F ^ 2 * (15 : ℝ) ^ (2 * k + 2) * (3 : ℝ) ^ (2 * k + 4)) *
              (Real.exp ((2 * α) * Real.log R) * L ^ E_prog) := by rw [hexp_eq]
        _ ≤ (2 * M_F ^ 2 * (15 : ℝ) ^ (2 * k + 2) * (3 : ℝ) ^ (2 * k + 4)) *
              (((32 ^ E_prog * E_prog.factorial : ℕ) : ℝ) * (thirtySecondRoot (X : ℝ)) ^ 31) :=
            mul_le_mul_of_nonneg_left hexp_L (by positivity)
        _ = C_prog * (thirtySecondRoot (X : ℝ)) ^ 31 := by dsimp [C_prog]; ring
    have htX_Cprog : (64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) / δ ≤ thirtySecondRoot (X : ℝ) :=
      le_trans (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)) htX_ge
    have htX_bound : C_prog * (thirtySecondRoot (X : ℝ)) ^ 31 ≤
        ((X : ℝ) / (W₀ : ℝ)) * (δ / (64 * (m_target : ℝ))) := by
      have htX32 : (thirtySecondRoot (X : ℝ)) ^ 32 = (X : ℝ) :=
        thirtySecondRoot_pow_thirty_two (Nat.cast_nonneg X)
      have hmul := (div_le_iff₀ hδ_pos).mp htX_Cprog
      have hmul31 :
          (64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) * (thirtySecondRoot (X : ℝ)) ^ 31 ≤
          δ * (X : ℝ) := by
        calc (64 * (m_target : ℝ) * (W₀ : ℝ) * C_prog) * (thirtySecondRoot (X : ℝ)) ^ 31
            ≤ (thirtySecondRoot (X : ℝ) * δ) * (thirtySecondRoot (X : ℝ)) ^ 31 :=
              mul_le_mul_of_nonneg_right hmul (pow_nonneg (thirtySecondRoot_nonneg _) 31)
          _ = δ * (thirtySecondRoot (X : ℝ)) ^ 32 := by ring
          _ = δ * (X : ℝ) := by rw [htX32]
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      linarith only [hmul31]
    have huW_pow1 : (1 : ℝ) ≤ u_W ^ (k + 1) := one_le_pow₀ huW_ge1
    calc 2 * M_F ^ 2 * Z_F ^ 2 * (5 * (1 + Real.log Z_F)) ^ (2 * (k + 1)) * S_1d_F ^ (2 * k + 4)
        ≤ ((X : ℝ) / (W₀ : ℝ)) * (δ / (64 * (m_target : ℝ))) := hprod_le.trans htX_bound
      _ = ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * 1) := by ring
      _ ≤ ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huW_pow1 (by positivity))
            (div_nonneg (Nat.cast_nonneg X) hW₀_pos.le)
  have hQ1_le :
      (∑ d ∈ coupledSimplex (k + 1) W' Z_F,
        ∑ e ∈ coupledSimplex (k + 1) W' Z_F,
          if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
            (selbergWeight W' Z_F y_F d * selbergWeight W' Z_F y_F e) /
              ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
          else 0) ≤
      u_W ^ (k + 1) * dilatedSimplexEnergy (k + 1) α F +
        (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) +
        (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1) := by
    have h2' := sub_le_iff_le_add'.mp h2
    change (∑ d ∈ coupledSimplex (k + 1) W' Z_F,
        ∑ e ∈ coupledSimplex (k + 1) W' Z_F,
          if ∀ p : OffDiag (k + 1), Nat.Coprime (d p.1.1) (e p.1.2) then
            (selbergWeight W' Z_F y_F d * selbergWeight W' Z_F y_F e) /
              ∏ i : Fin (k + 1), (Nat.lcm (d i) (e i) : ℝ)
          else 0) ≤
      (∑ r ∈ coupledSimplex (k + 1) W' Z_F,
        (y_F r) ^ 2 / ∏ i : Fin (k + 1), ((r i).totient : ℝ)) +
        (((4 * ((k + 1 : ℕ) : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d_F ^ (k + 1)) at h2'
    linarith only [h2', h3', hlat_G, hw₀_S1_err]
  have hXW_nn : 0 ≤ (X : ℝ) / (W₀ : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_pos.le
  calc sieveS1 W₀ v₀ W' Z_F y_F h_v X
      ≤ ((X : ℝ) / (W₀ : ℝ)) *
          (u_W ^ (k + 1) * dilatedSimplexEnergy (k + 1) α F +
            (δ / (32 * (m_target : ℝ))) * u_W ^ (k + 1) +
            (δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) +
        ((X : ℝ) / (W₀ : ℝ)) * ((δ / (64 * (m_target : ℝ))) * u_W ^ (k + 1)) :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left hQ1_le hXW_nn) hprog_S1)
    _ = (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
          (dilatedSimplexEnergy (k + 1) α F + δ / (16 * (m_target : ℝ))) := by
        ring

/-- **Unconditional Two-Array `DHL[k + 1, m_target + 1]` Master Theorem (`V = 0`)**:
For any dilated simplex scales `0 < β ≤ α ≤ 15 / 8` satisfying the pure Bombieri–Vinogradov
constraint `α + β ≤ 2` and any coordinate-polynomial profiles `F, U` on `ℝ^{k+1}` with
`totalTwoArrayMarginalEnergy α β F U / dilatedSimplexEnergy (k + 1) α F > 4 * m_target`,
every admissible `(k + 1)`-tuple captures at least `m_target + 1` primes infinitely often. -/
theorem unconditional_dhl_of_twoArray_coordPoly_rayleigh {k m_target : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m_target)
    {α β : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α) (hαβ2 : α + β ≤ 2) (hα_cap : α ≤ 15 / 8)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U)
    (hI_pos : 0 < dilatedSimplexEnergy (k + 1) α F)
    (hRayleigh : 4 * (m_target : ℝ) <
      totalTwoArrayMarginalEnergy α β F U / dilatedSimplexEnergy (k + 1) α F) :
    DHL (k + 1) (m_target + 1) := by
  classical
  intro H hH_card hadm
  rw [Filter.frequently_atTop]
  have hex_enum : ∃ h_v : Fin (k + 1) → ℕ,
      Function.Injective h_v ∧ (∀ i, h_v i ∈ H) ∧
      ∀ x ∈ H, ∃ i, h_v i = x := by
    let eH : Fin (k + 1) ≃ {x // x ∈ H} :=
      (Fintype.equivFinOfCardEq (by simp [hH_card])).symm
    refine ⟨fun i => (eH i).1, ?_, fun i => (eH i).2, fun x hx => ⟨eH.symm ⟨x, hx⟩, by simp⟩⟩
    intro i₁ i₂ heq
    exact eH.injective (Subtype.ext heq)
  rcases hex_enum with ⟨h_v, hinj, hh_mem, hh_surj⟩
  let I_val := dilatedSimplexEnergy (k + 1) α F
  let J_val := totalTwoArrayMarginalEnergy α β F U
  have hJ_gt : 4 * (m_target : ℝ) * I_val < J_val := (lt_div_iff₀ hI_pos).mp hRayleigh
  let δ := J_val - 4 * (m_target : ℝ) * I_val
  have hδ_pos : 0 < δ := sub_pos.mpr hJ_gt
  have hJ_eq_δ : J_val = 4 * (m_target : ℝ) * I_val + δ := by dsimp [δ]; ring
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  obtain ⟨w₀_S2, _, _, hS2_unif⟩ :=
    twoArray_S2_uniform_thresholds hk hm hβ_pos hβα hαβ2 hF hU hinj hI_pos hδ_pos hJ_eq_δ
  obtain ⟨w₀_S1, _, _, hS1_unif⟩ :=
    sieveS1_dilated_uniform_thresholds hm hα_pos hα_cap hF hinj hδ_pos
  let w₀ : ℕ := max w₀_S1 w₀_S2
  let W₀ := wheelModulus w₀
  obtain ⟨v₀, _, hv₀_H⟩ := exists_wheel_translate_coprime hadm (squarefree_wheelModulus w₀)
  have hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) W₀ :=
    fun i => hv₀_H (h_v i) (hh_mem i)
  obtain ⟨B_Q, X₀_bv, hX₀_bv32, hBV⟩ :=
    unconditional_divisor_weighted_thetaAP_bv w₀ (3 * k + 10) (2 * k)
  obtain ⟨t_L_S2_min, htL2_ge4, hS2_X⟩ := hS2_unif (le_max_right _ _) hv₀ B_Q
  obtain ⟨t_L_S1_min, t_X_S1_min, htL1_ge4, htX1_ge4, hS1_X⟩ :=
    hS1_unif (le_max_left _ _) hv₀ B_Q
  intro N₀
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let L_need : ℝ := max (t_L_S1_min ^ 4) (t_L_S2_min ^ 4)
  let X_cand : ℕ :=
    max (max N₀ X₀_bv)
      (max h_max
        (max (Nat.ceil (Real.exp L_need) + 1)
          (Nat.ceil (t_X_S1_min ^ 32) + 1)))
  have hX_N₀ : N₀ ≤ X_cand := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_bv : X₀_bv ≤ X_cand := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX32 : 32 ≤ X_cand := le_trans hX₀_bv32 hX_bv
  have hh_le_X : ∀ i : Fin (k + 1), h_v i ≤ X_cand := fun i =>
    le_trans (hh_lt_max i).le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hL_ge_need : L_need ≤ Real.log (X_cand : ℝ) := by
    have h1 : Nat.ceil (Real.exp L_need) ≤ X_cand :=
      le_trans (Nat.le_succ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : Real.exp L_need ≤ (X_cand : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 := Real.log_le_log (Real.exp_pos L_need) h2
    rwa [Real.log_exp] at h3
  have htX32_ge : t_X_S1_min ≤ thirtySecondRoot (X_cand : ℝ) := by
    have h1 : Nat.ceil (t_X_S1_min ^ 32) ≤ X_cand :=
      le_trans (Nat.le_succ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : t_X_S1_min ^ 32 ≤ (X_cand : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : thirtySecondRoot (t_X_S1_min ^ 32) ≤ thirtySecondRoot (X_cand : ℝ) :=
      thirtySecondRoot_mono h2
    rwa [thirtySecondRoot_pow_thirty_two_self (by linarith [htX1_ge4])] at h3
  have htX4_ge : 4 ≤ fourthRoot (X_cand : ℝ) := by
    have ht8 : (thirtySecondRoot (X_cand : ℝ)) ^ 8 = fourthRoot (X_cand : ℝ) := by
      have h32 := thirtySecondRoot_pow_thirty_two (Nat.cast_nonneg X_cand)
      have hpow4 : ((thirtySecondRoot (X_cand : ℝ)) ^ 8) ^ 4 = (X_cand : ℝ) := by
        calc ((thirtySecondRoot (X_cand : ℝ)) ^ 8) ^ 4
            = (thirtySecondRoot (X_cand : ℝ)) ^ 32 := by ring
          _ = (X_cand : ℝ) := h32
      have hc := congrArg fourthRoot hpow4
      rw [fourthRoot_pow_four_self_two (pow_nonneg (thirtySecondRoot_nonneg _) 8)] at hc
      exact hc
    rw [← ht8]
    have h4_le : (4 : ℝ) ≤ thirtySecondRoot (X_cand : ℝ) := le_trans htX1_ge4 htX32_ge
    calc (4 : ℝ) ≤ (4 : ℝ) ^ 8 := by norm_num
      _ ≤ (thirtySecondRoot (X_cand : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) h4_le 8
  obtain ⟨p_bad, hp_bad, hgt_pbad, hBV_X⟩ := hBV hX_bv
  have hS1_val := hS1_X hX32 (le_trans (le_max_left _ _) hL_ge_need) htX32_ge hp_bad hgt_pbad
  rcases hS2_X hX32 hh_le_X (le_trans (le_max_right _ _) hL_ge_need) htX4_ge
      hp_bad hgt_pbad hBV_X with ⟨_, _, _, hdom⟩
  let W' := W₀ * p_bad
  let L := Real.log (X_cand : ℝ)
  let R := fourthRoot (X_cand : ℝ) / L ^ (B_Q + 1)
  let Z_F := Real.exp (α * Real.log R)
  let Z_U := Real.exp (β * Real.log R)
  let y_F : (Fin (k + 1) → ℕ) → ℝ := fun r => F (fun l => Real.log (r l : ℝ) / Real.log R)
  let y_U : (Fin (k + 1) → ℕ) → ℝ := fun r => U (fun l => Real.log (r l : ℝ) / Real.log R)
  have hS1_nn : 0 ≤ sieveS1 W₀ v₀ W' Z_F y_F h_v X_cand :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstrict := hdom hS1_nn hS1_val
  have hprob_eq :
      (∑ n ∈ (Finset.Ioc X_cand (2 * X_cand)).filter (fun n => n ≡ v₀ [MOD W₀]),
        probedMajorantWeight (sieveFactor W' Z_F y_F h_v) (sieveFactor W' Z_U y_U h_v)
          (fun _ => 0) n) =
      sieveS1 W₀ v₀ W' Z_F y_F h_v X_cand := by
    unfold sieveS1
    exact Finset.sum_congr rfl (fun n _ => probedMajorantWeight_zero_probe _ _ n)
  rw [← hprob_eq] at hstrict
  obtain ⟨n, hnIoc, hcard_fin⟩ :=
    exists_multiPrime_translate_of_probed_sieve_gt (by omega : 1 ≤ X_cand) hh_le_X hstrict
  refine ⟨n, le_trans hX_N₀ (Finset.mem_Ioc.mp hnIoc).1.le, ?_⟩
  have himg_eq :
      (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_v i))).image h_v =
      H.filter (fun h => Nat.Prime (n + h)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hpr, rfl⟩
      exact ⟨hh_mem i, hpr⟩
    · rintro ⟨hxH, hpr⟩
      obtain ⟨i, rfl⟩ := hh_surj x hxH
      exact ⟨i, hpr, rfl⟩
  rw [← himg_eq, Finset.card_image_of_injective _ hinj]
  exact hcard_fin

end TruthMines.UnconditionalPrimeGaps
