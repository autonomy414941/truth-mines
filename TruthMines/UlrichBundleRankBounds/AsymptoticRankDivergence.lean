import TruthMines.UlrichBundleRankBounds.WhitneyChernIdentity

/-!
# Positivity-Free Uniform All-Degree, All-Characteristic Divergence of Ulrich Bundle Ranks

In characteristic zero, Lopez and Raychaudhury (`arXiv:2503.13396v2`, January 2026) and
Lopez, Raychaudhury, and Takahashi (`arXiv:2607.03944v2`, July 2026) proved via
Hirzebruch–Riemann–Roch, Kodaira-type vanishing, and Lazarsfeld positivity of twisted normal bundles
that the minimum rank of an Ulrich bundle on a smooth complex projective hypersurface
`X ⊂ ℙ^{m+1}_ℂ` of degree `D ≥ 3` grows unboundedly with the dimension `m`.

In positive characteristic `char(k) = p > 0` (or across `D = 2` uniformly with `D ≥ 3`),
characteristic-zero vanishing and topological `K`-theory (`arXiv:2612.10140v1`) are unavailable.

In this module we prove a strictly stronger, characteristic-free and **positivity-free** divergence
theorem:

1. **Polynomial Lift & Top-`D`-Degree Asymptotic Recurrence (`ulrichChernPoly`,
   `asymptotic_whitney_relation`)**:
   Lifting `ulrichPowerSum D j` and `ulrichChern r D j` to universal polynomials in `ℚ[D]` of
   degree `≤ j` and extracting `[D^k]` from `whitney_coeff_relation` via an elementary Cauchy
   root bound shows that the leading coefficients `L_j(r) = [D^j] C_j(r, D)` satisfy
   `∑_{j=0}^k ((r^{k-j} / (k - j)!) - qBinom(r - j, k - j)) (-1)^{k-j} L_j(r) = 0` for all `k ≥ 0`.
2. **Wronskian Transcendence Obstruction to Eventual Vanishing
   (`exists_gt_rank_asymptoticChernCoeff_ne_zero`, `exists_gt_rank_ulrichChernPoly_ne_zero`)**:
   If `L_j(r) = 0` held for all `j > r` at some rank `r ≥ 1`, then `E_{-r}(X) P_r(X) = Q_r(X)` in
   `ℚ⟦X⟧` with nonzero polynomials `P_r, Q_r ∈ ℚ[X]` (`P_r(0) = Q_r(0) = 1`), yielding the
   polynomial Wronskian equation `P_r' Q_r - P_r Q_r' = r · P_r Q_r` in `ℚ[X]`, whose coefficient
   at `deg P_r + deg Q_r` vanishes on the left and equals `r · lc(P_r) · lc(Q_r) ≠ 0` on the right.
   Consequently, for **every** `r ≥ 1` there exists `j₀ > r` such that `C_{j₀}(r, D) ∈ ℚ[D]` has
   nonzero `D^{j₀}` coefficient (and hence is nonzero for all `D ≥ D₀(r)`).
3. **Uniform All-Degree (`D ≥ 2`) Divergence Without Positivity on Numerical Chern Data
   (`whitney_rank_unbounded_uniform_all_deg_all_char`,
   `ulrich_rank_unbounded_uniform_all_deg_all_char`)**:
   Combining high-degree non-vanishing of `C_{j₀(r)}(r, D)` (`D ≥ D₀(r)`) with the bounded-degree
   rank-vanishing bound `m ≤ (D + 1) r` (`2 ≤ D < D₀(r)`) proves that for every target rank `R`,
   there exists `M` such that for **all** `m ≥ M` and **all** `D ≥ 2`, any
   `WhitneyRankVanishingData m D r` (without assuming `γ_j ≥ 0`) — and hence any
   `UlrichHypersurfaceChernData m D r` — satisfies `R ≤ r`. Constructing such numerical Chern data
   from an arbitrary Ulrich bundle lies outside the formal proof.
-/

set_option autoImplicit false

namespace TruthMines.UlrichBundleRankBounds

open scoped PowerSeries

/-! ## Elementary Degree-Truncation Predicates and Cauchy Root Bound in `ℚ[X]` -/

/-- `CoeffZeroAbove d P` states that all coefficients of `P ∈ ℚ[X]` strictly above degree `d` vanish. -/
def CoeffZeroAbove (d : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, d < k → P.coeff k = 0

theorem coeffZeroAbove_C (c : ℚ) (d : ℕ) : CoeffZeroAbove d (Polynomial.C c) := by
  intro k hk
  rw [Polynomial.coeff_C]; simp [show k ≠ 0 by omega]

theorem coeffZeroAbove_one (d : ℕ) : CoeffZeroAbove d 1 := by
  simpa using coeffZeroAbove_C 1 d

theorem coeffZeroAbove_X_pow (n : ℕ) : CoeffZeroAbove n (Polynomial.X ^ n) := by
  intro k hk
  rw [Polynomial.coeff_X_pow]; simp [show ¬(k = n) by omega]

theorem coeffZeroAbove_mono {d₁ d₂ : ℕ} {P : Polynomial ℚ}
    (hle : d₁ ≤ d₂) (hP : CoeffZeroAbove d₁ P) : CoeffZeroAbove d₂ P :=
  fun k hk => hP k (Nat.lt_of_le_of_lt hle hk)

theorem coeffZeroAbove_sub {d : ℕ} {A B : Polynomial ℚ}
    (hA : CoeffZeroAbove d A) (hB : CoeffZeroAbove d B) : CoeffZeroAbove d (A - B) := by
  intro k hk
  rw [Polynomial.coeff_sub, hA k hk, hB k hk, sub_zero]

theorem coeffZeroAbove_C_mul (c : ℚ) {d : ℕ} {A : Polynomial ℚ}
    (hA : CoeffZeroAbove d A) : CoeffZeroAbove d (Polynomial.C c * A) := by
  intro k hk
  rw [Polynomial.coeff_C_mul, hA k hk, mul_zero]

theorem coeffZeroAbove_neg_X_pow (n : ℕ) : CoeffZeroAbove n ((-Polynomial.X) ^ n) := by
  intro k hk
  have h0 : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X := by simp
  have h1 : (-Polynomial.X : Polynomial ℚ) ^ n = Polynomial.C ((-1 : ℚ) ^ n) * Polynomial.X ^ n := by
    rw [h0, mul_pow, ← map_pow]
  rw [h1]
  exact coeffZeroAbove_C_mul _ (coeffZeroAbove_X_pow n) k hk

theorem coeffZeroAbove_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, CoeffZeroAbove d (f i)) : CoeffZeroAbove d (∑ i ∈ s, f i) := by
  intro k hk
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => hf i hi k hk

theorem coeffZeroAbove_mul {a b : ℕ} {A B : Polynomial ℚ}
    (hA : CoeffZeroAbove a A) (hB : CoeffZeroAbove b B) : CoeffZeroAbove (a + b) (A * B) := by
  intro k hk
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.1 hp
  by_cases ha : a < p.1
  · rw [hA p.1 ha, zero_mul]
  · have hb : b < p.2 := by omega
    rw [hB p.2 hb, mul_zero]

/-- Top-degree product coefficient under `CoeffZeroAbove` bounds, with no `≠ 0` side conditions. -/
theorem coeff_mul_top {a b : ℕ} {A B : Polynomial ℚ}
    (hA : CoeffZeroAbove a A) (hB : CoeffZeroAbove b B) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro p hp hne
    have hsum : p.1 + p.2 = a + b := Finset.mem_antidiagonal.1 hp
    by_cases ha : a < p.1
    · rw [hA p.1 ha, zero_mul]
    · by_cases hb : b < p.2
      · rw [hB p.2 hb, mul_zero]
      · exfalso
        apply hne
        ext <;> omega
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.2 rfl)

/-- Elementary Cauchy root bound in `ℚ[X]`: every nonzero rational polynomial is nonzero at all
sufficiently large natural numbers. -/
theorem exists_nat_forall_ge_eval_ne_zero {P : Polynomial ℚ} (hP : P ≠ 0) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → P.eval (D : ℚ) ≠ 0 := by
  set d : ℕ := P.natDegree
  set ad : ℚ := P.leadingCoeff
  have had_ne : ad ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
  have had_pos : 0 < |ad| := abs_pos.2 had_ne
  set S : ℚ := ∑ i ∈ Finset.range d, |P.coeff i|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℚ := 1 + S / |ad|
  rcases exists_nat_ge B with ⟨D₀, hD₀⟩
  refine ⟨D₀, fun D hD => ?_⟩
  set x : ℚ := (D : ℚ)
  have hxD₀ : (D₀ : ℚ) ≤ x := Nat.cast_le.2 hD
  have hxB : B ≤ x := le_trans hD₀ hxD₀
  have hx1 : 1 ≤ x := by
    have hdiv_nn : 0 ≤ S / |ad| := div_nonneg hS_nn (le_of_lt had_pos)
    linarith
  have hx_pos : 0 < x := by linarith
  rw [Polynomial.eval_eq_sum_range]
  change (∑ i ∈ Finset.range (d + 1), P.coeff i * x ^ i) ≠ 0
  rw [Finset.sum_range_succ]
  have hlead : P.coeff d = ad := Polynomial.coeff_natDegree
  rw [hlead]
  rcases d with _ | d'
  · simp [had_ne]
  · intro heval
    have htail_eq : ad * x ^ (d' + 1) = -(∑ i ∈ Finset.range (d' + 1), P.coeff i * x ^ i) := by
      linarith
    have habs_eq : |ad * x ^ (d' + 1)| = |∑ i ∈ Finset.range (d' + 1), P.coeff i * x ^ i| := by
      rw [htail_eq, abs_neg]
    have htail_le : |∑ i ∈ Finset.range (d' + 1), P.coeff i * x ^ i| ≤ S * x ^ d' := by
      calc |∑ i ∈ Finset.range (d' + 1), P.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range (d' + 1), |P.coeff i * x ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (d' + 1), |P.coeff i| * x ^ d' := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx_pos) i)]
            have hi_le : i ≤ d' := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi_le) (abs_nonneg _)
        _ = S * x ^ d' := by rw [← Finset.sum_mul]
    have hstrict : S * x ^ d' < |ad * x ^ (d' + 1)| := by
      have hSx : S < |ad| * x := by
        have hB_def : |ad| * B = |ad| + S := by
          dsimp [B]
          rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt had_pos)]
        have hmul_le : |ad| * B ≤ |ad| * x := mul_le_mul_of_nonneg_left hxB (le_of_lt had_pos)
        linarith
      have hpow_pos : 0 < x ^ d' := pow_pos hx_pos d'
      calc S * x ^ d' < (|ad| * x) * x ^ d' := mul_lt_mul_of_pos_right hSx hpow_pos
        _ = |ad| * x ^ (d' + 1) := by rw [mul_assoc, ← pow_succ']
        _ = |ad * x ^ (d' + 1)| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx_pos) (d' + 1))]
    linarith

/-- Any polynomial in `ℚ[X]` vanishing at all natural numbers is identically zero. -/
theorem poly_eq_zero_of_forall_nat_eval_zero {P : Polynomial ℚ}
    (h : ∀ D : ℕ, P.eval (D : ℚ) = 0) : P = 0 := by
  by_contra hne
  rcases exists_nat_forall_ge_eval_ne_zero hne with ⟨D₀, hD₀⟩
  exact hD₀ D₀ le_rfl (h D₀)

/-! ## Polynomial Lifts of `qBinom`, `ulrichPowerSum`, and `ulrichChern` in `ℚ[D]` -/

/-- Polynomial lift of `qBinom`: `qBinomPoly P n = P (P - 1) ⋯ (P - n + 1) / n!`. -/
noncomputable def qBinomPoly (P : Polynomial ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
      Polynomial.C (((n + 1 : ℕ) : ℚ)⁻¹) *
        (qBinomPoly P n * (P - Polynomial.C (n : ℚ)))

theorem eval_qBinomPoly (P : Polynomial ℚ) (x : ℚ) :
    ∀ n : ℕ, (qBinomPoly P n).eval x = qBinom (P.eval x) n
  | 0 => by simp [qBinomPoly]
  | n + 1 => by
      simp only [qBinomPoly, qBinom_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, eval_qBinomPoly P x n]
      ring

theorem qBinomPoly_linear_deg_and_top (r : ℚ) :
    ∀ s : ℕ,
      CoeffZeroAbove s (qBinomPoly (Polynomial.C r * Polynomial.X) s) ∧
      (qBinomPoly (Polynomial.C r * Polynomial.X) s).coeff s =
        r ^ s / (Nat.factorial s : ℚ)
  | 0 => ⟨coeffZeroAbove_one 0, by simp [qBinomPoly]⟩
  | s + 1 => by
      rcases qBinomPoly_linear_deg_and_top r s with ⟨hdeg, htop⟩
      set L : Polynomial ℚ := Polynomial.C r * Polynomial.X - Polynomial.C (s : ℚ)
      have hL_deg : CoeffZeroAbove 1 L := by
        refine coeffZeroAbove_sub ?_ (coeffZeroAbove_C (s : ℚ) 1)
        simpa using coeffZeroAbove_C_mul r (coeffZeroAbove_X_pow 1)
      have hL_top : L.coeff 1 = r := by
        simp [L, Polynomial.coeff_C]
      refine ⟨?_, ?_⟩
      · dsimp only [qBinomPoly]
        exact coeffZeroAbove_C_mul _ (coeffZeroAbove_mul hdeg hL_deg)
      · dsimp only [qBinomPoly]
        rw [Polynomial.coeff_C_mul, coeff_mul_top hdeg hL_deg, htop, hL_top,
          Nat.factorial_succ, pow_succ]
        have hs1 : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hsf : (Nat.factorial s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
        push_cast
        field_simp [hs1, hsf]

/-- Universal polynomial `ulrichPowerSumPoly j ∈ ℚ[D]` representing `D ↦ ulrichPowerSum D j`. -/
noncomputable def ulrichPowerSumPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
      Polynomial.C (((n + 2 : ℕ) : ℚ)⁻¹) *
        (Polynomial.C ((-1 : ℚ) ^ (n + 1)) -
          ∑ i ∈ (Finset.range (n + 1)).attach,
            Polynomial.C (Nat.choose (n + 2) i.1 : ℚ) * (-Polynomial.X) ^ (n + 1 - i.1) *
              ulrichPowerSumPoly i.1)
termination_by j => j
decreasing_by
  exact Finset.mem_range.1 i.2

theorem eval_ulrichPowerSumPoly (D : ℚ) (j : ℕ) :
    (ulrichPowerSumPoly j).eval D = ulrichPowerSum D j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [ulrichPowerSumPoly, ulrichPowerSum_zero, Polynomial.eval_one]
    | succ n =>
      rw [ulrichPowerSumPoly, ulrichPowerSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]
      have hsum :
          (∑ x ∈ (Finset.range (n + 1)).attach,
            (Nat.choose (n + 2) x.1 : ℚ) * (-D) ^ (n + 1 - x.1) *
              (ulrichPowerSumPoly x.1).eval D) =
          ∑ x ∈ (Finset.range (n + 1)).attach,
            (Nat.choose (n + 2) x.1 : ℚ) * (-D) ^ (n + 1 - x.1) *
              ulrichPowerSum D x.1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ih x.1 (Finset.mem_range.1 x.2)]
      rw [hsum, div_eq_inv_mul]

theorem coeffZeroAbove_ulrichPowerSumPoly (j : ℕ) :
    CoeffZeroAbove j (ulrichPowerSumPoly j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [ulrichPowerSumPoly]
      exact coeffZeroAbove_one 0
    | succ n =>
      rw [ulrichPowerSumPoly]
      refine coeffZeroAbove_C_mul _ (coeffZeroAbove_sub (coeffZeroAbove_C _ _) ?_)
      refine coeffZeroAbove_sum _ _ _ fun x _ => ?_
      have hx_lt : x.1 < n + 1 := Finset.mem_range.1 x.2
      have hprod := coeffZeroAbove_mul
        (coeffZeroAbove_C_mul (Nat.choose (n + 2) x.1 : ℚ)
          (coeffZeroAbove_neg_X_pow (n + 1 - x.1)))
        (ih x.1 hx_lt)
      exact coeffZeroAbove_mono (by omega) hprod

/-- Universal polynomial `ulrichChernPoly r j ∈ ℚ[D]` representing `D ↦ ulrichChern r D j`. -/
noncomputable def ulrichChernPoly (r : ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
      Polynomial.C (((n + 1 : ℕ) : ℚ)⁻¹ * r) *
        ∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
          Polynomial.C ((-1 : ℚ) ^ (i.1 - 1)) * ulrichPowerSumPoly i.1 *
            ulrichChernPoly r (n + 1 - i.1)
termination_by j => j
decreasing_by
  have := (Finset.mem_Icc.1 i.2).1
  omega

theorem eval_ulrichChernPoly (r D : ℚ) (j : ℕ) :
    (ulrichChernPoly r j).eval D = ulrichChern r D j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [ulrichChernPoly, ulrichChern_zero, Polynomial.eval_one]
    | succ n =>
      rw [ulrichChernPoly, ulrichChern_of_ne_zero r D (Nat.succ_ne_zero n)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      rw [Finset.sum_attach (Finset.Icc 1 (n + 1)) fun i =>
        (-1 : ℚ) ^ (i - 1) * (ulrichPowerSumPoly i).eval D *
          (ulrichChernPoly r (n + 1 - i)).eval D]
      have hsum :
          (∑ i ∈ Finset.Icc 1 (n + 1),
            (-1 : ℚ) ^ (i - 1) * (ulrichPowerSumPoly i).eval D *
              (ulrichChernPoly r (n + 1 - i)).eval D) =
          ∑ i ∈ Finset.Icc 1 (n + 1),
            (-1 : ℚ) ^ (i - 1) * ulrichPowerSum D i * ulrichChern r D (n + 1 - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
        rw [eval_ulrichPowerSumPoly, ih (n + 1 - i) (by omega)]
      rw [hsum]
      ring

theorem coeffZeroAbove_ulrichChernPoly (r : ℚ) (j : ℕ) :
    CoeffZeroAbove j (ulrichChernPoly r j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [ulrichChernPoly]
      exact coeffZeroAbove_one 0
    | succ n =>
      rw [ulrichChernPoly]
      refine coeffZeroAbove_C_mul _ (coeffZeroAbove_sum _ _ _ fun x _ => ?_)
      rcases Finset.mem_Icc.1 x.2 with ⟨hx1, hxn⟩
      have hprod := coeffZeroAbove_mul
        (coeffZeroAbove_C_mul ((-1 : ℚ) ^ (x.1 - 1)) (coeffZeroAbove_ulrichPowerSumPoly x.1))
        (ih (n + 1 - x.1) (by omega))
      exact coeffZeroAbove_mono (by omega) hprod

/-- Top-degree (`D^j`) asymptotic Chern coefficient `L_j(r) = [D^j] C_j(r, D)`. -/
noncomputable def asymptoticChernCoeff (r : ℚ) (j : ℕ) : ℚ :=
  (ulrichChernPoly r j).coeff j

@[simp]
theorem asymptoticChernCoeff_zero (r : ℚ) : asymptoticChernCoeff r 0 = 1 := by
  simp [asymptoticChernCoeff, ulrichChernPoly]

/-- **Asymptotic Top-`D`-Degree Whitney Recurrence**:
for all `r, k : ℕ`,
`∑_{j=0}^k ((r^{k-j} / (k - j)!) - qBinom(r - j, k - j)) * (-1)^{k-j} * L_j(r) = 0`. -/
theorem asymptotic_whitney_relation (r k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (((r : ℚ) ^ (k - j) / (Nat.factorial (k - j) : ℚ)) -
        qBinom ((r : ℚ) - (j : ℚ)) (k - j)) *
        (-1 : ℚ) ^ (k - j) * asymptoticChernCoeff (r : ℚ) j = 0 := by
  set W : Polynomial ℚ :=
    ∑ j ∈ Finset.range (k + 1),
      (qBinomPoly (Polynomial.C (r : ℚ) * Polynomial.X) (k - j) -
        Polynomial.C (qBinom ((r : ℚ) - (j : ℚ)) (k - j)) * Polynomial.X ^ (k - j)) *
        (Polynomial.C ((-1 : ℚ) ^ (k - j)) * ulrichChernPoly (r : ℚ) j)
  have hW_zero : W = 0 := by
    refine poly_eq_zero_of_forall_nat_eval_zero fun D => ?_
    simp only [W, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_qBinomPoly,
      eval_ulrichChernPoly]
    have heq :
        (∑ j ∈ Finset.range (k + 1),
          (qBinom ((r : ℚ) * (D : ℚ)) (k - j) -
            qBinom ((r : ℚ) - (j : ℚ)) (k - j) * (D : ℚ) ^ (k - j)) *
            ((-1 : ℚ) ^ (k - j) * ulrichChern (r : ℚ) (D : ℚ) j)) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (r * D) (k - j) : ℚ) -
            qBinom ((r : ℚ) - (j : ℚ)) (k - j) * (D : ℚ) ^ (k - j)) *
            (-1 : ℚ) ^ (k - j) * ulrichChern (r : ℚ) (D : ℚ) j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : ((r : ℚ) * (D : ℚ)) = ((r * D : ℕ) : ℚ) := (Nat.cast_mul r D).symm
      rw [hcast, qBinom_natCast]
      ring
    rw [heq]
    exact whitney_coeff_relation r D k
  have hcoeff := congr_arg (fun P : Polynomial ℚ => P.coeff k) hW_zero
  simp only [Polynomial.coeff_zero] at hcoeff
  rw [← hcoeff]
  dsimp only [W]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rcases qBinomPoly_linear_deg_and_top (r : ℚ) (k - j) with ⟨hq_deg, hq_top⟩
  have hA_deg : CoeffZeroAbove (k - j)
      (qBinomPoly (Polynomial.C (r : ℚ) * Polynomial.X) (k - j) -
        Polynomial.C (qBinom ((r : ℚ) - (j : ℚ)) (k - j)) * Polynomial.X ^ (k - j)) :=
    coeffZeroAbove_sub hq_deg (coeffZeroAbove_C_mul _ (coeffZeroAbove_X_pow (k - j)))
  have hB_deg : CoeffZeroAbove j
      (Polynomial.C ((-1 : ℚ) ^ (k - j)) * ulrichChernPoly (r : ℚ) j) :=
    coeffZeroAbove_C_mul _ (coeffZeroAbove_ulrichChernPoly (r : ℚ) j)
  have hk_split : (k - j) + j = k := by omega
  have htop_c := coeff_mul_top hA_deg hB_deg
  rw [hk_split] at htop_c
  rw [htop_c, Polynomial.coeff_sub, hq_top,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
    Polynomial.coeff_C_mul]
  dsimp only [asymptoticChernCoeff]
  ring

/-! ## Formal Exponential Series and Polynomial Wronskian Transcendence Obstruction -/

/-- Embedding `ℚ[X] → ℚ⟦X⟧` via `PowerSeries.mk P.coeff`. -/
def polyToSeries (P : Polynomial ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk P.coeff

@[simp]
theorem coeff_polyToSeries (P : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (polyToSeries P) = P.coeff n :=
  PowerSeries.coeff_mk n P.coeff

theorem polyToSeries_injective {A B : Polynomial ℚ}
    (h : polyToSeries A = polyToSeries B) : A = B := by
  ext n
  simpa using congr_arg (PowerSeries.coeff n) h

theorem polyToSeries_add (A B : Polynomial ℚ) :
    polyToSeries (A + B) = polyToSeries A + polyToSeries B := by
  ext n
  simp

theorem polyToSeries_C_mul (c : ℚ) (A : Polynomial ℚ) :
    polyToSeries (Polynomial.C c * A) = PowerSeries.C c * polyToSeries A := by
  ext n
  simp

theorem polyToSeries_mul (A B : Polynomial ℚ) :
    polyToSeries (A * B) = polyToSeries A * polyToSeries B := by
  ext n
  simp [PowerSeries.coeff_mul, Polynomial.coeff_mul]

theorem derivative_polyToSeries (P : Polynomial ℚ) :
    d⁄dX (polyToSeries P) = polyToSeries P.derivative := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_polyToSeries, coeff_polyToSeries,
    Polynomial.coeff_derivative]

/-- Formal exponential power series `exp(a X) = ∑_{n ≥ 0} (a^n / n!) X^n` in `ℚ⟦X⟧`. -/
noncomputable def expSeries (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => a ^ n / (Nat.factorial n : ℚ)

@[simp]
theorem coeff_expSeries (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n (expSeries a) = a ^ n / (Nat.factorial n : ℚ) :=
  PowerSeries.coeff_mk n _

theorem derivative_expSeries (a : ℚ) :
    d⁄dX (expSeries a) = PowerSeries.C a * expSeries a := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_expSeries, coeff_expSeries,
    Nat.factorial_succ, pow_succ']
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hnf : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  push_cast
  field_simp [hn1, hnf]

theorem expSeries_mul_neg (a : ℚ) : expSeries a * expSeries (-a) = 1 := by
  ext n
  cases n with
  | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, expSeries]
  | succ m =>
      have hrhs : PowerSeries.coeff (m + 1) (1 : ℚ⟦X⟧) = 0 := by
        simp [PowerSeries.coeff_one]
      rw [hrhs, PowerSeries.coeff_mul]
      have hbij :
          (∑ p ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff p.1 (expSeries a) * PowerSeries.coeff p.2 (expSeries (-a))) =
          ∑ i ∈ Finset.range (m + 2),
            (a ^ i / (Nat.factorial i : ℚ)) *
              ((-a) ^ (m + 1 - i) / (Nat.factorial (m + 1 - i) : ℚ)) := by
        symm
        refine Finset.sum_bij (fun i _ => (i, m + 1 - i)) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_antidiagonal]
          have := Finset.mem_range.1 hi
          omega
        · intro i₁ _ i₂ _ h
          exact congr_arg Prod.fst h
        · intro p hp
          have hs := Finset.mem_antidiagonal.1 hp
          refine ⟨p.1, Finset.mem_range.2 (by omega), ?_⟩
          refine Prod.ext rfl (by dsimp; omega)
        · intro i _
          simp
      rw [hbij]
      have hfac_ne : (Nat.factorial (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m + 1))
      suffices hmul :
          (Nat.factorial (m + 1) : ℚ) *
            (∑ i ∈ Finset.range (m + 2),
              (a ^ i / (Nat.factorial i : ℚ)) *
                ((-a) ^ (m + 1 - i) / (Nat.factorial (m + 1 - i) : ℚ))) = 0 by
        exact (mul_eq_zero.1 hmul).resolve_left hfac_ne
      rw [Finset.mul_sum]
      have hbinom :
          (∑ i ∈ Finset.range (m + 2),
            (Nat.factorial (m + 1) : ℚ) *
              ((a ^ i / (Nat.factorial i : ℚ)) *
                ((-a) ^ (m + 1 - i) / (Nat.factorial (m + 1 - i) : ℚ)))) =
          ∑ i ∈ Finset.range (m + 2),
            a ^ i * (-a) ^ (m + 1 - i) * (Nat.choose (m + 1) i : ℚ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hile : i ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
        have hchoose_nat := Nat.choose_mul_factorial_mul_factorial hile
        have hchoose_q :
            (Nat.choose (m + 1) i : ℚ) * (Nat.factorial i : ℚ) *
                (Nat.factorial (m + 1 - i) : ℚ) =
              (Nat.factorial (m + 1) : ℚ) := by
          exact_mod_cast hchoose_nat
        have hfi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
        have hfm : (Nat.factorial (m + 1 - i) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m + 1 - i))
        rw [← hchoose_q]
        field_simp [hfi, hfm]
      rw [hbinom, ← add_pow a (-a) (m + 1), add_neg_cancel, zero_pow (Nat.succ_ne_zero m)]

/-- **Polynomial Wronskian Degree Contradiction**:
no two nonzero polynomials `P, Q ∈ ℚ[X]` can satisfy `P' Q - P Q' = c · P Q` for `c ≠ 0`. -/
theorem not_wronskian_eq_C_mul {P Q : Polynomial ℚ} {c : ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hc : c ≠ 0)
    (heq : P.derivative * Q - P * Q.derivative = Polynomial.C c * (P * Q)) : False := by
  set a : ℕ := P.natDegree
  set b : ℕ := Q.natDegree
  have hPa : CoeffZeroAbove a P := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hQb : CoeffZeroAbove b Q := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hrhs : (Polynomial.C c * (P * Q)).coeff (a + b) ≠ 0 := by
    rw [Polynomial.coeff_C_mul, coeff_mul_top hPa hQb]
    have h1 : P.coeff a ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.2 hP
    have h2 : Q.coeff b ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.2 hQ
    exact mul_ne_zero hc (mul_ne_zero h1 h2)
  have hlhs1 : (P.derivative * Q).coeff (a + b) = 0 := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs : p.1 + p.2 = a + b := Finset.mem_antidiagonal.1 hp
    by_cases hp1 : a ≤ p.1
    · rw [Polynomial.coeff_derivative, hPa (p.1 + 1) (by omega), zero_mul, zero_mul]
    · rw [hQb p.2 (by omega), mul_zero]
  have hlhs2 : (P * Q.derivative).coeff (a + b) = 0 := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs : p.1 + p.2 = a + b := Finset.mem_antidiagonal.1 hp
    by_cases hp2 : b ≤ p.2
    · rw [Polynomial.coeff_derivative, hQb (p.2 + 1) (by omega), zero_mul, mul_zero]
    · rw [hPa p.1 (by omega), zero_mul]
  have hlhs : (P.derivative * Q - P * Q.derivative).coeff (a + b) = 0 := by
    rw [Polynomial.coeff_sub, hlhs1, hlhs2, sub_zero]
  rw [heq] at hlhs
  exact hrhs hlhs

/-- **Non-Polynomial Asymptotic Obstruction (`L_{j₀}(r) ≠ 0` for Some `j₀ > r`)**:
for every rank `r ≥ 1`, there exists `j₀ > r` such that the leading coefficient
`L_{j₀}(r) = [D^{j₀}] C_{j₀}(r, D)` is nonzero. -/
theorem exists_gt_rank_asymptoticChernCoeff_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    ∃ j₀ : ℕ, r < j₀ ∧ asymptoticChernCoeff (r : ℚ) j₀ ≠ 0 := by
  by_contra hnone
  have hvan : ∀ j : ℕ, r < j → asymptoticChernCoeff (r : ℚ) j = 0 := by
    intro j hj
    by_contra hne
    exact hnone ⟨j, hj, hne⟩
  set P : Polynomial ℚ :=
    ∑ j ∈ Finset.range (r + 1),
      Polynomial.monomial j (asymptoticChernCoeff (r : ℚ) j)
  let dualCoeff : ℕ → ℚ := fun k =>
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose (r - j) (k - j) : ℚ) * (-1 : ℚ) ^ (k - j) *
        asymptoticChernCoeff (r : ℚ) j
  set Q : Polynomial ℚ :=
    ∑ k ∈ Finset.range (r + 1),
      Polynomial.monomial k (dualCoeff k)
  have hP_coeff : ∀ n : ℕ, P.coeff n = asymptoticChernCoeff (r : ℚ) n := by
    intro n
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hnr : n ≤ r
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.2 (by omega))
    · rw [hvan n (by omega)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : j < r + 1 := Finset.mem_range.1 hj
      simp [show ¬(j = n) by omega]
  have hdual_van : ∀ k : ℕ, r < k → dualCoeff k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjr : j ≤ r
    · have hlt : r - j < k - j := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · rw [hvan j (by omega), mul_zero]
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = dualCoeff k := by
    intro k
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hkr : k ≤ r
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.2 (by omega))
    · rw [hdual_van k (by omega)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : j < r + 1 := Finset.mem_range.1 hj
      simp [show ¬(j = k) by omega]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 := congr_arg (fun A : Polynomial ℚ => A.coeff 0) h0
    rw [hP_coeff 0, asymptoticChernCoeff_zero, Polynomial.coeff_zero] at hc0
    exact one_ne_zero hc0
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc0 := congr_arg (fun A : Polynomial ℚ => A.coeff 0) h0
    rw [hQ_coeff 0, Polynomial.coeff_zero] at hc0
    have hd0 : dualCoeff 0 = 1 := by simp [dualCoeff]
    rw [hd0] at hc0
    exact one_ne_zero hc0
  have hexp_eq : expSeries (-(r : ℚ)) * polyToSeries P = polyToSeries Q := by
    ext k
    rw [PowerSeries.coeff_mul, coeff_polyToSeries, hQ_coeff]
    have hbij :
        (∑ p ∈ Finset.antidiagonal k,
          PowerSeries.coeff p.1 (expSeries (-(r : ℚ))) *
            PowerSeries.coeff p.2 (polyToSeries P)) =
        ∑ j ∈ Finset.range (k + 1),
          ((-(r : ℚ)) ^ (k - j) / (Nat.factorial (k - j) : ℚ)) *
            asymptoticChernCoeff (r : ℚ) j := by
      symm
      refine Finset.sum_bij (fun j _ => (k - j, j)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_antidiagonal]
        have := Finset.mem_range.1 hj
        omega
      · intro j₁ _ j₂ _ h
        exact congr_arg Prod.snd h
      · intro p hp
        have hs := Finset.mem_antidiagonal.1 hp
        refine ⟨p.2, Finset.mem_range.2 (by omega), ?_⟩
        refine Prod.ext (by dsimp; omega) rfl
      · intro j _
        rw [coeff_expSeries, coeff_polyToSeries, hP_coeff]
    rw [hbij]
    have hrel := asymptotic_whitney_relation r k
    have hrel' :
        (∑ j ∈ Finset.range (k + 1),
          ((-(r : ℚ)) ^ (k - j) / (Nat.factorial (k - j) : ℚ)) *
            asymptoticChernCoeff (r : ℚ) j) -
        dualCoeff k = 0 := by
      dsimp only [dualCoeff]
      rw [← Finset.sum_sub_distrib, ← hrel]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hneg_pow : (-(r : ℚ)) ^ (k - j) = (r : ℚ) ^ (k - j) * (-1 : ℚ) ^ (k - j) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_comm]
      rw [hneg_pow]
      by_cases hjr : j ≤ r
      · have hsub : ((r : ℚ) - (j : ℚ)) = ((r - j : ℕ) : ℚ) := (Nat.cast_sub hjr).symm
        rw [hsub, qBinom_natCast]
        ring
      · rw [hvan j (by omega)]
        ring
    linarith
  have hP_exp : polyToSeries P = expSeries (r : ℚ) * polyToSeries Q := by
    calc polyToSeries P
        = 1 * polyToSeries P := (one_mul _).symm
      _ = (expSeries (r : ℚ) * expSeries (-(r : ℚ))) * polyToSeries P := by
            rw [expSeries_mul_neg]
      _ = expSeries (r : ℚ) * (expSeries (-(r : ℚ)) * polyToSeries P) := mul_assoc _ _ _
      _ = expSeries (r : ℚ) * polyToSeries Q := by rw [hexp_eq]
  have hderiv : polyToSeries P.derivative =
      expSeries (r : ℚ) * polyToSeries Q.derivative +
        polyToSeries Q * (PowerSeries.C (r : ℚ) * expSeries (r : ℚ)) := by
    have hd := congr_arg (d⁄dX) hP_exp
    rw [derivative_polyToSeries, Derivation.leibniz, derivative_expSeries,
      derivative_polyToSeries, smul_eq_mul, smul_eq_mul] at hd
    exact hd
  have hmulQ :
      polyToSeries (P.derivative * Q) =
        polyToSeries (Polynomial.C (r : ℚ) * (P * Q) + P * Q.derivative) := by
    rw [polyToSeries_mul, polyToSeries_add, polyToSeries_C_mul, polyToSeries_mul,
      polyToSeries_mul, hderiv]
    linear_combination
      (PowerSeries.C (r : ℚ) * polyToSeries Q + polyToSeries Q.derivative) * hP_exp.symm
  have hpoly_eq : P.derivative * Q = Polynomial.C (r : ℚ) * (P * Q) + P * Q.derivative :=
    polyToSeries_injective hmulQ
  have hwronsk : P.derivative * Q - P * Q.derivative = Polynomial.C (r : ℚ) * (P * Q) := by
    rw [hpoly_eq, add_sub_cancel_right]
  have hr_ne : (r : ℚ) ≠ 0 := by positivity
  exact not_wronskian_eq_C_mul hP_ne hQ_ne hr_ne hwronsk

/-- For every rank `r ≥ 1`, there exists `j₀ > r` such that `ulrichChernPoly r j₀ ≠ 0` in `ℚ[D]`. -/
theorem exists_gt_rank_ulrichChernPoly_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    ∃ j₀ : ℕ, r < j₀ ∧ ulrichChernPoly (r : ℚ) j₀ ≠ 0 := by
  rcases exists_gt_rank_asymptoticChernCoeff_ne_zero hr with ⟨j₀, hj₀, hne⟩
  refine ⟨j₀, hj₀, fun h0 => hne ?_⟩
  simp [asymptoticChernCoeff, h0]

/-! ## Positivity-Free Whitney Rank-Vanishing Data and Uniform All-Degree Divergence -/

/-- Purely cohomological / Chow four-term Whitney and rank-vanishing data on an `m`-dimensional
degree-`D` hypersurface in arbitrary characteristic, **without** assuming Chern nonnegativity
`0 ≤ γ_j`. -/
structure WhitneyRankVanishingData (m D r : ℕ) where
  gamma : ℕ → ℚ
  gamma_zero : gamma 0 = 1
  gamma_eq_zero_of_gt_rank : ∀ j, r < j → j ≤ m → gamma j = 0
  whitney_four_term :
    ∀ k, 1 ≤ k → k ≤ m →
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (r * D) (k - j) : ℚ) -
          (Nat.choose (r - j) (k - j) : ℚ) * (D : ℚ) ^ (k - j)) *
          (-1 : ℚ) ^ (k - j) * gamma j = 0

/-- Forgetful projection from `UlrichHypersurfaceChernData` to `WhitneyRankVanishingData`. -/
def UlrichHypersurfaceChernData.toWhitneyRankVanishingData
    {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r) :
    WhitneyRankVanishingData m D r where
  gamma := d.gamma
  gamma_zero := d.gamma_zero
  gamma_eq_zero_of_gt_rank := d.gamma_eq_zero_of_gt_rank
  whitney_four_term := d.whitney_four_term

/-- Even without `gamma_nonneg`, the four-term Whitney identity and rank vanishing uniquely identify
`γ_j = C_j(r, D)` for all `j < m` (`D ≥ 1`). -/
theorem WhitneyRankVanishingData.gamma_eq_ulrichChern
    {m D r : ℕ} (d : WhitneyRankVanishingData m D r) (hD : 1 ≤ D) :
    ∀ j, j < m → d.gamma j = ulrichChern (r : ℚ) (D : ℚ) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    by_cases hj0 : j = 0
    · subst hj0
      rw [d.gamma_zero, ulrichChern_zero]
    · have hk1 : 1 ≤ j + 1 := by omega
      have hkm : j + 1 ≤ m := by omega
      have hw_geom := d.whitney_four_term (j + 1) hk1 hkm
      have hw_univ := whitney_coeff_relation r D (j + 1)
      have hw_geom_q :
          ∑ i ∈ Finset.range (j + 2),
            ((Nat.choose (r * D) (j + 1 - i) : ℚ) -
              qBinom ((r : ℚ) - (i : ℚ)) (j + 1 - i) * (D : ℚ) ^ (j + 1 - i)) *
              (-1 : ℚ) ^ (j + 1 - i) * d.gamma i = 0 := by
        rw [← hw_geom]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := by
          have := Finset.mem_range.1 hi
          omega
        by_cases hir : i ≤ r
        · have hsub : ((r : ℚ) - (i : ℚ)) = ((r - i : ℕ) : ℚ) := (Nat.cast_sub hir).symm
          rw [hsub, qBinom_natCast]
        · have hgt : r < i := Nat.lt_of_not_ge hir
          rw [d.gamma_eq_zero_of_gt_rank i hgt him, mul_zero, mul_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hw_geom_q hw_univ
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, qBinom_zero, pow_zero,
        mul_one, sub_self, zero_mul, add_zero,
        show j + 1 - j = 1 by omega, Nat.choose_one_right, pow_one] at hw_geom_q hw_univ
      have hqb1 : qBinom ((r : ℚ) - (j : ℚ)) 1 = (r : ℚ) - (j : ℚ) := by
        rw [qBinom_succ, qBinom_zero]; simp
      rw [hqb1] at hw_geom_q hw_univ
      have hprev_eq :
          (∑ i ∈ Finset.range j,
            ((Nat.choose (r * D) (j + 1 - i) : ℚ) -
              qBinom ((r : ℚ) - (i : ℚ)) (j + 1 - i) * (D : ℚ) ^ (j + 1 - i)) *
              (-1 : ℚ) ^ (j + 1 - i) * d.gamma i) =
          ∑ i ∈ Finset.range j,
            ((Nat.choose (r * D) (j + 1 - i) : ℚ) -
              qBinom ((r : ℚ) - (i : ℚ)) (j + 1 - i) * (D : ℚ) ^ (j + 1 - i)) *
              (-1 : ℚ) ^ (j + 1 - i) * ulrichChern (r : ℚ) (D : ℚ) i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i < j := Finset.mem_range.1 hi
        rw [ih i hij (Nat.lt_trans hij hjm)]
      rw [hprev_eq] at hw_geom_q
      have hcoeff_eq :
          ((r * D : ℕ) : ℚ) - ((r : ℚ) - (j : ℚ)) * (D : ℚ) = (j : ℚ) * (D : ℚ) := by
        push_cast; ring
      rw [hcoeff_eq] at hw_geom_q hw_univ
      have hne : (j : ℚ) * (D : ℚ) * (-1 : ℚ) ≠ 0 := by
        have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hj0
        have hDq : (D : ℚ) ≠ 0 := by positivity
        exact mul_ne_zero (mul_ne_zero hjq hDq) (by norm_num)
      exact mul_left_cancel₀ hne (by linarith)

/-- Even without `gamma_nonneg`, rank vanishing forces `m ≤ (D + 1) * r` for all `r ≥ 1, D ≥ 2`. -/
theorem WhitneyRankVanishingData.linear_degree_rank_bound
    {m D r : ℕ} (d : WhitneyRankVanishingData m D r) (hr : 1 ≤ r) (hD : 2 ≤ D) :
    m ≤ (D + 1) * r := by
  by_contra hlt
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun j => d.gamma j ≠ 0
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.2 (by omega), by rw [d.gamma_zero]; exact one_ne_zero⟩
  let s : ℕ := S.max' ⟨0, h0S⟩
  have hs_mem : s ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hs_le_r : s ≤ r := by
    have := Finset.mem_range.1 (Finset.mem_filter.1 hs_mem).1
    omega
  have hs_ne : d.gamma s ≠ 0 := (Finset.mem_filter.1 hs_mem).2
  have hs_max : ∀ j, s < j → j ≤ r → d.gamma j = 0 := by
    intro j hsj hjr
    by_contra hj_ne
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj_ne⟩
    have hle : j ≤ s := Finset.le_max' S j hjS
    omega
  set k : ℕ := r * D + s
  have hrD : 2 * r ≤ r * D := by
    calc 2 * r = r * 2 := Nat.mul_comm 2 r
      _ ≤ r * D := Nat.mul_le_mul_left r hD
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ m := by
    have : k ≤ (D + 1) * r := by
      calc r * D + s ≤ r * D + r := by omega
        _ = (D + 1) * r := by ring
    omega
  have hw := d.whitney_four_term k hk1 hkm
  have hsingle :
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (r * D) (k - j) : ℚ) -
          (Nat.choose (r - j) (k - j) : ℚ) * (D : ℚ) ^ (k - j)) *
          (-1 : ℚ) ^ (k - j) * d.gamma j =
      (-1 : ℚ) ^ (r * D) * d.gamma s := by
    rw [Finset.sum_eq_single s]
    · have hks : k - s = r * D := by omega
      have hch_zero : Nat.choose (r - s) (r * D) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hks, Nat.choose_self, hch_zero]
      simp
    · intro j hj hne
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      by_cases hjs : j < s
      · have hgt1 : r * D < k - j := by omega
        have hgt2 : r - j < k - j := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
        simp
      · have hsj : s < j := by omega
        by_cases hjr : j ≤ r
        · rw [hs_max j hsj hjr, mul_zero]
        · rw [d.gamma_eq_zero_of_gt_rank j (by omega) (by omega), mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.2 (by omega))
  rw [hsingle] at hw
  have hpm : (-1 : ℚ) ^ (r * D) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hs_ne ((mul_eq_zero.1 hw).resolve_left hpm)

/-- For every fixed rank `r ≥ 1`, there exists a dimension threshold `M_r` ruling out
`WhitneyRankVanishingData m D r` uniformly across **all** degrees `D ≥ 2` and **all**
characteristics. -/
theorem exists_dim_obstruction_for_fixed_rank {r : ℕ} (hr : 1 ≤ r) :
    ∃ M_r : ℕ, ∀ {m D : ℕ}, M_r ≤ m → 2 ≤ D →
      IsEmpty (WhitneyRankVanishingData m D r) := by
  rcases exists_gt_rank_ulrichChernPoly_ne_zero hr with ⟨j₀, hj₀, hpoly_ne⟩
  rcases exists_nat_forall_ge_eval_ne_zero hpoly_ne with ⟨D₀, hD₀⟩
  set Dcap : ℕ := max D₀ 2
  refine ⟨max (j₀ + 1) ((Dcap + 1) * r + 1), ?_⟩
  intro m D hm hD
  refine ⟨fun d => ?_⟩
  by_cases hhigh : D₀ ≤ D
  · have hjm : j₀ < m := by
      have : j₀ + 1 ≤ max (j₀ + 1) ((Dcap + 1) * r + 1) := le_max_left _ _
      omega
    have hgamma_eq := d.gamma_eq_ulrichChern (by omega) j₀ hjm
    have hgamma0 := d.gamma_eq_zero_of_gt_rank j₀ hj₀ (Nat.le_of_lt hjm)
    have heval : (ulrichChernPoly (r : ℚ) j₀).eval (D : ℚ) = 0 := by
      rw [eval_ulrichChernPoly, ← hgamma_eq, hgamma0]
    exact hD₀ D hhigh heval
  · have hD_le : D ≤ Dcap := le_trans (by omega : D ≤ D₀) (le_max_left D₀ 2)
    have hm_le : m ≤ (D + 1) * r := d.linear_degree_rank_bound hr hD
    have hmul_le : (D + 1) * r ≤ (Dcap + 1) * r :=
      Nat.mul_le_mul_right r (Nat.add_le_add_right hD_le 1)
    have hcap_lt : (Dcap + 1) * r + 1 ≤ m :=
      le_trans (le_max_right (j₀ + 1) ((Dcap + 1) * r + 1)) hm
    omega

/-- **Positivity-Free Uniform All-Degree (`D ≥ 2`), All-Characteristic Divergence**:
for every target rank `R`, there exists `M` such that for all `m ≥ M`, all `D ≥ 2`, and all
`r ≥ 1`, any `WhitneyRankVanishingData m D r` (without assuming `0 ≤ γ_j`) satisfies `R ≤ r`. -/
theorem whitney_rank_unbounded_uniform_all_deg_all_char (R : ℕ) :
    ∃ M : ℕ, ∀ {m D r : ℕ}, M ≤ m → 2 ≤ D → 1 ≤ r →
      Nonempty (WhitneyRankVanishingData m D r) → R ≤ r := by
  induction R with
  | zero =>
    exact ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  | succ R' ih =>
    by_cases hR0 : R' = 0
    · subst hR0
      exact ⟨0, fun _ _ hr _ => hr⟩
    · have hR1 : 1 ≤ R' := Nat.pos_of_ne_zero hR0
      rcases ih with ⟨M₁, hM₁⟩
      rcases exists_dim_obstruction_for_fixed_rank hR1 with ⟨M₂, hM₂⟩
      refine ⟨max M₁ M₂, fun {m D r} hm hD hr hne => ?_⟩
      have hge : R' ≤ r := hM₁ (le_trans (le_max_left M₁ M₂) hm) hD hr hne
      by_cases heq : r = R'
      · subst heq
        rcases hne with ⟨d⟩
        exact False.elim ((hM₂ (le_trans (le_max_right M₁ M₂) hm) hD).false d)
      · omega

/-- **Uniform All-Degree (`D ≥ 2`), All-Characteristic Divergence of Ulrich Bundle Ranks**:
for every target rank `R`, there exists a dimension threshold `M` such that on **every**
`m`-dimensional projective hypersurface `X ⊂ ℙ^{m+1}_k` of dimension `m ≥ M` and degree `D ≥ 2`
over **any** field `k` of arbitrary characteristic `char(k) ≥ 0`, every nonzero Ulrich vector
bundle of rank `r ≥ 1` satisfies `R ≤ r`. -/
theorem ulrich_rank_unbounded_uniform_all_deg_all_char (R : ℕ) :
    ∃ M : ℕ, ∀ {m D r : ℕ}, M ≤ m → 2 ≤ D → 1 ≤ r →
      Nonempty (UlrichHypersurfaceChernData m D r) → R ≤ r := by
  rcases whitney_rank_unbounded_uniform_all_deg_all_char R with ⟨M, hM⟩
  exact ⟨M, fun hm hD hr ⟨d⟩ => hM hm hD hr ⟨d.toWhitneyRankVanishingData⟩⟩

end TruthMines.UlrichBundleRankBounds
