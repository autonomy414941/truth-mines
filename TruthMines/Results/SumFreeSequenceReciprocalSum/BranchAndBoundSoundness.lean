module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.CertificateChecker
public import TruthMines.Results.SumFreeSequenceReciprocalSum.CliqueAndChainBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Bitwise

/-!
# Soundness of the Packed-Stream Branch-and-Bound Verifier

Proves that any `ChunkTree` certificate accepted by `verifyPackedSumFreeTree` (together with
`AllTemplatesVerified` for the Pareto envelope template table) yields an unconditional real-valued
upper bound `finsetReciprocalSum F < (target : ℝ) / certScale` for every `IsPositiveSumFreeFinset F`
satisfying `∀ x ∈ F, xStart ≤ x`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-! ## Basic arithmetic, `ceilDiv`, `recipUpper`, and `tailRecipSum` helpers -/

/-- Partial reciprocal sum `∑_{n ∈ [nLo, nHi)} 1 / x_n` along `xs`. -/
noncomputable def tailRecipSum (xs : List ℕ) (nLo nHi : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico nLo nHi, (1 : ℝ) / (nthElem xs n : ℝ)

theorem tailRecipSum_nonneg (xs : List ℕ) (nLo nHi : ℕ) : 0 ≤ tailRecipSum xs nLo nHi := by
  unfold tailRecipSum
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem tailRecipSum_eq_zero_of_le {xs : List ℕ} {nLo nHi : ℕ} (h : nHi ≤ nLo) :
    tailRecipSum xs nLo nHi = 0 := by
  unfold tailRecipSum
  rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

theorem tailRecipSum_split {xs : List ℕ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    tailRecipSum xs a c = tailRecipSum xs a b + tailRecipSum xs b c := by
  unfold tailRecipSum
  exact (Finset.sum_Ico_consecutive (fun n => (1 : ℝ) / (nthElem xs n : ℝ)) hab hbc).symm

theorem tailRecipSum_mono_right {xs : List ℕ} {a b c : ℕ} (hbc : b ≤ c) :
    tailRecipSum xs a b ≤ tailRecipSum xs a c := by
  unfold tailRecipSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hbc)
    fun _ _ _ => by positivity

theorem tailRecipSum_mono_left {xs : List ℕ} {a b c : ℕ} (hab : a ≤ b) :
    tailRecipSum xs b c ≤ tailRecipSum xs a c := by
  unfold tailRecipSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hab)
    fun _ _ _ => by positivity

theorem tailRecipSum_succ_left {xs : List ℕ} {a b : ℕ} (hab : a < b) :
    tailRecipSum xs a b = (1 : ℝ) / (nthElem xs a : ℝ) + tailRecipSum xs (a + 1) b := by
  rw [tailRecipSum_split (by omega : a ≤ a + 1) (by omega : a + 1 ≤ b)]
  congr 1
  unfold tailRecipSum
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton]

private theorem list_map_sum_eq_sum_range (xs : List ℕ) :
    (xs.map (fun x : ℕ => (1 : ℝ) / (x : ℝ))).sum =
      ∑ i ∈ Finset.range xs.length, (1 : ℝ) / (xs.getD i 0 : ℝ) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih]
    have h0 : (a :: t).getD 0 0 = a := rfl
    have hs : ∀ k, (a :: t).getD (k + 1) 0 = t.getD k 0 := fun _ => rfl
    simp_rw [hs, h0]
    ring

theorem finsetReciprocalSum_eq_tailRecipSum (F : Finset ℕ) :
    finsetReciprocalSum F = tailRecipSum (F.sort (· ≤ ·)) 1 ((F.sort (· ≤ ·)).length + 1) := by
  rw [finsetReciprocalSum_eq_sort_sum, list_map_sum_eq_sum_range]
  set xs := F.sort (· ≤ ·)
  unfold tailRecipSum
  symm
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_range]
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_Ico] at hn₁ hn₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    rw [Finset.mem_Ico] at hn
    rfl

theorem le_mul_ceilDiv {a b : ℕ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  omega

theorem div_le_ceilDiv_real {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]
  exact_mod_cast le_mul_ceilDiv (a := a) hb

theorem certScale_div_le_recipUpper {x : ℕ} (hx : 0 < x) :
    (certScale : ℝ) / (x : ℝ) ≤ (recipUpper x : ℝ) := by
  change (certScale : ℝ) / (x : ℝ) ≤ (ceilDiv certScale x : ℝ)
  exact div_le_ceilDiv_real hx

theorem one_div_le_recipUpper_div_certScale {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 : ℝ) / (y : ℝ) * (certScale : ℝ) ≤ (recipUpper x : ℝ) := by
  have hy : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (lt_of_lt_of_le hx hxy)
  have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  have h1 : (1 : ℝ) / (y : ℝ) * (certScale : ℝ) ≤ (certScale : ℝ) / (x : ℝ) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hx) hxyR
  exact le_trans h1 (certScale_div_le_recipUpper hx)

/-! ## Soundness of `checkPow33_32` -/

private theorem two_mul_32_pow_23_le_33_pow_23 : 2 * 32 ^ 23 ≤ 33 ^ 23 := by decide

private theorem pow33Ratio1024_fin_spec :
    ∀ r : Fin 23, pow33Ratio1024 r.1 * 32 ^ r.1 ≤ 1024 * 33 ^ r.1 := by
  decide

private theorem pow33Ratio1024_spec (r : ℕ) (hr : r < 23) :
    pow33Ratio1024 r * 32 ^ r ≤ 1024 * 33 ^ r :=
  pow33Ratio1024_fin_spec ⟨r, hr⟩

theorem checkPow33_32_sound {num den L : ℕ} (h : checkPow33_32 num den L = true) :
    num * 32 ^ L ≤ den * 33 ^ L := by
  unfold checkPow33_32 at h
  dsimp only at h
  have hble : 1024 * num ≤ pow33Ratio1024 (L % 23) * Nat.shiftLeft den (L / 23) := by
    simpa [Nat.ble_eq] using h
  have hsh : Nat.shiftLeft den (L / 23) = den * 2 ^ (L / 23) := Nat.shiftLeft_eq den (L / 23)
  rw [hsh] at hble
  set k := L / 23
  set r := L % 23
  have hr : r < 23 := Nat.mod_lt L (by decide)
  have hL : L = 23 * k + r := (Nat.div_add_mod L 23).symm
  have hpow23 : 2 ^ k * (32 ^ 23) ^ k ≤ (33 ^ 23) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left two_mul_32_pow_23_le_33_pow_23 k
  have hstep1 : 1024 * (num * 32 ^ L) = (1024 * num) * 32 ^ (23 * k) * 32 ^ r := by
    rw [hL, pow_add]; ring
  have hstep2 : (1024 * num) * 32 ^ (23 * k) * 32 ^ r ≤
      (pow33Ratio1024 r * (den * 2 ^ k)) * 32 ^ (23 * k) * 32 ^ r :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hble)
  have hstep3 : (pow33Ratio1024 r * (den * 2 ^ k)) * 32 ^ (23 * k) * 32 ^ r =
      (pow33Ratio1024 r * 32 ^ r) * den * (2 ^ k * (32 ^ 23) ^ k) := by
    rw [pow_mul]; ring
  have hstep4 : (pow33Ratio1024 r * 32 ^ r) * den * (2 ^ k * (32 ^ 23) ^ k) ≤
      (1024 * 33 ^ r) * den * (33 ^ 23) ^ k :=
    Nat.mul_le_mul (Nat.mul_le_mul_right den (pow33Ratio1024_spec r hr)) hpow23
  have hstep5 : (1024 * 33 ^ r) * den * (33 ^ 23) ^ k = 1024 * (den * 33 ^ L) := by
    rw [hL, pow_add, pow_mul]; ring
  have hcomb : 1024 * (num * 32 ^ L) ≤ 1024 * (den * 33 ^ L) := by
    calc 1024 * (num * 32 ^ L)
        = (1024 * num) * 32 ^ (23 * k) * 32 ^ r := hstep1
      _ ≤ (pow33Ratio1024 r * (den * 2 ^ k)) * 32 ^ (23 * k) * 32 ^ r := hstep2
      _ = (pow33Ratio1024 r * 32 ^ r) * den * (2 ^ k * (32 ^ 23) ^ k) := hstep3
      _ ≤ (1024 * 33 ^ r) * den * (33 ^ 23) ^ k := hstep4
      _ = 1024 * (den * 33 ^ L) := hstep5
  omega

/-! ## Logarithm midpoint bound & `evalPackedSegs` soundness -/

/-- Elementary convexity/midpoint inequality: for `0 ≤ h < M`,
`2 * h / M ≤ Real.log ((M + h) / (M - h))`. -/
theorem two_mul_div_le_log_add_sub {M h : ℝ} (hh : 0 ≤ h) (hM : h < M) :
    2 * h / M ≤ Real.log ((M + h) / (M - h)) := by
  have hMpos : 0 < M := lt_of_le_of_lt hh hM
  let f : ℝ → ℝ := fun x => Real.log ((M + x) / (M - x)) - 2 * x / M
  have hderiv : ∀ x ∈ Set.Icc 0 h,
      HasDerivAt f (2 * M / (M ^ 2 - x ^ 2) - 2 / M) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxh : x ≤ h := hx.2
    have hxM : x < M := lt_of_le_of_lt hxh hM
    have hMp : M + x ≠ 0 := by linarith
    have hMm : M - x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => M + t) 1 x := (hasDerivAt_id x).const_add M
    have hd2 : HasDerivAt (fun t => M - t) (-1) x := (hasDerivAt_id x).const_sub M
    have hddiv : HasDerivAt (fun t => (M + t) / (M - t))
        ((1 * (M - x) - (M + x) * (-1)) / (M - x) ^ 2) x := hd1.div hd2 hMm
    have hqne : (M + x) / (M - x) ≠ 0 := div_ne_zero hMp hMm
    have hdlog : HasDerivAt (fun t => Real.log ((M + t) / (M - t)))
        (((1 * (M - x) - (M + x) * (-1)) / (M - x) ^ 2) / ((M + x) / (M - x))) x :=
      hddiv.log hqne
    have hdlin : HasDerivAt (fun t => 2 * t / M) (2 / M) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const M
    have hsqne : M ^ 2 - x ^ 2 ≠ 0 := by nlinarith
    have heq : ((1 * (M - x) - (M + x) * (-1)) / (M - x) ^ 2) / ((M + x) / (M - x)) =
        2 * M / (M ^ 2 - x ^ 2) := by
      field_simp [hMp, hMm, hsqne]
      ring
    rw [heq] at hdlog
    exact hdlog.sub hdlin
  have hmono : MonotoneOn f (Set.Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx0 : 0 ≤ x := hx'.1
      have hxM : x < M := lt_of_le_of_lt hx'.2 hM
      have hsq : 0 < M ^ 2 - x ^ 2 := by nlinarith
      rw [(hderiv x hx').deriv]
      have hdiff : 2 * M / (M ^ 2 - x ^ 2) - 2 / M =
          2 * x ^ 2 / (M * (M ^ 2 - x ^ 2)) := by
        field_simp
        ring
      rw [hdiff]
      positivity
  have h0h := hmono (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh
  have hf0 : f 0 = 0 := by simp [f, div_self (ne_of_gt hMpos)]
  linarith

/-- Centered `(33/32)`-step segment bound: if `1 ≤ A`, `A < 2 * u0`, `p < q`,
`a = 2 * u0 - A`, `b = a + 2 * A * (q - p)`, and `checkPow33_32 (2 * b - 1) (2 * a - 1) stepsL = true`,
then `∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) ≤ (stepsL * 2079 : ℝ) / (65536 * A)`. -/
theorem centered_arith_recip_sum_le {A u0 p q stepsL : ℕ}
    (hA : 1 ≤ A) (hu0 : A < 2 * u0) (_hpq : p < q)
    (hpow : checkPow33_32 (2 * (2 * u0 - A + 2 * A * (q - p)) - 1) (2 * (2 * u0 - A) - 1) stepsL = true) :
    ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) ≤
      ((stepsL * 2079 : ℕ) : ℝ) / ((65536 * A : ℕ) : ℝ) := by
  set a := 2 * u0 - A
  set b := a + 2 * A * (q - p)
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hterm : ∀ j : ℕ, (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) ≤
      (Real.log (((a + 2 * A * (j + 1) : ℕ) : ℝ)) -
       Real.log (((a + 2 * A * j : ℕ) : ℝ))) / (A : ℝ) := by
    intro j
    have hlog := two_mul_div_le_log_add_sub (M := ((2 * (u0 + A * j) : ℕ) : ℝ)) (h := (A : ℝ))
      (by positivity) (by exact_mod_cast (by omega : A < 2 * (u0 + A * j)))
    have hadd : ((2 * (u0 + A * j) : ℕ) : ℝ) + (A : ℝ) = ((a + 2 * A * (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by
        dsimp only [a]
        zify [show A ≤ 2 * u0 by omega]
        ring : 2 * (u0 + A * j) + A = a + 2 * A * (j + 1))
    have hsub : ((2 * (u0 + A * j) : ℕ) : ℝ) - (A : ℝ) = ((a + 2 * A * j : ℕ) : ℝ) := by
      rw [← Nat.cast_sub (by omega : A ≤ 2 * (u0 + A * j))]
      exact_mod_cast (by
        dsimp only [a]
        zify [show A ≤ 2 * u0 by omega, show A ≤ 2 * (u0 + A * j) by omega]
        ring : 2 * (u0 + A * j) - A = a + 2 * A * j)
    rw [hadd, hsub, Real.log_div (by positivity) (by positivity)] at hlog
    have hdiv : (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) =
        (2 * (A : ℝ) / ((2 * (u0 + A * j) : ℕ) : ℝ)) / (A : ℝ) := by
      have hAR : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
      have huR : ((u0 + A * j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : u0 + A * j ≠ 0)
      push_cast
      field_simp [hAR, huR]
    rw [hdiv]
    exact div_le_div_of_nonneg_right hlog (by positivity)
  have hsum_le : ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) ≤
      (Real.log (b : ℝ) - Real.log (a : ℝ)) / (A : ℝ) := by
    calc ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range (q - p),
            (Real.log (((a + 2 * A * (j + 1) : ℕ) : ℝ)) -
             Real.log (((a + 2 * A * j : ℕ) : ℝ))) / (A : ℝ) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j ∈ Finset.range (q - p),
            (Real.log (((a + 2 * A * (j + 1) : ℕ) : ℝ)) -
             Real.log (((a + 2 * A * j : ℕ) : ℝ)))) / (A : ℝ) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
      _ = (Real.log (b : ℝ) - Real.log (a : ℝ)) / (A : ℝ) := by
          rw [Finset.sum_range_sub (fun j => Real.log (((a + 2 * A * j : ℕ) : ℝ)))]
          simp [b]
  have hba_le : (b : ℝ) / (a : ℝ) ≤ ((2 * b - 1 : ℕ) : ℝ) / ((2 * a - 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < a))
        (by exact_mod_cast (by omega : 0 < 2 * a - 1))]
    have hab : a ≤ b := by dsimp only [b]; omega
    have hnat : b * (2 * a - 1) ≤ (2 * b - 1) * a := by
      zify [show 1 ≤ 2 * a by omega, show 1 ≤ 2 * b by omega]
      have : (a : ℤ) ≤ b := by exact_mod_cast hab
      nlinarith
    exact_mod_cast hnat
  have hpowNat := checkPow33_32_sound hpow
  have hpowReal : ((2 * b - 1 : ℕ) : ℝ) / ((2 * a - 1 : ℕ) : ℝ) ≤ ((33 : ℝ) / 32) ^ stepsL := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * a - 1))]
    have h32 : (0 : ℝ) < 32 ^ stepsL := by positivity
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h32, mul_comm ((33 : ℝ) ^ stepsL) _]
    exact_mod_cast hpowNat
  have hlog_ba : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ (stepsL : ℝ) * Real.log (33 / 32) := by
    rw [← Real.log_div (by exact_mod_cast (by omega : b ≠ 0))
        (by exact_mod_cast (by omega : a ≠ 0)),
        ← Real.log_pow]
    exact Real.log_le_log (by positivity) (le_trans hba_le hpowReal)
  have hlog_33 : Real.log ((33 : ℝ) / 32) ≤ 2079 / 65536 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
    linarith
  have hfinal : (Real.log (b : ℝ) - Real.log (a : ℝ)) / (A : ℝ) ≤
      ((stepsL * 2079 : ℕ) : ℝ) / ((65536 * A : ℕ) : ℝ) := by
    have hmul : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ (stepsL : ℝ) * (2079 / 65536) :=
      le_trans hlog_ba (mul_le_mul_of_nonneg_left hlog_33 (by positivity))
    have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg A)
    refine le_trans hdiv ?_
    push_cast
    ring_nf
    exact le_rfl
  exact le_trans hsum_le hfinal

/-- Pure `Real.log` upper bound on `tailRecipSum xs p (min q (xs.length + 1))` from an affine
lower bound `u0 + A * (n - p) ≤ x_n`. -/
theorem tailRecipSum_arith_le_log {xs : List ℕ} {A u0 p q : ℕ}
    (hA : 1 ≤ A) (hu0 : A < 2 * u0)
    (hlb : ∀ n, p ≤ n → n < q → n ≤ xs.length → u0 + A * (n - p) ≤ nthElem xs n) :
    tailRecipSum xs p (min q (xs.length + 1)) ≤
      (Real.log ((2 * u0 - A + 2 * A * (q - p) : ℕ) : ℝ) -
       Real.log ((2 * u0 - A : ℕ) : ℝ)) / (A : ℝ) := by
  by_cases hpq : p < min q (xs.length + 1)
  · set q' := min q (xs.length + 1)
    set a := 2 * u0 - A
    have ha1 : 1 ≤ a := by dsimp only [a]; omega
    have hsum_eq : tailRecipSum xs p q' =
        ∑ j ∈ Finset.range (q' - p), (1 : ℝ) / ((nthElem xs (p + j) : ℕ) : ℝ) := by
      unfold tailRecipSum
      refine Finset.sum_bij (fun n _ => n - p) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨p + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Finset.mem_Ico] at hn
        rw [show p + (n - p) = n by omega]
    have hle_arith : ∑ j ∈ Finset.range (q' - p), (1 : ℝ) / ((nthElem xs (p + j) : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range (q' - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hj_lb : u0 + A * j ≤ nthElem xs (p + j) := by
        have h1 := hlb (p + j) (by omega) (by omega) (by omega)
        rwa [show p + j - p = j by omega] at h1
      have hpos : (0 : ℝ) < ((u0 + A * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u0 + A * j)
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast hj_lb)
    have hterm : ∀ j : ℕ, (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) ≤
        (Real.log (((a + 2 * A * (j + 1) : ℕ) : ℝ)) -
         Real.log (((a + 2 * A * j : ℕ) : ℝ))) / (A : ℝ) := by
      intro j
      have hlog := two_mul_div_le_log_add_sub (M := ((2 * (u0 + A * j) : ℕ) : ℝ)) (h := (A : ℝ))
        (by positivity) (by exact_mod_cast (by omega : A < 2 * (u0 + A * j)))
      have hadd : ((2 * (u0 + A * j) : ℕ) : ℝ) + (A : ℝ) = ((a + 2 * A * (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by
          dsimp only [a]; zify [show A ≤ 2 * u0 by omega]; ring : 2 * (u0 + A * j) + A = a + 2 * A * (j + 1))
      have hsub : ((2 * (u0 + A * j) : ℕ) : ℝ) - (A : ℝ) = ((a + 2 * A * j : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : A ≤ 2 * (u0 + A * j))]
        exact_mod_cast (by
          dsimp only [a]; zify [show A ≤ 2 * u0 by omega, show A ≤ 2 * (u0 + A * j) by omega]; ring : 2 * (u0 + A * j) - A = a + 2 * A * j)
      rw [hadd, hsub, Real.log_div (by positivity) (by positivity)] at hlog
      have hdiv : (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) =
          (2 * (A : ℝ) / ((2 * (u0 + A * j) : ℕ) : ℝ)) / (A : ℝ) := by
        have hAR : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
        have huR : ((u0 + A * j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : u0 + A * j ≠ 0)
        push_cast; field_simp [hAR, huR]
      rw [hdiv]
      exact div_le_div_of_nonneg_right hlog (by positivity)
    have hsum_log : ∑ j ∈ Finset.range (q' - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ) ≤
        (Real.log ((a + 2 * A * (q' - p) : ℕ) : ℝ) - Real.log (a : ℝ)) / (A : ℝ) := by
      calc ∑ j ∈ Finset.range (q' - p), (1 : ℝ) / ((u0 + A * j : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.range (q' - p),
              (Real.log (((a + 2 * A * (j + 1) : ℕ) : ℝ)) -
               Real.log (((a + 2 * A * j : ℕ) : ℝ))) / (A : ℝ) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j ∈ Finset.range (q' - p),
              (Real.log (((a + 2 * A * (j + 1) : ℕ) : ℝ)) -
               Real.log (((a + 2 * A * j : ℕ) : ℝ)))) / (A : ℝ) := by
            simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        _ = (Real.log ((a + 2 * A * (q' - p) : ℕ) : ℝ) - Real.log (a : ℝ)) / (A : ℝ) := by
            rw [Finset.sum_range_sub (fun j => Real.log (((a + 2 * A * j : ℕ) : ℝ)))]
            simp
    have hmono : a + 2 * A * (q' - p) ≤ 2 * u0 - A + 2 * A * (q - p) := by
      have h1 : q' - p ≤ q - p := by dsimp only [q']; omega
      have h2 : 2 * A * (q' - p) ≤ 2 * A * (q - p) := Nat.mul_le_mul_left (2 * A) h1
      dsimp only [a]
      exact Nat.add_le_add_left h2 (2 * u0 - A)
    have hlog_mono : Real.log ((a + 2 * A * (q' - p) : ℕ) : ℝ) ≤
        Real.log ((2 * u0 - A + 2 * A * (q - p) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < a + 2 * A * (q' - p))) (by exact_mod_cast hmono)
    have hdiv_mono : (Real.log ((a + 2 * A * (q' - p) : ℕ) : ℝ) - Real.log (a : ℝ)) / (A : ℝ) ≤
        (Real.log ((2 * u0 - A + 2 * A * (q - p) : ℕ) : ℝ) - Real.log (a : ℝ)) / (A : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hlog_mono _) (Nat.cast_nonneg A)
    rw [hsum_eq]
    exact le_trans hle_arith (le_trans hsum_log hdiv_mono)
  · rw [tailRecipSum_eq_zero_of_le (by omega)]
    have hle : 2 * u0 - A ≤ 2 * u0 - A + 2 * A * (q - p) := by omega
    have hlog_le : Real.log ((2 * u0 - A : ℕ) : ℝ) ≤
        Real.log ((2 * u0 - A + 2 * A * (q - p) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * u0 - A)) (by exact_mod_cast hle)
    exact div_nonneg (sub_nonneg.mpr hlog_le) (Nat.cast_nonneg A)

/-! ## Linear bound environments and `evalPackedSegs` soundness -/

/-- Soundness of an unsigned affine lower bound `L` on `xs` starting from index `nLo`. -/
def LinBoundSound (xs : List ℕ) (nLo : ℕ) (L : LinBound) : Prop :=
  1 ≤ L.a ∧ ∀ n, nLo ≤ n → n ≤ xs.length → L.a * n + L.addC ≤ nthElem xs n + L.subD

/-- Soundness of `(floorVal, env)` on `xs` starting from `nLo`. -/
def EnvSound (xs : List ℕ) (nLo floorVal : ℕ) (env : List LinBound) : Prop :=
  1 ≤ floorVal ∧
  (∀ n, nLo ≤ n → n ≤ xs.length → floorVal + (n - nLo) ≤ nthElem xs n) ∧
  (∀ L ∈ env, LinBoundSound xs nLo L)

theorem linBoundSound_mono {xs : List ℕ} {nLo nLo' : ℕ} {L : LinBound}
    (h : LinBoundSound xs nLo L) (hle : nLo ≤ nLo') : LinBoundSound xs nLo' L :=
  ⟨h.1, fun n hn => h.2 n (le_trans hle hn)⟩

theorem linEval_le_nthElem {xs : List ℕ} {nLo n : ℕ} {L : LinBound}
    (hL : LinBoundSound xs nLo L) (hnLo : nLo ≤ n) (hn : n ≤ xs.length) :
    linEval L n ≤ nthElem xs n := by
  unfold linEval
  dsimp only
  have hle := hL.2 n hnLo hn
  split_ifs with hlt
  · omega
  · exact Nat.zero_le _

theorem linEval_mono {L : LinBound} {p q : ℕ} (hpq : p ≤ q) :
    linEval L p ≤ linEval L q := by
  unfold linEval
  dsimp only
  have hmul : L.a * p ≤ L.a * q := Nat.mul_le_mul_left L.a hpq
  split_ifs <;> simp only [Nat.blt_eq] at * <;> omega

theorem linEval_add_step {L : LinBound} {p j : ℕ} (hp : 1 ≤ linEval L p) :
    linEval L (p + j) = linEval L p + L.a * j := by
  unfold linEval at hp ⊢
  dsimp only at hp ⊢
  split_ifs at hp with hltp
  · have hltp' : L.subD < L.a * p + L.addC := by simpa [Nat.blt_eq] using hltp
    have hmul : L.a * p ≤ L.a * (p + j) := Nat.mul_le_mul_left L.a (by omega)
    have hltj : L.subD < L.a * (p + j) + L.addC := by omega
    have hltj_b : L.subD.blt (L.a * (p + j) + L.addC) = true := by simpa [Nat.blt_eq] using hltj
    simp only [hltj_b, hltp, ↓reduceIte]
    zify [show L.subD ≤ L.a * p + L.addC by omega, show L.subD ≤ L.a * (p + j) + L.addC by omega]
    ring
  · omega

theorem envVal_sound {xs : List ℕ} {nLo floorVal n : ℕ} {env : List LinBound}
    (henv : EnvSound xs nLo floorVal env) (hnLo : nLo ≤ n) (hn : n ≤ xs.length) :
    1 ≤ envVal env n nLo floorVal ∧ envVal env n nLo floorVal ≤ nthElem xs n := by
  have aux : ∀ (Ls : List LinBound) (best : ℕ),
      (∀ L ∈ Ls, LinBoundSound xs nLo L) →
      1 ≤ best → best ≤ nthElem xs n →
      1 ≤ envValAux Ls n best ∧ envValAux Ls n best ≤ nthElem xs n := by
    intro Ls
    induction Ls with
    | nil => intro best _ hb1 hb2; exact ⟨hb1, hb2⟩
    | cons L Ls ih =>
      intro best hLs hb1 hb2
      unfold envValAux
      apply ih _ (fun M hM => hLs M (List.mem_cons_of_mem L hM))
      · unfold maxNat
        split_ifs with hm4
        · have := Nat.ble_eq.mp hm4; omega
        · exact hb1
      · have hL := linEval_le_nthElem (hLs L List.mem_cons_self) hnLo hn
        unfold maxNat; split_ifs <;> simp only [Nat.ble_eq] at * <;> omega
  unfold envVal
  have hfl : floorVal + (n - nLo) ≤ nthElem xs n := henv.2.1 n hnLo hn
  have hf1 : 1 ≤ floorVal := henv.1
  exact aux env (floorVal + (n - nLo)) henv.2.2 (by omega) hfl

private theorem listGetOpt_mem {α : Type} :
    ∀ {xs : List α} {i : ℕ} {x : α}, listGetOpt xs i = some x → x ∈ xs
  | [], _, _, h => by simp [listGetOpt] at h
  | _ :: _, 0, _, h => by simp [listGetOpt] at h; rw [h]; exact List.mem_cons_self
  | y :: _, _ + 1, _, h => by
    simp only [listGetOpt] at h
    exact List.mem_cons_of_mem y (listGetOpt_mem h)

theorem getEnvLine_sound {xs : List ℕ} {nLo floorVal idx : ℕ} {env : List LinBound} {L : LinBound}
    (henv : EnvSound xs nLo floorVal env) (hget : getEnvLine env nLo floorVal idx = some L) :
    LinBoundSound xs nLo L := by
  cases idx with
  | zero =>
    simp only [getEnvLine, Option.some.injEq] at hget
    rw [← hget]
    refine ⟨le_rfl, fun n hnLo hn => ?_⟩
    have h1 := henv.2.1 n hnLo hn
    dsimp only
    omega
  | succ i =>
    simp only [getEnvLine] at hget
    exact henv.2.2 L (listGetOpt_mem hget)

theorem envSound_mono {xs : List ℕ} {nLo nLo' floorVal floorVal' : ℕ} {env : List LinBound}
    (henv : EnvSound xs nLo floorVal env) (hle : nLo ≤ nLo')
    (hf1 : 1 ≤ floorVal')
    (hfl : ∀ n, nLo' ≤ n → n ≤ xs.length → floorVal' + (n - nLo') ≤ nthElem xs n) :
    EnvSound xs nLo' floorVal' env :=
  ⟨hf1, hfl, fun L hL => linBoundSound_mono (henv.2.2 L hL) hle⟩

theorem trapLineCost_sound {xs : List ℕ} {nLo p q cost : ℕ} {L : LinBound}
    (hL : LinBoundSound xs nLo L) (hp : nLo ≤ p) (hpq : p + 1 < q)
    (htrap : trapLineCost L p q = some cost) :
    tailRecipSum xs p (min q (xs.length + 1)) * (certScale : ℝ) ≤ (cost : ℝ) := by
  unfold trapLineCost at htrap
  dsimp only at htrap
  split_ifs at htrap with hLa hu0
  · simp only [Option.some.injEq] at htrap
    have hu0_pos : 1 ≤ linEval L p := by simpa [Nat.ble_eq] using hu0
    have hq' : tailRecipSum xs p (min q (xs.length + 1)) ≤
        ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) := by
      calc tailRecipSum xs p (min q (xs.length + 1))
          ≤ ∑ n ∈ Finset.Ico p (min q (xs.length + 1)),
              (1 : ℝ) / ((linEval L n : ℕ) : ℝ) := by
            unfold tailRecipSum
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Ico] at hn
            have hle := linEval_le_nthElem hL (n := n) (by omega) (by omega)
            have hm : linEval L p ≤ linEval L n := linEval_mono (by omega)
            have hpos : (0 : ℝ) < ((linEval L n : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < linEval L n)
            exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
        _ ≤ ∑ n ∈ Finset.Ico p q, (1 : ℝ) / ((linEval L n : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (min_le_left _ _))
              fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) := by
            refine Finset.sum_bij (fun n _ => n - p) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
            · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨p + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn; rw [Finset.mem_Ico] at hn; rw [show p + (n - p) = n by omega]
    set u0 := linEval L p
    set u1 := linEval L (q - 1)
    have hu1_ge : u0 ≤ u1 := linEval_mono (by omega : p ≤ q - 1)
    have hpair : ∀ j ∈ Finset.range (q - p),
        (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) +
          (1 : ℝ) / ((linEval L (p + (q - p - 1 - j)) : ℕ) : ℝ) ≤
        (1 : ℝ) / (u0 : ℝ) + (1 : ℝ) / (u1 : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj1 := linEval_add_step (L := L) (p := p) (j := j) hu0_pos
      have hj2 := linEval_add_step (L := L) (p := p) (j := q - p - 1 - j) hu0_pos
      have hu1_eq : u1 = u0 + L.a * (q - p - 1) := by
        have hq1 : q - 1 = p + (q - p - 1) := by omega
        dsimp only [u1]
        rw [hq1, linEval_add_step (L := L) (p := p) hu0_pos]
      have hxy : linEval L (p + j) + linEval L (p + (q - p - 1 - j)) = u0 + u1 := by
        rw [hj1, hj2, hu1_eq]
        have hlen : j + (q - p - 1 - j) = q - p - 1 := by omega
        nlinarith
      have hxge : u0 ≤ linEval L (p + j) := by rw [hj1]; omega
      have hxle : linEval L (p + j) ≤ u1 := by
        rw [hj1, hu1_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      have hy_pos : 1 ≤ linEval L (p + (q - p - 1 - j)) := by rw [hj2]; omega
      have hprod : u0 * u1 ≤ linEval L (p + j) * linEval L (p + (q - p - 1 - j)) := by
        zify [hxge, hxle]
        have : (linEval L (p + j) : ℤ) + linEval L (p + (q - p - 1 - j)) = u0 + u1 := by
          exact_mod_cast hxy
        nlinarith
      have hsum_frac : (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) +
            (1 : ℝ) / ((linEval L (p + (q - p - 1 - j)) : ℕ) : ℝ) =
          ((u0 + u1 : ℕ) : ℝ) / (((linEval L (p + j) * linEval L (p + (q - p - 1 - j)) : ℕ) : ℝ)) := by
        have hxR : ((linEval L (p + j) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : linEval L (p + j) ≠ 0)
        have hyR : ((linEval L (p + (q - p - 1 - j)) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : linEval L (p + (q - p - 1 - j)) ≠ 0)
        have hxy' : (linEval L (p + (q - p - 1 - j)) : ℝ) + (linEval L (p + j) : ℝ) = (u0 : ℝ) + (u1 : ℝ) := by
          exact_mod_cast (by omega : linEval L (p + (q - p - 1 - j)) + linEval L (p + j) = u0 + u1)
        push_cast; field_simp [hxR, hyR]; exact hxy'
      have hrhs_frac : (1 : ℝ) / (u0 : ℝ) + (1 : ℝ) / (u1 : ℝ) = ((u0 + u1 : ℕ) : ℝ) / ((u0 * u1 : ℕ) : ℝ) := by
        have hu0R : (u0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : u0 ≠ 0)
        have hu1R : (u1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : u1 ≠ 0)
        push_cast; field_simp [hu0R, hu1R]; ring
      rw [hsum_frac, hrhs_frac]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.mul_pos (by omega) (by omega))
        (by exact_mod_cast hprod)
    have hrev : ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + (q - p - 1 - j)) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) := by
      rw [← Finset.sum_range_reflect (fun j => (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ)) (q - p)]
    have h2sum : 2 * ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) ≤
        ((q - p : ℕ) : ℝ) * ((1 : ℝ) / (u0 : ℝ) + (1 : ℝ) / (u1 : ℝ)) := by
      have htot := Finset.sum_le_sum hpair
      rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
      linarith
    have hbound_real : ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) * (certScale : ℝ) ≤
        ((ceilDiv (certScale * (q - p)) (2 * u0) + ceilDiv (certScale * (q - p)) (2 * u1) : ℕ) : ℝ) := by
      have hc1 : ((certScale * (q - p) : ℕ) : ℝ) / ((2 * u0 : ℕ) : ℝ) ≤ (ceilDiv (certScale * (q - p)) (2 * u0) : ℝ) :=
        div_le_ceilDiv_real (a := certScale * (q - p)) (b := 2 * u0) (by omega)
      have hc2 : ((certScale * (q - p) : ℕ) : ℝ) / ((2 * u1 : ℕ) : ℝ) ≤ (ceilDiv (certScale * (q - p)) (2 * u1) : ℝ) :=
        div_le_ceilDiv_real (a := certScale * (q - p)) (b := 2 * u1) (by have : 1 ≤ u1 := le_trans hu0_pos hu1_ge; omega)
      have hdiv : ((q - p : ℕ) : ℝ) * ((1 : ℝ) / (u0 : ℝ) + (1 : ℝ) / (u1 : ℝ)) / 2 * (certScale : ℝ) =
          ((certScale * (q - p) : ℕ) : ℝ) / ((2 * u0 : ℕ) : ℝ) + ((certScale * (q - p) : ℕ) : ℝ) / ((2 * u1 : ℕ) : ℝ) := by
        push_cast; ring
      have hmul : ∑ j ∈ Finset.range (q - p), (1 : ℝ) / ((linEval L (p + j) : ℕ) : ℝ) * (certScale : ℝ) ≤
          ((q - p : ℕ) : ℝ) * ((1 : ℝ) / (u0 : ℝ) + (1 : ℝ) / (u1 : ℝ)) / 2 * (certScale : ℝ) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      push_cast
      linarith
    rw [← htrap]
    exact le_trans (mul_le_mul_of_nonneg_right hq' (by positivity)) (by simpa [Finset.sum_mul] using hbound_real)

theorem evalPackedSegsAux_sound (xs : List ℕ) (env : List LinBound) (nLo nHi floorVal : ℕ)
    (henv : EnvSound xs nLo floorVal env) :
    ∀ (fuel : List Unit) (rem p acc : ℕ) (s s' : WordStream) (cost : ℕ),
      nLo ≤ p →
      evalPackedSegsAux env nLo nHi floorVal fuel rem p acc s = some (cost, s') →
      acc ≤ cost ∧
      tailRecipSum xs p (min nHi (xs.length + 1)) * (certScale : ℝ) ≤ ((cost - acc : ℕ) : ℝ) := by
  intro fuel
  induction fuel with
  | nil =>
    intro rem p acc s s' cost _ h
    unfold evalPackedSegsAux at h
    split_ifs at h with hcond
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      have hnHi : nHi ≤ p := by
        have := Bool.and_eq_true_iff.mp hcond
        simpa [Nat.ble_eq] using this.2
      rw [tailRecipSum_eq_zero_of_le (le_trans (min_le_left _ _) hnHi)]
      simp
  | cons _ more ih =>
    intro rem p acc s s' cost hp h
    unfold evalPackedSegsAux at h
    dsimp only at h
    by_cases hrem0 : rem.beq 0 = true
    · simp only [hrem0, ↓reduceIte] at h
      by_cases hble : nHi.ble p = true
      · simp only [hble, ↓reduceIte] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        have hnHi : nHi ≤ p := by simpa [Nat.ble_eq] using hble
        rw [tailRecipSum_eq_zero_of_le (le_trans (min_le_left _ _) hnHi)]
        simp
      · simp only [hble, Bool.false_eq_true, ↓reduceIte] at h; simp at h
    · simp only [hrem0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk0 : (pop32 s).1.beq 0 = true
      · simp only [hk0, ↓reduceIte] at h
        have hrec := ih (rem - 1) (p + 1) (acc + recipUpper (envVal env p nLo floorVal))
          (pop32 s).2 s' cost (by omega) h
        rcases hrec with ⟨hle, htail⟩
        refine ⟨by omega, ?_⟩
        by_cases hp_len : p < min nHi (xs.length + 1)
        · have hsplit := tailRecipSum_split (xs := xs) (a := p) (b := p + 1) (c := min nHi (xs.length + 1))
            (by omega) (by omega)
          have hstep : tailRecipSum xs p (p + 1) * (certScale : ℝ) ≤
              (recipUpper (envVal env p nLo floorVal) : ℝ) := by
            unfold tailRecipSum
            rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
            have hev := envVal_sound henv hp (by omega)
            exact one_div_le_recipUpper_div_certScale (by omega) hev.2
          have hmono : tailRecipSum xs (p + 1) (min nHi (xs.length + 1)) * (certScale : ℝ) ≤
              ((cost - (acc + recipUpper (envVal env p nLo floorVal)) : ℕ) : ℝ) := htail
          rw [hsplit, add_mul]
          have hsub : (recipUpper (envVal env p nLo floorVal) : ℝ) +
              ((cost - (acc + recipUpper (envVal env p nLo floorVal)) : ℕ) : ℝ) =
              ((cost - acc : ℕ) : ℝ) := by
            exact_mod_cast (by omega : recipUpper (envVal env p nLo floorVal) +
              (cost - (acc + recipUpper (envVal env p nLo floorVal))) = cost - acc)
          linarith
        · rw [tailRecipSum_eq_zero_of_le (by omega)]
          simp
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hk1 : (pop32 s).1.beq 1 = true
        · simp only [hk1, ↓reduceIte] at h
          by_cases hpq_b : Nat.blt (p + 1) (pop32 (pop32 s).2).1 = true
          · simp only [hpq_b, ↓reduceIte] at h
            match hget : getEnvLine env nLo floorVal (pop32 (pop32 (pop32 s).2).2).1 with
            | none => rw [hget] at h; simp at h
            | some L =>
              rw [hget] at h
              dsimp only at h
              match htr : trapLineCost L p (pop32 (pop32 s).2).1 with
              | none => rw [htr] at h; simp at h
              | some segC =>
                rw [htr] at h
                dsimp only at h
                set q := (pop32 (pop32 s).2).1
                have hpq : p + 1 < q := by simpa [Nat.blt_eq] using hpq_b
                have hrec := ih (rem - 1) q (acc + segC) (pop32 (pop32 (pop32 s).2).2).2 s' cost (by omega) h
                rcases hrec with ⟨hle, htail⟩
                refine ⟨by omega, ?_⟩
                have hL := getEnvLine_sound henv hget
                have hseg := trapLineCost_sound hL hp hpq htr
                by_cases hpq' : p < min nHi (xs.length + 1)
                · by_cases hq_le : q ≤ min nHi (xs.length + 1)
                  · have hsplit := tailRecipSum_split (xs := xs) (a := p) (b := q) (c := min nHi (xs.length + 1))
                      (by omega) hq_le
                    have hminq : min q (xs.length + 1) = q := by omega
                    rw [hminq] at hseg
                    rw [hsplit, add_mul]
                    have hsub : (segC : ℝ) + ((cost - (acc + segC) : ℕ) : ℝ) = ((cost - acc : ℕ) : ℝ) := by
                      exact_mod_cast (by omega : segC + (cost - (acc + segC)) = cost - acc)
                    linarith
                  · have hsub : tailRecipSum xs p (min nHi (xs.length + 1)) ≤
                        tailRecipSum xs p (min q (xs.length + 1)) :=
                      tailRecipSum_mono_right (by omega)
                    have hle1 : tailRecipSum xs p (min nHi (xs.length + 1)) * (certScale : ℝ) ≤ (segC : ℝ) :=
                      le_trans (mul_le_mul_of_nonneg_right hsub (by positivity)) hseg
                    have hle2 : (segC : ℝ) ≤ ((cost - acc : ℕ) : ℝ) := by
                      exact_mod_cast (by omega : segC ≤ cost - acc)
                    exact le_trans hle1 hle2
                · rw [tailRecipSum_eq_zero_of_le (by omega)]
                  simp
          · simp only [hpq_b, Bool.false_eq_true, ↓reduceIte] at h; simp at h
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hk2 : (pop32 s).1.beq 2 = true
          · simp only [hk2, ↓reduceIte] at h
            by_cases hpq_b : Nat.blt p (pop32 (pop32 s).2).1 = true
            · simp only [hpq_b, ↓reduceIte] at h
              match hget : getEnvLine env nLo floorVal (pop32 (pop32 (pop32 s).2).2).1 with
              | none => rw [hget] at h; simp at h
              | some L =>
                rw [hget] at h
                dsimp only at h
                split_ifs at h with hLa hu0 hpow
                · set q := (pop32 (pop32 s).2).1
                  set st := (pop32 (pop32 (pop32 (pop32 s).2).2).2).1
                  set segC := ceilDiv (certScale * st * 2079) (65536 * L.a)
                  have hpq : p < q := by simpa [Nat.blt_eq] using hpq_b
                  have hLa1 : 1 ≤ L.a := by simpa [Nat.ble_eq] using hLa
                  have hu0_gt : L.a < 2 * linEval L p := by simpa [Nat.blt_eq] using hu0
                  have hrec := ih (rem - 1) q (acc + segC)
                    (pop32 (pop32 (pop32 (pop32 s).2).2).2).2 s' cost (by omega) h
                  rcases hrec with ⟨hle, htail⟩
                  refine ⟨by omega, ?_⟩
                  have hL := getEnvLine_sound henv hget
                  have hlog := tailRecipSum_arith_le_log (xs := xs) (A := L.a) (u0 := linEval L p) (p := p) (q := q)
                    hLa1 hu0_gt (fun n hn1 hn2 hn3 => by
                      have hle := linEval_le_nthElem hL (by omega) hn3
                      have hu0_pos : 1 ≤ linEval L p := by omega
                      have hstep : linEval L n = linEval L p + L.a * (n - p) := by
                        have hnp : n = p + (n - p) := by omega
                        conv_lhs => rw [hnp]
                        exact linEval_add_step hu0_pos
                      omega)
                  have hseg_real : tailRecipSum xs p (min q (xs.length + 1)) * (certScale : ℝ) ≤ (segC : ℝ) := by
                    set a := 2 * linEval L p - L.a
                    set b := a + 2 * L.a * (q - p)
                    have ha1 : 1 ≤ a := by dsimp only [a]; omega
                    have hba_le : (b : ℝ) / (a : ℝ) ≤ ((2 * b - 1 : ℕ) : ℝ) / ((2 * a - 1 : ℕ) : ℝ) := by
                      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < a))
                          (by exact_mod_cast (by omega : 0 < 2 * a - 1))]
                      have hab : a ≤ b := by dsimp only [b]; omega
                      have hnat : b * (2 * a - 1) ≤ (2 * b - 1) * a := by
                        zify [show 1 ≤ 2 * a by omega, show 1 ≤ 2 * b by omega]
                        have : (a : ℤ) ≤ b := by exact_mod_cast hab
                        nlinarith
                      exact_mod_cast hnat
                    have hpowNat := checkPow33_32_sound hpow
                    have hpowReal : ((2 * b - 1 : ℕ) : ℝ) / ((2 * a - 1 : ℕ) : ℝ) ≤ ((33 : ℝ) / 32) ^ st := by
                      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * a - 1))]
                      have h32 : (0 : ℝ) < 32 ^ st := by positivity
                      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h32, mul_comm ((33 : ℝ) ^ st) _]
                      exact_mod_cast hpowNat
                    have hlog_ba : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ (st : ℝ) * Real.log (33 / 32) := by
                      rw [← Real.log_div (by exact_mod_cast (by omega : b ≠ 0))
                          (by exact_mod_cast (by omega : a ≠ 0)), ← Real.log_pow]
                      exact Real.log_le_log (by positivity) (le_trans hba_le hpowReal)
                    have hlog_33 : Real.log ((33 : ℝ) / 32) ≤ 2079 / 65536 := by
                      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
                      linarith
                    have hlog_div : (Real.log (b : ℝ) - Real.log (a : ℝ)) / (L.a : ℝ) ≤
                        ((st * 2079 : ℕ) : ℝ) / ((65536 * L.a : ℕ) : ℝ) := by
                      have hmul : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ (st : ℝ) * (2079 / 65536) :=
                        le_trans hlog_ba (mul_le_mul_of_nonneg_left hlog_33 (by positivity))
                      refine le_trans (div_le_div_of_nonneg_right hmul (Nat.cast_nonneg L.a)) ?_
                      push_cast; ring_nf; exact le_rfl
                    have hceil := div_le_ceilDiv_real (a := certScale * st * 2079) (b := 65536 * L.a)
                      (Nat.mul_pos (by decide) (by omega))
                    have hmul_scale : tailRecipSum xs p (min q (xs.length + 1)) * (certScale : ℝ) ≤
                        (certScale * st * 2079 : ℕ) / ((65536 * L.a : ℕ) : ℝ) := by
                      have h1 := mul_le_mul_of_nonneg_right (le_trans hlog hlog_div) (by positivity : (0 : ℝ) ≤ certScale)
                      refine le_trans h1 ?_
                      push_cast; ring_nf; exact le_rfl
                    exact le_trans hmul_scale hceil
                  by_cases hpq' : p < min nHi (xs.length + 1)
                  · by_cases hq_le : q ≤ min nHi (xs.length + 1)
                    · have hsplit := tailRecipSum_split (xs := xs) (a := p) (b := q) (c := min nHi (xs.length + 1))
                        (by omega) hq_le
                      have hminq : min q (xs.length + 1) = q := by omega
                      rw [hminq] at hseg_real
                      rw [hsplit, add_mul]
                      have hsub : (segC : ℝ) + ((cost - (acc + segC) : ℕ) : ℝ) = ((cost - acc : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : segC + (cost - (acc + segC)) = cost - acc)
                      linarith
                    · have hsub : tailRecipSum xs p (min nHi (xs.length + 1)) ≤
                          tailRecipSum xs p (min q (xs.length + 1)) :=
                        tailRecipSum_mono_right (by omega)
                      have hle1 : tailRecipSum xs p (min nHi (xs.length + 1)) * (certScale : ℝ) ≤ (segC : ℝ) :=
                        le_trans (mul_le_mul_of_nonneg_right hsub (by positivity)) hseg_real
                      have hle2 : (segC : ℝ) ≤ ((cost - acc : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : segC ≤ cost - acc)
                      exact le_trans hle1 hle2
                  · rw [tailRecipSum_eq_zero_of_le (by omega)]
                    simp
            · simp only [hpq_b, Bool.false_eq_true, ↓reduceIte] at h; simp at h
          · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at h; simp at h

theorem evalPackedSegs_sound {xs : List ℕ} {env : List LinBound} {nLo nHi floorVal cost : ℕ}
    {s s' : WordStream} (henv : EnvSound xs nLo floorVal env)
    (h : evalPackedSegs env nLo nHi floorVal s = some (cost, s')) :
    tailRecipSum xs nLo (min nHi (xs.length + 1)) * (certScale : ℝ) ≤ (cost : ℝ) := by
  unfold evalPackedSegs at h
  simpa using (evalPackedSegsAux_sound xs env nLo nHi floorVal henv segFuel16
    (pop32 s).1 nLo 0 (pop32 s).2 s' cost le_rfl h).2

/-! ## Part 4: Dyadic Tower Remainder (`dyadicTowerRem_sound`) -/

theorem tailRecipSum_le_const {xs : List ℕ} {a b C : ℕ} (hC : 0 < C)
    (hlb : ∀ n, a ≤ n → n < min b (xs.length + 1) → C ≤ nthElem xs n) :
    tailRecipSum xs a (min b (xs.length + 1)) ≤
      ((min b (xs.length + 1) - a : ℕ) : ℝ) / (C : ℝ) := by
  unfold tailRecipSum
  calc ∑ n ∈ Finset.Ico a (min b (xs.length + 1)), (1 : ℝ) / (nthElem xs n : ℝ)
      ≤ ∑ _n ∈ Finset.Ico a (min b (xs.length + 1)), (1 : ℝ) / (C : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        exact one_div_le_one_div_of_le (by exact_mod_cast hC) (by exact_mod_cast hlb n hn.1 hn.2)
    _ = ((min b (xs.length + 1) - a : ℕ) : ℝ) / (C : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]

theorem tailRecipSum_scaled_le_log {xs : List ℕ} {s8 p q : ℕ}
    (hs8 : 1 ≤ s8) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hlb : ∀ n, p ≤ n → n < min q (xs.length + 1) → s8 * n ≤ 8 * nthElem xs n) :
    tailRecipSum xs p (min q (xs.length + 1)) ≤
      8 * (Real.log ((2 * q - 1 : ℕ) : ℝ) - Real.log ((2 * p - 1 : ℕ) : ℝ)) / (s8 : ℝ) := by
  by_cases hne : p < min q (xs.length + 1)
  · set q' := min q (xs.length + 1)
    have hq'le : q' ≤ q := min_le_left _ _
    have hterm : ∀ n ∈ Finset.Ico p q', (1 : ℝ) / (nthElem xs n : ℝ) ≤
        (8 / (s8 : ℝ)) * (Real.log ((2 * (n + 1) - 1 : ℕ) : ℝ) -
          Real.log ((2 * n - 1 : ℕ) : ℝ)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := le_trans hp hn.1
      have hsn : s8 * n ≤ 8 * nthElem xs n := hlb n hn.1 hn.2
      have hxpos : 0 < nthElem xs n := by
        have : 0 < s8 * n := Nat.mul_pos hs8 hn1
        omega
      have hdiv : (1 : ℝ) / (nthElem xs n : ℝ) ≤ (8 / (s8 : ℝ)) * ((1 : ℝ) / (n : ℝ)) := by
        rw [mul_one_div, div_div, div_le_div_iff₀ (by exact_mod_cast hxpos)
          (mul_pos (by exact_mod_cast hs8) (by exact_mod_cast hn1))]
        exact_mod_cast (by linarith : 1 * (s8 * n) ≤ 8 * nthElem xs n)
      have hlog := two_mul_div_le_log_add_sub (M := ((2 * n : ℕ) : ℝ)) (h := 1)
        (by positivity) (by exact_mod_cast (by omega : 1 < 2 * n))
      have hadd : ((2 * n : ℕ) : ℝ) + 1 = ((2 * (n + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * n + 1 = 2 * (n + 1) - 1)
      have hsub : ((2 * n : ℕ) : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 * n := by omega
        zify [h1]
      rw [hadd, hsub, Real.log_div (by exact_mod_cast (by omega : 2 * (n + 1) - 1 ≠ 0))
        (by exact_mod_cast (by omega : 2 * n - 1 ≠ 0))] at hlog
      have h2m : 2 * (1 : ℝ) / ((2 * n : ℕ) : ℝ) = (1 : ℝ) / (n : ℝ) := by
        push_cast; field_simp
      rw [h2m] at hlog
      exact le_trans hdiv (mul_le_mul_of_nonneg_left hlog (by positivity))
    have hsum : tailRecipSum xs p q' ≤ (8 / (s8 : ℝ)) *
        ∑ n ∈ Finset.Ico p q', (Real.log ((2 * (n + 1) - 1 : ℕ) : ℝ) -
          Real.log ((2 * n - 1 : ℕ) : ℝ)) := by
      unfold tailRecipSum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have htel : ∀ a b : ℕ, a ≤ b →
        ∑ n ∈ Finset.Ico a b, (Real.log ((2 * (n + 1) - 1 : ℕ) : ℝ) -
          Real.log ((2 * n - 1 : ℕ) : ℝ)) =
          Real.log ((2 * b - 1 : ℕ) : ℝ) - Real.log ((2 * a - 1 : ℕ) : ℝ) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ihd (by omega)]
        ring
    have hmono : Real.log ((2 * q' - 1 : ℕ) : ℝ) ≤ Real.log ((2 * q - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * q' - 1))
        (by exact_mod_cast (by omega : 2 * q' - 1 ≤ 2 * q - 1))
    have hle : tailRecipSum xs p q' ≤ (8 / (s8 : ℝ)) *
        (Real.log ((2 * q - 1 : ℕ) : ℝ) - Real.log ((2 * p - 1 : ℕ) : ℝ)) := by
      refine le_trans hsum ?_
      rw [htel p q' (le_of_lt hne)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hmono _) (by positivity)
    refine le_trans hle ?_
    ring_nf; exact le_rfl
  · rw [tailRecipSum_eq_zero_of_le (by omega)]
    have hmono : Real.log ((2 * p - 1 : ℕ) : ℝ) ≤ Real.log ((2 * q - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * p - 1))
        (by exact_mod_cast (by omega : 2 * p - 1 ≤ 2 * q - 1))
    have : 0 ≤ Real.log ((2 * q - 1 : ℕ) : ℝ) - Real.log ((2 * p - 1 : ℕ) : ℝ) := sub_nonneg.mpr hmono
    positivity

private theorem log_two_mul_add_one_div_antitone {S₁ S₂ : ℝ} (hS₁ : 4096 ≤ S₁) (h12 : S₁ ≤ S₂) :
    (1 + Real.log (2 * S₂ + 1)) / S₂ ≤ (1 + Real.log (2 * S₁ + 1)) / S₁ := by
  let f : ℝ → ℝ := fun x => (1 + Real.log (2 * x + 1)) / x
  have hderiv : ∀ x ∈ Set.Icc S₁ S₂,
      HasDerivAt f (((2 * x) / (2 * x + 1) - (1 + Real.log (2 * x + 1))) / x ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have h2x1 : 2 * x + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => 1 + Real.log (2 * t + 1)) (2 / (2 * x + 1)) x := by
      have hlin : HasDerivAt (fun t => 2 * t + 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const 1
      simpa using (hlin.log h2x1).const_add 1
    have hddiv := hd1.div (hasDerivAt_id x) (ne_of_gt hxpos)
    have heq1 : (fun t => 1 + Real.log (2 * t + 1)) / id = f := by
      ext t; simp [f]
    have heq2 : (2 / (2 * x + 1) * id x - (1 + Real.log (2 * x + 1)) * 1) / id x ^ 2 =
        ((2 * x) / (2 * x + 1) - (1 + Real.log (2 * x + 1))) / x ^ 2 := by
      simp only [id_eq]; ring
    rw [heq1, heq2] at hddiv
    exact hddiv
  have hanti : AntitoneOn f (Set.Icc S₁ S₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc S₁ S₂)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxpos : 0 < x := by linarith [hx'.1]
      have hlogpos : 0 ≤ Real.log (2 * x + 1) :=
        Real.log_nonneg (by linarith [hx'.1])
      have hfrac : 2 * x / (2 * x + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      rw [(hderiv x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · positivity
  exact hanti (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12

private theorem nthElem_mono {xs : List ℕ} (hxs : IsSortedSumFreeList xs) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ xs.length) : nthElem xs m ≤ nthElem xs n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (nthElem_strictMono hxs hm hlt hn)

private theorem log_s8_div_antitone {s₁ s₂ : ℝ} (hs₁ : 32768 ≤ s₁) (h12 : s₁ ≤ s₂) :
    8 * (1 + Real.log (3 * s₂ / 8 + 1)) / s₂ ≤ 8 * (1 + Real.log (3 * s₁ / 8 + 1)) / s₁ := by
  let f : ℝ → ℝ := fun x => 8 * (1 + Real.log (3 * x / 8 + 1)) / x
  have hderiv : ∀ x ∈ Set.Icc s₁ s₂,
      HasDerivAt f (8 * ((3 * x / 8) / (3 * x / 8 + 1) - (1 + Real.log (3 * x / 8 + 1))) / x ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hne : 3 * x / 8 + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => 8 * (1 + Real.log (3 * t / 8 + 1))) (8 * ((3 / 8) / (3 * x / 8 + 1))) x := by
      have hlin : HasDerivAt (fun t => 3 * t / 8 + 1) (3 / 8) x := by
        simpa using (((hasDerivAt_id x).const_mul (3 : ℝ)).div_const 8).add_const 1
      simpa using ((hlin.log hne).const_add 1).const_mul 8
    have hddiv := hd1.div (hasDerivAt_id x) (ne_of_gt hxpos)
    have heq1 : (fun t => 8 * (1 + Real.log (3 * t / 8 + 1))) / id = f := by
      ext t; simp [f]
    have heq2 : (8 * ((3 / 8) / (3 * x / 8 + 1)) * id x - 8 * (1 + Real.log (3 * x / 8 + 1)) * 1) / id x ^ 2 =
        8 * ((3 * x / 8) / (3 * x / 8 + 1) - (1 + Real.log (3 * x / 8 + 1))) / x ^ 2 := by
      simp only [id_eq]; field_simp [hne]
    rw [heq1, heq2] at hddiv
    exact hddiv
  have hanti : AntitoneOn f (Set.Icc s₁ s₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxpos : 0 < x := by linarith [hx'.1]
      have hlogpos : 0 ≤ Real.log (3 * x / 8 + 1) := Real.log_nonneg (by linarith [hx'.1])
      have hfrac : (3 * x / 8) / (3 * x / 8 + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      rw [(hderiv x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith
      · positivity
  exact hanti (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12

private theorem dyadicTower_step_bound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {N s8 : ℕ} (hN : 8192 ≤ N) (hs8 : 32768 ≤ s8)
    (hNle : N ≤ xs.length)
    (hslope : ∀ n, N ≤ n → n ≤ xs.length → s8 * n ≤ 8 * nthElem xs n) :
    ∃ N', 8193 * N ≤ N' ∧
      tailRecipSum xs N (min N' (xs.length + 1)) ≤
        8 * (1 + Real.log (3 * (s8 : ℝ) / 8 + 1)) / (s8 : ℝ) ∧
      (∀ n, N' ≤ n → n ≤ xs.length → (4 * N) * n ≤ 8 * nthElem xs n) := by
  set R := nthElem xs N
  have hR_lb : s8 * N ≤ 8 * R := hslope N le_rfl hNle
  have hRN : 4096 * N ≤ R := by nlinarith
  set N' := 2 * R + N
  refine ⟨N', by omega, ?_, ?_⟩
  · set n1 := min ((8 * R) / s8 + 1) N'
    have hNn1 : N ≤ n1 := by
      simp only [n1, N']
      have : N ≤ (8 * R) / s8 + 1 := by
        have := Nat.div_le_div_right (c := s8) hR_lb
        rw [Nat.mul_div_cancel_left N (by omega)] at this
        omega
      omega
    have hn1N' : n1 ≤ N' := min_le_right _ _
    have hsplit : tailRecipSum xs N (min N' (xs.length + 1)) =
        tailRecipSum xs N (min n1 (xs.length + 1)) +
        tailRecipSum xs (min n1 (xs.length + 1)) (min N' (xs.length + 1)) :=
      tailRecipSum_split (le_min hNn1 (by omega)) (min_le_min_right _ hn1N')
    rw [hsplit]
    have hRpos : 0 < R := by omega
    have hflat : tailRecipSum xs N (min n1 (xs.length + 1)) ≤ (8 : ℝ) / (s8 : ℝ) := by
      have h1 := tailRecipSum_le_const (xs := xs) (a := N) (b := n1) (C := R) hRpos (fun n hn hn2 =>
        nthElem_mono hxs (by omega) hn (by omega))
      have hlen : min n1 (xs.length + 1) - N ≤ (8 * R) / s8 := by
        have : min n1 (xs.length + 1) ≤ n1 := min_le_left _ _
        have : n1 ≤ (8 * R) / s8 + 1 := min_le_left _ _
        omega
      have hlen_mul : ((min n1 (xs.length + 1) - N : ℕ) : ℝ) / (R : ℝ) ≤ (8 : ℝ) / (s8 : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hRpos) (by exact_mod_cast (by omega : 0 < s8))]
        have hnat : (min n1 (xs.length + 1) - N) * s8 ≤ 8 * R := by
          calc (min n1 (xs.length + 1) - N) * s8
              ≤ ((8 * R) / s8) * s8 := Nat.mul_le_mul_right s8 hlen
            _ ≤ 8 * R := Nat.div_mul_le_self (8 * R) s8
        exact_mod_cast hnat
      exact le_trans h1 hlen_mul
    have hlog : tailRecipSum xs (min n1 (xs.length + 1)) (min N' (xs.length + 1)) ≤
        8 * Real.log (3 * (s8 : ℝ) / 8 + 1) / (s8 : ℝ) := by
      have hs8r : (32768 : ℝ) ≤ s8 := by exact_mod_cast hs8
      by_cases hlt : min n1 (xs.length + 1) < min N' (xs.length + 1)
      · have hn1_eq : min n1 (xs.length + 1) = n1 := by omega
        rw [hn1_eq]
        have htail := tailRecipSum_scaled_le_log (xs := xs) (s8 := s8) (p := n1) (q := N')
          (by omega) (by omega) hn1N' (fun n hn hn2 => hslope n (le_trans hNn1 hn) (by omega))
        refine le_trans htail ?_
        have hpos1 : (0 : ℝ) < ((2 * n1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n1 - 1)
        have hpos2 : (0 : ℝ) < ((2 * N' - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N' - 1)
        rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
        have hdiv_le : ((2 * N' - 1 : ℕ) : ℝ) / ((2 * n1 - 1 : ℕ) : ℝ) ≤ 3 * (s8 : ℝ) / 8 + 1 := by
          have hn1_eq' : n1 = (8 * R) / s8 + 1 := by
            have : (8 * R) / s8 + 1 < N' := by omega
            omega
          set q := (8 * R) / s8
          have hqN : N ≤ q := by
            have := Nat.div_le_div_right (c := s8) hR_lb
            rw [Nat.mul_div_cancel_left N (by omega)] at this
            exact this
          have h8R : 8 * R ≤ q * s8 + s8 := by
            have := Nat.lt_div_mul_add (a := 8 * R) (b := s8) (by omega)
            dsimp only [q]
            omega
          have hmul_nat : (2 * N' - 1) * 8 ≤ (3 * s8 + 8) * (2 * n1 - 1) := by
            have hn1_2 : 2 * n1 - 1 = 2 * q + 1 := by omega
            have hN'_2 : 2 * N' - 1 = 4 * R + 2 * N - 1 := by dsimp only [N']; omega
            have hle_lhs : (4 * R + 2 * N - 1) * 8 ≤ 32 * R + 16 * N := by omega
            rw [hn1_2, hN'_2]
            nlinarith
          rw [div_le_iff₀ hpos1]
          have hmul : ((2 * N' - 1 : ℕ) : ℝ) * 8 ≤ (3 * (s8 : ℝ) + 8) * ((2 * n1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast hmul_nat
          linarith
        have hlog_le : Real.log (((2 * N' - 1 : ℕ) : ℝ) / ((2 * n1 - 1 : ℕ) : ℝ)) ≤
            Real.log (3 * (s8 : ℝ) / 8 + 1) :=
          Real.log_le_log (div_pos hpos2 hpos1) hdiv_le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
          (Nat.cast_nonneg s8)
      · rw [tailRecipSum_eq_zero_of_le (by omega)]
        have hlog0 : 0 ≤ Real.log (3 * (s8 : ℝ) / 8 + 1) := Real.log_nonneg (by linarith)
        positivity
    have hadd : (8 : ℝ) / (s8 : ℝ) + 8 * Real.log (3 * (s8 : ℝ) / 8 + 1) / (s8 : ℝ) =
        8 * (1 + Real.log (3 * (s8 : ℝ) / 8 + 1)) / (s8 : ℝ) := by ring
    linarith
  · intro n hn hnle
    by_cases hn1 : N + 1 ≤ n
    · have hpc := prefix_chain_growth_bound hxs (by omega : 1 ≤ N) hn1 hnle (le_refl R)
      have hdiv : 2 * (N * (N + 3) / 2) ≤ N * (N + 3) := Nat.mul_div_le (N * (N + 3)) 2
      have h2 : 2 * ((N + 1) * n) ≤ 2 * nthElem xs n + 2 * (N - 1) * R + N * (N + 3) := by
        linarith
      have hN1 : 1 ≤ N := by omega
      zify [hN1] at h2 ⊢
      have hNn : (2 * (R : ℤ) + N) ≤ n := by exact_mod_cast hn
      nlinarith
    · omega

private theorem log_16384_le : Real.log (16384 : ℝ) ≤ 322 * 2079 / 65536 := by
  have h23 : (2 : ℝ) ≤ ((33 : ℝ) / 32) ^ 23 := by norm_num
  have h14 : (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
  have hpow : (16384 : ℝ) ≤ (((33 : ℝ) / 32) ^ 23) ^ 14 := by
    rw [h14]
    exact pow_le_pow_left₀ (by norm_num) h23 14
  have hlog : Real.log (16384 : ℝ) ≤ Real.log ((((33 : ℝ) / 32) ^ 23) ^ 14) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog33 : Real.log ((33 : ℝ) / 32) ≤ 2079 / 65536 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
    linarith
  nlinarith

private theorem log_two_ge_two_thirds : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := two_mul_div_le_log_add_sub (M := 3) (h := 1) (by norm_num) (by norm_num)
  have heq : ((3 : ℝ) + 1) / (3 - 1) = 2 := by norm_num
  rw [heq] at h
  linarith

private theorem dyadicTower_step_shrink {s : ℝ} (hs : 32768 ≤ s) :
    8 * (1 + Real.log (3 * (8193 * s) / 8 + 1)) / (8193 * s) ≤
      (1 / 1000 : ℝ) * (8 * (1 + Real.log (3 * s / 8 + 1)) / s) := by
  have hspos : 0 < s := by linarith
  have hlog1 : 2 ≤ Real.log (3 * s / 8 + 1) := by
    have h8 : (8 : ℝ) ≤ 3 * s / 8 + 1 := by linarith
    have h23 : (2 : ℝ) ^ 3 ≤ 3 * s / 8 + 1 := by linarith
    calc (2 : ℝ) = 3 * (2 / 3) := by ring
      _ ≤ 3 * Real.log 2 := mul_le_mul_of_nonneg_left log_two_ge_two_thirds (by norm_num)
      _ = Real.log ((2 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (3 * s / 8 + 1) := Real.log_le_log (by norm_num) h23
  have hlog2 : Real.log (3 * (8193 * s) / 8 + 1) ≤ Real.log (16384 * (3 * s / 8 + 1)) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hlog3 : Real.log (16384 * (3 * s / 8 + 1)) = Real.log 16384 + Real.log (3 * s / 8 + 1) :=
    Real.log_mul (by norm_num) (by linarith)
  have h16384 := log_16384_le
  have hnum : 1 + Real.log (3 * (8193 * s) / 8 + 1) ≤ 8 * (1 + Real.log (3 * s / 8 + 1)) := by
    linarith
  have hpos_rhs : 0 ≤ 8 * (1 + Real.log (3 * s / 8 + 1)) / s := by
    apply div_nonneg (mul_nonneg (by norm_num) (by linarith)) (le_of_lt hspos)
  calc 8 * (1 + Real.log (3 * (8193 * s) / 8 + 1)) / (8193 * s)
      ≤ 8 * (8 * (1 + Real.log (3 * s / 8 + 1))) / (8193 * s) := by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
    _ = (8 / 8193 : ℝ) * (8 * (1 + Real.log (3 * s / 8 + 1)) / s) := by ring
    _ ≤ (1 / 1000 : ℝ) * (8 * (1 + Real.log (3 * s / 8 + 1)) / s) := by
        apply mul_le_mul_of_nonneg_right (by norm_num) hpos_rhs

private theorem dyadicTower_rem_aux {xs : List ℕ} (hxs : IsSortedSumFreeList xs) :
    ∀ (rem N s8 : ℕ), xs.length + 1 - N ≤ rem → 8192 ≤ N → 32768 ≤ s8 →
      (∀ n, N ≤ n → n ≤ xs.length → s8 * n ≤ 8 * nthElem xs n) →
      tailRecipSum xs N (xs.length + 1) ≤
        8 * (1 + Real.log (3 * (s8 : ℝ) / 8 + 1)) / (s8 : ℝ) +
          (101 / 100 : ℝ) * (8 * (1 + Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1)) / ((4 * N : ℕ) : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro N s8 hrem hN hs8 _
    rw [tailRecipSum_eq_zero_of_le (by omega)]
    have hs8r : (32768 : ℝ) ≤ s8 := by exact_mod_cast hs8
    have h4Nr : (32768 : ℝ) ≤ (4 * N : ℕ) := by exact_mod_cast (by omega : 32768 ≤ 4 * N)
    have hlog1 : 0 ≤ Real.log (3 * (s8 : ℝ) / 8 + 1) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1) := Real.log_nonneg (by linarith)
    positivity
  | succ rem ih =>
    intro N s8 hrem hN hs8 hslope
    have hs8r : (32768 : ℝ) ≤ s8 := by exact_mod_cast hs8
    have h4Nr : (32768 : ℝ) ≤ (4 * N : ℕ) := by exact_mod_cast (by omega : 32768 ≤ 4 * N)
    have hlog1 : 0 ≤ Real.log (3 * (s8 : ℝ) / 8 + 1) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1) := Real.log_nonneg (by linarith)
    by_cases hNle : N ≤ xs.length
    · obtain ⟨N', hNN', hstep, hnext⟩ := dyadicTower_step_bound hxs hN hs8 hNle hslope
      have hsplit : tailRecipSum xs N (xs.length + 1) =
          tailRecipSum xs N (min N' (xs.length + 1)) +
          tailRecipSum xs (min N' (xs.length + 1)) (xs.length + 1) :=
        tailRecipSum_split (by omega) (min_le_right _ _)
      rw [hsplit]
      by_cases hN'le : N' ≤ xs.length
      · have hmin : min N' (xs.length + 1) = N' := by omega
        rw [hmin] at hstep ⊢
        have hih := ih N' (4 * N) (by omega) (by omega) (by omega) hnext
        have hN'lb : 8193 * (4 * N) ≤ 4 * N' := by omega
        have hanti1 := log_s8_div_antitone (s₁ := 8193 * ((4 * N : ℕ) : ℝ)) (s₂ := ((4 * N' : ℕ) : ℝ))
          (by linarith) (by exact_mod_cast hN'lb)
        have hshrink := dyadicTower_step_shrink (s := ((4 * N : ℕ) : ℝ)) h4Nr
        have hcomb : 8 * (1 + Real.log (3 * ((4 * N' : ℕ) : ℝ) / 8 + 1)) / ((4 * N' : ℕ) : ℝ) ≤
            (1 / 1000 : ℝ) * (8 * (1 + Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1)) / ((4 * N : ℕ) : ℝ)) :=
          le_trans (by convert hanti1 using 2) hshrink
        have hlog2_pos : 0 ≤ 8 * (1 + Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1)) / ((4 * N : ℕ) : ℝ) := by
          positivity
        have htail_le : tailRecipSum xs N' (xs.length + 1) ≤
            (101 / 100 : ℝ) * (8 * (1 + Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1)) / ((4 * N : ℕ) : ℝ)) := by
          linarith
        linarith
      · have hmin : min N' (xs.length + 1) = xs.length + 1 := by omega
        rw [hmin] at hstep ⊢
        rw [tailRecipSum_eq_zero_of_le le_rfl, add_zero]
        have hpos2 : 0 ≤ (101 / 100 : ℝ) * (8 * (1 + Real.log (3 * ((4 * N : ℕ) : ℝ) / 8 + 1)) / ((4 * N : ℕ) : ℝ)) := by
          positivity
        linarith
    · rw [tailRecipSum_eq_zero_of_le (by omega)]
      positivity

theorem dyadicTowerRem_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {N s8 : ℕ} (hN : 8192 ≤ N) (hs8 : 32768 ≤ s8)
    (hslope : ∀ n, N ≤ n → n ≤ xs.length → s8 * n ≤ 8 * nthElem xs n) :
    tailRecipSum xs N (xs.length + 1) * (certScale : ℝ) ≤ (dyadicTowerRem : ℝ) := by
  have haux := dyadicTower_rem_aux hxs (xs.length + 1 - N) N s8 le_rfl hN hs8 hslope
  have hanti1 := log_s8_div_antitone (s₁ := 32768) (s₂ := (s8 : ℝ)) le_rfl (by exact_mod_cast hs8)
  have hanti2 := log_s8_div_antitone (s₁ := 32768) (s₂ := ((4 * N : ℕ) : ℝ)) le_rfl
    (by exact_mod_cast (by omega : 32768 ≤ 4 * N))
  have h16384 := log_16384_le
  have hnum : 8 * (1 + Real.log (3 * (32768 : ℝ) / 8 + 1)) / (32768 : ℝ) ≤
      (1 + 322 * 2079 / 65536 : ℝ) / 4096 := by
    have hlog_le : Real.log (3 * (32768 : ℝ) / 8 + 1) ≤ Real.log 16384 :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have htot : tailRecipSum xs N (xs.length + 1) ≤ (201 / 100 : ℝ) * ((1 + 322 * 2079 / 65536 : ℝ) / 4096) := by
    have h1 : tailRecipSum xs N (xs.length + 1) ≤
        (201 / 100 : ℝ) * (8 * (1 + Real.log (3 * (32768 : ℝ) / 8 + 1)) / (32768 : ℝ)) := by
      have h2 := le_trans haux (add_le_add hanti1 (mul_le_mul_of_nonneg_left hanti2 (by norm_num)))
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hnum (by norm_num))
  have hscale : (201 / 100 : ℝ) * ((1 + 322 * 2079 / 65536 : ℝ) / 4096) * (certScale : ℝ) ≤
      (dyadicTowerRem : ℝ) := by
    norm_num [certScale, dyadicTowerRem]
  exact le_trans (mul_le_mul_of_nonneg_right htot (by positivity)) hscale

/-! ## Part 5: `oneStageCostWords_sound` and `verifyPackedBase_sound` -/

private theorem log_56_div_27_antitone {x₁ x₂ : ℝ} (hx₁ : 129 ≤ x₁) (h12 : x₁ ≤ x₂) :
    Real.log (56 * x₂ / 27) / x₂ ≤ Real.log (56 * x₁ / 27) / x₁ := by
  let f : ℝ → ℝ := fun x => Real.log (56 * x / 27) / x
  have hderiv : ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt f ((1 - Real.log (56 * x / 27)) / x ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hne : 56 * x / 27 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => Real.log (56 * t / 27)) (1 / x) x := by
      have hlin : HasDerivAt (fun t => 56 * t / 27) (56 / 27) x := by
        simpa using ((hasDerivAt_id x).const_mul (56 : ℝ)).div_const 27
      have hlog := hlin.log hne
      convert hlog using 1
      field_simp [ne_of_gt hxpos]
    have hddiv := hd1.div (hasDerivAt_id x) (ne_of_gt hxpos)
    have heq1 : (fun t => Real.log (56 * t / 27)) / id = f := by ext t; simp [f]
    have heq2 : (1 / x * id x - Real.log (56 * x / 27) * 1) / id x ^ 2 =
        (1 - Real.log (56 * x / 27)) / x ^ 2 := by
      simp only [id_eq]; field_simp [ne_of_gt hxpos]
    rw [heq1, heq2] at hddiv
    exact hddiv
  have hanti : AntitoneOn f (Set.Icc x₁ x₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxpos : 0 < x := by linarith [hx'.1]
      have hlog1 : 1 ≤ Real.log (56 * x / 27) := by
        have h4 : (4 : ℝ) ≤ 56 * x / 27 := by linarith [hx'.1]
        have h22 : (2 : ℝ) ^ 2 ≤ 56 * x / 27 := by linarith
        calc (1 : ℝ) ≤ 2 * (2 / 3) := by norm_num
          _ ≤ 2 * Real.log 2 := mul_le_mul_of_nonneg_left log_two_ge_two_thirds (by norm_num)
          _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.log (56 * x / 27) := Real.log_le_log (by norm_num) h22
      rw [(hderiv x hx').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact hanti (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12

private theorem postSlope_sound {xs : List ℕ} {m N n2 n3 u2 lm0 : ℕ}
    (hm : 128 ≤ m) (hMN : m ≤ N) (_hn23 : n2 ≤ n3)
    (hu2 : N + 1 < 2 * u2)
    (hpow : checkPow33_32 (28 * (m + 1)) 27 lm0 = true)
    (hlb : ∀ n, n2 ≤ n → n < n3 → n ≤ xs.length → u2 + (N + 1) * (n - n2) ≤ nthElem xs n)
    (hratio : (2 * (u2 + (N + 1) * (n3 - n2)) - (N + 1)) * 27 ≤
        56 * (N + 1) * (2 * u2 - (N + 1))) :
    tailRecipSum xs n2 (min n3 (xs.length + 1)) * (certScale : ℝ) ≤
      (ceilDiv (certScale * 15) (14 * (m + 1)) +
       ceilDiv (certScale * (lm0 + 23) * 2079) (65536 * (m + 1)) : ℕ) := by
  have hlog := tailRecipSum_arith_le_log (xs := xs) (A := N + 1) (u0 := u2) (p := n2) (q := n3)
    (by omega) hu2 hlb
  set u3 := u2 + (N + 1) * (n3 - n2)
  have hu3 : 2 * u2 - (N + 1) ≤ 2 * u3 - (N + 1) := by dsimp only [u3]; omega
  have hpos2 : (0 : ℝ) < ((2 * u2 - (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * u2 - (N + 1))
  have hpos3 : (0 : ℝ) < ((2 * u3 - (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * u3 - (N + 1))
  have hdiv_le : ((2 * u3 - (N + 1) : ℕ) : ℝ) / ((2 * u2 - (N + 1) : ℕ) : ℝ) ≤
      56 * ((N + 1 : ℕ) : ℝ) / 27 := by
    rw [div_le_iff₀ hpos2]
    have h1 : ((2 * u3 - (N + 1) : ℕ) : ℝ) * 27 ≤ 56 * ((N + 1 : ℕ) : ℝ) * ((2 * u2 - (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast hratio
    linarith
  have hlog_le : (Real.log ((2 * u3 - (N + 1) : ℕ) : ℝ) - Real.log ((2 * u2 - (N + 1) : ℕ) : ℝ)) /
      ((N + 1 : ℕ) : ℝ) ≤ Real.log (56 * ((N + 1 : ℕ) : ℝ) / 27) / ((N + 1 : ℕ) : ℝ) := by
    rw [← Real.log_div (ne_of_gt hpos3) (ne_of_gt hpos2)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hpos3 hpos2) hdiv_le) (by positivity)
  have hanti := log_56_div_27_antitone (x₁ := ((m + 1 : ℕ) : ℝ)) (x₂ := ((N + 1 : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 129 ≤ m + 1)) (by exact_mod_cast (by omega : m + 1 ≤ N + 1))
  have hpowNat := checkPow33_32_sound hpow
  have hpowReal : (28 * ((m + 1 : ℕ) : ℝ)) / 27 ≤ ((33 : ℝ) / 32) ^ lm0 := by
    rw [div_le_iff₀ (by norm_num)]
    have h32 : (0 : ℝ) < 32 ^ lm0 := by positivity
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h32, mul_comm ((33 : ℝ) ^ lm0) _]
    have hmul : (28 * (m + 1) : ℕ) * 32 ^ lm0 ≤ 27 * 33 ^ lm0 := hpowNat
    exact_mod_cast hmul
  have h23 : (2 : ℝ) ≤ ((33 : ℝ) / 32) ^ 23 := by norm_num
  have hpowLm : 56 * ((m + 1 : ℕ) : ℝ) / 27 ≤ ((33 : ℝ) / 32) ^ (lm0 + 23) := by
    rw [pow_add]
    have : 56 * ((m + 1 : ℕ) : ℝ) / 27 = (28 * ((m + 1 : ℕ) : ℝ) / 27) * 2 := by ring
    rw [this]
    exact mul_le_mul hpowReal h23 (by norm_num) (by positivity)
  have hlog_m : Real.log (56 * ((m + 1 : ℕ) : ℝ) / 27) / ((m + 1 : ℕ) : ℝ) ≤
      (((lm0 + 23) * 2079 : ℕ) : ℝ) / ((65536 * (m + 1) : ℕ) : ℝ) := by
    have h1 : Real.log (56 * ((m + 1 : ℕ) : ℝ) / 27) ≤ ((lm0 + 23 : ℕ) : ℝ) * Real.log (33 / 32) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpowLm
    have hlog33 : Real.log ((33 : ℝ) / 32) ≤ 2079 / 65536 := by
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
      linarith
    have h2 : Real.log (56 * ((m + 1 : ℕ) : ℝ) / 27) ≤ ((lm0 + 23 : ℕ) : ℝ) * (2079 / 65536) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hlog33 (by positivity))
    have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
    have heq : ((lm0 + 23 : ℕ) : ℝ) * (2079 / 65536) / ((m + 1 : ℕ) : ℝ) =
        (((lm0 + 23) * 2079 : ℕ) : ℝ) / ((65536 * (m + 1) : ℕ) : ℝ) := by
      push_cast; field_simp
    exact heq ▸ h3
  have htail_le : tailRecipSum xs n2 (min n3 (xs.length + 1)) * (certScale : ℝ) ≤
      ((certScale * (lm0 + 23) * 2079 : ℕ) : ℝ) / ((65536 * (m + 1) : ℕ) : ℝ) := by
    have h1 : tailRecipSum xs n2 (min n3 (xs.length + 1)) ≤
        (((lm0 + 23) * 2079 : ℕ) : ℝ) / ((65536 * (m + 1) : ℕ) : ℝ) := by
      have hlog' : tailRecipSum xs n2 (min n3 (xs.length + 1)) ≤
          (Real.log ((2 * u3 - (N + 1) : ℕ) : ℝ) - Real.log ((2 * u2 - (N + 1) : ℕ) : ℝ)) /
            ((N + 1 : ℕ) : ℝ) := by
        have heq_u3 : 2 * u2 - (N + 1) + 2 * (N + 1) * (n3 - n2) = 2 * u3 - (N + 1) := by
          dsimp only [u3]
          have : 2 * (u2 + (N + 1) * (n3 - n2)) = 2 * u2 + 2 * (N + 1) * (n3 - n2) := by ring
          omega
        rwa [← heq_u3]
      have h3 := le_trans hlog' hlog_le
      exact le_trans h3 (le_trans hanti hlog_m)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ certScale)
    have heq : (((lm0 + 23) * 2079 : ℕ) : ℝ) / ((65536 * (m + 1) : ℕ) : ℝ) * (certScale : ℝ) =
        ((certScale * (lm0 + 23) * 2079 : ℕ) : ℝ) / ((65536 * (m + 1) : ℕ) : ℝ) := by
      push_cast; ring
    exact heq ▸ h2
  have hceil := div_le_ceilDiv_real (a := certScale * (lm0 + 23) * 2079) (b := 65536 * (m + 1))
    (Nat.mul_pos (by decide) (by omega))
  have hsum : (ceilDiv (certScale * (lm0 + 23) * 2079) (65536 * (m + 1)) : ℝ) ≤
      (ceilDiv (certScale * 15) (14 * (m + 1)) +
       ceilDiv (certScale * (lm0 + 23) * 2079) (65536 * (m + 1)) : ℕ) := by
    push_cast; linarith [Nat.zero_le (ceilDiv (certScale * 15) (14 * (m + 1)))]
  exact le_trans htail_le (le_trans hceil hsum)

private theorem le_maxNat_left (a b : ℕ) : a ≤ maxNat a b := by
  unfold maxNat
  split_ifs with h
  · exact Nat.ble_eq.mp h
  · exact le_rfl

private theorem le_maxNat_right (a b : ℕ) : b ≤ maxNat a b := by
  unfold maxNat
  split_ifs with h
  · exact le_rfl
  · have : ¬ a ≤ b := by simpa [Nat.ble_eq] using h
    omega

private theorem caseA_postSlope_bounds {N s8 R : ℕ}
    (hN : 128 ≤ N) (hs8 : 14 ≤ s8) (_hR_lb : s8 * N ≤ 8 * R) (hRsmall : 8 * R ≤ 4 * s8 * N) :
    let n2 := ((s8 + 2) * N + 1) / 2
    let n3 := (s8 + 2) * N
    let u2 := (N + 1) * n2 - (N - 1) * R - (N * (N + 3)) / 2
    u2 + (N - 1) * R + (N * (N + 3)) / 2 = (N + 1) * n2 ∧
    N + 1 < 2 * u2 ∧
    (2 * (u2 + (N + 1) * (n3 - n2)) - (N + 1)) * 27 ≤ 56 * (N + 1) * (2 * u2 - (N + 1)) ∧
    (∀ n x, n3 ≤ n → (N + 1) * n ≤ x + (N - 1) * R + (N * (N + 3)) / 2 → (4 * N) * n ≤ 8 * x) := by
  dsimp only
  set n2 := ((s8 + 2) * N + 1) / 2
  set n3 := (s8 + 2) * N
  set u2 := (N + 1) * n2 - (N - 1) * R - (N * (N + 3)) / 2
  have h2R : 2 * R ≤ s8 * N := by nlinarith
  have hdiv : 2 * ((N * (N + 3)) / 2) ≤ N * (N + 3) := Nat.mul_div_le _ 2
  have h2n2 : (s8 + 2) * N ≤ 2 * n2 := by dsimp only [n2]; omega
  have hNm1 : (N - 1) + 1 = N := by omega
  have hmul1 : (N - 1) * (2 * R) ≤ (N - 1) * (s8 * N) := Nat.mul_le_mul_left _ h2R
  have hmul2 : (N + 1) * ((s8 + 2) * N) ≤ (N + 1) * (2 * n2) := Nat.mul_le_mul_left _ h2n2
  have hu2_eq : u2 + (N - 1) * R + (N * (N + 3)) / 2 = (N + 1) * n2 := by
    dsimp only [u2]
    have hle : (N - 1) * R + (N * (N + 3)) / 2 ≤ (N + 1) * n2 := by nlinarith
    omega
  have hu2_gt : N + 1 < 2 * u2 := by nlinarith
  have hratio : (2 * (u2 + (N + 1) * (n3 - n2)) - (N + 1)) * 27 ≤
      56 * (N + 1) * (2 * u2 - (N + 1)) := by
    have hn23 : n2 ≤ n3 := by
      have : 16 * N ≤ (s8 + 2) * N := Nat.mul_le_mul_right N (by omega)
      dsimp only [n2, n3]; omega
    have hu2_le : u2 ≤ (N + 1) * n2 := by omega
    have h3_ub : u2 + (N + 1) * (n3 - n2) ≤ (N + 1) * n3 := by
      have : (N + 1) * n2 + (N + 1) * (n3 - n2) = (N + 1) * n3 := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hn23]
      omega
    have hsub1 : 2 * (u2 + (N + 1) * (n3 - n2)) - (N + 1) ≤ 2 * ((N + 1) * n3) := by omega
    have hsub2 : (2 * u2 - (N + 1)) + (N + 1) = 2 * u2 := by omega
    have hmul_s8 : 14 * N ≤ s8 * N := Nat.mul_le_mul_right N hs8
    have hmul_N : 128 * N ≤ N * N := Nat.mul_le_mul_right N hN
    dsimp only [n3] at hsub1
    nlinarith
  refine ⟨hu2_eq, hu2_gt, hratio, ?_⟩
  intro n x hn hpc
  have hmul_n : (s8 + 2) * N ≤ n := hn
  have hmul_s8 : 14 * N ≤ s8 * N := Nat.mul_le_mul_right N hs8
  nlinarith

private theorem caseB_postSlope_bounds {N s8 R : ℕ}
    (hN : 128 ≤ N) (hs8 : 14 ≤ s8) (hR_gt : 4 * s8 * N < 8 * R) :
    let n2 := R + N
    let n3 := 2 * R + N
    let u2 := (N + 1) * n2 - (N - 1) * R - (N * (N + 3)) / 2
    u2 + (N - 1) * R + (N * (N + 3)) / 2 = (N + 1) * n2 ∧
    N + 1 < 2 * u2 ∧
    (2 * (u2 + (N + 1) * (n3 - n2)) - (N + 1)) * 27 ≤ 56 * (N + 1) * (2 * u2 - (N + 1)) ∧
    (∀ n x, n3 ≤ n → (N + 1) * n ≤ x + (N - 1) * R + (N * (N + 3)) / 2 → (4 * N) * n ≤ 8 * x) := by
  dsimp only
  set n2 := R + N
  set n3 := 2 * R + N
  set u2 := (N + 1) * n2 - (N - 1) * R - (N * (N + 3)) / 2
  have hR7 : 7 * N < R := by
    have : 14 * N ≤ s8 * N := Nat.mul_le_mul_right N hs8
    nlinarith
  have hdiv : 2 * ((N * (N + 3)) / 2) ≤ N * (N + 3) := Nat.mul_div_le _ 2
  have hNm1 : (N - 1) + 1 = N := by omega
  have hu2_eq : u2 + (N - 1) * R + (N * (N + 3)) / 2 = (N + 1) * n2 := by
    dsimp only [u2]
    have hle : (N - 1) * R + (N * (N + 3)) / 2 ≤ (N + 1) * n2 := by
      dsimp only [n2]; nlinarith
    omega
  have hu2_gt : N + 1 < 2 * u2 := by
    dsimp only [n2] at hu2_eq; nlinarith
  have hratio : (2 * (u2 + (N + 1) * (n3 - n2)) - (N + 1)) * 27 ≤
      56 * (N + 1) * (2 * u2 - (N + 1)) := by
    have hn32 : n3 - n2 = R := by dsimp only [n2, n3]; omega
    rw [hn32]
    have hsub1 : 2 * (u2 + (N + 1) * R) - (N + 1) ≤ 2 * (u2 + (N + 1) * R) := Nat.sub_le _ _
    have hsub2 : (2 * u2 - (N + 1)) + (N + 1) = 2 * u2 := by omega
    dsimp only [n2] at hu2_eq
    have hmul_N : 128 * N ≤ N * N := Nat.mul_le_mul_right N hN
    nlinarith
  refine ⟨hu2_eq, hu2_gt, hratio, ?_⟩
  intro n x hn hpc
  dsimp only [n3] at hn
  nlinarith

private theorem caseB_ramp_mul {N s8 R : ℕ}
    (_hN : 128 ≤ N) (hs8 : 14 ≤ s8) (hR_gt : 4 * s8 * N < 8 * R) :
    (2 * (R + N) - 1) * 459 ≤ 64 * (s8 + 2) * (2 * ((8 * R) / s8 + 1) - 1) := by
  set q := (8 * R) / s8
  have h8R : 8 * R < q * s8 + s8 := by
    have := Nat.lt_div_mul_add (a := 8 * R) (b := s8) (by omega)
    dsimp only [q]; omega
  have hq4N : 4 * N ≤ q := by
    have := Nat.div_le_div_right (c := s8) (by linarith : 4 * s8 * N ≤ 8 * R)
    rw [show 4 * s8 * N = (4 * N) * s8 by ring, Nat.mul_div_cancel _ (by omega)] at this
    exact this
  have hR7 : 7 * N < R := by
    have : 14 * N ≤ s8 * N := Nat.mul_le_mul_right N hs8
    nlinarith
  have h1 : 2 * (R + N) - 1 ≤ 2 * R + 2 * N := by omega
  have h2 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  rw [h2]
  nlinarith

theorem oneStageCostWords_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {m N s8 aMMin l1 l0 lm0 cost : ℕ}
    (hm : 128 ≤ m) (hMN : m ≤ N) (hs8 : 14 ≤ s8)
    (hNm : N = m ∨ aMMin = 0)
    (hslope : ∀ n, N ≤ n → n ≤ xs.length → s8 * n ≤ 8 * nthElem xs n)
    (haM : N ≤ xs.length → aMMin ≤ nthElem xs N)
    (hone : oneStageCostWords m s8 aMMin l1 l0 lm0 = some cost) :
    ∃ nNext, N ≤ nNext ∧ 16 * m ≤ nNext ∧ (512 ≤ s8 → 512 * m ≤ nNext) ∧
      tailRecipSum xs N (min nNext (xs.length + 1)) * (certScale : ℝ) ≤ (cost : ℝ) ∧
      (∀ n, nNext ≤ n → n ≤ xs.length → (4 * m) * n ≤ 8 * nthElem xs n) := by
  by_cases hNle : N ≤ xs.length
  · unfold oneStageCostWords at hone
    have hcond : (Nat.ble 128 m && Nat.ble 14 s8) = true := by
      simp [Nat.ble_eq, hm, hs8]
    rw [hcond] at hone
    simp only [↓reduceIte] at hone
    by_cases hpow12 : (checkPow33_32 (64 * (s8 + 2)) 459 l1 &&
        checkPow33_32 (28 * (m + 1)) 27 lm0) = true
    · rw [hpow12] at hone
      simp only [↓reduceIte] at hone
      set sm := s8 * m
      set a8 := 8 * aMMin
      set hasBigAM := Nat.blt (4 * sm) a8
      set b0 := if hasBigAM = true then maxNat 4 ((a8 - 1) / sm) else 4
      set preR := ceilDiv (certScale * 17) (4 * b0 * s8)
      set flatR := ceilDiv (certScale * 8) s8 + ceilDiv (certScale * 8) sm
      set rampR1 := ceilDiv (certScale * l1 * 2079 * 8) (65536 * s8)
      set costR1 := preR + flatR + rampR1
      set lm := lm0 + 23
      set mp1 := m + 1
      set postSlope := ceilDiv (certScale * 15) (14 * mp1) + ceilDiv (certScale * lm * 2079) (65536 * mp1)
      have hpow12' := Bool.and_eq_true_iff.mp hpow12
      have hpow_l1 := hpow12'.1
      have hpow_lm0 := hpow12'.2
      have hworst : ∃ worst, cost = worst + postSlope ∧
          costR1 ≤ worst ∧
          (hasBigAM = false → checkPow33_32 (128 * (s8 + 2)) 255 l0 = true ∧
            ceilDiv (certScale * l0 * 2079 * 8) (65536 * s8) ≤ worst) := by
        by_cases hbig : hasBigAM = true
        · have hone' : costR1 + postSlope = cost := by
            simpa [hbig] using hone
          exact ⟨costR1, hone'.symm, le_rfl, fun hf => by simp [hbig] at hf⟩
        · have hbf : hasBigAM = false := Bool.eq_false_iff.mpr hbig
          by_cases hpow0 : checkPow33_32 (128 * (s8 + 2)) 255 l0 = true
          · set costR0 := ceilDiv (certScale * l0 * 2079 * 8) (65536 * s8)
            have hone' : maxNat costR1 costR0 + postSlope = cost := by
              simpa [hbf, hpow0] using hone
            exact ⟨maxNat costR1 costR0, hone'.symm, le_maxNat_left _ _,
              fun _ => ⟨hpow0, le_maxNat_right _ _⟩⟩
          · simp [hbf, hpow0] at hone
      rcases hworst with ⟨worst, rfl, hcostR1_le, hcostR0_le⟩
      set R := nthElem xs N
      have hR_lb : s8 * N ≤ 8 * R := hslope N le_rfl hNle
      have hRN : N ≤ R := by nlinarith
      by_cases hRsmall : 8 * R ≤ 4 * s8 * N
      · -- Case A: R ≤ (s8 / 2) * N
        have hbf : hasBigAM = false := by
          by_contra hbt
          have hbt' : hasBigAM = true := Bool.eq_true_of_not_eq_false hbt
          have hlt : 4 * sm < a8 := by simpa [hasBigAM, Nat.blt_eq] using hbt'
          dsimp only [sm, a8] at hlt
          rcases hNm with rfl | ha0
          · have haR : aMMin ≤ R := haM hNle
            nlinarith
          · nlinarith
        obtain ⟨hpow_l0, hR0_le⟩ := hcostR0_le hbf
        set n2 := ((s8 + 2) * N + 1) / 2
        set n3 := (s8 + 2) * N
        have hNn2 : N + 1 ≤ n2 := by
          have : 16 * N ≤ (s8 + 2) * N := Nat.mul_le_mul_right N (by omega)
          dsimp only [n2]; omega
        have hn23 : n2 ≤ n3 := by
          have : 16 * N ≤ (s8 + 2) * N := Nat.mul_le_mul_right N (by omega)
          dsimp only [n2, n3]; omega
        refine ⟨n3, by dsimp only [n3]; nlinarith, by dsimp only [n3]; nlinarith,
          fun hs512 => by dsimp only [n3]; nlinarith, ?_, ?_⟩
        · have hsplit : tailRecipSum xs N (min n3 (xs.length + 1)) =
              tailRecipSum xs N (min n2 (xs.length + 1)) +
              tailRecipSum xs (min n2 (xs.length + 1)) (min n3 (xs.length + 1)) :=
            tailRecipSum_split (le_min (by omega) (by omega)) (min_le_min_right _ hn23)
          rw [hsplit, add_mul]
          have hpart1 : tailRecipSum xs N (min n2 (xs.length + 1)) * (certScale : ℝ) ≤
              (ceilDiv (certScale * l0 * 2079 * 8) (65536 * s8) : ℝ) := by
            have htail := tailRecipSum_scaled_le_log (xs := xs) (s8 := s8) (p := N) (q := n2)
              (by omega) (by omega) (by omega) (fun n hn _ => hslope n hn (by omega))
            have hpos1 : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N - 1)
            have hpos2 : (0 : ℝ) < ((2 * n2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n2 - 1)
            have hdiv_le : ((2 * n2 - 1 : ℕ) : ℝ) / ((2 * N - 1 : ℕ) : ℝ) ≤
                128 * ((s8 + 2 : ℕ) : ℝ) / 255 := by
              rw [div_le_iff₀ hpos1]
              have hmul : (2 * n2 - 1) * 255 ≤ 128 * (s8 + 2) * (2 * N - 1) := by
                have h2n2 : 2 * n2 - 1 ≤ (s8 + 2) * N := by dsimp only [n2]; omega
                have h2N : 255 * N ≤ 128 * (2 * N - 1) := by omega
                nlinarith
              have hmulr : ((2 * n2 - 1 : ℕ) : ℝ) * 255 ≤
                  128 * ((s8 + 2 : ℕ) : ℝ) * ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
              linarith
            have hpowNat := checkPow33_32_sound hpow_l0
            have hpowReal : 128 * ((s8 + 2 : ℕ) : ℝ) / 255 ≤ ((33 : ℝ) / 32) ^ l0 := by
              rw [div_le_iff₀ (by norm_num)]
              have h32 : (0 : ℝ) < 32 ^ l0 := by positivity
              rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h32, mul_comm ((33 : ℝ) ^ l0) _]
              exact_mod_cast hpowNat
            have hlog_le : Real.log ((2 * n2 - 1 : ℕ) : ℝ) - Real.log ((2 * N - 1 : ℕ) : ℝ) ≤
                (l0 : ℝ) * (2079 / 65536) := by
              rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
              have h1 : Real.log (((2 * n2 - 1 : ℕ) : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) ≤
                  (l0 : ℝ) * Real.log (33 / 32) := by
                rw [← Real.log_pow]
                exact Real.log_le_log (div_pos hpos2 hpos1) (le_trans hdiv_le hpowReal)
              have hlog33 : Real.log ((33 : ℝ) / 32) ≤ 2079 / 65536 := by
                have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
                linarith
              exact le_trans h1 (mul_le_mul_of_nonneg_left hlog33 (by positivity))
            have hscaled : tailRecipSum xs N (min n2 (xs.length + 1)) * (certScale : ℝ) ≤
                ((certScale * l0 * 2079 * 8 : ℕ) : ℝ) / ((65536 * s8 : ℕ) : ℝ) := by
              have h1 : 8 * (Real.log ((2 * n2 - 1 : ℕ) : ℝ) - Real.log ((2 * N - 1 : ℕ) : ℝ)) / (s8 : ℝ) ≤
                  8 * ((l0 : ℝ) * (2079 / 65536)) / (s8 : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (by positivity)
              have h2 := mul_le_mul_of_nonneg_right (le_trans htail h1) (by positivity : (0 : ℝ) ≤ certScale)
              have heq : 8 * ((l0 : ℝ) * (2079 / 65536)) / (s8 : ℝ) * (certScale : ℝ) =
                  ((certScale * l0 * 2079 * 8 : ℕ) : ℝ) / ((65536 * s8 : ℕ) : ℝ) := by
                push_cast; ring
              exact heq ▸ h2
            exact le_trans hscaled (div_le_ceilDiv_real (Nat.mul_pos (by decide) (by omega)))
          have hpart2 : tailRecipSum xs (min n2 (xs.length + 1)) (min n3 (xs.length + 1)) * (certScale : ℝ) ≤
              (postSlope : ℝ) := by
            by_cases hn2_le : n2 < min n3 (xs.length + 1)
            · have hmin2 : min n2 (xs.length + 1) = n2 := by omega
              rw [hmin2]
              obtain ⟨hu2_eq, hu2_gt, hratio, _⟩ :=
                caseA_postSlope_bounds (by omega : 128 ≤ N) hs8 hR_lb hRsmall
              set u2 := (N + 1) * n2 - (N - 1) * R - (N * (N + 3)) / 2
              have hlb : ∀ n, n2 ≤ n → n < n3 → n ≤ xs.length →
                  u2 + (N + 1) * (n - n2) ≤ nthElem xs n := by
                intro n hn1 _hn2 hn3
                have hpc := prefix_chain_growth_bound hxs (by omega : 1 ≤ N) (by omega) hn3 (le_refl R)
                have hu2_eq' : u2 + (N - 1) * R + (N * (N + 3)) / 2 = (N + 1) * n2 := hu2_eq
                have hmul : (N + 1) * n2 + (N + 1) * (n - n2) = (N + 1) * n := by
                  rw [← Nat.mul_add, Nat.add_sub_of_le hn1]
                omega
              exact postSlope_sound hm hMN hn23 hu2_gt hpow_lm0 hlb hratio
            · rw [tailRecipSum_eq_zero_of_le (by omega), zero_mul]
              positivity
          have hR0_real : (ceilDiv (certScale * l0 * 2079 * 8) (65536 * s8) : ℝ) ≤ (worst : ℝ) := by
            exact_mod_cast hR0_le
          push_cast
          linarith
        · intro n hn hnle
          have hpc := prefix_chain_growth_bound hxs (by omega : 1 ≤ N) (by omega) hnle (le_refl R)
          have h2 := (caseA_postSlope_bounds (by omega : 128 ≤ N) hs8 hR_lb hRsmall).2.2.2 n _ hn hpc
          exact le_trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 hMN)) h2
      · -- Case B: 4 * s8 * N < 8 * R
        have hR_gt : 4 * s8 * N < 8 * R := by omega
        set n1 := (8 * R) / s8 + 1
        set n2 := R + N
        set n3 := 2 * R + N
        set nNext := max n3 (16 * m)
        have hNn1 : 4 * N < n1 := by
          have := Nat.div_le_div_right (c := s8) (by linarith : 4 * s8 * N ≤ 8 * R)
          rw [show 4 * s8 * N = (4 * N) * s8 by ring, Nat.mul_div_cancel _ (by omega)] at this
          omega
        have hn12 : n1 ≤ n2 := by
          have hdiv : (8 * R) / s8 ≤ (8 * R) / 14 := Nat.div_le_div_left hs8 (by omega)
          omega
        have hn23 : n2 ≤ n3 := by dsimp only [n2, n3]; omega
        have hslope_n3 : ∀ n, n3 ≤ n → n ≤ xs.length → (4 * m) * n ≤ 8 * nthElem xs n := by
          intro n hn hnle
          have hpc := prefix_chain_growth_bound hxs (by omega : 1 ≤ N) (by omega) hnle (le_refl R)
          have h2 := (caseB_postSlope_bounds (by omega : 128 ≤ N) hs8 hR_gt).2.2.2 n _ hn hpc
          exact le_trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 hMN)) h2
        refine ⟨nNext, le_trans (by dsimp only [n3]; omega) (le_max_left _ _), le_max_right _ _,
          fun hs512 => ?_, ?_, ?_⟩
        · have h512 : 4 * (512 * m) ≤ 4 * s8 * N := by
            rw [show 4 * s8 * N = 4 * (s8 * N) by ring]
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hs512 hMN)
          have hR256 : 256 * m < R := by omega
          exact le_trans (by dsimp only [n3]; omega) (le_max_left _ _)
        · have hRpos : 0 < R := by omega
          have hn3_cost : tailRecipSum xs N (min n3 (xs.length + 1)) * (certScale : ℝ) ≤
              (flatR + rampR1 + postSlope : ℝ) := by
            have hsplit1 : tailRecipSum xs N (min n3 (xs.length + 1)) =
                tailRecipSum xs N (min n1 (xs.length + 1)) +
                tailRecipSum xs (min n1 (xs.length + 1)) (min n3 (xs.length + 1)) :=
              tailRecipSum_split (le_min (by omega) (by omega)) (min_le_min_right _ (by omega))
            have hsplit2 : tailRecipSum xs (min n1 (xs.length + 1)) (min n3 (xs.length + 1)) =
                tailRecipSum xs (min n1 (xs.length + 1)) (min n2 (xs.length + 1)) +
                tailRecipSum xs (min n2 (xs.length + 1)) (min n3 (xs.length + 1)) :=
              tailRecipSum_split (min_le_min_right _ hn12) (min_le_min_right _ hn23)
            rw [hsplit1, hsplit2, add_mul, add_mul]
            have hpart_flat : tailRecipSum xs N (min n1 (xs.length + 1)) * (certScale : ℝ) ≤
                (flatR : ℝ) := by
              have h1 := tailRecipSum_le_const (xs := xs) (a := N) (b := n1) (C := R) hRpos
                (fun n hn _ => nthElem_mono hxs (by omega) hn (by omega))
              have hlen : min n1 (xs.length + 1) - N ≤ (8 * R) / s8 := by
                have : min n1 (xs.length + 1) ≤ n1 := min_le_left _ _
                omega
              have hlen_mul : ((min n1 (xs.length + 1) - N : ℕ) : ℝ) / (R : ℝ) ≤ (8 : ℝ) / (s8 : ℝ) := by
                rw [div_le_div_iff₀ (by exact_mod_cast hRpos) (by exact_mod_cast (by omega : 0 < s8))]
                have hnat : (min n1 (xs.length + 1) - N) * s8 ≤ 8 * R :=
                  le_trans (Nat.mul_le_mul_right s8 hlen) (Nat.div_mul_le_self (8 * R) s8)
                exact_mod_cast hnat
              have hscaled : tailRecipSum xs N (min n1 (xs.length + 1)) * (certScale : ℝ) ≤
                  ((certScale * 8 : ℕ) : ℝ) / (s8 : ℝ) := by
                have h2 := mul_le_mul_of_nonneg_right (le_trans h1 hlen_mul) (by positivity : (0 : ℝ) ≤ certScale)
                have heq : (8 : ℝ) / (s8 : ℝ) * (certScale : ℝ) = ((certScale * 8 : ℕ) : ℝ) / (s8 : ℝ) := by
                  push_cast; ring
                exact heq ▸ h2
              have hceil := div_le_ceilDiv_real (a := certScale * 8) (b := s8) (by omega)
              have hflat_ge : (ceilDiv (certScale * 8) s8 : ℝ) ≤ (flatR : ℝ) := by
                dsimp only [flatR]; push_cast; linarith [Nat.zero_le (ceilDiv (certScale * 8) sm)]
              exact le_trans hscaled (le_trans hceil hflat_ge)
            have hpart_ramp : tailRecipSum xs (min n1 (xs.length + 1)) (min n2 (xs.length + 1)) * (certScale : ℝ) ≤
                (rampR1 : ℝ) := by
              by_cases hn1_lt : min n1 (xs.length + 1) < min n2 (xs.length + 1)
              · have hmin1 : min n1 (xs.length + 1) = n1 := by omega
                rw [hmin1]
                have htail := tailRecipSum_scaled_le_log (xs := xs) (s8 := s8) (p := n1) (q := n2)
                  (by omega) (by omega) hn12 (fun n hn _ => hslope n (by omega) (by omega))
                have hpos1 : (0 : ℝ) < ((2 * n1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n1 - 1)
                have hpos2 : (0 : ℝ) < ((2 * n2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n2 - 1)
                have hdiv_le : ((2 * n2 - 1 : ℕ) : ℝ) / ((2 * n1 - 1 : ℕ) : ℝ) ≤
                    64 * ((s8 + 2 : ℕ) : ℝ) / 459 := by
                  have hmul : (2 * n2 - 1) * 459 ≤ 64 * (s8 + 2) * (2 * n1 - 1) :=
                    caseB_ramp_mul (by omega : 128 ≤ N) hs8 hR_gt
                  rw [div_le_iff₀ hpos1]
                  have hmulr : ((2 * n2 - 1 : ℕ) : ℝ) * 459 ≤
                      64 * ((s8 + 2 : ℕ) : ℝ) * ((2 * n1 - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
                  linarith
                have hpowNat := checkPow33_32_sound hpow_l1
                have hpowReal : 64 * ((s8 + 2 : ℕ) : ℝ) / 459 ≤ ((33 : ℝ) / 32) ^ l1 := by
                  rw [div_le_iff₀ (by norm_num)]
                  have h32 : (0 : ℝ) < 32 ^ l1 := by positivity
                  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h32, mul_comm ((33 : ℝ) ^ l1) _]
                  exact_mod_cast hpowNat
                have hlog_le : Real.log ((2 * n2 - 1 : ℕ) : ℝ) - Real.log ((2 * n1 - 1 : ℕ) : ℝ) ≤
                    (l1 : ℝ) * (2079 / 65536) := by
                  rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
                  have h1 : Real.log (((2 * n2 - 1 : ℕ) : ℝ) / ((2 * n1 - 1 : ℕ) : ℝ)) ≤
                      (l1 : ℝ) * Real.log (33 / 32) := by
                    rw [← Real.log_pow]
                    exact Real.log_le_log (div_pos hpos2 hpos1) (le_trans hdiv_le hpowReal)
                  have hlog33 : Real.log ((33 : ℝ) / 32) ≤ 2079 / 65536 := by
                    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
                    linarith
                  exact le_trans h1 (mul_le_mul_of_nonneg_left hlog33 (by positivity))
                have hscaled : tailRecipSum xs n1 (min n2 (xs.length + 1)) * (certScale : ℝ) ≤
                    ((certScale * l1 * 2079 * 8 : ℕ) : ℝ) / ((65536 * s8 : ℕ) : ℝ) := by
                  have h1 : 8 * (Real.log ((2 * n2 - 1 : ℕ) : ℝ) - Real.log ((2 * n1 - 1 : ℕ) : ℝ)) / (s8 : ℝ) ≤
                      8 * ((l1 : ℝ) * (2079 / 65536)) / (s8 : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (by positivity)
                  have h2 := mul_le_mul_of_nonneg_right (le_trans htail h1) (by positivity : (0 : ℝ) ≤ certScale)
                  have heq : 8 * ((l1 : ℝ) * (2079 / 65536)) / (s8 : ℝ) * (certScale : ℝ) =
                      ((certScale * l1 * 2079 * 8 : ℕ) : ℝ) / ((65536 * s8 : ℕ) : ℝ) := by
                    push_cast; ring
                  exact heq ▸ h2
                exact le_trans hscaled (div_le_ceilDiv_real (Nat.mul_pos (by decide) (by omega)))
              · rw [tailRecipSum_eq_zero_of_le (by omega), zero_mul]
                positivity
            have hpart_post : tailRecipSum xs (min n2 (xs.length + 1)) (min n3 (xs.length + 1)) * (certScale : ℝ) ≤
                (postSlope : ℝ) := by
              by_cases hn2_lt : n2 < min n3 (xs.length + 1)
              · have hmin2 : min n2 (xs.length + 1) = n2 := by omega
                rw [hmin2]
                obtain ⟨hu2_eq, hu2_gt, hratio, _⟩ :=
                  caseB_postSlope_bounds (by omega : 128 ≤ N) hs8 hR_gt
                set u2 := (N + 1) * n2 - (N - 1) * R - (N * (N + 3)) / 2
                have hR_pos' : 1 ≤ R := by omega
                have hlb : ∀ n, n2 ≤ n → n < n3 → n ≤ xs.length →
                    u2 + (N + 1) * (n - n2) ≤ nthElem xs n := by
                  intro n hn1 _hn2 hn3
                  have hNn : N + 1 ≤ n := by dsimp only [n2] at hn1; omega
                  have hpc := prefix_chain_growth_bound hxs (by omega : 1 ≤ N) hNn hn3 (le_refl R)
                  have hu2_eq' : u2 + (N - 1) * R + (N * (N + 3)) / 2 = (N + 1) * n2 := hu2_eq
                  have hmul : (N + 1) * n2 + (N + 1) * (n - n2) = (N + 1) * n := by
                    rw [← Nat.mul_add, Nat.add_sub_of_le hn1]
                  omega
                exact postSlope_sound hm hMN hn23 hu2_gt hpow_lm0 hlb hratio
              · rw [tailRecipSum_eq_zero_of_le (by omega), zero_mul]
                positivity
            linarith
          have hR1_real : (preR : ℝ) + (flatR : ℝ) + (rampR1 : ℝ) ≤ (worst : ℝ) := by
            have : (costR1 : ℝ) ≤ (worst : ℝ) := by exact_mod_cast hcostR1_le
            have heq : (costR1 : ℝ) = (preR : ℝ) + (flatR : ℝ) + (rampR1 : ℝ) := by
              dsimp only [costR1]; push_cast; ring
            linarith
          by_cases hn3_ge : 16 * m ≤ n3
          · have hmax : nNext = n3 := max_eq_left hn3_ge
            rw [hmax]
            have hpre0 : (0 : ℝ) ≤ (preR : ℝ) := by positivity
            push_cast at hn3_cost ⊢
            linarith
          · have hn3_lt : n3 < 16 * m := by omega
            have hmax : nNext = 16 * m := max_eq_right (le_of_lt hn3_lt)
            rw [hmax]
            have h2R_lt : 2 * R < 15 * m := by dsimp only [n3] at hn3_lt; omega
            have hR_gt7 : 7 * m < R := by
              have h1 : 4 * (14 * m) ≤ 4 * s8 * N := by
                rw [show 4 * s8 * N = 4 * (s8 * N) by ring]
                exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hs8 hMN)
              omega
            have hs8_eq : s8 = 14 := by
              by_contra hne
              have h15 : 4 * (15 * m) ≤ 4 * s8 * N := by
                rw [show 4 * s8 * N = 4 * (s8 * N) by ring]
                exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega : 15 ≤ s8) hMN)
              omega
            have hb0_eq : b0 = 4 := by
              dsimp only [b0]
              split_ifs with hbig
              · have hlt : 4 * sm < a8 := by simpa [hasBigAM, Nat.blt_eq] using hbig
                dsimp only [sm, a8] at hlt
                rcases hNm with rfl | ha0
                · have haR : aMMin ≤ R := haM hNle
                  have hdiv5 : (a8 - 1) / sm ≤ 4 := by
                    dsimp only [a8, sm]
                    rw [hs8_eq]
                    apply Nat.lt_succ_iff.mp
                    rw [Nat.div_lt_iff_lt_mul (by omega)]
                    omega
                  unfold maxNat
                  split_ifs with hm4
                  · exact le_antisymm hdiv5 (Nat.ble_eq.mp hm4)
                  · rfl
                · omega
              · rfl
            have hpre_lb : ((certScale * 17 : ℕ) : ℝ) / 224 ≤ (preR : ℝ) := by
              have hpre_eq : preR = ceilDiv (certScale * 17) 224 := by
                dsimp only [preR]; rw [hb0_eq, hs8_eq]
              rw [hpre_eq]
              simpa using div_le_ceilDiv_real (a := certScale * 17) (b := 224) (by norm_num)
            have hsplit_ext : tailRecipSum xs N (min (16 * m) (xs.length + 1)) =
                tailRecipSum xs N (min n3 (xs.length + 1)) +
                tailRecipSum xs (min n3 (xs.length + 1)) (min (16 * m) (xs.length + 1)) :=
              tailRecipSum_split (le_min (by dsimp only [n3]; omega) (by omega))
                (min_le_min_right _ (le_of_lt hn3_lt))
            have hpart_ext : tailRecipSum xs (min n3 (xs.length + 1)) (min (16 * m) (xs.length + 1)) * (certScale : ℝ) ≤
                (preR : ℝ) := by
              by_cases hn3_in : n3 < min (16 * m) (xs.length + 1)
              · have hmin3 : min n3 (xs.length + 1) = n3 := by omega
                rw [hmin3]
                have hC_pos : 0 < 7 * m * m := Nat.mul_pos (by omega) (by omega)
                have h15m_n3 : 15 * m ≤ n3 := by dsimp only [n3]; omega
                have hC_le : ∀ n, n3 ≤ n → n < min (16 * m) (xs.length + 1) → 7 * m * m ≤ nthElem xs n := by
                  intro n hn hnlt
                  have h1 := hslope_n3 n hn (by omega)
                  have h2 : (4 * m) * (15 * m) ≤ (4 * m) * n :=
                    Nat.mul_le_mul_left (4 * m) (le_trans h15m_n3 hn)
                  have h3 : 56 * (m * m) ≤ (4 * m) * (15 * m) := by
                    have : (4 * m) * (15 * m) = 60 * (m * m) := by ring
                    omega
                  have h4 : 7 * m * m = 7 * (m * m) := by ring
                  omega
                have hconst := tailRecipSum_le_const (xs := xs) (a := n3) (b := 16 * m)
                  (C := 7 * m * m) hC_pos hC_le
                have hlen_ext : min (16 * m) (xs.length + 1) - n3 ≤ m := by
                  have : min (16 * m) (xs.length + 1) ≤ 16 * m := min_le_left _ _
                  omega
                have h1 : tailRecipSum xs n3 (min (16 * m) (xs.length + 1)) * (certScale : ℝ) ≤
                    ((certScale * 17 : ℕ) : ℝ) / 224 := by
                  have hmul := mul_le_mul_of_nonneg_right hconst (by positivity : (0 : ℝ) ≤ certScale)
                  have hnat_ineq : (min (16 * m) (xs.length + 1) - n3) * certScale * 224 ≤
                      certScale * 17 * (7 * m * m) := by
                    have ha : (min (16 * m) (xs.length + 1) - n3) * certScale * 224 ≤ m * (certScale * 224) := by
                      have : (min (16 * m) (xs.length + 1) - n3) * (certScale * 224) ≤ m * (certScale * 224) :=
                        Nat.mul_le_mul_right _ hlen_ext
                      linarith
                    have hb : m * (certScale * 224) ≤ m * (certScale * (119 * m)) :=
                      Nat.mul_le_mul_left m (Nat.mul_le_mul_left certScale (by omega : 224 ≤ 119 * m))
                    have hc : m * (certScale * (119 * m)) = certScale * 17 * (7 * m * m) := by ring
                    exact le_trans ha (le_trans hb (le_of_eq hc))
                  have hdiv : ((min (16 * m) (xs.length + 1) - n3 : ℕ) : ℝ) / ((7 * m * m : ℕ) : ℝ) * (certScale : ℝ) ≤
                      ((certScale * 17 : ℕ) : ℝ) / 224 := by
                    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by exact_mod_cast hC_pos) (by norm_num)]
                    exact_mod_cast hnat_ineq
                  exact le_trans hmul hdiv
                exact le_trans h1 hpre_lb
              · rw [tailRecipSum_eq_zero_of_le (by omega), zero_mul]
                positivity
            rw [hsplit_ext, add_mul]
            push_cast at hn3_cost ⊢
            linarith
        · intro n hn hnle
          exact hslope_n3 n (le_trans (le_max_left _ _) hn) hnle
    · rw [Bool.eq_false_iff.mpr hpow12] at hone; simp at hone
  · refine ⟨max N (512 * m), le_max_left _ _, le_trans (by omega) (le_max_right _ _),
      fun _ => le_max_right _ _, ?_, ?_⟩
    · rw [min_eq_right (by omega), tailRecipSum_eq_zero_of_le (by omega), zero_mul]
      positivity
    · intro n hn hnle
      have : N ≤ n := le_trans (le_max_left _ _) hn
      omega

theorem verifyPackedBase_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {nCur : ℕ} {env : List LinBound} {minVal budget : ℕ} {s s' : WordStream}
    (henv : EnvSound xs nCur minVal env)
    (h : verifyPackedBase nCur env minVal budget s = some s') :
    tailRecipSum xs nCur (xs.length + 1) * (certScale : ℝ) < (budget : ℝ) := by
  unfold verifyPackedBase at h
  by_cases hbud0 : Nat.beq budget 0 = true
  · simp [hbud0] at h
  · simp only [hbud0, Bool.false_eq_true, ↓reduceIte] at h
    set m0 := (pop32 s).1
    set s8 := (pop32 (pop32 s).2).1
    set slopeIdx := (pop32 (pop32 (pop32 s).2).2).1
    set w0_l1 := (pop32 (pop32 (pop32 (pop32 s).2).2).2).1
    set w0_l0 := (pop32 (pop32 (pop32 (pop32 (pop32 s).2).2).2).2).1
    set w0_lm0 := (pop32 (pop32 (pop32 (pop32 (pop32 (pop32 s).2).2).2).2).2).1
    set s6 := (pop32 (pop32 (pop32 (pop32 (pop32 (pop32 s).2).2).2).2).2).2
    by_cases hcond0 : (Nat.ble 128 m0 && Nat.ble nCur m0 && Nat.ble 14 s8) = true
    · rw [hcond0] at h
      simp only [↓reduceIte] at h
      have hc0' := Bool.and_eq_true_iff.mp hcond0
      have hc0'' := Bool.and_eq_true_iff.mp hc0'.1
      have hm0 : 128 ≤ m0 := by simpa [Nat.ble_eq] using hc0''.1
      have hncur : nCur ≤ m0 := by simpa [Nat.ble_eq] using hc0''.2
      have hs8 : 14 ≤ s8 := by simpa [Nat.ble_eq] using hc0'.2
      match hget : listGetOpt env slopeIdx with
      | none => rw [hget] at h; simp at h
      | some L =>
        rw [hget] at h
        dsimp only at h
        by_cases hslope_chk : (Nat.ble s8 (8 * L.a) &&
            Nat.ble (s8 * m0 + 8 * L.subD) (8 * L.a * m0 + 8 * L.addC)) = true
        · rw [hslope_chk] at h
          simp only [↓reduceIte] at h
          have hsl' := Bool.and_eq_true_iff.mp hslope_chk
          have hs8L : s8 ≤ 8 * L.a := by simpa [Nat.ble_eq] using hsl'.1
          have hL0 : s8 * m0 + 8 * L.subD ≤ 8 * L.a * m0 + 8 * L.addC := by
            simpa [Nat.ble_eq] using hsl'.2
          have hL_sound : LinBoundSound xs nCur L := henv.2.2 L (listGetOpt_mem hget)
          have hslope0 : ∀ n, m0 ≤ n → n ≤ xs.length → s8 * n ≤ 8 * nthElem xs n := by
            intro n hn hnle
            have hle := linEval_le_nthElem hL_sound (le_trans hncur hn) hnle
            have hlin : s8 * n ≤ 8 * linEval L n := by
              have hdiff : s8 * (n - m0) ≤ (8 * L.a) * (n - m0) :=
                Nat.mul_le_mul_right (n - m0) hs8L
              have heq1 : s8 * m0 + s8 * (n - m0) = s8 * n := by
                rw [← Nat.mul_add, Nat.add_sub_of_le hn]
              have heq2 : (8 * L.a) * m0 + (8 * L.a) * (n - m0) = 8 * (L.a * n) := by
                have : L.a * m0 + L.a * (n - m0) = L.a * n := by
                  rw [← Nat.mul_add, Nat.add_sub_of_le hn]
                linarith
              have hev : linEval L n = L.a * n + L.addC - L.subD := by
                unfold linEval
                dsimp only
                split_ifs with hlt
                · rfl
                · exfalso
                  have : L.a * n + L.addC ≤ L.subD := by simpa [Nat.blt_eq, not_lt] using hlt
                  have : 14 * 128 ≤ s8 * m0 := Nat.mul_le_mul hs8 hm0
                  omega
              rw [hev]
              omega
            omega
          match heval : evalPackedSegs env nCur m0 minVal s6 with
          | none => rw [heval] at h; simp at h
          | some (sFin, sRest) =>
            rw [heval] at h
            dsimp only at h
            by_cases hsFin : Nat.blt sFin budget = true
            · rw [hsFin] at h
              simp only [↓reduceIte] at h
              have hsFin_sound := evalPackedSegs_sound henv heval
              set aM0Min := envVal env m0 nCur minVal
              have haM0 : m0 ≤ xs.length → aM0Min ≤ nthElem xs m0 :=
                fun hm0le => (envVal_sound henv hncur hm0le).2
              match hc0 : oneStageCostWords m0 s8 aM0Min w0_l1 w0_l0 w0_lm0 with
              | none => rw [hc0] at h; simp at h
              | some c0 =>
                rw [hc0] at h
                dsimp only at h
                obtain ⟨N1, hN1_ge, hN1_16, _, hc0_sound, hslope1⟩ :=
                  oneStageCostWords_sound hxs hm0 le_rfl hs8 (Or.inl rfl) hslope0 haM0 hc0
                have hsplit0 : tailRecipSum xs nCur (xs.length + 1) =
                    tailRecipSum xs nCur (min m0 (xs.length + 1)) +
                    tailRecipSum xs m0 (min N1 (xs.length + 1)) +
                    tailRecipSum xs N1 (xs.length + 1) := by
                  by_cases hm0le : m0 ≤ xs.length
                  · have hm0_eq : min m0 (xs.length + 1) = m0 := by omega
                    rw [hm0_eq]
                    have ha := tailRecipSum_split (xs := xs) hncur (by omega : m0 ≤ xs.length + 1)
                    have hb := tailRecipSum_split (xs := xs) (by omega : m0 ≤ min N1 (xs.length + 1)) (min_le_right _ _)
                    have hmin_eq : tailRecipSum xs (min N1 (xs.length + 1)) (xs.length + 1) =
                        tailRecipSum xs N1 (xs.length + 1) := by
                      by_cases hN1le : N1 ≤ xs.length + 1
                      · rw [min_eq_left hN1le]
                      · rw [min_eq_right (by omega), tailRecipSum_eq_zero_of_le le_rfl,
                            tailRecipSum_eq_zero_of_le (by omega)]
                    linarith
                  · have hm0_eq : min m0 (xs.length + 1) = xs.length + 1 := by omega
                    rw [hm0_eq,
                        tailRecipSum_eq_zero_of_le (nLo := m0) (nHi := min N1 (xs.length + 1)) (by omega),
                        tailRecipSum_eq_zero_of_le (nLo := N1) (nHi := xs.length + 1) (by omega),
                        add_zero, add_zero]
                by_cases hm0_big : Nat.ble 16384 m0 = true
                · rw [hm0_big] at h
                  simp only [↓reduceIte] at h
                  by_cases hbud_chk : Nat.blt (sFin + c0 + dyadicTowerRem) budget = true
                  · have hbud_lt : sFin + c0 + dyadicTowerRem < budget := by
                      simpa [Nat.blt_eq] using hbud_chk
                    have hm0_16k : 16384 ≤ m0 := by simpa [Nat.ble_eq] using hm0_big
                    have hrem := dyadicTowerRem_sound hxs (N := N1) (s8 := 4 * m0)
                      (by omega) (by omega) hslope1
                    have hsum_le : tailRecipSum xs nCur (xs.length + 1) * (certScale : ℝ) ≤
                        ((sFin + c0 + dyadicTowerRem : ℕ) : ℝ) := by
                      rw [hsplit0, add_mul, add_mul]
                      push_cast
                      linarith
                    exact lt_of_le_of_lt hsum_le (by exact_mod_cast hbud_lt)
                  · rw [Bool.eq_false_iff.mpr hbud_chk] at h; simp at h
                · rw [Bool.eq_false_iff.mpr hm0_big] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  set m1 := 16 * m0
                  set s8_1 := 4 * m0
                  set w1_l1 := (pop32 sRest).1
                  set w1_l0 := (pop32 (pop32 sRest).2).1
                  set w1_lm0 := (pop32 (pop32 (pop32 sRest).2).2).1
                  set s9 := (pop32 (pop32 (pop32 sRest).2).2).2
                  match hc1 : oneStageCostWords m1 s8_1 0 w1_l1 w1_l0 w1_lm0 with
                  | none => rw [hc1] at h; simp at h
                  | some c1 =>
                    rw [hc1] at h
                    dsimp only at h
                    have hm1_ge : 128 ≤ m1 := by omega
                    have hs8_1_ge : 512 ≤ s8_1 := by omega
                    obtain ⟨N2, hN2_ge, _, hN2_512, hc1_sound, hslope2⟩ :=
                      oneStageCostWords_sound hxs hm1_ge hN1_16 (by omega) (Or.inr rfl) hslope1
                        (fun _ => Nat.zero_le _) hc1
                    have hN2_512' : 512 * m1 ≤ N2 := hN2_512 hs8_1_ge
                    have hsplit1 : tailRecipSum xs N1 (xs.length + 1) =
                        tailRecipSum xs N1 (min N2 (xs.length + 1)) +
                        tailRecipSum xs N2 (xs.length + 1) := by
                      by_cases hN1le : N1 ≤ xs.length + 1
                      · have ha := tailRecipSum_split (xs := xs) (le_min hN2_ge hN1le) (min_le_right _ _)
                        have hmin_eq : tailRecipSum xs (min N2 (xs.length + 1)) (xs.length + 1) =
                            tailRecipSum xs N2 (xs.length + 1) := by
                          by_cases hN2le : N2 ≤ xs.length + 1
                          · rw [min_eq_left hN2le]
                          · rw [min_eq_right (by omega), tailRecipSum_eq_zero_of_le le_rfl,
                                tailRecipSum_eq_zero_of_le (by omega)]
                        linarith
                      · rw [tailRecipSum_eq_zero_of_le (by omega),
                            tailRecipSum_eq_zero_of_le (by omega),
                            tailRecipSum_eq_zero_of_le (by omega), add_zero]
                    by_cases hm1_big : Nat.ble 8192 m1 = true
                    · rw [hm1_big] at h
                      simp only [↓reduceIte] at h
                      by_cases hbud_chk : Nat.blt (sFin + c0 + c1 + dyadicTowerRem) budget = true
                      · have hbud_lt : sFin + c0 + c1 + dyadicTowerRem < budget := by
                          simpa [Nat.blt_eq] using hbud_chk
                        have hm1_8k : 8192 ≤ m1 := by simpa [Nat.ble_eq] using hm1_big
                        have hrem := dyadicTowerRem_sound hxs (N := N2) (s8 := 4 * m1)
                          (by omega) (by omega) hslope2
                        have hsum_le : tailRecipSum xs nCur (xs.length + 1) * (certScale : ℝ) ≤
                            ((sFin + c0 + c1 + dyadicTowerRem : ℕ) : ℝ) := by
                          rw [hsplit0, hsplit1, add_mul, add_mul, add_mul]
                          push_cast
                          linarith
                        exact lt_of_le_of_lt hsum_le (by exact_mod_cast hbud_lt)
                      · rw [Bool.eq_false_iff.mpr hbud_chk] at h; simp at h
                    · rw [Bool.eq_false_iff.mpr hm1_big] at h
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      set m2 := 512 * m1
                      set s8_2 := 4 * m1
                      set w2_l1 := (pop32 s9).1
                      set w2_l0 := (pop32 (pop32 s9).2).1
                      set w2_lm0 := (pop32 (pop32 (pop32 s9).2).2).1
                      match hc2 : oneStageCostWords m2 s8_2 0 w2_l1 w2_l0 w2_lm0 with
                      | none => rw [hc2] at h; simp at h
                      | some c2 =>
                        rw [hc2] at h
                        dsimp only at h
                        by_cases hbud_chk : Nat.blt (sFin + c0 + c1 + c2 + dyadicTowerRem) budget = true
                        · have hbud_lt : sFin + c0 + c1 + c2 + dyadicTowerRem < budget := by
                            simpa [Nat.blt_eq] using hbud_chk
                          have hm2_ge : 128 ≤ m2 := by omega
                          have hs8_2_ge : 14 ≤ s8_2 := by omega
                          obtain ⟨N3, hN3_ge, hN3_16, _, hc2_sound, hslope3⟩ :=
                            oneStageCostWords_sound hxs hm2_ge hN2_512' hs8_2_ge (Or.inr rfl) hslope2
                              (fun _ => Nat.zero_le _) hc2
                          have hsplit2 : tailRecipSum xs N2 (xs.length + 1) =
                              tailRecipSum xs N2 (min N3 (xs.length + 1)) +
                              tailRecipSum xs N3 (xs.length + 1) := by
                            by_cases hN2le : N2 ≤ xs.length + 1
                            · have ha := tailRecipSum_split (xs := xs) (le_min hN3_ge hN2le) (min_le_right _ _)
                              have hmin_eq : tailRecipSum xs (min N3 (xs.length + 1)) (xs.length + 1) =
                                  tailRecipSum xs N3 (xs.length + 1) := by
                                by_cases hN3le : N3 ≤ xs.length + 1
                                · rw [min_eq_left hN3le]
                                · rw [min_eq_right (by omega), tailRecipSum_eq_zero_of_le le_rfl,
                                      tailRecipSum_eq_zero_of_le (by omega)]
                              linarith
                            · rw [tailRecipSum_eq_zero_of_le (by omega),
                                  tailRecipSum_eq_zero_of_le (by omega),
                                  tailRecipSum_eq_zero_of_le (by omega), add_zero]
                          have hm2_8k : 8192 ≤ m2 := by omega
                          have hrem := dyadicTowerRem_sound hxs (N := N3) (s8 := 4 * m2)
                            (by omega) (by omega) hslope3
                          have hsum_le : tailRecipSum xs nCur (xs.length + 1) * (certScale : ℝ) ≤
                              ((sFin + c0 + c1 + c2 + dyadicTowerRem : ℕ) : ℝ) := by
                            rw [hsplit0, hsplit1, hsplit2, add_mul, add_mul, add_mul, add_mul]
                            push_cast
                            linarith
                          exact lt_of_le_of_lt hsum_le (by exact_mod_cast hbud_lt)
                        · rw [Bool.eq_false_iff.mpr hbud_chk] at h; simp at h
            · rw [Bool.eq_false_iff.mpr hsFin] at h; simp at h
        · rw [Bool.eq_false_iff.mpr hslope_chk] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hcond0] at h; simp at h

/-! ## Part 6: `verifyPackedBuckets`, `verifyPackedTail`, `TmplSpec`, and `checkPackedLeafWitness` -/

private theorem le_envValAux (n : ℕ) : ∀ (Ls : List LinBound) (best : ℕ),
    best ≤ envValAux Ls n best
  | [], _ => le_rfl
  | L :: Ls, best => le_trans (le_maxNat_left best (linEval L n)) (le_envValAux n Ls _)

theorem le_envVal (env : List LinBound) (n nLo floorVal : ℕ) :
    floorVal + (n - nLo) ≤ envVal env n nLo floorVal :=
  le_envValAux n env _

private theorem envValAux_le_of_sound {xs : List ℕ} {m : ℕ} (hm : m ≤ xs.length) :
    ∀ (Ls : List LinBound) (best : ℕ),
      (∀ L ∈ Ls, LinBoundSound xs m L) →
      best ≤ nthElem xs m →
      envValAux Ls m best ≤ nthElem xs m
  | [], _, _, hbest => hbest
  | L :: Ls, best, hLs, hbest => by
    unfold envValAux
    apply envValAux_le_of_sound hm Ls _ (fun M hM => hLs M (List.mem_cons_of_mem L hM))
    have hL := linEval_le_nthElem (hLs L List.mem_cons_self) le_rfl hm
    unfold maxNat
    split_ifs <;> omega

theorem envSound_step {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {nLo nHi floorVal : ℕ} {env : List LinBound}
    (henv : EnvSound xs nLo floorVal env) (hn1 : 1 ≤ nLo) (hle : nLo ≤ nHi) :
    EnvSound xs nHi (envVal env nHi nLo floorVal) env := by
  refine ⟨?_, ?_, fun L hL => linBoundSound_mono (henv.2.2 L hL) hle⟩
  · have h1 := henv.1
    have h2 := le_envVal env nHi nLo floorVal
    omega
  · intro n hnHi hnle
    have hval := (envVal_sound henv hle (le_trans hnHi hnle)).2
    have hstep := nthElem_add_diff_le hxs (le_trans hn1 hle) hnHi hnle
    omega

theorem tailRecipSum_split_min (xs : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    tailRecipSum xs a (xs.length + 1) =
      tailRecipSum xs a (min b (xs.length + 1)) +
      tailRecipSum xs b (xs.length + 1) := by
  by_cases hble : b ≤ xs.length + 1
  · rw [min_eq_left hble]
    exact tailRecipSum_split hab hble
  · rw [min_eq_right (by omega),
        tailRecipSum_eq_zero_of_le (nLo := b) (nHi := xs.length + 1) (by omega), add_zero]

theorem verifyPackedBuckets_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {recVerify : ℕ → List LinBound → ℕ → ℕ → WordStream → Option WordStream}
    (hrec : ∀ n' env' mv' bud' sa sb,
      1 ≤ n' → EnvSound xs n' mv' env' →
      recVerify n' env' mv' bud' sa = some sb →
      tailRecipSum xs n' (xs.length + 1) * (certScale : ℝ) < (bud' : ℝ))
    {env : List LinBound} {k remBud : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ xs.length) :
    ∀ (fuel : List Unit) (rem bLo : ℕ) (s s' : WordStream),
      EnvSound xs k bLo env →
      bLo ≤ nthElem xs k →
      verifyPackedBuckets recVerify env k remBud fuel rem bLo s = some s' →
      tailRecipSum xs k (xs.length + 1) * (certScale : ℝ) < (remBud : ℝ)
  | [], rem, bLo, s, s', henv, _, h => by
    unfold verifyPackedBuckets at h
    by_cases hr0 : Nat.beq rem 0 = true
    · rw [hr0] at h
      simp only [↓reduceIte] at h
      exact hrec k env bLo remBud s s' hk1 henv h
    · rw [Bool.eq_false_iff.mpr hr0] at h; simp at h
  | _ :: more, rem, bLo, s, s', henv, hblo_xk, h => by
    unfold verifyPackedBuckets at h
    by_cases hr0 : Nat.beq rem 0 = true
    · rw [hr0] at h
      simp only [↓reduceIte] at h
      exact hrec k env bLo remBud s s' hk1 henv h
    · rw [Bool.eq_false_iff.mpr hr0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      set bHi := (pop32 s).1
      set s1 := (pop32 s).2
      by_cases hohi : Nat.ble bLo bHi = true
      · rw [hohi] at h
        simp only [↓reduceIte] at h
        have hblo_bhi : bLo ≤ bHi := Nat.ble_eq.mp hohi
        set termK := recipUpper bLo
        by_cases htk : Nat.blt termK remBud = true
        · rw [htk] at h
          simp only [↓reduceIte] at h
          have htk_lt : termK < remBud := Nat.blt_eq.mp htk
          set bNew := (k - 1) * bHi + (k * (k + 3)) / 2
          set Lnew : LinBound := { a := k + 1, addC := 0, subD := bNew }
          set nextEnv := env ++ [Lnew]
          set mvNext := envVal nextEnv (k + 1) k bLo
          match hchild : recVerify (k + 1) nextEnv mvNext (remBud - termK) s1 with
          | none => rw [hchild] at h; simp at h
          | some sAfterChild =>
            rw [hchild] at h
            dsimp only at h
            by_cases hxk_hi : nthElem xs k ≤ bHi
            · -- x_k falls in [bLo, bHi]
              have hLnew : LinBoundSound xs (k + 1) Lnew := by
                refine ⟨by dsimp only [Lnew]; omega, fun n hkn hnle => ?_⟩
                dsimp only [Lnew, bNew]
                have hpc := prefix_chain_growth_bound hxs hk1 hkn hnle hxk_hi
                omega
              have hnext_lines : ∀ L ∈ nextEnv, LinBoundSound xs (k + 1) L := by
                intro L hL
                rcases List.mem_append.mp hL with hLe | hLn
                · exact linBoundSound_mono (henv.2.2 L hLe) (by omega)
                · rw [List.mem_singleton] at hLn
                  rwa [hLn]
              have hmv1 : 1 ≤ mvNext := by
                have h1 := henv.1
                have h2 := le_envVal nextEnv (k + 1) k bLo
                dsimp only [mvNext]
                omega
              have henv_next : EnvSound xs (k + 1) mvNext nextEnv := by
                refine ⟨hmv1, ?_, hnext_lines⟩
                intro n hkn hnle
                have hk1_le : k + 1 ≤ xs.length := le_trans hkn hnle
                have hxk_lt : nthElem xs k + 1 ≤ nthElem xs (k + 1) :=
                  nthElem_strictMono hxs hk1 (by omega) hk1_le
                have hmv_le : mvNext ≤ nthElem xs (k + 1) := by
                  unfold mvNext envVal
                  refine envValAux_le_of_sound hk1_le nextEnv _ hnext_lines ?_
                  omega
                have hstep := nthElem_add_diff_le hxs (by omega : 1 ≤ k + 1) hkn hnle
                omega
              have htail_child :=
                hrec (k + 1) nextEnv mvNext (remBud - termK) s1 sAfterChild (by omega) henv_next hchild
              have htermK_sound : (1 : ℝ) / (nthElem xs k : ℝ) * (certScale : ℝ) ≤ (termK : ℝ) :=
                one_div_le_recipUpper_div_certScale (lt_of_lt_of_le Nat.zero_lt_one henv.1) hblo_xk
              have hsplit := tailRecipSum_succ_left (xs := xs) (by omega : k < xs.length + 1)
              rw [hsplit, add_mul]
              have hsub : ((remBud - termK : ℕ) : ℝ) = (remBud : ℝ) - (termK : ℝ) :=
                Nat.cast_sub (le_of_lt htk_lt)
              rw [hsub] at htail_child
              linarith
            · -- x_k > bHi, so bHi + 1 ≤ x_k
              have hxk_gt : bHi + 1 ≤ nthElem xs k := by omega
              have henv_more : EnvSound xs k (bHi + 1) env := by
                refine ⟨by omega, ?_, henv.2.2⟩
                intro n hkn hnle
                have hstep := nthElem_add_diff_le hxs hk1 hkn hnle
                omega
              exact verifyPackedBuckets_sound hxs hrec hk1 hkle more (rem - 1) (bHi + 1)
                sAfterChild s' henv_more hxk_gt h
        · rw [Bool.eq_false_iff.mpr htk] at h; simp at h
      · rw [Bool.eq_false_iff.mpr hohi] at h; simp at h

theorem verifyPackedTail_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs) :
    ∀ (fuel : List Unit) {nCur : ℕ} {env : List LinBound} {minVal budget : ℕ} {s s' : WordStream},
      1 ≤ nCur →
      EnvSound xs nCur minVal env →
      verifyPackedTail fuel nCur env minVal budget s = some s' →
      tailRecipSum xs nCur (xs.length + 1) * (certScale : ℝ) < (budget : ℝ)
  | [], _, _, _, _, _, _, _, _, h => by simp [verifyPackedTail] at h
  | _ :: fuel, nCur, env, minVal, budget, s, s', hn1, henv, h => by
    unfold verifyPackedTail at h
    rcases hpop0 : pop32 s with ⟨tag, s1⟩
    rw [hpop0] at h; dsimp only at h
    by_cases ht0 : Nat.beq tag 0 = true
    · rw [ht0] at h
      simp only [↓reduceIte] at h
      exact verifyPackedBase_sound hxs henv h
    · rw [Bool.eq_false_iff.mpr ht0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht1 : Nat.beq tag 1 = true
      · rw [ht1] at h
        simp only [↓reduceIte] at h
        rcases hpop1 : pop32 s1 with ⟨kJump, s2⟩
        rw [hpop1] at h; dsimp only at h
        by_cases hkj : Nat.blt nCur kJump = true
        · rw [hkj] at h
          simp only [↓reduceIte] at h
          have hkj_lt : nCur < kJump := Nat.blt_eq.mp hkj
          match heval : evalPackedSegs env nCur kJump minVal s2 with
          | none => rw [heval] at h; simp at h
          | some (jcost, s3) =>
            rw [heval] at h
            dsimp only at h
            by_cases hjc : Nat.blt jcost budget = true
            · rw [hjc] at h
              simp only [↓reduceIte] at h
              have hjc_lt : jcost < budget := Nat.blt_eq.mp hjc
              have hjc_sound := evalPackedSegs_sound henv heval
              have henv_j := envSound_step hxs henv hn1 (le_of_lt hkj_lt)
              have htail_j := verifyPackedTail_sound hxs fuel (by omega) henv_j h
              rw [tailRecipSum_split_min xs (le_of_lt hkj_lt), add_mul]
              have hsub : ((budget - jcost : ℕ) : ℝ) = (budget : ℝ) - (jcost : ℝ) :=
                Nat.cast_sub (le_of_lt hjc_lt)
              rw [hsub] at htail_j
              linarith
            · rw [Bool.eq_false_iff.mpr hjc] at h; simp at h
        · rw [Bool.eq_false_iff.mpr hkj] at h; simp at h
      · rw [Bool.eq_false_iff.mpr ht1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht2 : Nat.beq tag 2 = true
        · rw [ht2] at h
          simp only [↓reduceIte] at h
          rcases hpop1 : pop32 s1 with ⟨k, s2⟩
          rw [hpop1] at h; dsimp only at h
          by_cases hnk : Nat.blt nCur k = true
          · rw [hnk] at h
            simp only [↓reduceIte] at h
            have hnk_lt : nCur < k := Nat.blt_eq.mp hnk
            match heval : evalPackedSegs env nCur k minVal s2 with
            | none => rw [heval] at h; simp at h
            | some (pre, s3) =>
              rw [heval] at h
              dsimp only at h
              by_cases hpre : Nat.blt pre budget = true
              · rw [hpre] at h
                simp only [↓reduceIte] at h
                have hpre_lt : pre < budget := Nat.blt_eq.mp hpre
                have hpre_sound := evalPackedSegs_sound henv heval
                set remBud := budget - pre
                set bLo0 := envVal env k nCur minVal
                rcases hpop3 : pop32 s3 with ⟨nBuckets, s4⟩
                rw [hpop3] at h; dsimp only at h
                have henv_k := envSound_step hxs henv hn1 (le_of_lt hnk_lt)
                have htail_k : tailRecipSum xs k (xs.length + 1) * (certScale : ℝ) < (remBud : ℝ) := by
                  by_cases hkle : k ≤ xs.length
                  · have hblo_xk : bLo0 ≤ nthElem xs k :=
                      (envVal_sound henv (le_of_lt hnk_lt) hkle).2
                    exact verifyPackedBuckets_sound hxs
                      (fun n' env' mv' bud' sa sb hn' henv' hr =>
                        verifyPackedTail_sound hxs fuel hn' henv' hr)
                      (by omega) hkle bucketFuel16 nBuckets bLo0 s4 s'
                      henv_k hblo_xk h
                  · rw [tailRecipSum_eq_zero_of_le (by omega), zero_mul]
                    exact_mod_cast (by omega : 0 < remBud)
                rw [tailRecipSum_split_min xs (le_of_lt hnk_lt), add_mul]
                have hsub : (remBud : ℝ) = (budget : ℝ) - (pre : ℝ) :=
                  Nat.cast_sub (le_of_lt hpre_lt)
                rw [hsub] at htail_k
                linarith
              · rw [Bool.eq_false_iff.mpr hpre] at h; simp at h
          · rw [Bool.eq_false_iff.mpr hnk] at h; simp at h
        · rw [Bool.eq_false_iff.mpr ht2] at h; simp at h

theorem baseLinBound_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {nLo : ℕ} (hn1 : 1 ≤ nLo) :
    LinBoundSound xs nLo { a := 2, addC := 0, subD := 2 } := by
  refine ⟨by decide, fun n hnLo hnle => ?_⟩
  dsimp only
  have h := two_mul_le_nthElem_add_two hxs (le_trans hn1 hnLo) hnle
  omega

/-- Semantic soundness specification of a `TmplSpec` record. -/
def TmplSpecSound (t : TmplSpec) : Prop :=
  2 ≤ t.nStart ∧ 1 ≤ t.x0 ∧
  ∀ {xs : List ℕ}, IsSortedSumFreeList xs →
    (t.nStart ≤ xs.length → t.x0 ≤ nthElem xs t.nStart) →
    (2 < t.csz → LinBoundSound xs t.nStart { a := t.csz, addC := t.addC0, subD := t.subD0 }) →
    tailRecipSum xs t.nStart (xs.length + 1) * (certScale : ℝ) < (t.bud0 : ℝ)

theorem verifyPackedTemplate_sound {t : TmplSpec} {c : ChunkTree}
    (h : verifyPackedTemplate t c = true) : TmplSpecSound t := by
  unfold verifyPackedTemplate at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hnS : 2 ≤ t.nStart := Nat.ble_eq.mp h2.1
  have hx0 : 1 ≤ t.x0 := Nat.ble_eq.mp h2.2
  refine ⟨hnS, hx0, ?_⟩
  intro xs hxs hfloor hclique
  set baseL : LinBound := { a := 2, addC := 0, subD := 2 }
  set env : List LinBound :=
    if Nat.blt 2 t.csz then [baseL, { a := t.csz, addC := t.addC0, subD := t.subD0 }]
    else [baseL]
  have hm := h1.2
  dsimp only at hm
  match hvt : verifyPackedTail tailFuel8 t.nStart env t.x0 t.bud0 (initStream c) with
  | none => rw [hvt] at hm; simp at hm
  | some s' =>
    have henv : EnvSound xs t.nStart t.x0 env := by
      refine ⟨hx0, ?_, ?_⟩
      · intro n hn hnle
        have hx_le := hfloor (le_trans hn hnle)
        have hstep := nthElem_add_diff_le hxs (by omega : 1 ≤ t.nStart) hn hnle
        omega
      · intro L hL
        dsimp only [env] at hL
        split_ifs at hL with hcsz
        · rcases List.mem_cons.mp hL with rfl | hL2
          · exact baseLinBound_sound hxs (by omega)
          · rw [List.mem_singleton] at hL2
            rw [hL2]
            exact hclique (Nat.blt_eq.mp hcsz)
        · rw [List.mem_singleton] at hL
          rw [hL]
          exact baseLinBound_sound hxs (by omega)
    exact verifyPackedTail_sound hxs tailFuel8 (by omega) henv hvt

/-- Soundness of every leaf in a `TmplBTree`. -/
def BTreeSound : TmplBTree → Prop
  | .empty => True
  | .leaf t => TmplSpecSound t
  | .node l r => BTreeSound l ∧ BTreeSound r

theorem lookupTmpl_sound :
    ∀ {tree : TmplBTree} {idx : ℕ} {t : TmplSpec},
      BTreeSound tree → lookupTmpl tree idx = some t → TmplSpecSound t
  | .empty, _, _, _, h => by simp [lookupTmpl] at h
  | .leaf t', 0, _, hbt, h => by
    simp only [lookupTmpl, Option.some.injEq] at h
    rwa [← h]
  | .leaf _, _ + 1, _, _, h => by simp [lookupTmpl] at h
  | .node l r, idx, _, hbt, h => by
    unfold lookupTmpl at h
    split_ifs at h
    · exact lookupTmpl_sound hbt.1 h
    · exact lookupTmpl_sound hbt.2 h

private theorem splitEvenOdd_sound :
    ∀ {ts : List TmplSpec},
      AllTemplatesVerified ts →
      AllTemplatesVerified (splitEvenOdd ts).1 ∧ AllTemplatesVerified (splitEvenOdd ts).2
  | [] => fun _ => ⟨trivial, trivial⟩
  | [_] => fun h => ⟨h, trivial⟩
  | _ :: _ :: _ => fun ⟨ha, hb, hrest⟩ =>
    let ih := splitEvenOdd_sound hrest
    ⟨⟨ha, ih.1⟩, ⟨hb, ih.2⟩⟩

theorem buildTmplBTree_sound :
    ∀ (fuel : List Unit) {ts : List TmplSpec},
      AllTemplatesVerified ts → BTreeSound (buildTmplBTree fuel ts)
  | [], [], _ => trivial
  | _ :: _, [], _ => trivial
  | [], [_], ⟨⟨_, hc⟩, _⟩ => verifyPackedTemplate_sound hc
  | _ :: _, [_], ⟨⟨_, hc⟩, _⟩ => verifyPackedTemplate_sound hc
  | [], _ :: _ :: _, ⟨⟨_, hc⟩, _⟩ => verifyPackedTemplate_sound hc
  | _ :: fuel, _ :: _ :: _, h =>
    let hp := splitEvenOdd_sound h
    ⟨buildTmplBTree_sound fuel hp.1, buildTmplBTree_sound fuel hp.2⟩

theorem checkPackedLeafWitness_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {tmpls : TmplBTree} (hbt : BTreeSound tmpls)
    {recScaled kLen csz cspan xMin target : ℕ} {s s' : WordStream}
    (hpre : tailRecipSum xs 1 (min (if 1 ≤ kLen then kLen + 1 else 2) (xs.length + 1)) * (certScale : ℝ) ≤
      (recScaled : ℝ))
    (hxmin : (if 1 ≤ kLen then kLen + 1 else 2) ≤ xs.length →
      xMin ≤ nthElem xs (if 1 ≤ kLen then kLen + 1 else 2))
    (hclique : 1 ≤ kLen → 2 < csz →
      ∀ n, kLen + 1 ≤ n → n ≤ xs.length →
        csz * n + nthElem xs (kLen + 1) ≤ nthElem xs n + csz * kLen + cspan + 1)
    (h : checkPackedLeafWitness tmpls recScaled kLen csz cspan xMin target s = some s') :
    tailRecipSum xs 1 (xs.length + 1) * (certScale : ℝ) < (target : ℝ) := by
  unfold checkPackedLeafWitness at h
  by_cases hbad : (Nat.ble target recScaled || Nat.beq xMin 0) = true
  · rw [hbad] at h; simp at h
  · rw [Bool.eq_false_iff.mpr hbad] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hbad' : Nat.ble target recScaled = false ∧ Nat.beq xMin 0 = false :=
      Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hbad)
    have hrec_lt : recScaled < target := by
      have : ¬ target ≤ recScaled := by
        intro hle
        have hb : Nat.ble target recScaled = true := Nat.ble_eq.mpr hle
        rw [hb] at hbad'
        exact Bool.noConfusion hbad'.1
      omega
    have hxmin1 : 1 ≤ xMin := by
      have : xMin ≠ 0 := by
        intro heq
        have hb : Nat.beq xMin 0 = true := Nat.beq_eq.mpr heq
        rw [hb] at hbad'
        exact Bool.noConfusion hbad'.2
      omega
    set bud := target - recScaled
    set nStart := if Nat.ble 1 kLen then kLen + 1 else 2
    set effCsz := if Nat.ble 1 kLen && Nat.blt 2 csz then csz else 2
    set addC := if Nat.blt 2 effCsz then xMin else 0
    set subD := if Nat.blt 2 effCsz then effCsz * kLen + cspan + 1 else 0
    have hnStart_eq : nStart = (if 1 ≤ kLen then kLen + 1 else 2) := by
      dsimp only [nStart]
      by_cases hk : 1 ≤ kLen
      · have hkb : Nat.ble 1 kLen = true := Nat.ble_eq.mpr hk
        simp [hkb, hk]
      · have hkb : Nat.ble 1 kLen = false := Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using hk)
        simp [hkb, hk]
    have hnStart_ge2 : 2 ≤ nStart := by rw [hnStart_eq]; split_ifs <;> omega
    have heff_sound : 2 < effCsz →
        LinBoundSound xs nStart { a := effCsz, addC := addC, subD := subD } := by
      intro heff
      have heff_b : Nat.blt 2 effCsz = true := Nat.blt_eq.mpr heff
      have hk_csz : 1 ≤ kLen ∧ 2 < csz ∧ effCsz = csz := by
        dsimp only [effCsz] at heff ⊢
        by_cases hc : (Nat.ble 1 kLen && Nat.blt 2 csz) = true
        · rw [hc] at heff ⊢
          have hc' := Bool.and_eq_true_iff.mp hc
          exact ⟨Nat.ble_eq.mp hc'.1, Nat.blt_eq.mp hc'.2, rfl⟩
        · rw [Bool.eq_false_iff.mpr hc] at heff
          simp at heff
      rcases hk_csz with ⟨hk1, hcsz2, heff_eq⟩
      have hnS_k : nStart = kLen + 1 := by rw [hnStart_eq]; simp [hk1]
      refine ⟨by dsimp only; omega, fun n hn hnle => ?_⟩
      dsimp only [addC, subD]
      rw [heff_b]
      simp only [↓reduceIte]
      rw [heff_eq]
      rw [hnS_k] at hn
      have hxm : xMin ≤ nthElem xs (kLen + 1) := by
        have h1 := hxmin (by rw [← hnStart_eq, hnS_k]; exact le_trans hn hnle)
        rwa [← hnStart_eq, hnS_k] at h1
      have hcg := hclique hk1 hcsz2 n hn hnle
      omega
    rcases hpop0 : pop32 s with ⟨wKind, s1⟩
    rw [hpop0] at h; dsimp only at h
    have htail_bud : tailRecipSum xs nStart (xs.length + 1) * (certScale : ℝ) < (bud : ℝ) := by
      by_cases hwk0 : Nat.beq wKind 0 = true
      · rw [hwk0] at h
        simp only [↓reduceIte] at h
        set baseL : LinBound := { a := 2, addC := 0, subD := 2 }
        set env : List LinBound :=
          if Nat.blt 2 effCsz then [baseL, { a := effCsz, addC := addC, subD := subD }]
          else [baseL]
        have henv : EnvSound xs nStart xMin env := by
          refine ⟨hxmin1, ?_, ?_⟩
          · intro n hn hnle
            have hxm : xMin ≤ nthElem xs nStart := by
              rw [hnStart_eq]
              exact hxmin (by rw [← hnStart_eq]; exact le_trans hn hnle)
            have hstep := nthElem_add_diff_le hxs (by omega : 1 ≤ nStart) hn hnle
            omega
          · intro L hL
            dsimp only [env] at hL
            split_ifs at hL with heff_b
            · rcases List.mem_cons.mp hL with rfl | hL2
              · exact baseLinBound_sound hxs (by omega)
              · rw [List.mem_singleton] at hL2; rw [hL2]
                exact heff_sound (Nat.blt_eq.mp heff_b)
            · rw [List.mem_singleton] at hL; rw [hL]
              exact baseLinBound_sound hxs (by omega)
        exact verifyPackedBase_sound hxs henv h
      · rw [Bool.eq_false_iff.mpr hwk0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hwk1 : Nat.beq wKind 1 = true
        · rw [hwk1] at h
          simp only [↓reduceIte] at h
          rcases hpop1 : pop32 s1 with ⟨idx, s2⟩
          rw [hpop1] at h; dsimp only at h
          match hlk : lookupTmpl tmpls idx with
          | none => rw [hlk] at h; simp at h
          | some t =>
            rw [hlk] at h
            dsimp only at h
            by_cases hchk : (Nat.beq t.nStart nStart &&
                Nat.beq t.csz effCsz &&
                Nat.ble t.x0 xMin &&
                Nat.ble t.bud0 bud &&
                (Nat.ble effCsz 2 || Nat.ble (t.addC0 + subD) (addC + t.subD0))) = true
            · have hc1 := Bool.and_eq_true_iff.mp hchk
              have hc2 := Bool.and_eq_true_iff.mp hc1.1
              have hc3 := Bool.and_eq_true_iff.mp hc2.1
              have hc4 := Bool.and_eq_true_iff.mp hc3.1
              have htn : t.nStart = nStart := Nat.beq_eq.mp hc4.1
              have htc : t.csz = effCsz := Nat.beq_eq.mp hc4.2
              have htx : t.x0 ≤ xMin := Nat.ble_eq.mp hc3.2
              have htb : t.bud0 ≤ bud := Nat.ble_eq.mp hc2.2
              have htsub := hc1.2
              have ht_sound := lookupTmpl_sound hbt hlk
              have hres := ht_sound.2.2 hxs
                (fun htle => by
                  rw [htn, hnStart_eq] at htle ⊢
                  exact le_trans htx (hxmin htle))
                (fun htcsz => by
                  rw [htc] at htcsz
                  have heffL := heff_sound htcsz
                  have hnot_le2 : Nat.ble effCsz 2 = false :=
                    Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using htcsz)
                  rw [hnot_le2, Bool.false_or] at htsub
                  have hdom : t.addC0 + subD ≤ addC + t.subD0 := Nat.ble_eq.mp htsub
                  refine ⟨by rw [htc]; exact le_of_lt (lt_trans (by decide : 1 < 2) htcsz), fun n hn hnle => ?_⟩
                  rw [htn] at hn
                  have h1 : effCsz * n + addC ≤ nthElem xs n + subD := heffL.2 n hn hnle
                  change t.csz * n + t.addC0 ≤ nthElem xs n + t.subD0
                  rw [htc]
                  exact Nat.le_of_add_le_add_right (b := subD)
                    (by calc
                      effCsz * n + t.addC0 + subD = effCsz * n + (t.addC0 + subD) := by ring
                      _ ≤ effCsz * n + (addC + t.subD0) := Nat.add_le_add_left hdom _
                      _ = (effCsz * n + addC) + t.subD0 := by ring
                      _ ≤ (nthElem xs n + subD) + t.subD0 := Nat.add_le_add_right h1 _
                      _ = nthElem xs n + t.subD0 + subD := by ring))
              rw [htn] at hres
              exact lt_of_lt_of_le hres (by exact_mod_cast htb)
            · rw [Bool.eq_false_iff.mpr hchk] at h; simp at h
        · rw [Bool.eq_false_iff.mpr hwk1] at h; simp at h
    rw [tailRecipSum_split_min xs (by omega : 1 ≤ nStart), add_mul]
    rw [← hnStart_eq] at hpre
    have hsub : (bud : ℝ) = (target : ℝ) - (recScaled : ℝ) :=
      Nat.cast_sub (le_of_lt hrec_lt)
    rw [hsub] at htail_bud
    linarith

/-! ## Part 7: `MaskSound`, `decodePackedClique`, `verifyPackedNode`, and Top-Level Soundness -/

theorem bitIsSet_eq_true_iff {mask z : ℕ} :
    bitIsSet mask z = true ↔ mask.testBit z = true := by
  unfold bitIsSet Nat.testBit
  rw [Nat.beq_eq]
  change (mask >>> z) &&& 1 = 1 ↔ ((1 &&& (mask >>> z)) != 0) = true
  rw [Nat.and_comm 1 (mask >>> z), Nat.and_one_is_mod]
  have hlt : (mask >>> z) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases h : (mask >>> z) % 2 with _ | _ | k
  · simp
  · simp
  · omega

theorem allRangeInMask_sound {mask lo hi y : ℕ}
    (h : allRangeInMask mask lo hi = true) (hlo : lo ≤ y) (hhi : y < hi) :
    mask.testBit y = true := by
  unfold allRangeInMask at h
  have hnot : Nat.ble hi lo = false :=
    Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using (by omega : ¬ hi ≤ lo))
  rw [hnot] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at h
  set len := hi - lo
  set ones := Nat.shiftLeft 1 len - 1
  have hones : ones = 2 ^ len - 1 := by
    change 1 <<< len - 1 = 2 ^ len - 1
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hbit_ones : ones.testBit (y - lo) = true := by
    rw [hones, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega
  have hand : (Nat.land (Nat.shiftRight mask lo) ones).testBit (y - lo) = true := by
    rw [h]; exact hbit_ones
  change (((mask >>> lo) &&& ones).testBit (y - lo)) = true at hand
  rw [Nat.testBit_and, Bool.and_eq_true_iff] at hand
  have hsh := hand.1
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hlo] at hsh
  exact hsh

/-- Bitmask invariant: `kLen ≤ xs.length` and every set bit `z > 0` in `sumMask` is a
non-empty subset sum of `xs.take kLen`. -/
def MaskSound (xs : List ℕ) (kLen sumMask : ℕ) : Prop :=
  kLen ≤ xs.length ∧
  ∀ z, sumMask.testBit z = true → z = 0 ∨ NonemptyPrefixSum (xs.take kLen) z

private theorem mem_take_mono {xs : List ℕ} {a b u : ℕ} (hab : a ≤ b) (hu : u ∈ xs.take a) :
    u ∈ xs.take b := by
  rw [List.mem_iff_getElem] at hu ⊢
  rcases hu with ⟨i, hi, rfl⟩
  rw [List.length_take] at hi
  refine ⟨i, by rw [List.length_take]; omega, ?_⟩
  rw [List.getElem_take, List.getElem_take]

theorem maskSound_zero (xs : List ℕ) : MaskSound xs 0 1 := by
  refine ⟨Nat.zero_le _, fun z hz => ?_⟩
  cases z with
  | zero => exact Or.inl rfl
  | succ z =>
    have hlt : 1 < 2 ^ (z + 1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.testBit_lt_two_pow hlt] at hz
    simp at hz

theorem maskSound_step {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {kLen sumMask : ℕ} (hm : MaskSound xs kLen sumMask) (hk1 : kLen + 1 ≤ xs.length) :
    MaskSound xs (kLen + 1)
      (Nat.lor sumMask (Nat.shiftLeft sumMask (nthElem xs (kLen + 1)))) := by
  set xChild := nthElem xs (kLen + 1)
  refine ⟨hk1, fun z hz => ?_⟩
  change (sumMask ||| (sumMask <<< xChild)).testBit z = true at hz
  rw [Nat.testBit_or, Bool.or_eq_true] at hz
  have hx_mem_take : xChild ∈ xs.take (kLen + 1) := by
    dsimp only [xChild]
    rw [nthElem_eq_getElem (by omega) hk1]
    simp only [Nat.add_sub_cancel]
    have hget : xs[kLen]'(by omega) =
        (xs.take (kLen + 1))[kLen]'(by rw [List.length_take]; omega) :=
      List.getElem_take.symm
    rw [hget]
    exact List.getElem_mem _
  rcases hz with hz1 | hz2
  · rcases hm.2 z hz1 with rfl | ⟨S, hS, hne, hsum⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨S, fun u hu => mem_take_mono (by omega) (hS u hu), hne, hsum⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq] at hz2
    rcases hm.2 (z - xChild) hz2.2 with h0 | ⟨S, hS, hne, hsum⟩
    · have hzx : z = xChild := by omega
      rw [hzx]
      exact Or.inr ⟨{xChild},
        fun u hu => by rw [Finset.mem_singleton] at hu; rwa [hu],
        Finset.singleton_nonempty xChild,
        by simp⟩
    · have hxnot : xChild ∉ S := by
        intro hxS
        cases kLen with
        | zero =>
          have := hS xChild hxS
          simp at this
        | succ k' =>
          have hle := mem_take_le_nthElem hxs (by omega) (hS xChild hxS)
          have hlt := nthElem_strictMono hxs (by omega : 1 ≤ k' + 1) (by omega) hk1
          dsimp only [xChild] at hle
          omega
      refine Or.inr ⟨insert xChild S, ?_, Finset.insert_nonempty xChild S, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hx_mem_take
        · exact mem_take_mono (by omega) (hS u huS)
      · rw [Finset.sum_insert hxnot, id_eq, hsum]
        omega

theorem maskSound_not_nthElem {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {kLen sumMask : ℕ} (hm : MaskSound xs kLen sumMask)
    (hk1 : 1 ≤ kLen) (hkle : kLen + 1 ≤ xs.length) :
    sumMask.testBit (nthElem xs (kLen + 1)) ≠ true := by
  intro hbit
  have hpos := nthElem_pos hxs (by omega : 1 ≤ kLen + 1) hkle
  rcases hm.2 (nthElem xs (kLen + 1)) hbit with h0 | hsum
  · omega
  · have hgt : nthElem xs kLen < nthElem xs (kLen + 1) :=
      nthElem_strictMono hxs hk1 (by omega) hkle
    exact gap_not_mem_of_nonemptyPrefixSum hxs hk1 (by omega) hgt hsum
      (nthElem_mem (by omega) hkle)

private theorem allDiffsInMask_sound {xs : List ℕ} {kLen sumMask d : ℕ}
    (hm : MaskSound xs kLen sumMask) :
    ∀ {seen : List ℕ},
      allDiffsInMask sumMask d seen = true →
      ∀ x ∈ seen, x < d ∧ NonemptyPrefixSum (xs.take kLen) (d - x)
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    unfold allDiffsInMask at h
    by_cases hc : (Nat.blt y d && bitIsSet sumMask (d - y)) = true
    · rw [hc] at h
      simp only [↓reduceIte] at h
      have hc' := Bool.and_eq_true_iff.mp hc
      have hyd : y < d := Nat.blt_eq.mp hc'.1
      have hbit : sumMask.testBit (d - y) = true := bitIsSet_eq_true_iff.mp hc'.2
      rcases List.mem_cons.mp hx with rfl | hxy
      · rcases hm.2 (d - x) hbit with h0 | hnp
        · omega
        · exact ⟨hyd, hnp⟩
      · exact allDiffsInMask_sound hm h x hxy
    · rw [Bool.eq_false_iff.mpr hc] at h; simp at h

private theorem decodeCliqueRest_sound {xs : List ℕ} {kLen sumMask : ℕ}
    (hm : MaskSound xs kLen sumMask) :
    ∀ (fuel : List Unit) (rem prevMax : ℕ) (seen : List ℕ) (s : WordStream)
      {csz cspan : ℕ} {s' : WordStream},
      seen.Nodup →
      (∀ x ∈ seen, x ≤ prevMax) →
      (∀ x ∈ seen, ∀ y ∈ seen, x < y → NonemptyPrefixSum (xs.take kLen) (y - x)) →
      decodeCliqueRest fuel sumMask rem prevMax seen s = some (csz, cspan, s') →
      ∃ D : Finset ℕ, D.card = csz ∧
        (∀ d ∈ D, d ≤ cspan) ∧
        (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → NonemptyPrefixSum (xs.take kLen) (d₂ - d₁))
  | [], rem, prevMax, seen, s, csz, cspan, s', hnd, hmax, hdiff, h => by
    unfold decodeCliqueRest at h
    by_cases hr0 : Nat.beq rem 0 = true
    · rw [hr0] at h
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨seen.toFinset, List.toFinset_card_of_nodup hnd, ?_, ?_⟩
      · intro d hd; exact hmax d (List.mem_toFinset.mp hd)
      · intro d₁ hd₁ d₂ hd₂ hlt
        exact hdiff d₁ (List.mem_toFinset.mp hd₁) d₂ (List.mem_toFinset.mp hd₂) hlt
    · rw [Bool.eq_false_iff.mpr hr0] at h; simp at h
  | _ :: more, rem, prevMax, seen, s, csz, cspan, s', hnd, hmax, hdiff, h => by
    unfold decodeCliqueRest at h
    by_cases hr0 : Nat.beq rem 0 = true
    · rw [hr0] at h
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨seen.toFinset, List.toFinset_card_of_nodup hnd, ?_, ?_⟩
      · intro d hd; exact hmax d (List.mem_toFinset.mp hd)
      · intro d₁ hd₁ d₂ hd₂ hlt
        exact hdiff d₁ (List.mem_toFinset.mp hd₁) d₂ (List.mem_toFinset.mp hd₂) hlt
    · rw [Bool.eq_false_iff.mpr hr0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases hpop0 : pop32 s with ⟨d, s1⟩
      rw [hpop0] at h; dsimp only at h
      by_cases hc : (Nat.blt prevMax d && allDiffsInMask sumMask d seen) = true
      · rw [hc] at h
        simp only [↓reduceIte] at h
        have hc' := Bool.and_eq_true_iff.mp hc
        have hpd : prevMax < d := Nat.blt_eq.mp hc'.1
        have had := allDiffsInMask_sound hm hc'.2
        have hd_not : d ∉ seen := fun hmem => by have := hmax d hmem; omega
        refine decodeCliqueRest_sound hm more (rem - 1) d (d :: seen) s1
          (List.nodup_cons.mpr ⟨hd_not, hnd⟩) ?_ ?_ h
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxs'
          · exact le_rfl
          · exact le_trans (hmax x hxs') (le_of_lt hpd)
        · intro x hx y hy hxy
          rcases List.mem_cons.mp hx with rfl | hxs'
          · rcases List.mem_cons.mp hy with rfl | hys'
            · omega
            · have := hmax y hys'; omega
          · rcases List.mem_cons.mp hy with rfl | hys'
            · exact (had x hxs').2
            · exact hdiff x hxs' y hys' hxy
      · rw [Bool.eq_false_iff.mpr hc] at h; simp at h

theorem decodePackedClique_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {kLen sumMask csz cspan : ℕ} {s s' : WordStream}
    (hm : MaskSound xs kLen sumMask)
    (h : decodePackedClique kLen sumMask s = some (csz, cspan, s')) :
    1 ≤ kLen → 2 < csz →
      ∀ n, kLen + 1 ≤ n → n ≤ xs.length →
        csz * n + nthElem xs (kLen + 1) ≤ nthElem xs n + csz * kLen + cspan + 1 := by
  unfold decodePackedClique at h
  rcases hpop0 : pop32 s with ⟨cLen, s1⟩
  rw [hpop0] at h; dsimp only at h
  by_cases hc0 : Nat.beq cLen 0 = true
  · rw [hc0] at h
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    intro _ h2; omega
  · rw [Bool.eq_false_iff.mpr hc0] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hk1_b : Nat.ble 1 kLen = true
    · rw [hk1_b] at h
      simp only [↓reduceIte] at h
      rcases hpop1 : pop32 s1 with ⟨d0, s2⟩
      rw [hpop1] at h; dsimp only at h
      by_cases hd0 : Nat.beq d0 0 = true
      · rw [hd0] at h
        simp only [↓reduceIte] at h
        obtain ⟨D, hcard, hspan, hdiff⟩ := decodeCliqueRest_sound hm cliqueFuel128 (cLen - 1) 0 [0] s2
          (List.nodup_singleton 0)
          (fun x hx => by rw [List.mem_singleton] at hx; omega)
          (fun x hx y hy hlt => by rw [List.mem_singleton] at hx hy; omega)
          h
        intro hk1 _ n hkn hnle
        rw [← hcard]
        exact clique_growth_bound hxs hk1 hkn hnle hspan hdiff
      · rw [Bool.eq_false_iff.mpr hd0] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hk1_b] at h; simp at h

theorem verifyPackedChildren_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {target : ℕ}
    {recVerify : ℕ → ℕ → ℕ → ℕ → WordStream → Option WordStream}
    (hrec : ∀ (k' mask' rec' xS' : ℕ) (sa sb : WordStream),
      MaskSound xs k' mask' →
      tailRecipSum xs 1 (k' + 1) * (certScale : ℝ) ≤ (rec' : ℝ) →
      (k' + 1 ≤ xs.length → xS' ≤ nthElem xs (k' + 1)) →
      recVerify k' mask' rec' xS' sa = some sb →
      tailRecipSum xs 1 (xs.length + 1) * (certScale : ℝ) < (target : ℝ))
    {kLen sumMask recScaled xCut : ℕ}
    (hm : MaskSound xs kLen sumMask)
    (hkle : kLen + 1 ≤ xs.length)
    (hpre : tailRecipSum xs 1 (kLen + 1) * (certScale : ℝ) ≤ (recScaled : ℝ))
    (hxcut : nthElem xs (kLen + 1) < xCut) :
    ∀ (fuel : List Unit) (rem xCur : ℕ) (s s' : WordStream),
      1 ≤ xCur →
      xCur ≤ nthElem xs (kLen + 1) →
      verifyPackedChildren recVerify kLen sumMask recScaled xCut fuel rem xCur s = some s' →
      tailRecipSum xs 1 (xs.length + 1) * (certScale : ℝ) < (target : ℝ)
  | [], rem, xCur, s, s', _, hxcur, h => by
    unfold verifyPackedChildren at h
    by_cases hr0 : Nat.beq rem 0 = true
    · rw [hr0] at h; simp only [↓reduceIte] at h
      by_cases hcov : (Nat.ble xCut xCur || (Nat.ble 1 kLen && allRangeInMask sumMask xCur xCut)) = true
      · rw [Bool.or_eq_true] at hcov
        rcases hcov with hle_b | hand_b
        · have := Nat.ble_eq.mp hle_b; omega
        · have hand := Bool.and_eq_true_iff.mp hand_b
          have hbit := allRangeInMask_sound hand.2 hxcur hxcut
          exact False.elim (maskSound_not_nthElem hxs hm (Nat.ble_eq.mp hand.1) hkle hbit)
      · rw [Bool.eq_false_iff.mpr hcov] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hr0] at h; simp at h
  | _ :: more, rem, xCur, s, s', _, hxcur, h => by
    unfold verifyPackedChildren at h
    by_cases hr0 : Nat.beq rem 0 = true
    · rw [hr0] at h; simp only [↓reduceIte] at h
      by_cases hcov : (Nat.ble xCut xCur || (Nat.ble 1 kLen && allRangeInMask sumMask xCur xCut)) = true
      · rw [Bool.or_eq_true] at hcov
        rcases hcov with hle_b | hand_b
        · have := Nat.ble_eq.mp hle_b; omega
        · have hand := Bool.and_eq_true_iff.mp hand_b
          have hbit := allRangeInMask_sound hand.2 hxcur hxcut
          exact False.elim (maskSound_not_nthElem hxs hm (Nat.ble_eq.mp hand.1) hkle hbit)
      · rw [Bool.eq_false_iff.mpr hcov] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hr0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases hpop0 : pop32 s with ⟨xChild, s1⟩
      rw [hpop0] at h; dsimp only at h
      by_cases hchk : (Nat.ble xCur xChild &&
          Nat.blt xChild xCut &&
          (Nat.beq xCur xChild || (Nat.ble 1 kLen && allRangeInMask sumMask xCur xChild))) = true
      · rw [hchk] at h
        simp only [↓reduceIte] at h
        have hc1 := Bool.and_eq_true_iff.mp hchk
        have hc2 := Bool.and_eq_true_iff.mp hc1.1
        have hcur_ch : xCur ≤ xChild := Nat.ble_eq.mp hc2.1
        have hgap := hc1.2
        set nextMask := Nat.lor sumMask (Nat.shiftLeft sumMask xChild)
        set nextRec := recScaled + recipUpper xChild
        match hch : recVerify (kLen + 1) nextMask nextRec (xChild + 1) s1 with
        | none => rw [hch] at h; simp at h
        | some sAfterChild =>
          rw [hch] at h
          dsimp only at h
          rcases lt_trichotomy (nthElem xs (kLen + 1)) xChild with hlt | heq | hgt
          · rw [Bool.or_eq_true] at hgap
            rcases hgap with heq_b | hand_b
            · have := Nat.beq_eq.mp heq_b; omega
            · have hand := Bool.and_eq_true_iff.mp hand_b
              have hbit := allRangeInMask_sound hand.2 hxcur hlt
              exact False.elim (maskSound_not_nthElem hxs hm (Nat.ble_eq.mp hand.1) hkle hbit)
          · -- nthElem xs (kLen + 1) = xChild
            have hm_next : MaskSound xs (kLen + 1) nextMask := by
              dsimp only [nextMask]; rw [← heq]
              exact maskSound_step hxs hm hkle
            have hrec_next : tailRecipSum xs 1 (kLen + 1 + 1) * (certScale : ℝ) ≤ (nextRec : ℝ) := by
              have hsplit : tailRecipSum xs 1 (kLen + 1 + 1) =
                  tailRecipSum xs 1 (kLen + 1) + (1 : ℝ) / (nthElem xs (kLen + 1) : ℝ) := by
                rw [tailRecipSum_split (xs := xs) (by omega : 1 ≤ kLen + 1) (by omega : kLen + 1 ≤ kLen + 1 + 1)]
                congr 1
                unfold tailRecipSum
                rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
              have hterm : (1 : ℝ) / (nthElem xs (kLen + 1) : ℝ) * (certScale : ℝ) ≤
                  (recipUpper xChild : ℝ) := by
                rw [heq]
                exact one_div_le_recipUpper_div_certScale (by omega : 0 < xChild) le_rfl
              rw [hsplit, add_mul]
              dsimp only [nextRec]
              push_cast
              linarith
            have hxS_next : kLen + 1 + 1 ≤ xs.length → xChild + 1 ≤ nthElem xs (kLen + 1 + 1) := by
              intro hk2
              rw [← heq]
              exact nthElem_strictMono hxs (by omega : 1 ≤ kLen + 1) (by omega) hk2
            exact hrec (kLen + 1) nextMask nextRec (xChild + 1) s1 sAfterChild
              hm_next hrec_next hxS_next hch
          · exact verifyPackedChildren_sound hxs hrec hm hkle hpre hxcut
              more (rem - 1) (xChild + 1) sAfterChild s' (by omega) (by omega) h
      · rw [Bool.eq_false_iff.mpr hchk] at h; simp at h

theorem verifyPackedNode_sound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {tmpls : TmplBTree} (hbt : BTreeSound tmpls) {target : ℕ} :
    ∀ (fuel : List Unit) {kLen sumMask recScaled xStart : ℕ} {s s' : WordStream},
      MaskSound xs kLen sumMask →
      tailRecipSum xs 1 (kLen + 1) * (certScale : ℝ) ≤ (recScaled : ℝ) →
      (kLen + 1 ≤ xs.length → xStart ≤ nthElem xs (kLen + 1)) →
      verifyPackedNode tmpls target fuel kLen sumMask recScaled xStart s = some s' →
      tailRecipSum xs 1 (xs.length + 1) * (certScale : ℝ) < (target : ℝ)
  | [], _, _, _, _, _, _, _, _, _, h => by simp [verifyPackedNode] at h
  | _ :: fuel, kLen, sumMask, recScaled, xStart, s, s', hm, hpre, hxstart, h => by
    unfold verifyPackedNode at h
    rcases hpop0 : pop32 s with ⟨nodeTag, s1⟩
    rw [hpop0] at h; dsimp only at h
    by_cases hnt0 : Nat.beq nodeTag 0 = true
    · rw [hnt0] at h
      simp only [↓reduceIte] at h
      rcases hpop1 : pop32 s1 with ⟨nf, s2⟩
      rw [hpop1] at h; dsimp only at h
      by_cases hchk : (Nat.ble 1 kLen &&
          Nat.ble 1 xStart &&
          Nat.blt recScaled target &&
          Nat.ble xStart nf &&
          allRangeInMask sumMask xStart nf) = true
      · rw [hchk] at h
        simp only [↓reduceIte] at h
        have hc1 := Bool.and_eq_true_iff.mp hchk
        have hc2 := Bool.and_eq_true_iff.mp hc1.1
        have hc3 := Bool.and_eq_true_iff.mp hc2.1
        have hc4 := Bool.and_eq_true_iff.mp hc3.1
        have hk1 : 1 ≤ kLen := Nat.ble_eq.mp hc4.1
        have hrec_lt : recScaled < target := Nat.blt_eq.mp hc3.2
        have hall : allRangeInMask sumMask xStart nf = true := hc1.2
        match hcl : decodePackedClique kLen sumMask s2 with
        | none => rw [hcl] at h; simp at h
        | some (csz, cspan, s3) =>
          rw [hcl] at h
          dsimp only at h
          have hcl_sound := decodePackedClique_sound hxs hm hcl
          have hpre_min :
              tailRecipSum xs 1 (min (if 1 ≤ kLen then kLen + 1 else 2) (xs.length + 1)) * (certScale : ℝ) ≤
                (recScaled : ℝ) := by
            simp only [hk1, ↓reduceIte]
            have hle : min (kLen + 1) (xs.length + 1) ≤ kLen + 1 := min_le_left _ _
            exact le_trans
              (mul_le_mul_of_nonneg_right (tailRecipSum_mono_right hle)
                (by unfold certScale; norm_num))
              hpre
          have hnf_le : (if 1 ≤ kLen then kLen + 1 else 2) ≤ xs.length →
              nf ≤ nthElem xs (if 1 ≤ kLen then kLen + 1 else 2) := by
            simp only [hk1, ↓reduceIte]
            intro hkle
            by_contra hlt
            have hbit := allRangeInMask_sound hall (hxstart hkle) (by omega)
            exact maskSound_not_nthElem hxs hm hk1 hkle hbit
          exact checkPackedLeafWitness_sound hxs hbt hpre_min hnf_le hcl_sound h
      · rw [Bool.eq_false_iff.mpr hchk] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hnt0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hnt1 : Nat.beq nodeTag 1 = true
      · rw [hnt1] at h
        simp only [↓reduceIte] at h
        rcases hpop1 : pop32 s1 with ⟨xCut, s2⟩
        rw [hpop1] at h; dsimp only at h
        by_cases hchk : (Nat.ble 1 xStart &&
            Nat.blt recScaled target &&
            Nat.ble xStart xCut) = true
        · rw [hchk] at h
          simp only [↓reduceIte] at h
          have hc1 := Bool.and_eq_true_iff.mp hchk
          have hc2 := Bool.and_eq_true_iff.mp hc1.1
          have hx1 : 1 ≤ xStart := Nat.ble_eq.mp hc2.1
          have hrec_lt : recScaled < target := Nat.blt_eq.mp hc2.2
          have hxcut_ge : xStart ≤ xCut := Nat.ble_eq.mp hc1.2
          match hcl : decodePackedClique kLen sumMask s2 with
          | none => rw [hcl] at h; simp at h
          | some (csz, cspan, s3) =>
            rw [hcl] at h
            dsimp only at h
            set tailOpt : Option WordStream :=
              if Nat.ble 1 kLen then
                checkPackedLeafWitness tmpls recScaled kLen csz cspan xCut target s3
              else
                checkPackedLeafWitness tmpls (recipUpper xCut) 0 2 0 (xCut + 1) target s3
            match htail : tailOpt with
            | none => simp at h
            | some s4 =>
              dsimp only at h
              rcases hpop4 : pop32 s4 with ⟨nChildren, s5⟩
              rw [hpop4] at h; dsimp only at h
              by_cases hkle : kLen + 1 ≤ xs.length
              · by_cases hge_cut : xCut ≤ nthElem xs (kLen + 1)
                · -- Covered by tailOpt witness
                  dsimp only [tailOpt] at htail
                  by_cases hk1 : 1 ≤ kLen
                  · have hk1_b : Nat.ble 1 kLen = true := Nat.ble_eq.mpr hk1
                    rw [hk1_b] at htail
                    simp only [↓reduceIte] at htail
                    have hpre_min :
                        tailRecipSum xs 1 (min (if 1 ≤ kLen then kLen + 1 else 2) (xs.length + 1)) *
                            (certScale : ℝ) ≤ (recScaled : ℝ) := by
                      simp only [hk1, ↓reduceIte]
                      rw [min_eq_left (by omega)]
                      exact hpre
                    have hxmin_cut : (if 1 ≤ kLen then kLen + 1 else 2) ≤ xs.length →
                        xCut ≤ nthElem xs (if 1 ≤ kLen then kLen + 1 else 2) := by
                      simp only [hk1, ↓reduceIte]; intro _; exact hge_cut
                    exact checkPackedLeafWitness_sound hxs hbt hpre_min hxmin_cut
                      (decodePackedClique_sound hxs hm hcl) htail
                  · have hk0 : kLen = 0 := by omega
                    have hk1_b : Nat.ble 1 kLen = false :=
                      Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using hk1)
                    rw [hk1_b] at htail
                    simp only [Bool.false_eq_true, ↓reduceIte] at htail
                    rw [hk0] at hkle hge_cut
                    have hpre0 :
                        tailRecipSum xs 1 (min (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) (xs.length + 1)) *
                            (certScale : ℝ) ≤ (recipUpper xCut : ℝ) := by
                      have hmin2 : min (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) (xs.length + 1) = 2 := by
                        simp; omega
                      rw [hmin2]
                      have h12 : tailRecipSum xs 1 2 = (1 : ℝ) / (nthElem xs 1 : ℝ) := by
                        rw [tailRecipSum_succ_left (by omega : 1 < 2),
                            tailRecipSum_eq_zero_of_le le_rfl, add_zero]
                      rw [h12]
                      exact one_div_le_recipUpper_div_certScale (by omega : 0 < xCut) hge_cut
                    have hxmin0 : (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) ≤ xs.length →
                        xCut + 1 ≤ nthElem xs (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) := by
                      have hcond2 : (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) = 2 := by decide
                      rw [hcond2]
                      intro h2le
                      simp only [Nat.zero_add] at hge_cut
                      have hlt12 := nthElem_strictMono hxs le_rfl (by omega : 1 < 2) h2le
                      omega
                    exact checkPackedLeafWitness_sound hxs hbt hpre0 hxmin0
                      (fun h10 => by omega) htail
                · -- nthElem xs (kLen + 1) < xCut: covered by verifyPackedChildren
                  exact verifyPackedChildren_sound hxs
                    (fun k' mask' rec' xS' sa sb hm' hpre' hxS' hr =>
                      verifyPackedNode_sound hxs hbt fuel hm' hpre' hxS' hr)
                    hm hkle hpre (by omega) childFuel256 nChildren xStart s5 s'
                    hx1 (hxstart hkle) h
              · -- xs.length = kLen
                have hlen_eq : xs.length = kLen := by have := hm.1; omega
                rw [hlen_eq]
                exact lt_of_le_of_lt hpre (by exact_mod_cast hrec_lt)
        · rw [Bool.eq_false_iff.mpr hchk] at h; simp at h
      · rw [Bool.eq_false_iff.mpr hnt1] at h; simp at h

/-- **Main Tree Verifier Soundness Theorem**:
If `AllTemplatesVerified tmpls` and `verifyPackedSumFreeTree tmpls target xStart packedTree = true`,
then every finite positive sum-free set `F : Finset ℕ` with `∀ x ∈ F, xStart ≤ x` satisfies
`finsetReciprocalSum F < (target : ℝ) / (certScale : ℝ)`. -/
theorem finsetReciprocalSum_lt_of_verifyPackedSumFreeTree
    {tmpls : List TmplSpec} {target xStart : ℕ} {packedTree : ChunkTree}
    (htmpls : AllTemplatesVerified tmpls)
    (htree : verifyPackedSumFreeTree tmpls target xStart packedTree = true)
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F) (hmin : ∀ x ∈ F, xStart ≤ x) :
    finsetReciprocalSum F < (target : ℝ) / (certScale : ℝ) := by
  rw [finsetReciprocalSum_eq_tailRecipSum F]
  set xs := F.sort (· ≤ ·)
  have hxs : IsSortedSumFreeList xs := finset_sort_isSortedSumFreeList hF
  unfold verifyPackedSumFreeTree at htree
  dsimp only at htree
  set btree := buildTmplBTree treeFuel16 tmpls
  have hbt : BTreeSound btree := buildTmplBTree_sound treeFuel16 htmpls
  match hv : verifyPackedNode btree target treeFuel16 0 1 0 xStart (initStream packedTree) with
  | none => rw [hv] at htree; simp at htree
  | some s' =>
    have hpre0 : tailRecipSum xs 1 (0 + 1) * (certScale : ℝ) ≤ ((0 : ℕ) : ℝ) := by
      rw [tailRecipSum_eq_zero_of_le le_rfl, zero_mul]
      simp
    have hxS0 : 0 + 1 ≤ xs.length → xStart ≤ nthElem xs (0 + 1) := by
      intro h1le
      have hmem : nthElem xs 1 ∈ xs := nthElem_mem le_rfl h1le
      exact hmin _ ((Finset.mem_sort (· ≤ ·)).mp hmem)
    have hlt := verifyPackedNode_sound hxs hbt treeFuel16 (maskSound_zero xs) hpre0 hxS0 hv
    exact (lt_div_iff₀ (show (0 : ℝ) < certScale by unfold certScale; norm_num)).mpr hlt

/-- Soundness of a sharded root-children slice `[xLo, xHi)` (`verifyRootSlice`). -/
theorem finsetReciprocalSum_lt_of_verifyRootSlice
    {tmpls : List TmplSpec} {target nChildren xLo xHi : ℕ} {packedSlice : ChunkTree}
    (htmpls : AllTemplatesVerified tmpls)
    (hx1 : 1 ≤ xLo)
    (hslice : verifyRootSlice tmpls target nChildren xLo xHi packedSlice = true)
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F)
    (hne : F.Nonempty)
    (hlo : xLo ≤ F.min' hne) (hhi : F.min' hne < xHi) :
    finsetReciprocalSum F < (target : ℝ) / (certScale : ℝ) := by
  rw [finsetReciprocalSum_eq_tailRecipSum F]
  set xs := F.sort (· ≤ ·)
  have hxs : IsSortedSumFreeList xs := finset_sort_isSortedSumFreeList hF
  have h1le : 1 ≤ xs.length := by
    dsimp only [xs]; rw [Finset.length_sort]; exact Finset.Nonempty.card_pos hne
  have hfirst_eq : nthElem xs 1 = F.min' hne := by
    apply le_antisymm
    · by_contra hgt
      have hmem : F.min' hne ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem F hne)
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, heq⟩
      cases i with
      | zero =>
        rw [nthElem_eq_getElem le_rfl h1le] at hgt
        have h0 : xs[1 - 1]'(by omega) = xs[0]'(by omega) := rfl
        rw [h0, heq] at hgt
        omega
      | succ i' =>
        have hlt := nthElem_strictMono hxs le_rfl (by omega : 1 < i' + 2) (by omega)
        have h2 : nthElem xs (i' + 2) = xs[i' + 1]'(by omega) := by
          rw [nthElem_eq_getElem (by omega) (by omega)]
          rfl
        rw [h2, heq] at hlt
        omega
    · exact F.min'_le _ ((Finset.mem_sort (· ≤ ·)).mp (nthElem_mem le_rfl h1le))
  unfold verifyRootSlice at hslice
  dsimp only at hslice
  set btree := buildTmplBTree treeFuel16 tmpls
  have hbt : BTreeSound btree := buildTmplBTree_sound treeFuel16 htmpls
  match hv : verifyPackedChildren (verifyPackedNode btree target treeFuel16) 0 1 0 xHi
      childFuel256 nChildren xLo (initStream packedSlice) with
  | none => rw [hv] at hslice; simp at hslice
  | some s' =>
    have hpre0 : tailRecipSum xs 1 (0 + 1) * (certScale : ℝ) ≤ ((0 : ℕ) : ℝ) := by
      rw [tailRecipSum_eq_zero_of_le le_rfl, zero_mul]; simp
    have hlt := verifyPackedChildren_sound hxs
      (fun k' mask' rec' xS' sa sb hm' hpre' hxS' hr =>
        verifyPackedNode_sound hxs hbt treeFuel16 hm' hpre' hxS' hr)
      (maskSound_zero xs) h1le hpre0 (by rw [hfirst_eq]; exact hhi)
      childFuel256 nChildren xLo (initStream packedSlice) s'
      hx1 (by rw [hfirst_eq]; exact hlo) hv
    exact (lt_div_iff₀ (show (0 : ℝ) < certScale by unfold certScale; norm_num)).mpr hlt

/-- Soundness of a sharded root tail-cutoff witness (`xCut ≤ F.min'`, `verifyRootTail`). -/
theorem finsetReciprocalSum_lt_of_verifyRootTail
    {tmpls : List TmplSpec} {target xStart xCut : ℕ} {packedTailW : ChunkTree}
    (htmpls : AllTemplatesVerified tmpls)
    (htail : verifyRootTail tmpls target xStart xCut packedTailW = true)
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F)
    (hne : F.Nonempty)
    (hcut : xCut ≤ F.min' hne) :
    finsetReciprocalSum F < (target : ℝ) / (certScale : ℝ) := by
  rw [finsetReciprocalSum_eq_tailRecipSum F]
  set xs := F.sort (· ≤ ·)
  have hxs : IsSortedSumFreeList xs := finset_sort_isSortedSumFreeList hF
  have h1le : 1 ≤ xs.length := by
    dsimp only [xs]; rw [Finset.length_sort]; exact Finset.Nonempty.card_pos hne
  have hcut_x1 : xCut ≤ nthElem xs 1 :=
    le_trans hcut (F.min'_le _ ((Finset.mem_sort (· ≤ ·)).mp (nthElem_mem le_rfl h1le)))
  unfold verifyRootTail at htail
  have hc1 := Bool.and_eq_true_iff.mp htail
  have hc2 := Bool.and_eq_true_iff.mp hc1.1
  have hx1 : 1 ≤ xStart := Nat.ble_eq.mp hc2.1
  have hxcut_ge : xStart ≤ xCut := Nat.ble_eq.mp hc2.2
  have hm := hc1.2
  dsimp only at hm
  set btree := buildTmplBTree treeFuel16 tmpls
  have hbt : BTreeSound btree := buildTmplBTree_sound treeFuel16 htmpls
  match hv : checkPackedLeafWitness btree (recipUpper xCut) 0 2 0 (xCut + 1) target
      (initStream packedTailW) with
  | none => rw [hv] at hm; simp at hm
  | some s' =>
    have hpre0 :
        tailRecipSum xs 1 (min (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) (xs.length + 1)) *
            (certScale : ℝ) ≤ (recipUpper xCut : ℝ) := by
      have hmin2 : min (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) (xs.length + 1) = 2 := by
        simp; omega
      rw [hmin2]
      have h12 : tailRecipSum xs 1 2 = (1 : ℝ) / (nthElem xs 1 : ℝ) := by
        rw [tailRecipSum_succ_left (by omega : 1 < 2),
            tailRecipSum_eq_zero_of_le le_rfl, add_zero]
      rw [h12]
      exact one_div_le_recipUpper_div_certScale (by omega : 0 < xCut) hcut_x1
    have hxmin0 : (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) ≤ xs.length →
        xCut + 1 ≤ nthElem xs (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) := by
      have hcond2 : (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) = 2 := by decide
      rw [hcond2]
      intro h2le
      have hlt12 := nthElem_strictMono hxs le_rfl (by omega : 1 < 2) h2le
      omega
    have hlt := checkPackedLeafWitness_sound hxs hbt hpre0 hxmin0 (fun h10 => by omega) hv
    exact (lt_div_iff₀ (show (0 : ℝ) < certScale by unfold certScale; norm_num)).mpr hlt

end TruthMines.SumFreeSequenceReciprocalSum
