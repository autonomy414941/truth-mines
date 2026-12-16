import TruthMines.LonelyRunnerSpectralGap.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

/-!
# Quantitative Fourier-Bias Upper Bound on Maximum Loneliness

For any modulus `N ≥ 2` and any nonempty finite speed set `V ⊆ {1, …, N - 1}`, let
`B(V; N) = max_{1 ≤ j < N} ‖∑_{v ∈ V} exp(2π i j v / N)‖` denote its nontrivial `ℤ/Nℤ`-Fourier
bias (`fourierBiasMod V N`). This module establishes the universal quantitative upper bound

  `ML(V) ≤ 6 * √(B(V; N) / |V|)`

(`maxLoneliness_le_six_sqrt_fourierBiasMod`), showing that every sequence of speed sets satisfying
the Chung–Graham (`[CG1992]`, Theorem 1 `(EXP)`) quasirandomness condition `B(V_m; N_m) = o(|V_m|)`
has maximum loneliness tending to `0` (`chung_graham_quasirandom_eventually_maxLoneliness_le`).
This negatively resolves the Chung–Graham quasirandomness question in **Open Problem 10** of
Perarnau and Serra (*Computer Science Review* 58, 2025, §11; `arXiv:2409.20160`), which asked
whether Czerwiński's random-runner theorem (`ML(V) ≥ 1/2 - ε`) extends to Chung–Graham quasirandom
sets.
-/

namespace TruthMines.LonelyRunnerQuasirandomSidon

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-! ### Additive unit-circle character `expChar u = exp(2π i u)` -/

/-- The `1`-periodic additive character `e(u) = exp(2π i u)` on `ℝ`. -/
noncomputable def expChar (u : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * u * Complex.I)

lemma expChar_zero : expChar 0 = 1 := by
  simp [expChar]

lemma expChar_add (u v : ℝ) : expChar (u + v) = expChar u * expChar v := by
  unfold expChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma expChar_sub (u v : ℝ) : expChar (u - v) = expChar u * expChar (-v) := by
  rw [sub_eq_add_neg, expChar_add]

lemma norm_expChar (u : ℝ) : ‖expChar u‖ = 1 := by
  unfold expChar
  have h : (2 : ℂ) * Real.pi * u * Complex.I = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * u)

lemma star_expChar (u : ℝ) : (starRingEnd ℂ) (expChar u) = expChar (-u) := by
  unfold expChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma expChar_int (z : ℤ) : expChar (z : ℝ) = 1 := by
  unfold expChar
  have h : (2 : ℂ) * Real.pi * (z : ℝ) * Complex.I =
      (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I z

lemma expChar_add_int (u : ℝ) (z : ℤ) : expChar (u + (z : ℝ)) = expChar u := by
  rw [expChar_add, expChar_int, mul_one]

lemma expChar_nat_mul (n : ℕ) (u : ℝ) : expChar ((n : ℝ) * u) = (expChar u) ^ n := by
  unfold expChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma four_mul_distInt_le_norm_expChar_sub_one (u : ℝ) :
    4 * distInt u ≤ ‖expChar u - 1‖ := by
  have hdecomp : expChar u - 1 =
      expChar (u / 2) * (expChar (u / 2) - expChar (-(u / 2))) := by
    rw [mul_sub, ← expChar_add, ← expChar_add]
    have h1 : u / 2 + u / 2 = u := by ring
    have h2 : u / 2 + -(u / 2) = 0 := by ring
    rw [h1, h2, expChar_zero]
  have hdiff : expChar (u / 2) - expChar (-(u / 2)) =
      ((2 * Real.sin (Real.pi * u) : ℝ) : ℂ) * Complex.I := by
    unfold expChar
    have hp : (2 : ℂ) * ↑Real.pi * ↑(u / 2) * Complex.I =
        ((Real.pi * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hm : (2 : ℂ) * ↑Real.pi * ↑(-(u / 2)) * Complex.I =
        ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hp, hm, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hdecomp, norm_mul, norm_expChar, one_mul, hdiff, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * distInt u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (le_of_lt Real.pi_pos) (distInt_nonneg u))
      (by nlinarith [Real.pi_pos, distInt_le_half u])
  have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * distInt u) := by
    have hsq := sin_sq_pi_eq_sin_sq_pi_distInt u
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hsin_nn] at habs
  rw [habs_sin]
  have hjordan : 2 / Real.pi * (Real.pi * distInt u) ≤ Real.sin (Real.pi * distInt u) :=
    Real.mul_le_sin (mul_nonneg (le_of_lt Real.pi_pos) (distInt_nonneg u))
      (by nlinarith [Real.pi_pos, distInt_le_half u])
  have hcancel : 2 / Real.pi * (Real.pi * distInt u) = 2 * distInt u := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [hcancel] at hjordan
  linarith

lemma norm_sum_range_expChar_le {u : ℝ} (hu : 0 < distInt u) (K : ℕ) :
    ‖∑ r ∈ Finset.range K, expChar ((r : ℝ) * u)‖ ≤ 1 / (2 * distInt u) := by
  have hpow : ∑ r ∈ Finset.range K, expChar ((r : ℝ) * u) =
      ∑ r ∈ Finset.range K, (expChar u) ^ r :=
    Finset.sum_congr rfl fun r _ ↦ expChar_nat_mul r u
  rw [hpow]
  have hgeom := geom_sum_mul (expChar u) K
  have hnorm_prod : ‖∑ r ∈ Finset.range K, (expChar u) ^ r‖ * ‖expChar u - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc
      ‖(expChar u) ^ K - 1‖ ≤ ‖(expChar u) ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_expChar, one_pow, norm_one]
      _ = 2 := by norm_num
  have hlow := four_mul_distInt_le_norm_expChar_sub_one u
  have hle : ‖∑ r ∈ Finset.range K, (expChar u) ^ r‖ * (4 * distInt u) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)) hnorm_prod
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! ### `ℤ/Nℤ` character orthogonality, Fourier bias, and Parseval lower bound -/

/-- Discrete `ℤ/Nℤ` exponential sum `∑_{v ∈ V} exp(2π i j v / N)`. -/
noncomputable def fourierSumMod (V : Finset ℕ) (N j : ℕ) : ℂ :=
  ∑ v ∈ V, expChar (((j * v : ℕ) : ℝ) / (N : ℝ))

/-- Maximum nontrivial `ℤ/Nℤ`-Fourier bias `B(V; N) = max_{1 ≤ j < N} ‖∑_{v ∈ V} e(j v / N)‖`
(corresponding to Chung and Graham `[CG1992]`, Theorem 1 `(EXP)`). -/
noncomputable def fourierBiasMod (V : Finset ℕ) (N : ℕ) : ℝ :=
  if h : 2 ≤ N then
    (Finset.Ico 1 N).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_refl 1, h⟩⟩
      (fun j ↦ ‖fourierSumMod V N j‖)
  else 0

lemma norm_fourierSumMod_le_fourierBiasMod {V : Finset ℕ} {N j : ℕ}
    (hj : j ∈ Finset.Ico 1 N) :
    ‖fourierSumMod V N j‖ ≤ fourierBiasMod V N := by
  have hN : 2 ≤ N := by
    have := (Finset.mem_Ico.mp hj).2
    have := (Finset.mem_Ico.mp hj).1
    omega
  unfold fourierBiasMod
  split_ifs
  exact Finset.le_sup' (fun k ↦ ‖fourierSumMod V N k‖) hj

lemma fourierBiasMod_nonneg (V : Finset ℕ) (N : ℕ) : 0 ≤ fourierBiasMod V N := by
  by_cases hN : 2 ≤ N
  · have h1 : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_refl 1, hN⟩
    exact le_trans (norm_nonneg _) (norm_fourierSumMod_le_fourierBiasMod h1)
  · unfold fourierBiasMod
    split_ifs
    exact le_refl 0

lemma sum_range_expChar_div {N : ℕ} (hN : 1 ≤ N) (d : ℤ) :
    ∑ j ∈ Finset.range N, expChar ((j : ℝ) * (d : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hterm : ∀ j ∈ Finset.range N,
        expChar ((j : ℝ) * (((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ)) = 1 := by
      intro j _
      have harg : (j : ℝ) * (((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ) = (((j : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        field_simp [hN_ne]
      rw [harg, expChar_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  · let z : ℂ := expChar ((d : ℝ) / (N : ℝ))
    have hpow : ∑ j ∈ Finset.range N, expChar ((j : ℝ) * (d : ℝ) / (N : ℝ)) =
        ∑ j ∈ Finset.range N, z ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [z]
      rw [← expChar_nat_mul]
      congr 1
      ring
    rw [hpow]
    have hzN : z ^ N = 1 := by
      dsimp [z]
      rw [← expChar_nat_mul]
      have harg : (N : ℝ) * ((d : ℝ) / (N : ℝ)) = (d : ℝ) := by field_simp [hN_ne]
      rw [harg, expChar_int]
    have hzne : z - 1 ≠ 0 := by
      intro heq
      have hz1 : z = 1 := sub_eq_zero.mp heq
      have hlow := four_mul_distInt_le_norm_expChar_sub_one ((d : ℝ) / (N : ℝ))
      change 4 * distInt ((d : ℝ) / (N : ℝ)) ≤ ‖z - 1‖ at hlow
      rw [hz1, sub_self, norm_zero] at hlow
      have hdist0 : distInt ((d : ℝ) / (N : ℝ)) = 0 :=
        le_antisymm (by linarith) (distInt_nonneg _)
      rcases exists_abs_sub_int_eq_distInt ((d : ℝ) / (N : ℝ)) with ⟨k, hk⟩
      rw [hdist0] at hk
      have hsub0 : (d : ℝ) / (N : ℝ) - (k : ℝ) = 0 := abs_eq_zero.mp hk
      have hd_eq : (d : ℝ) = (N : ℝ) * (k : ℝ) := by
        have := sub_eq_zero.mp hsub0
        exact (div_eq_iff hN_ne).mp this |>.trans (mul_comm _ _)
      have hd_int : d = (N : ℤ) * k := by exact_mod_cast hd_eq
      exact hdvd ⟨k, hd_int⟩
    have hgeom := geom_sum_mul z N
    rw [hzN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right hzne

lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma sum_Ico_norm_fourierSumMod_sq {V : Finset ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hV : V ⊆ Finset.Ico 1 N) :
    ∑ j ∈ Finset.Ico 1 N, ‖fourierSumMod V N j‖ ^ 2 =
      (V.card : ℝ) * ((N : ℝ) - (V.card : ℝ)) := by
  have htot : ∑ j ∈ Finset.range N, ‖fourierSumMod V N j‖ ^ 2 =
      (N : ℝ) * (V.card : ℝ) := by
    have h1 : ∀ j : ℕ, ‖fourierSumMod V N j‖ ^ 2 =
        (∑ v ∈ V, ∑ w ∈ V, expChar ((j : ℝ) * (((v : ℤ) - (w : ℤ) : ℤ) : ℝ) / (N : ℝ))).re := by
      intro j
      rw [norm_sq_eq_re_mul_star]
      congr 1
      unfold fourierSumMod
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [star_expChar, ← expChar_add]
      congr 1
      push_cast
      ring
    simp_rw [h1, ← Complex.re_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ v ∈ V, ∑ j ∈ Finset.range N, ∑ w ∈ V,
        expChar ((j : ℝ) * (((v : ℤ) - (w : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
        ∑ v ∈ V, ∑ w ∈ V, ∑ j ∈ Finset.range N,
          expChar ((j : ℝ) * (((v : ℤ) - (w : ℤ) : ℤ) : ℝ) / (N : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hinner : ∀ v ∈ V, ∀ w ∈ V,
        ∑ j ∈ Finset.range N, expChar ((j : ℝ) * (((v : ℤ) - (w : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
          if v = w then (N : ℂ) else 0 := by
      intro v hv w hw
      rw [sum_range_expChar_div (by omega)]
      have hv1 := Finset.mem_Ico.mp (hV hv)
      have hw1 := Finset.mem_Ico.mp (hV hw)
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [hvw, ↓reduceIte]
        split_ifs with hdvd
        · exfalso
          rcases hdvd with ⟨k, hk⟩
          have habs : |(v : ℤ) - (w : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
          have hkne : k ≠ 0 := by
            intro hk0; rw [hk0, mul_zero] at hk; apply hvw; omega
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
          have hge : (N : ℤ) ≤ |(N : ℤ) * k| := by
            rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]
            nlinarith
          rw [← hk] at hge
          linarith
        · rfl
    have hsumV : ∑ v ∈ V, ∑ w ∈ V,
        ∑ j ∈ Finset.range N, expChar ((j : ℝ) * (((v : ℤ) - (w : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
        (V.card : ℂ) * (N : ℂ) := by
      calc
        _ = ∑ v ∈ V, ∑ w ∈ V, (if v = w then (N : ℂ) else 0) :=
          Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun w hw ↦ hinner v hv w hw
        _ = ∑ v ∈ V, (N : ℂ) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          simp [hv]
        _ = (V.card : ℂ) * (N : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumV]
    have hre : ((V.card : ℂ) * (N : ℂ)).re = (N : ℝ) * (V.card : ℝ) := by
      simp [mul_comm]
    exact hre
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
  rw [hsplit, Finset.sum_insert h0_not] at htot
  have hf0 : fourierSumMod V N 0 = (V.card : ℂ) := by
    unfold fourierSumMod
    simp [expChar_zero]
  have hnorm0 : ‖fourierSumMod V N 0‖ ^ 2 = (V.card : ℝ) ^ 2 := by
    rw [hf0, Complex.norm_natCast]
  linarith

lemma one_lt_mul_fourierBiasMod_div_card {V : Finset ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hV : V ⊆ Finset.Ico 1 N) (hne : V.Nonempty) :
    1 < (N : ℝ) * (fourierBiasMod V N / (V.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_le : V.card ≤ N - 1 := by
    calc
      V.card ≤ (Finset.Ico 1 N).card := Finset.card_le_card hV
      _ = N - 1 := by simp
  have hparseval := sum_Ico_norm_fourierSumMod_sq hN hV
  have hsup : ∑ j ∈ Finset.Ico 1 N, ‖fourierSumMod V N j‖ ^ 2 ≤
      ((N - 1 : ℕ) : ℝ) * (fourierBiasMod V N) ^ 2 := by
    calc
      ∑ j ∈ Finset.Ico 1 N, ‖fourierSumMod V N j‖ ^ 2
        ≤ ∑ _j ∈ Finset.Ico 1 N, (fourierBiasMod V N) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_fourierSumMod_le_fourierBiasMod hj) 2
      _ = ((Finset.Ico 1 N).card : ℝ) * (fourierBiasMod V N) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N - 1 : ℕ) : ℝ) * (fourierBiasMod V N) ^ 2 := by simp
  have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub (by omega) |>.trans (by simp)
  have hV_le_Nm1 : (V.card : ℝ) ≤ (N : ℝ) - 1 := by
    rw [← hNm1_cast]; exact_mod_cast hcard_le
  have hN_sub_V : (1 : ℝ) ≤ (N : ℝ) - (V.card : ℝ) := by linarith
  have hB_nn : 0 ≤ fourierBiasMod V N := fourierBiasMod_nonneg V N
  have hsq : (V.card : ℝ) ^ 2 ≤ (((N : ℝ) - 1) * fourierBiasMod V N) ^ 2 := by
    have h1 : (V.card : ℝ) ≤ ((N : ℝ) - 1) * (fourierBiasMod V N) ^ 2 := by
      have : (V.card : ℝ) * 1 ≤ (V.card : ℝ) * ((N : ℝ) - (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_sub_V (le_of_lt hcard_pos)
      rw [← hNm1_cast]
      linarith
    nlinarith
  have hlin : (V.card : ℝ) ≤ ((N : ℝ) - 1) * fourierBiasMod V N := by
    have habs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt hcard_pos),
      Real.sqrt_sq (mul_nonneg (by linarith) hB_nn)] at habs
  have hB_pos : 0 < fourierBiasMod V N := by
    by_contra hnot
    have hB0 : fourierBiasMod V N = 0 := le_antisymm (not_lt.mp hnot) hB_nn
    rw [hB0, mul_zero] at hlin
    linarith
  have hlt : (V.card : ℝ) < (N : ℝ) * fourierBiasMod V N := by nlinarith
  rw [mul_div_assoc', one_lt_div hcard_pos]
  exact hlt

/-! ### Unified discrete tent-window Fourier transfer on `ℤ/Nℤ` -/

/-- Discrete convolution tent weight supported on `{u * q : 1 ≤ u ≤ 2 M - 1}`:
`tentWeight M q x = |{(a, b) ∈ {0, …, M - 1}² : (a + b + 1) * q = x}|`. -/
def tentWeight (M q x : ℕ) : ℝ :=
  (((Finset.range M ×ˢ Finset.range M).filter (fun p ↦ (p.1 + p.2 + 1) * q = x)).card : ℝ)

lemma tentWeight_nonneg (M q x : ℕ) : 0 ≤ tentWeight M q x :=
  Nat.cast_nonneg _

lemma exists_of_tentWeight_pos {M q x : ℕ} (h : 0 < tentWeight M q x) :
    ∃ a < M, ∃ b < M, (a + b + 1) * q = x := by
  unfold tentWeight at h
  have hcard : 0 < ((Finset.range M ×ˢ Finset.range M).filter
      (fun p ↦ (p.1 + p.2 + 1) * q = x)).card := by exact_mod_cast h
  rcases Finset.card_pos.mp hcard with ⟨⟨a, b⟩, hmem⟩
  rcases Finset.mem_filter.mp hmem with ⟨hab, heq⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  exact ⟨a, Finset.mem_range.mp ha, b, Finset.mem_range.mp hb, heq⟩

/-- `j`-th `ℤ/Nℤ`-Fourier coefficient of `x ↦ tentWeight M q x * expChar (θ * x)`. -/
noncomputable def tentCoeff (M q N : ℕ) (θ : ℝ) (j : ℕ) : ℂ :=
  (1 / (N : ℂ)) *
    ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      expChar ((θ - (j : ℝ) / (N : ℝ)) * (((a + b + 1) * q : ℕ) : ℝ))

lemma tentCoeff_eq_mul_sq (M q N : ℕ) (θ : ℝ) (j : ℕ) :
    tentCoeff M q N θ j =
      (1 / (N : ℂ)) * expChar ((θ - (j : ℝ) / (N : ℝ)) * (q : ℝ)) *
        (∑ a ∈ Finset.range M, expChar ((θ - (j : ℝ) / (N : ℝ)) * ((a * q : ℕ) : ℝ))) ^ 2 := by
  unfold tentCoeff
  rw [mul_assoc]
  refine congrArg ((1 / (N : ℂ)) * ·) ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← expChar_add, ← expChar_add]
  congr 1
  push_cast
  ring

lemma tentWeight_mul_expChar_eq_sum_tentCoeff {M q N v : ℕ}
    (hN : 2 ≤ N) (hbound : (2 * M - 1) * q < N) (hv : v ∈ Finset.Ico 1 N) (θ : ℝ) :
    (tentWeight M q v : ℂ) * expChar (θ * (v : ℝ)) =
      ∑ j ∈ Finset.range N, tentCoeff M q N θ j * expChar (((j * v : ℕ) : ℝ) / (N : ℝ)) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_Ico := Finset.mem_Ico.mp hv
  unfold tentCoeff
  simp_rw [mul_assoc]
  have h1 : ∑ j ∈ Finset.range N,
      (1 / (N : ℂ)) * ((∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        expChar ((θ - (j : ℝ) / (N : ℝ)) * (((a + b + 1) * q : ℕ) : ℝ))) *
          expChar (((j * v : ℕ) : ℝ) / (N : ℝ))) =
      (1 / (N : ℂ)) * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        expChar (θ * (((a + b + 1) * q : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range N,
            expChar ((j : ℝ) * (((v : ℤ) - (((a + b + 1) * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← expChar_add, ← expChar_add]
    congr 1
    push_cast
    ring
  rw [h1]
  have hinner : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
      ∑ j ∈ Finset.range N,
        expChar ((j : ℝ) * (((v : ℤ) - (((a + b + 1) * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
      if (a + b + 1) * q = v then (N : ℂ) else 0 := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rw [sum_range_expChar_div (by omega)]
    have hprod_lt : (a + b + 1) * q < N := by
      have hab : a + b + 1 ≤ 2 * M - 1 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right q hab) hbound
    by_cases heq : (a + b + 1) * q = v
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      split_ifs with hdvd
      · exfalso
        rcases hdvd with ⟨k, hk⟩
        have habs : |(v : ℤ) - (((a + b + 1) * q : ℕ) : ℤ)| < (N : ℤ) :=
          abs_lt.mpr ⟨by omega, by omega⟩
        have hkne : k ≠ 0 := by
          intro hk0; rw [hk0, mul_zero] at hk; apply heq; omega
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have hge : (N : ℤ) ≤ |(N : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]
          nlinarith
        rw [← hk] at hge
        linarith
      · rfl
  have h2 : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      expChar (θ * (((a + b + 1) * q : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range N,
          expChar ((j : ℝ) * (((v : ℤ) - (((a + b + 1) * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        if (p.1 + p.2 + 1) * q = v then expChar (θ * (v : ℝ)) * (N : ℂ) else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hinner a ha b hb]
    split_ifs with heq
    · rw [heq]
    · simp
  rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold tentWeight
  push_cast
  field_simp [hN_ne]

lemma sum_norm_tentCoeff_eq {M q N : ℕ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hq : 1 ≤ q) (hbound : (2 * M - 1) * q < N) (θ : ℝ) :
    ∑ j ∈ Finset.range N, ‖tentCoeff M q N θ j‖ = (M : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let term : ℕ → ℕ → ℕ → ℂ := fun j a b ↦
    expChar (θ * (((a * q : ℕ) : ℝ) - ((b * q : ℕ) : ℝ))) *
      expChar ((j : ℝ) * ((((b * q : ℕ) : ℤ) - ((a * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ))
  have hnorm : ∀ j : ℕ, ‖tentCoeff M q N θ j‖ =
      (1 / (N : ℝ)) * (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, term j a b).re := by
    intro j
    rw [tentCoeff_eq_mul_sq, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast,
      norm_expChar, mul_one, norm_pow, norm_sq_eq_re_mul_star]
    congr 2
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [term]
    rw [star_expChar, ← expChar_add, ← expChar_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hnorm j, ← Finset.mul_sum]
  have hre_sum :
      (∑ j ∈ Finset.range N, (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, term j a b).re) =
        (∑ j ∈ Finset.range N, ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, term j a b).re :=
    (Complex.re_sum (Finset.range N)
      (fun j ↦ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, term j a b)).symm
  rw [hre_sum, Finset.sum_comm]
  have hswap : ∑ a ∈ Finset.range M, ∑ j ∈ Finset.range N, ∑ b ∈ Finset.range M, term j a b =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        expChar (θ * (((a * q : ℕ) : ℝ) - ((b * q : ℕ) : ℝ))) *
          ∑ j ∈ Finset.range N,
            expChar ((j : ℝ) * ((((b * q : ℕ) : ℤ) - ((a * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [term]
    rw [← Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
      ∑ j ∈ Finset.range N,
        expChar ((j : ℝ) * ((((b * q : ℕ) : ℤ) - ((a * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
      if a = b then (N : ℂ) else 0 := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rw [sum_range_expChar_div (by omega)]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      split_ifs with hdvd
      · exfalso
        rcases hdvd with ⟨k, hk⟩
        have hdiff_lt : (a * q : ℕ) < N ∧ (b * q : ℕ) < N := by
          have h1 : a ≤ 2 * M - 1 := by omega
          have h2 : b ≤ 2 * M - 1 := by omega
          exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right q h1) hbound,
                 lt_of_le_of_lt (Nat.mul_le_mul_right q h2) hbound⟩
        have habs : |(((b * q : ℕ) : ℤ) - ((a * q : ℕ) : ℤ))| < (N : ℤ) :=
          abs_lt.mpr ⟨by omega, by omega⟩
        have hkne : k ≠ 0 := by
          intro hk0
          rw [hk0, mul_zero] at hk
          have hbq_eq : b * q = a * q := by omega
          exact hab (Nat.eq_of_mul_eq_mul_right (by omega) hbq_eq).symm
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have hge : (N : ℤ) ≤ |(N : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]
          nlinarith
        rw [← hk] at hge
        linarith
      · rfl
  have hsum : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      expChar (θ * (((a * q : ℕ) : ℝ) - ((b * q : ℕ) : ℝ))) *
        ∑ j ∈ Finset.range N,
          expChar ((j : ℝ) * ((((b * q : ℕ) : ℤ) - ((a * q : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
      (M : ℂ) * (N : ℂ) := by
    calc
      _ = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          expChar (θ * (((a * q : ℕ) : ℝ) - ((b * q : ℕ) : ℝ))) *
            (if a = b then (N : ℂ) else 0) :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hinner a ha b hb]
      _ = ∑ a ∈ Finset.range M, (N : ℂ) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp [ha, expChar_zero]
      _ = (M : ℂ) * (N : ℂ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hre : ((M : ℂ) * (N : ℂ)).re = (M : ℝ) * (N : ℝ) := by simp
  rw [hre]
  field_simp [ne_of_gt hN_pos]

lemma tent_fourier_transfer {V : Finset ℕ} {M q N : ℕ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hq : 1 ≤ q) (hbound : (2 * M - 1) * q < N)
    (hV : V ⊆ Finset.Ico 1 N) (θ : ℝ) :
    ‖(∑ v ∈ V, (tentWeight M q v : ℂ) * expChar (θ * (v : ℝ))) -
        tentCoeff M q N θ 0 * (V.card : ℂ)‖ ≤
      (M : ℝ) * fourierBiasMod V N := by
  have hexp : ∑ v ∈ V, (tentWeight M q v : ℂ) * expChar (θ * (v : ℝ)) =
      ∑ j ∈ Finset.range N, tentCoeff M q N θ j * fourierSumMod V N j := by
    calc
      _ = ∑ v ∈ V, ∑ j ∈ Finset.range N,
            tentCoeff M q N θ j * expChar (((j * v : ℕ) : ℝ) / (N : ℝ)) :=
        Finset.sum_congr rfl fun v hv ↦
          tentWeight_mul_expChar_eq_sum_tentCoeff hN hbound (hV hv) θ
      _ = ∑ j ∈ Finset.range N, ∑ v ∈ V,
            tentCoeff M q N θ j * expChar (((j * v : ℕ) : ℝ) / (N : ℝ)) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range N, tentCoeff M q N θ j * fourierSumMod V N j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]; rfl
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
  have hf0 : fourierSumMod V N 0 = (V.card : ℂ) := by
    unfold fourierSumMod; simp [expChar_zero]
  rw [hexp, hsplit, Finset.sum_insert h0_not, hf0, add_sub_cancel_left]
  calc
    ‖∑ j ∈ Finset.Ico 1 N, tentCoeff M q N θ j * fourierSumMod V N j‖
      ≤ ∑ j ∈ Finset.Ico 1 N, ‖tentCoeff M q N θ j * fourierSumMod V N j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico 1 N, ‖tentCoeff M q N θ j‖ * fourierBiasMod V N := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_fourierSumMod_le_fourierBiasMod hj) (norm_nonneg _)
    _ = (∑ j ∈ Finset.Ico 1 N, ‖tentCoeff M q N θ j‖) * fourierBiasMod V N := by
        rw [← Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range N, ‖tentCoeff M q N θ j‖) * fourierBiasMod V N := by
        apply mul_le_mul_of_nonneg_right _ (fourierBiasMod_nonneg V N)
        rw [hsplit, Finset.sum_insert h0_not]
        linarith [norm_nonneg (tentCoeff M q N θ 0)]
    _ = (M : ℝ) * fourierBiasMod V N := by
        rw [sum_norm_tentCoeff_eq hN hM hq hbound θ]

lemma tentWeight_sum_bounds {V : Finset ℕ} {M q N : ℕ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hq : 1 ≤ q) (hbound : (2 * M - 1) * q < N)
    (hV : V ⊆ Finset.Ico 1 N) :
    ((M : ℝ) ^ 2 / (N : ℝ)) * (V.card : ℝ) - (M : ℝ) * fourierBiasMod V N ≤
        ∑ v ∈ V, tentWeight M q v ∧
      ∑ v ∈ V, tentWeight M q v ≤
        ((M : ℝ) ^ 2 / (N : ℝ)) * (V.card : ℝ) + (M : ℝ) * fourierBiasMod V N := by
  have htr := tent_fourier_transfer hN hM hq hbound hV 0
  have hc0 : tentCoeff M q N 0 0 = ((M : ℝ) ^ 2 / (N : ℝ) : ℝ) := by
    rw [tentCoeff_eq_mul_sq]
    simp [expChar_zero, sq]
    ring
  have hsum0 : ∑ v ∈ V, (tentWeight M q v : ℂ) * expChar (0 * (v : ℝ)) =
      ((∑ v ∈ V, tentWeight M q v : ℝ) : ℂ) := by
    simp [expChar_zero]
  rw [hsum0, hc0] at htr
  have habs : |(∑ v ∈ V, tentWeight M q v) - ((M : ℝ) ^ 2 / (N : ℝ)) * (V.card : ℝ)| ≤
      (M : ℝ) * fourierBiasMod V N := by
    have hcast : (((∑ v ∈ V, tentWeight M q v) -
        ((M : ℝ) ^ 2 / (N : ℝ)) * (V.card : ℝ) : ℝ) : ℂ) =
        ((∑ v ∈ V, tentWeight M q v : ℝ) : ℂ) -
          (((M : ℝ) ^ 2 / (N : ℝ) : ℝ) : ℂ) * (V.card : ℂ) := by
      push_cast; ring
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at htr
    exact htr
  rcases abs_le.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

lemma norm_sum_tentWeight_one_expChar_le {V : Finset ℕ} {M N : ℕ}
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hbound : 2 * M - 1 < N)
    (hV : V ⊆ Finset.Ico 1 N) {θ : ℝ} (hθ : 0 < distInt θ) :
    ‖∑ v ∈ V, (tentWeight M 1 v : ℂ) * expChar (θ * (v : ℝ))‖ ≤
      (V.card : ℝ) / (4 * (N : ℝ) * (distInt θ) ^ 2) + (M : ℝ) * fourierBiasMod V N := by
  have hbound' : (2 * M - 1) * 1 < N := by simpa using hbound
  have htr := tent_fourier_transfer hN hM (le_refl 1) hbound' hV θ
  have hc0_le : ‖tentCoeff M 1 N θ 0‖ ≤ 1 / (4 * (N : ℝ) * (distInt θ) ^ 2) := by
    rw [tentCoeff_eq_mul_sq]
    simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_one, mul_one, mul_comm θ]
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_expChar, mul_one,
      norm_pow]
    have hgeom : ‖∑ a ∈ Finset.range M, expChar ((a : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) :=
      norm_sum_range_expChar_le hθ M
    have hsq : ‖∑ a ∈ Finset.range M, expChar ((a : ℝ) * θ)‖ ^ 2 ≤
        (1 / (2 * distInt θ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgeom 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (1 / (N : ℝ)) * ‖∑ a ∈ Finset.range M, expChar ((a : ℝ) * θ)‖ ^ 2
        ≤ (1 / (N : ℝ)) * (1 / (2 * distInt θ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / (4 * (N : ℝ) * (distInt θ) ^ 2) := by ring
  calc
    ‖∑ v ∈ V, (tentWeight M 1 v : ℂ) * expChar (θ * (v : ℝ))‖
      ≤ ‖(∑ v ∈ V, (tentWeight M 1 v : ℂ) * expChar (θ * (v : ℝ))) -
          tentCoeff M 1 N θ 0 * (V.card : ℂ)‖ +
          ‖tentCoeff M 1 N θ 0 * (V.card : ℂ)‖ := by
        simpa using norm_add_le
          ((∑ v ∈ V, (tentWeight M 1 v : ℂ) * expChar (θ * (v : ℝ))) -
            tentCoeff M 1 N θ 0 * (V.card : ℂ))
          (tentCoeff M 1 N θ 0 * (V.card : ℂ))
    _ ≤ (M : ℝ) * fourierBiasMod V N +
          (1 / (4 * (N : ℝ) * (distInt θ) ^ 2)) * (V.card : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        exact add_le_add htr (mul_le_mul_of_nonneg_right hc0_le (Nat.cast_nonneg _))
    _ = (V.card : ℝ) / (4 * (N : ℝ) * (distInt θ) ^ 2) + (M : ℝ) * fourierBiasMod V N := by
        ring

/-! ### Elementary `distInt` scaling helpers and the universal `6 √(B(V; N) / |V|)` bound -/

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have hle : ∀ y : ℝ, distInt (-y) ≤ distInt y := by
    intro y
    rcases exists_abs_sub_int_eq_distInt y with ⟨z, hz⟩
    calc
      distInt (-y) ≤ |-y - ((-z : ℤ) : ℝ)| := distInt_le_abs_sub_int (-y) (-z)
      _ = |-(y - (z : ℝ))| := by push_cast; ring_nf
      _ = distInt y := by rw [abs_neg, hz]
  exact le_antisymm (hle x) (by simpa using hle (-x))

lemma distInt_nat_mul_le (u : ℕ) (x : ℝ) : distInt ((u : ℝ) * x) ≤ (u : ℝ) * distInt x := by
  rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
  calc
    distInt ((u : ℝ) * x) ≤ |(u : ℝ) * x - (((u : ℤ) * z : ℤ) : ℝ)| :=
      distInt_le_abs_sub_int ((u : ℝ) * x) ((u : ℤ) * z)
    _ = |(u : ℝ) * (x - (z : ℝ))| := by push_cast; ring_nf
    _ = (u : ℝ) * distInt x := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u), hz]

set_option maxHeartbeats 800000 in
/-- **Universal Quantitative Fourier-Bias Upper Bound on Maximum Loneliness**:
for every modulus `N ≥ 2`, every nonempty speed set `V ⊆ {1, …, N - 1}`, and every real time `t`,
at least one runner `v ∈ V` lies within torus distance `6 * √(B(V; N) / |V|)` of `0`. -/
theorem maxLoneliness_le_six_sqrt_fourierBiasMod {V : Finset ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hV : V ⊆ Finset.Ico 1 N) (hne : V.Nonempty) (t : ℝ) :
    ∃ v ∈ V, distInt (t * (v : ℝ)) ≤
      6 * Real.sqrt (fourierBiasMod V N / (V.card : ℝ)) := by
  let B : ℝ := fourierBiasMod V N
  let n : ℝ := (V.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hne.card_pos
  have hB_nn : 0 ≤ B := fourierBiasMod_nonneg V N
  let ε : ℝ := B / n
  have hε_nn : 0 ≤ ε := div_nonneg hB_nn (le_of_lt hn_pos)
  let δ : ℝ := 6 * Real.sqrt ε
  by_cases hδ_half : 1 / 2 ≤ δ
  · rcases hne with ⟨v, hv⟩
    exact ⟨v, hv, le_trans (distInt_le_half _) hδ_half⟩
  have hδ_lt : δ < 1 / 2 := not_le.mp hδ_half
  have hNε_gt : 1 < (N : ℝ) * ε := one_lt_mul_fourierBiasMod_div_card hN hV hne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := by
    by_contra hnot
    have h0 : ε = 0 := le_antisymm (not_lt.mp hnot) hε_nn
    rw [h0, mul_zero] at hNε_gt
    linarith
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hε_pos)
  have hδ_sq : δ ^ 2 = 36 * ε := by
    dsimp [δ]
    rw [mul_pow, Real.sq_sqrt hε_nn]
    ring
  have hε_lt : ε < 1 / 144 := by nlinarith
  have hN_ge : 145 ≤ N := by
    have hN_real : (144 : ℝ) < (N : ℝ) := by nlinarith
    have : 144 < N := by exact_mod_cast hN_real
    omega
  let M2 : ℕ := N / 2
  have hM2_ge : 72 ≤ M2 := by omega
  have hM2_le : 2 * (M2 : ℝ) ≤ (N : ℝ) := by
    have : 2 * M2 ≤ N := Nat.mul_div_le N 2
    exact_mod_cast this
  have hM2_low : (N : ℝ) - 1 ≤ 2 * (M2 : ℝ) := by
    have : N - 1 ≤ 2 * M2 := by omega
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub (by omega) |>.trans (by simp)
    rw [← hcast]
    exact_mod_cast this
  have hM2_pos : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℕ := ⌊1 / δ ^ 2⌋₊ + 1
  let L : ℕ := K + 1
  have hK_pos : 1 ≤ K := by omega
  have hK_gt : 1 / δ ^ 2 < (K : ℝ) := by
    dsimp [K]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (1 / δ ^ 2)
  have hK_le : (K : ℝ) ≤ 1 / δ ^ 2 + 1 := by
    dsimp [K]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ 1 / δ ^ 2)]
  have hinv_gt_four : (4 : ℝ) < 1 / δ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hδ_pos)]
    nlinarith
  have hK_lt : (K : ℝ) < 5 / (4 * δ ^ 2) := by
    have : (1 : ℝ) < 1 / (4 * δ ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have h5 : 1 / δ ^ 2 + 1 < 5 / (4 * δ ^ 2) := by
      have : 5 / (4 * δ ^ 2) = 1 / δ ^ 2 + 1 / (4 * δ ^ 2) := by ring
      linarith
    linarith
  let γ : ℝ := Real.sqrt (K : ℝ) / (M2 : ℝ)
  have hγ_pos : 0 < γ := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)) hM2_pos
  by_cases hres : ∃ q ∈ Finset.Ico 1 L, distInt ((q : ℝ) * t) ≤ γ
  · -- Case 1: resonant small denominator `1 ≤ q ≤ K`
    rcases hres with ⟨q, hq_mem, hq_dist⟩
    have hq_Ico := Finset.mem_Ico.mp hq_mem
    have hq_ge : 1 ≤ q := hq_Ico.1
    have hq_le_K : q ≤ K := by dsimp [L] at hq_Ico; omega
    let M1a : ℕ := ⌊(δ / γ + 1) / 2⌋₊
    let M1b : ℕ := ⌊(((N - 1 : ℕ) : ℝ) / (K : ℝ) + 1) / 2⌋₊
    let M1 : ℕ := min M1a M1b
    have hsqrtK_lt : Real.sqrt (K : ℝ) < 3 / (2 * δ) := by
      have hsq_lt : (K : ℝ) < (3 / (2 * δ)) ^ 2 := by
        have : (3 / (2 * δ)) ^ 2 = 9 / (4 * δ ^ 2) := by ring
        rw [this]
        have : 5 / (4 * δ ^ 2) < 9 / (4 * δ ^ 2) := by
          apply div_lt_div_of_pos_right (by norm_num) (by positivity)
        linarith
      have hrt := Real.sqrt_lt_sqrt (Nat.cast_nonneg K) hsq_lt
      rwa [Real.sqrt_sq (by positivity)] at hrt
    have hδ_div_γ : 10 * ((N : ℝ) * ε) < δ / γ := by
      dsimp [γ]
      rw [div_div_eq_mul_div, lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos))]
      have h1 : 10 * ((N : ℝ) * ε) * Real.sqrt (K : ℝ) <
          10 * ((N : ℝ) * ε) * (3 / (2 * δ)) :=
        mul_lt_mul_of_pos_left hsqrtK_lt (by positivity)
      have h2 : 10 * ((N : ℝ) * ε) * (3 / (2 * δ)) = 15 * (N : ℝ) * (ε / δ) := by ring
      have h3 : 15 * (N : ℝ) * (ε / δ) ≤ δ * (M2 : ℝ) := by
        suffices 15 * (N : ℝ) * ε ≤ δ ^ 2 * (M2 : ℝ) by
          have hdiv : 15 * (N : ℝ) * (ε / δ) = (15 * (N : ℝ) * ε) / δ := by ring
          rw [hdiv, div_le_iff₀ hδ_pos]
          linarith [show δ * (M2 : ℝ) * δ = δ ^ 2 * (M2 : ℝ) by ring]
        rw [hδ_sq]
        have hN145 : (145 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        nlinarith
      linarith
    have hM1a_gt : (N : ℝ) * ε < (M1a : ℝ) := by
      dsimp [M1a]
      have hfl := Nat.lt_floor_add_one ((δ / γ + 1) / 2)
      linarith
    have hNK_ratio : 25 * ((N : ℝ) * ε) < ((N - 1 : ℕ) : ℝ) / (K : ℝ) := by
      have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub (by omega) |>.trans (by simp)
      rw [hNm1, lt_div_iff₀ (Nat.cast_pos.mpr hK_pos)]
      have hK_eps : (K : ℝ) < 5 / (144 * ε) := by
        have : 4 * δ ^ 2 = 144 * ε := by rw [hδ_sq]; ring
        rwa [this] at hK_lt
      have hprod : 25 * ((N : ℝ) * ε) * (K : ℝ) < 25 * ((N : ℝ) * ε) * (5 / (144 * ε)) :=
        mul_lt_mul_of_pos_left hK_eps (by positivity)
      have hsimp : 25 * ((N : ℝ) * ε) * (5 / (144 * ε)) = (125 / 144) * (N : ℝ) := by
        have h1 : 25 * ((N : ℝ) * ε) * (5 / (144 * ε)) = (125 / 144) * (N : ℝ) * (ε / ε) := by
          ring
        rw [h1, div_self (ne_of_gt hε_pos), mul_one]
      have hN145 : (145 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have hM1b_gt : (N : ℝ) * ε < (M1b : ℝ) := by
      dsimp [M1b]
      have hfl := Nat.lt_floor_add_one ((((N - 1 : ℕ) : ℝ) / (K : ℝ) + 1) / 2)
      linarith
    have hM1_gt : (N : ℝ) * ε < (M1 : ℝ) := by
      dsimp [M1]
      rcases le_total M1a M1b with hle | hle
      · rw [min_eq_left hle]; exact hM1a_gt
      · rw [min_eq_right hle]; exact hM1b_gt
    have hM1_ge_one : 1 ≤ M1 := by
      have : (1 : ℝ) < (M1 : ℝ) := lt_trans hNε_gt hM1_gt
      have : 0 < M1 := by exact_mod_cast (lt_trans zero_lt_one this)
      omega
    have h2M1_γ : ((2 * M1 - 1 : ℕ) : ℝ) * γ ≤ δ := by
      have hle_a : M1 ≤ M1a := min_le_left _ _
      have hcast : ((2 * M1 - 1 : ℕ) : ℝ) = 2 * (M1 : ℝ) - 1 :=
        Nat.cast_sub (by omega) |>.trans (by push_cast; ring)
      rw [hcast]
      have hfl : (M1a : ℝ) ≤ (δ / γ + 1) / 2 :=
        Nat.floor_le (by positivity)
      have hM1_le : (M1 : ℝ) ≤ (δ / γ + 1) / 2 :=
        le_trans (by exact_mod_cast hle_a) hfl
      have h1 : 2 * (M1 : ℝ) - 1 ≤ δ / γ := by linarith
      exact (le_div_iff₀ hγ_pos).mp h1
    have h2M1_q_lt : (2 * M1 - 1) * q < N := by
      have hle_b : M1 ≤ M1b := min_le_right _ _
      have hfl : (M1b : ℝ) ≤ (((N - 1 : ℕ) : ℝ) / (K : ℝ) + 1) / 2 :=
        Nat.floor_le (by positivity)
      have hM1_le : (M1 : ℝ) ≤ (((N - 1 : ℕ) : ℝ) / (K : ℝ) + 1) / 2 :=
        le_trans (by exact_mod_cast hle_b) hfl
      have h1 : 2 * (M1 : ℝ) - 1 ≤ ((N - 1 : ℕ) : ℝ) / (K : ℝ) := by linarith
      have h2 : (2 * (M1 : ℝ) - 1) * (K : ℝ) ≤ ((N - 1 : ℕ) : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hK_pos)).mp h1
      have hcast : ((2 * M1 - 1 : ℕ) : ℝ) = 2 * (M1 : ℝ) - 1 :=
        Nat.cast_sub (by omega) |>.trans (by push_cast; ring)
      have hnat : (2 * M1 - 1) * K ≤ N - 1 := by
        have : (((2 * M1 - 1) * K : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
          push_cast; rw [← hcast] at h2; exact h2
        exact_mod_cast this
      calc
        (2 * M1 - 1) * q ≤ (2 * M1 - 1) * K := Nat.mul_le_mul_left _ hq_le_K
        _ ≤ N - 1 := hnat
        _ < N := by omega
    have hsum_pos : 0 < ∑ v ∈ V, tentWeight M1 q v := by
      have hlow := (tentWeight_sum_bounds hN hM1_ge_one hq_ge h2M1_q_lt hV).1
      have hB_eq : B = ε * n := by dsimp [ε]; exact (div_mul_cancel₀ B (ne_of_gt hn_pos)).symm
      have hM1_pos : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr hM1_ge_one
      have hstrict : (M1 : ℝ) * B < ((M1 : ℝ) ^ 2 / (N : ℝ)) * n := by
        rw [hB_eq]
        have hmul1 : ((N : ℝ) * ε) * (((M1 : ℝ) / (N : ℝ)) * n) <
            (M1 : ℝ) * (((M1 : ℝ) / (N : ℝ)) * n) :=
          mul_lt_mul_of_pos_right hM1_gt (mul_pos (div_pos hM1_pos hN_pos) hn_pos)
        have hlhs : ((N : ℝ) * ε) * (((M1 : ℝ) / (N : ℝ)) * n) = (M1 : ℝ) * (ε * n) := by
          have hcancel : (N : ℝ) * ((M1 : ℝ) / (N : ℝ)) = (M1 : ℝ) :=
            mul_div_cancel₀ (M1 : ℝ) (ne_of_gt hN_pos)
          calc
            ((N : ℝ) * ε) * (((M1 : ℝ) / (N : ℝ)) * n)
              = ((N : ℝ) * ((M1 : ℝ) / (N : ℝ))) * (ε * n) := by ring
            _ = (M1 : ℝ) * (ε * n) := by rw [hcancel]
        have hrhs : (M1 : ℝ) * (((M1 : ℝ) / (N : ℝ)) * n) = ((M1 : ℝ) ^ 2 / (N : ℝ)) * n := by
          ring
        linarith
      linarith
    have hexists_v : ∃ v ∈ V, 0 < tentWeight M1 q v := by
      by_contra hnot
      have hnot' : ∀ v ∈ V, tentWeight M1 q v ≤ 0 := fun v hv ↦ not_lt.mp (fun h ↦ hnot ⟨v, hv, h⟩)
      have h0 : ∑ v ∈ V, tentWeight M1 q v ≤ 0 :=
        Finset.sum_nonpos hnot'
      linarith
    rcases hexists_v with ⟨v, hv, htw_pos⟩
    rcases exists_of_tentWeight_pos htw_pos with ⟨a, ha, b, hb, hab_eq⟩
    refine ⟨v, hv, ?_⟩
    rw [← hab_eq]
    push_cast
    have hmul : t * (((a : ℝ) + (b : ℝ) + 1) * (q : ℝ)) =
        (((a + b + 1 : ℕ) : ℝ)) * ((q : ℝ) * t) := by push_cast; ring
    rw [hmul]
    calc
      distInt (((a + b + 1 : ℕ) : ℝ) * ((q : ℝ) * t))
        ≤ ((a + b + 1 : ℕ) : ℝ) * distInt ((q : ℝ) * t) := distInt_nat_mul_le _ _
      _ ≤ ((2 * M1 - 1 : ℕ) : ℝ) * γ := by
          have hab_le : a + b + 1 ≤ 2 * M1 - 1 := by omega
          exact mul_le_mul (by exact_mod_cast hab_le) hq_dist (distInt_nonneg _) (by positivity)
      _ ≤ δ := h2M1_γ
  · -- Case 2: non-resonant (`∀ q ∈ Ico 1 L, γ < distInt (q * t)`)
    have hres' : ∀ q ∈ Finset.Ico 1 L, γ < distInt ((q : ℝ) * t) :=
      fun q hq ↦ not_le.mp (fun h ↦ hres ⟨q, hq, h⟩)
    by_contra hall_not
    have hall : ∀ v ∈ V, δ < distInt (t * (v : ℝ)) :=
      fun v hv ↦ not_le.mp (fun h ↦ hall_not ⟨v, hv, h⟩)
    have hM2_ge_one : 1 ≤ M2 := by omega
    have h2M2_lt : 2 * M2 - 1 < N := by omega
    have h2M2_lt' : (2 * M2 - 1) * 1 < N := by simpa using h2M2_lt
    -- Define the Fejér value `F(v) = (1 / L) * ‖∑_{r < L} e(r t v)‖²`
    let F : ℕ → ℝ := fun v ↦
      (1 / (L : ℝ)) * ‖∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ)))‖ ^ 2
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hF_le : ∀ v ∈ V, F v ≤ 1 / (4 * (L : ℝ) * δ ^ 2) := by
      intro v hv
      have hdist_gt : δ < distInt (t * (v : ℝ)) := hall v hv
      have hgeom := norm_sum_range_expChar_le (lt_trans hδ_pos hdist_gt) L
      have hmono : 1 / (2 * distInt (t * (v : ℝ))) ≤ 1 / (2 * δ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hsq : ‖∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ)))‖ ^ 2 ≤
          (1 / (2 * δ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_trans hgeom hmono) 2
      dsimp [F]
      calc
        (1 / (L : ℝ)) * ‖∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ)))‖ ^ 2
          ≤ (1 / (L : ℝ)) * (1 / (2 * δ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 1 / (4 * (L : ℝ) * δ ^ 2) := by ring
    have hupper : ∑ v ∈ V, tentWeight M2 1 v * F v ≤
        (1 / 4 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n + (M2 : ℝ) * B) := by
      have h1 : ∑ v ∈ V, tentWeight M2 1 v * F v ≤
          (1 / (4 * (L : ℝ) * δ ^ 2)) * ∑ v ∈ V, tentWeight M2 1 v := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        rw [mul_comm (1 / (4 * (L : ℝ) * δ ^ 2))]
        exact mul_le_mul_of_nonneg_left (hF_le v hv) (tentWeight_nonneg _ _ _)
      have hLδ : 1 / (4 * (L : ℝ) * δ ^ 2) ≤ 1 / 4 := by
        have hL_gt : 1 / δ ^ 2 < (L : ℝ) := by
          dsimp [L]; push_cast; linarith
        have : 1 < (L : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hL_gt
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hsum_w := (tentWeight_sum_bounds hN hM2_ge_one (le_refl 1) h2M2_lt' hV).2
      have hsum_nn : 0 ≤ ∑ v ∈ V, tentWeight M2 1 v :=
        Finset.sum_nonneg fun v _ ↦ tentWeight_nonneg _ _ _
      calc
        ∑ v ∈ V, tentWeight M2 1 v * F v
          ≤ (1 / (4 * (L : ℝ) * δ ^ 2)) * ∑ v ∈ V, tentWeight M2 1 v := h1
        _ ≤ (1 / 4 : ℝ) * ∑ v ∈ V, tentWeight M2 1 v :=
            mul_le_mul_of_nonneg_right hLδ hsum_nn
        _ ≤ (1 / 4 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n + (M2 : ℝ) * B) :=
            mul_le_mul_of_nonneg_left hsum_w (by norm_num)
    -- Expand `∑_{v ∈ V} w(v) F(v)` over `(r, s) ∈ range L ×ˢ range L`
    let pairTerm : ℕ × ℕ → ℂ := fun p ↦
      ∑ v ∈ V, (tentWeight M2 1 v : ℂ) *
        expChar ((((p.1 : ℝ) - (p.2 : ℝ)) * t) * (v : ℝ))
    have hexpand : ∑ v ∈ V, tentWeight M2 1 v * F v =
        (1 / (L : ℝ)) * (∑ p ∈ Finset.range L ×ˢ Finset.range L, pairTerm p).re := by
      let innerC : ℕ → ℂ := fun v ↦
        ∑ p ∈ Finset.range L ×ˢ Finset.range L,
          (tentWeight M2 1 v : ℂ) * expChar ((((p.1 : ℝ) - (p.2 : ℝ)) * t) * (v : ℝ))
      have hFv : ∀ v : ℕ, tentWeight M2 1 v * F v = (1 / (L : ℝ)) * (innerC v).re := by
        intro v
        dsimp [F, innerC]
        rw [← mul_assoc, mul_comm (tentWeight M2 1 v), mul_assoc]
        congr 1
        rw [norm_sq_eq_re_mul_star]
        have hcast : tentWeight M2 1 v *
            ((∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ)))) *
              (starRingEnd ℂ) (∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ))))).re =
            ((tentWeight M2 1 v : ℂ) *
              ((∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ)))) *
                (starRingEnd ℂ) (∑ r ∈ Finset.range L, expChar ((r : ℝ) * (t * (v : ℝ)))))).re :=
          (Complex.re_ofReal_mul _ _).symm
        rw [hcast]
        congr 1
        rw [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_assoc, star_expChar, ← expChar_add]
        congr 2
        ring
      simp_rw [hFv, ← Finset.mul_sum]
      have hre_V : (∑ v ∈ V, (innerC v).re) = (∑ v ∈ V, innerC v).re :=
        (Complex.re_sum V innerC).symm
      rw [hre_V]
      congr 2
      dsimp [innerC, pairTerm]
      rw [Finset.sum_comm]
    let diag : Finset (ℕ × ℕ) := (Finset.range L ×ˢ Finset.range L).filter (fun p ↦ p.1 = p.2)
    let offDiag : Finset (ℕ × ℕ) := (Finset.range L ×ˢ Finset.range L).filter (fun p ↦ p.1 ≠ p.2)
    have hpart : Finset.range L ×ˢ Finset.range L = diag ∪ offDiag := by
      ext p
      simp only [diag, offDiag, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint diag offDiag :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hdiag_re : (∑ p ∈ diag, pairTerm p).re = (L : ℝ) * ∑ v ∈ V, tentWeight M2 1 v := by
      have hbij : diag = (Finset.range L).image (fun r ↦ (r, r)) := by
        ext ⟨r, s⟩
        simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
          Finset.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hr, _⟩, rfl⟩; exact ⟨r, hr, rfl, rfl⟩
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
      rw [hbij, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
      have hterm : ∀ r ∈ Finset.range L, pairTerm (r, r) =
          ((∑ v ∈ V, tentWeight M2 1 v : ℝ) : ℂ) := by
        intro r _
        dsimp [pairTerm]
        simp [expChar_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp
    have hoff_card : offDiag.card = L * K := by
      have hcard_prod : (Finset.range L ×ˢ Finset.range L).card = L * L := by simp
      have hcard_diag : diag.card = L := by
        have hbij : diag = (Finset.range L).image (fun r ↦ (r, r)) := by
          ext ⟨r, s⟩
          simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
            Finset.mem_range, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hr, _⟩, rfl⟩; exact ⟨r, hr, rfl, rfl⟩
          · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
          Finset.card_range]
      rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_diag] at hcard_prod
      dsimp [L] at hcard_prod ⊢
      nlinarith
    have hoff_bound : ∀ p ∈ offDiag,
        ‖pairTerm p‖ ≤ n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B := by
      intro ⟨r, s⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hrs_mem, hrs_ne⟩
      rcases Finset.mem_product.mp hrs_mem with ⟨hr_lt, hs_lt⟩
      have hr' := Finset.mem_range.mp hr_lt
      have hs' := Finset.mem_range.mp hs_lt
      have hdist_rs : γ < distInt (((r : ℝ) - (s : ℝ)) * t) := by
        rcases lt_or_gt_of_ne hrs_ne with hlt | hgt
        · let m : ℕ := s - r
          have hm_mem : m ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have heq : ((r : ℝ) - (s : ℝ)) * t = -((m : ℝ) * t) := by
            dsimp [m]
            rw [Nat.cast_sub (le_of_lt hlt)]
            ring
          rw [heq, distInt_neg]
          exact hres' m hm_mem
        · let m : ℕ := r - s
          have hm_mem : m ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have heq : ((r : ℝ) - (s : ℝ)) * t = (m : ℝ) * t := by
            dsimp [m]
            rw [Nat.cast_sub (le_of_lt hgt)]
          rw [heq]
          exact hres' m hm_mem
      have htr := norm_sum_tentWeight_one_expChar_le hN hM2_ge_one h2M2_lt hV
        (lt_trans hγ_pos hdist_rs)
      have hmono : n / (4 * (N : ℝ) * (distInt (((r : ℝ) - (s : ℝ)) * t)) ^ 2) ≤
          n / (4 * (N : ℝ) * γ ^ 2) := by
        apply div_le_div_of_nonneg_left (le_of_lt hn_pos)
          (mul_pos (mul_pos (by norm_num) hN_pos) (sq_pos_of_pos hγ_pos))
        have hsq : γ ^ 2 ≤ (distInt (((r : ℝ) - (s : ℝ)) * t)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hγ_pos) (le_of_lt hdist_rs) 2
        exact mul_le_mul_of_nonneg_left hsq (le_of_lt (mul_pos (by norm_num) hN_pos))
      exact le_trans htr (add_le_add hmono (le_refl ((M2 : ℝ) * B)))
    have hoff_re_ge : -((L : ℝ) * (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B)) ≤
        (∑ p ∈ offDiag, pairTerm p).re := by
      have habs : |(∑ p ∈ offDiag, pairTerm p).re| ≤
          (L : ℝ) * (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B) := by
        calc
          |(∑ p ∈ offDiag, pairTerm p).re|
            ≤ ‖∑ p ∈ offDiag, pairTerm p‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ p ∈ offDiag, ‖pairTerm p‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ offDiag, (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B) :=
              Finset.sum_le_sum hoff_bound
          _ = (offDiag.card : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (L : ℝ) * (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B) := by
              rw [hoff_card, Nat.cast_mul]
      exact (abs_le.mp habs).1
    have hlower : (3 / 4 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n) - (L : ℝ) * (M2 : ℝ) * B ≤
        ∑ v ∈ V, tentWeight M2 1 v * F v := by
      rw [hexpand, hpart, Finset.sum_union hdisj, Complex.add_re, hdiag_re]
      have h1 : (1 / (L : ℝ)) *
          ((L : ℝ) * (∑ v ∈ V, tentWeight M2 1 v) -
            (L : ℝ) * (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B)) ≤
          (1 / (L : ℝ)) * ((L : ℝ) * (∑ v ∈ V, tentWeight M2 1 v) +
            (∑ p ∈ offDiag, pairTerm p).re) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcancelL : (1 / (L : ℝ)) *
          ((L : ℝ) * (∑ v ∈ V, tentWeight M2 1 v) -
            (L : ℝ) * (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B)) =
          (∑ v ∈ V, tentWeight M2 1 v) -
            (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2)) - (K : ℝ) * ((M2 : ℝ) * B) := by
        have hL1 : (1 / (L : ℝ)) * (L : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hL_pos)
        calc
          (1 / (L : ℝ)) * ((L : ℝ) * (∑ v ∈ V, tentWeight M2 1 v) -
              (L : ℝ) * (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2) + (M2 : ℝ) * B))
            = ((1 / (L : ℝ)) * (L : ℝ)) * ((∑ v ∈ V, tentWeight M2 1 v) -
                (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2)) - (K : ℝ) * ((M2 : ℝ) * B)) := by ring
          _ = (∑ v ∈ V, tentWeight M2 1 v) -
                (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2)) - (K : ℝ) * ((M2 : ℝ) * B) := by
              rw [hL1, one_mul]
      have hK_γ : (K : ℝ) * (n / (4 * (N : ℝ) * γ ^ 2)) =
          (1 / 4 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n) := by
        dsimp [γ]
        have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsq : (Real.sqrt (K : ℝ) / (M2 : ℝ)) ^ 2 = (K : ℝ) / (M2 : ℝ) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
        rw [hsq]
        have hdiv1 : 4 * (N : ℝ) * ((K : ℝ) / (M2 : ℝ) ^ 2) =
            (K : ℝ) * (4 * (N : ℝ) / (M2 : ℝ) ^ 2) := by ring
        rw [hdiv1, ← mul_div_assoc, mul_div_mul_left _ _ hK_ne]
        have hM2_sq_ne : (M2 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hM2_pos)
        rw [div_eq_iff (div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hN_pos)) hM2_sq_ne)]
        calc
          n = ((M2 : ℝ) ^ 2 / (M2 : ℝ) ^ 2) * ((N : ℝ) / (N : ℝ)) * n := by
            rw [div_self hM2_sq_ne, div_self (ne_of_gt hN_pos)]; ring
          _ = 1 / 4 * ((M2 : ℝ) ^ 2 / (N : ℝ) * n) * (4 * (N : ℝ) / (M2 : ℝ) ^ 2) := by ring
      rw [hcancelL, hK_γ] at h1
      have hsum_low : ((M2 : ℝ) ^ 2 / (N : ℝ)) * n - (M2 : ℝ) * B ≤
          ∑ v ∈ V, tentWeight M2 1 v :=
        (tentWeight_sum_bounds hN hM2_ge_one (le_refl 1) h2M2_lt' hV).1
      have hLK_B : (K : ℝ) * ((M2 : ℝ) * B) + (M2 : ℝ) * B = (L : ℝ) * (M2 : ℝ) * B := by
        dsimp [L]; push_cast; ring
      linarith
    -- Compare `hlower` and `hupper`
    have hgap : (1 / 2 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n) ≤
        ((L : ℝ) + 1 / 4) * (M2 : ℝ) * B := by linarith
    have hB_eq : B = ε * n := by dsimp [ε]; exact (div_mul_cancel₀ B (ne_of_gt hn_pos)).symm
    have hL_eps : ((L : ℝ) + 1 / 4) * ε < 1 / 10 := by
      have hLK : (L : ℝ) = (K : ℝ) + 1 := by dsimp [L]; push_cast; ring
      have h94 : (9 / 4 : ℝ) < 1 / δ ^ 2 := by linarith
      have h1 : (L : ℝ) + 1 / 4 < 2 / δ ^ 2 := by
        have htwo : 2 / δ ^ 2 = 1 / δ ^ 2 + 1 / δ ^ 2 := by ring
        linarith [hK_le, hLK, h94, htwo]
      have h2 : ((L : ℝ) + 1 / 4) * ε < (2 / δ ^ 2) * ε :=
        mul_lt_mul_of_pos_right h1 hε_pos
      have h3 : (2 / δ ^ 2) * ε = 1 / 18 := by
        rw [hδ_sq]
        have : (2 / (36 * ε)) * ε = (1 / 18 : ℝ) * (ε / ε) := by ring
        rw [this, div_self (ne_of_gt hε_pos), mul_one]
      linarith
    have hM2_ratio : (1 / 5 : ℝ) < (M2 : ℝ) / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hN145 : (145 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have hcontra : ((L : ℝ) + 1 / 4) * (M2 : ℝ) * B <
        (1 / 2 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n) := by
      rw [hB_eq]
      have h1 : ((L : ℝ) + 1 / 4) * ε < (M2 : ℝ) / (2 * (N : ℝ)) := by linarith
      have h2 : (((L : ℝ) + 1 / 4) * ε) * ((M2 : ℝ) * n) <
          ((M2 : ℝ) / (2 * (N : ℝ))) * ((M2 : ℝ) * n) :=
        mul_lt_mul_of_pos_right h1 (mul_pos hM2_pos hn_pos)
      calc
        ((L : ℝ) + 1 / 4) * (M2 : ℝ) * (ε * n)
          = (((L : ℝ) + 1 / 4) * ε) * ((M2 : ℝ) * n) := by ring
        _ < ((M2 : ℝ) / (2 * (N : ℝ))) * ((M2 : ℝ) * n) := h2
        _ = (1 / 2 : ℝ) * (((M2 : ℝ) ^ 2 / (N : ℝ)) * n) := by ring
    linarith

/-- Image finset of `ℕ` speeds associated to an ordered positive integer speed tuple
`v : Fin k → ℤ`. -/
def speedFinset {k : ℕ} (v : Fin k → ℤ) : Finset ℕ :=
  Finset.univ.image (fun i ↦ (v i).toNat)

lemma speedFinset_subset_Ico {k N : ℕ} {v : Fin k → ℤ}
    (hv : IsPositiveStrictMono v) (hN : ∀ i : Fin k, v i < (N : ℤ)) :
    speedFinset v ⊆ Finset.Ico 1 N := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  have hpos := hv.1 i
  have hlt := hN i
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

lemma card_speedFinset {k : ℕ} {v : Fin k → ℤ} (hv : IsPositiveStrictMono v) :
    (speedFinset v).card = k := by
  unfold speedFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp at hij
    have hi : (((v i).toNat : ℕ) : ℤ) = v i := Int.toNat_of_nonneg (le_of_lt (hv.1 i))
    have hj : (((v j).toNat : ℕ) : ℤ) = v j := Int.toNat_of_nonneg (le_of_lt (hv.1 j))
    have heq : v i = v j := by rw [← hi, ← hj, hij]
    exact hv.2.injective heq

/-- Tuple version of `maxLoneliness_le_six_sqrt_fourierBiasMod` for ordered positive integer
speeds `0 < v₀ < ⋯ < v_{k-1} < N` using `TruthMines.LonelyRunnerSpectralGap.MaxLonelinessAtMost`. -/
theorem maxLonelinessAtMost_six_sqrt_fourierBiasMod {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N) {v : Fin k → ℤ}
    (hv : IsPositiveStrictMono v) (hbound : ∀ i : Fin k, v i < (N : ℤ)) :
    MaxLonelinessAtMost v (6 * Real.sqrt (fourierBiasMod (speedFinset v) N / (k : ℝ))) := by
  intro t
  have hsub := speedFinset_subset_Ico hv hbound
  have hcard := card_speedFinset hv
  have hne : (speedFinset v).Nonempty := Finset.card_pos.mp (by omega)
  rcases maxLoneliness_le_six_sqrt_fourierBiasMod hN hsub hne t with ⟨x, hx, hdist⟩
  rw [hcard] at hdist
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  have hvi_pos := hv.1 i
  have hcast : (((v i).toNat : ℕ) : ℝ) = (v i : ℝ) := by
    have : (((v i).toNat : ℕ) : ℤ) = v i := Int.toNat_of_nonneg (le_of_lt hvi_pos)
    exact_mod_cast this
  rw [hcast] at hdist
  exact ⟨i, hdist⟩

/-- **Negative Resolution of Perarnau–Serra Open Problem 10 for Chung–Graham Quasirandom Sets**:
for any sequence of nonempty speed sets `V m ⊆ {1, …, N m - 1}` (`N m ≥ 2`) whose nontrivial
`ℤ / (N m)ℤ`-Fourier bias satisfies `B(V m; N m) / |V m| → 0` (covering every positive-density
Chung–Graham `[CG1992]` Theorem 1 `(EXP)` family as well as sparse Fourier-quasirandom families),
for every `ε > 0`, eventually `ML(V m) ≤ ε` (`∀ t : ℝ, ∃ v ∈ V m, distInt (t * v) ≤ ε`). -/
theorem chung_graham_quasirandom_eventually_maxLoneliness_le
    (V : ℕ → Finset ℕ) (N : ℕ → ℕ)
    (hN : ∀ m : ℕ, 2 ≤ N m)
    (hV : ∀ m : ℕ, V m ⊆ Finset.Ico 1 (N m))
    (hne : ∀ m : ℕ, (V m).Nonempty)
    (hqr : Filter.Tendsto
      (fun m ↦ fourierBiasMod (V m) (N m) / ((V m).card : ℝ)) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop, ∀ t : ℝ, ∃ v ∈ V m, distInt (t * (v : ℝ)) ≤ ε := by
  have hη : 0 < (ε / 6) ^ 2 := by positivity
  have hev : ∀ᶠ m in Filter.atTop,
      fourierBiasMod (V m) (N m) / ((V m).card : ℝ) < (ε / 6) ^ 2 :=
    hqr.eventually (gt_mem_nhds hη)
  filter_upwards [hev] with m hm t
  rcases maxLoneliness_le_six_sqrt_fourierBiasMod (hN m) (hV m) (hne m) t with ⟨v, hv, hdist⟩
  refine ⟨v, hv, le_trans hdist ?_⟩
  have hrt : Real.sqrt (fourierBiasMod (V m) (N m) / ((V m).card : ℝ)) ≤ ε / 6 := by
    have := Real.sqrt_le_sqrt (le_of_lt hm)
    rwa [Real.sqrt_sq (by positivity)] at this
  linarith

end TruthMines.LonelyRunnerQuasirandomSidon
