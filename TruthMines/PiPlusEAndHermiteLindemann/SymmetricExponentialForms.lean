import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TruthMines.PiPlusEAndHermiteLindemann.Defs

/-!
# Symmetric Lindemann–Weierstrass Exponential Vanishing Obstruction

Completes the algebraic half of the Hermite–Lindemann–Weierstrass method on top of
`LindemannWeierstrass.exp_polynomial_approx` and
`Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`:

Given any nonzero integer `aZero ≠ 0` and any finite list of pairs `(a, F) : ℤ × ℤ[X]` with
`F.eval 0 ≠ 0`, the `ℤ`-weighted sum of `exp(r)` over `r ∈ F.aroots ℂ` (counted with
multiplicity) can never equal `-(aZero : ℂ)`.
-/

set_option autoImplicit false

noncomputable section

open scoped Nat Polynomial

namespace TruthMines.PiPlusEAndHermiteLindemann

/-! ## Elementary Factorial Dominance over Exponential Growth -/

private lemma pow_div_factorial_eventually_lt (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 1 ≤ p → B ^ p / ((p - 1)! : ℝ) < ε := by
  let M : ℕ := Nat.ceil (2 * B) + 1
  have hBM : 2 * B ≤ (M : ℝ) := by
    have hle : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil (2 * B)
    have hstep : (Nat.ceil (2 * B) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
    exact hle.trans hstep
  have hB_le_half : ∀ k : ℕ, M ≤ k → B / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    intro k hk
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hk_pos]
    have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    linarith
  have hratio : ∀ j : ℕ, B ^ (M + 1 + j) / (((M + j)! : ℕ) : ℝ) ≤
      (B ^ (M + 1) / ((M ! : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hfac : ((M + (j + 1))! : ℝ) = ((M + j + 1 : ℕ) : ℝ) * ((M + j)! : ℝ) := by
        have : M + (j + 1) = (M + j) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hpow : B ^ (M + 1 + (j + 1)) = B ^ (M + 1 + j) * B := by
        have : M + 1 + (j + 1) = (M + 1 + j) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow, hfac]
      have hrew : (B ^ (M + 1 + j) * B) / (((M + j + 1 : ℕ) : ℝ) * ((M + j)! : ℝ)) =
          (B ^ (M + 1 + j) / ((M + j)! : ℝ)) * (B / ((M + j + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have hstep := hB_le_half (M + j) (Nat.le_add_right M j)
      have hmul := mul_le_mul ih hstep (by positivity) (by positivity)
      exact hmul.trans_eq (by rw [pow_succ]; ring)
  let A : ℝ := B ^ (M + 1) / ((M ! : ℕ) : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let K : ℕ := Nat.ceil (A / ε) + 1
  refine ⟨M + 1 + K, fun p hp hp_one => ?_⟩
  let j : ℕ := p - (M + 1)
  have hp_eq : p = M + 1 + j := by omega
  have hp_sub : p - 1 = M + j := by omega
  have hj_ge : K ≤ j := by omega
  rw [hp_sub, hp_eq]
  have h1 := hratio j
  have hhalf_le : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge
  have h2pow_gt : (K : ℝ) < (2 : ℝ) ^ K := by
    exact_mod_cast Nat.lt_two_pow_self (n := K)
  have hK_gt : A / ε < (K : ℝ) := by
    have hle : A / ε ≤ (Nat.ceil (A / ε) : ℝ) := Nat.le_ceil (A / ε)
    have hlt : (Nat.ceil (A / ε) : ℝ) < (K : ℝ) := by
      dsimp [K]; exact_mod_cast Nat.lt_succ_self _
    exact hle.trans_lt hlt
  have hA_lt : A < ε * (2 : ℝ) ^ K := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have := (div_lt_iff₀ hε).mp (hK_gt.trans h2pow_gt)
    linarith
  have hhalf_inv : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by rw [one_div, inv_pow]
  have hAK_lt : A * (1 / 2 : ℝ) ^ K < ε := by
    rw [hhalf_inv]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos2]
    exact hA_lt
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left hhalf_le hA_pos.le).trans_lt hAK_lt)

/-! ## Polynomial Product Helpers over `ℤ[X]` -/

private lemma list_prod_eval_zero_ne_zero (L : List ℤ[X]) (h : ∀ P ∈ L, P.eval 0 ≠ 0) :
    L.prod.eval 0 ≠ 0 := by
  induction L with
  | nil => simp
  | cons P Ps ih =>
    rw [List.prod_cons, Polynomial.eval_mul]
    exact mul_ne_zero (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ))

private lemma leadingCoeff_dvd_of_dvd {P F : ℤ[X]} (hdvd : P ∣ F) :
    P.leadingCoeff ∣ F.leadingCoeff := by
  rcases hdvd with ⟨Q, rfl⟩
  exact ⟨Q.leadingCoeff, Polynomial.leadingCoeff_mul P Q⟩

private lemma mem_aroots_of_dvd {P F : ℤ[X]} (hF : F ≠ 0) (hdvd : P ∣ F)
    {r : ℂ} (hr : r ∈ P.aroots ℂ) : r ∈ F.aroots ℂ := by
  rw [Polynomial.mem_aroots] at hr ⊢
  refine ⟨hF, ?_⟩
  rcases hdvd with ⟨Q, rfl⟩
  rw [map_mul, hr.2, zero_mul]

private lemma list_sum_in_int_range :
    ∀ (xs : List ℂ), (∀ z ∈ xs, z ∈ Set.range (algebraMap ℤ ℂ)) →
      xs.sum ∈ Set.range (algebraMap ℤ ℂ)
  | [], _ => ⟨0, by simp⟩
  | z :: zs, h => by
    rcases h z List.mem_cons_self with ⟨m, hm⟩
    rcases list_sum_in_int_range zs (fun w hw => h w (List.mem_cons_of_mem z hw)) with ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [List.sum_cons, ← hm, ← hn, map_add]

private lemma norm_multiset_sum_le {m : Multiset ℂ} {B : ℝ}
    (h : ∀ z ∈ m, ‖z‖ ≤ B) : ‖m.sum‖ ≤ (m.card : ℝ) * B := by
  revert h
  refine Multiset.induction_on m (by simp) ?_
  intro a s ih hs
  rw [Multiset.sum_cons, Multiset.card_cons]
  push_cast
  have ha : ‖a‖ ≤ B := hs a (Multiset.mem_cons_self a s)
  have hs' : ‖s.sum‖ ≤ (s.card : ℝ) * B :=
    ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
  calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
    _ ≤ B + (s.card : ℝ) * B := add_le_add ha hs'
    _ = ((s.card : ℝ) + 1) * B := by ring

private lemma norm_list_sum_le :
    ∀ (xs : List ℂ) (bs : List ℝ) (hlen : xs.length = bs.length),
      (∀ i : Fin xs.length, ‖xs.get i‖ ≤ bs.get (i.cast hlen)) →
      ‖xs.sum‖ ≤ bs.sum
  | [], [], _, _ => by simp
  | x :: xs, b :: bs, hlen, h => by
    rw [List.sum_cons, List.sum_cons]
    have h0 : ‖x‖ ≤ b := h ⟨0, Nat.zero_lt_succ _⟩
    have htail : ‖xs.sum‖ ≤ bs.sum :=
      norm_list_sum_le xs bs (Nat.succ.inj hlen) (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    exact (norm_add_le _ _).trans (add_le_add h0 htail)

/-! ## Main Theorem: Symmetric Lindemann–Weierstrass Exponential Vanishing Obstruction -/

/-- **Symmetric Lindemann–Weierstrass Exponential Vanishing Obstruction**:
For any nonzero integer `aZero` and any finite list of weighted integer polynomials
`items : List (ℤ × ℤ[X])` whose members satisfy `F(0) ≠ 0`, the `ℤ`-weighted sum of `exp(r)` over
all complex roots `r ∈ F.aroots ℂ` (counted with multiplicity) cannot equal `-(aZero : ℂ)`. -/
theorem symmetric_exponential_form_ne_zero
    (aZero : ℤ) (haZero : aZero ≠ 0)
    (items : List (ℤ × ℤ[X]))
    (hZero : ∀ pair ∈ items, pair.2.eval 0 ≠ 0) :
    (aZero : ℂ) +
      (items.map (fun pair => (pair.1 : ℂ) * ((pair.2.aroots ℂ).map Complex.exp).sum)).sum ≠ 0 := by
  intro hEq
  let F : ℤ[X] := (items.map Prod.snd).prod
  have hF0 : F.eval 0 ≠ 0 :=
    list_prod_eval_zero_ne_zero (items.map Prod.snd) (by
      intro P hP
      rcases List.mem_map.mp hP with ⟨pair, hmem, rfl⟩
      exact hZero pair hmem)
  have hF_ne : F ≠ 0 := fun h => hF0 (by simp [h])
  let L : ℤ := F.leadingCoeff
  have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
  obtain ⟨c, hc_approx⟩ := LindemannWeierstrass.exp_polynomial_approx F hF0
  let B : ℝ := max ((|(L : ℝ)| ^ F.natDegree) * max |c| 1) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let W : ℝ := (items.map (fun pair => |(pair.1 : ℝ)| * ((pair.2.aroots ℂ).card : ℝ))).sum
  have hW_nn : 0 ≤ W := List.sum_nonneg (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨pair, _, rfl⟩
    positivity)
  obtain ⟨N_bound, hN_bound⟩ :=
    pow_div_factorial_eventually_lt B (1 / (W + 1)) hB_pos (by positivity)
  let threshold : ℕ :=
    max (max ((F.eval 0).natAbs + 1) (N_bound + 1))
        (max (aZero.natAbs + 1) (L.natAbs + 1))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes threshold
  have hp_gt_F0 : (F.eval 0).natAbs < p := by
    have : (F.eval 0).natAbs + 1 ≤ threshold :=
      (le_max_left _ _).trans (le_max_left _ _)
    omega
  have hp_ge_N : N_bound ≤ p := by
    have : N_bound + 1 ≤ threshold :=
      (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hp_gt_a0 : aZero.natAbs < p := by
    have : aZero.natAbs + 1 ≤ threshold :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hp_gt_L : L.natAbs < p := by
    have : L.natAbs + 1 ≤ threshold :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  obtain ⟨n_p, hn_p_ndvd, g_p, hg_deg, hg_err⟩ := hc_approx p hp_gt_F0 hp_prime
  let edeg : ℕ := p * F.natDegree
  let K_p : ℤ := L ^ edeg
  have hg_deg_le : g_p.natDegree ≤ edeg := hg_deg.trans (Nat.sub_le _ _)
  -- Each symmetric polynomial evaluation sum scaled by `K_p = L ^ edeg` is an integer
  have h_int_sum :
      (items.map (fun pair =>
        (pair.1 : ℂ) * ((K_p : ℂ) *
          ((pair.2.aroots ℂ).map (fun r => Polynomial.aeval r g_p)).sum))).sum ∈
      Set.range (algebraMap ℤ ℂ) := by
    refine list_sum_in_int_range _ ?_
    intro z hz
    rcases List.mem_map.mp hz with ⟨pair, hpair_mem, rfl⟩
    have hdvd_F : pair.2 ∣ F :=
      List.dvd_prod (List.mem_map.mpr ⟨pair, hpair_mem, rfl⟩)
    have hlc_dvd : pair.2.leadingCoeff ∣ L := leadingCoeff_dvd_of_dvd hdvd_F
    have hsplits : (pair.2.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
    have hmem := Polynomial.pow_smul_sum_map_aroots_aeval_mem_range_algebraMap
      pair.2 g_p L edeg hlc_dvd hg_deg_le hsplits
    rcases hmem with ⟨m_k, hm_k⟩
    refine ⟨pair.1 * m_k, ?_⟩
    simp only [map_mul, eq_intCast] at hm_k ⊢
    rw [zsmul_eq_mul, Int.cast_pow] at hm_k
    dsimp only [K_p]
    rw [Int.cast_pow, ← hm_k]
  rcases h_int_sum with ⟨M_p, hM_p⟩
  simp only [eq_intCast] at hM_p
  let Z_p : ℤ := -(K_p * n_p * aZero) - (p : ℤ) * M_p
  -- Step 1: `Z_p ≠ 0` by prime non-divisibility modulo `p`
  have hZ_ne : Z_p ≠ 0 := by
    intro hZ0
    have hdvd_prod : (p : ℤ) ∣ K_p * n_p * aZero := by
      refine ⟨-M_p, ?_⟩
      dsimp only [Z_p] at hZ0
      linarith
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int_prime.dvd_or_dvd hdvd_prod with h1 | ha0_dvd
    · rcases hp_int_prime.dvd_or_dvd h1 with hK_dvd | hn_dvd
      · have hL_dvd : (p : ℤ) ∣ L := hp_int_prime.dvd_of_dvd_pow hK_dvd
        have hle : p ≤ L.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hL_ne) (Int.natCast_dvd.mp hL_dvd)
        omega
      · exact hn_p_ndvd hn_dvd
    · have hle : p ≤ aZero.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr haZero) (Int.natCast_dvd.mp ha0_dvd)
      omega
  have hZ_norm_ge : (1 : ℝ) ≤ ‖(Z_p : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have hpos : (1 : ℤ) ≤ |Z_p| := Int.one_le_abs hZ_ne
    exact_mod_cast hpos
  -- Step 2: Algebraic identity expressing `(Z_p : ℂ)` as the sum of small analytic remainders
  have hZ_eq :
      (Z_p : ℂ) =
        (items.map (fun pair =>
          (pair.1 : ℂ) * (K_p : ℂ) *
            ((pair.2.aroots ℂ).map (fun r =>
              (n_p : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r g_p)).sum)).sum := by
    have hexp_sum :
        (items.map (fun pair => (pair.1 : ℂ) * ((pair.2.aroots ℂ).map Complex.exp).sum)).sum =
        -(aZero : ℂ) := by
      linear_combination hEq
    have hsplit_list :
        (items.map (fun pair =>
          (pair.1 : ℂ) * (K_p : ℂ) *
            ((pair.2.aroots ℂ).map (fun r =>
              (n_p : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r g_p)).sum)).sum =
        (K_p : ℂ) * (n_p : ℂ) *
          (items.map (fun pair => (pair.1 : ℂ) * ((pair.2.aroots ℂ).map Complex.exp).sum)).sum -
        (p : ℂ) *
          (items.map (fun pair =>
            (pair.1 : ℂ) * ((K_p : ℂ) *
              ((pair.2.aroots ℂ).map (fun r => Polynomial.aeval r g_p)).sum))).sum := by
      clear hexp_sum hM_p hEq
      generalize (K_p : ℂ) = Kc
      clear * -
      induction items with
      | nil => simp
      | cons pair rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        have hms :
            ((pair.2.aroots ℂ).map (fun r =>
              (n_p : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r g_p)).sum =
            (n_p : ℂ) * ((pair.2.aroots ℂ).map Complex.exp).sum -
              (p : ℂ) * ((pair.2.aroots ℂ).map (fun r => Polynomial.aeval r g_p)).sum := by
          refine Multiset.induction_on (pair.2.aroots ℂ) (by simp) ?_
          intro r s ihs
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [ihs]
          ring
        rw [hms]
        ring
    rw [hsplit_list, hexp_sum, ← hM_p]
    dsimp only [Z_p]
    push_cast
    ring
  -- Step 3: Upper bound `‖(Z_p : ℂ)‖ < 1` for the large prime `p`
  let stepErr : ℝ := |(K_p : ℝ)| * (|c| ^ p / ((p - 1)! : ℝ))
  have hstepErr_nn : 0 ≤ stepErr := by dsimp [stepErr]; positivity
  have hZ_norm_le : ‖(Z_p : ℂ)‖ ≤ W * stepErr := by
    rw [hZ_eq]
    have hlist_eq :
        W * stepErr =
          (items.map (fun pair =>
            |(pair.1 : ℝ)| * ((pair.2.aroots ℂ).card : ℝ) * stepErr)).sum := by
      dsimp only [W]
      generalize stepErr = se
      clear * -
      induction items with
      | nil => simp
      | cons pair rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [add_mul, ih, mul_assoc]
    rw [hlist_eq]
    refine norm_list_sum_le _ _ (by simp) ?_
    intro i
    simp only [List.get_eq_getElem, List.getElem_map]
    let pair := items[i.1]'(by simpa using i.2)
    change ‖(pair.1 : ℂ) * (K_p : ℂ) *
        ((pair.2.aroots ℂ).map (fun r =>
          (n_p : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r g_p)).sum‖ ≤
      |(pair.1 : ℝ)| * ((pair.2.aroots ℂ).card : ℝ) * stepErr
    have hpair_mem : pair ∈ items := List.getElem_mem _
    have hdvd_F : pair.2 ∣ F :=
      List.dvd_prod (List.mem_map.mpr ⟨pair, hpair_mem, rfl⟩)
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    have hms_le :
        ‖((pair.2.aroots ℂ).map (fun r =>
            (n_p : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r g_p)).sum‖ ≤
          ((pair.2.aroots ℂ).card : ℝ) * (|c| ^ p / ((p - 1)! : ℝ)) := by
      have hraw := norm_multiset_sum_le
        (m := (pair.2.aroots ℂ).map (fun r =>
          (n_p : ℂ) * Complex.exp r - (p : ℂ) * Polynomial.aeval r g_p))
        (B := |c| ^ p / ((p - 1)! : ℝ)) (by
          intro z hz
          rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
          have hrF : r ∈ F.aroots ℂ := mem_aroots_of_dvd hF_ne hdvd_F hr
          have herr := hg_err hrF
          simp only [zsmul_eq_mul, nsmul_eq_mul] at herr
          exact herr.trans (div_le_div_of_nonneg_right
            ((le_abs_self (c ^ p)).trans_eq (abs_pow c p)) (by positivity)))
      rwa [Multiset.card_map] at hraw
    have hmul := mul_le_mul_of_nonneg_left hms_le
      (mul_nonneg (abs_nonneg (pair.1 : ℝ)) (abs_nonneg (K_p : ℝ)))
    dsimp only [stepErr]
    linarith [show |(pair.1 : ℝ)| * |(K_p : ℝ)| *
        (((pair.2.aroots ℂ).card : ℝ) * (|c| ^ p / ((p - 1)! : ℝ))) =
      |(pair.1 : ℝ)| * ((pair.2.aroots ℂ).card : ℝ) *
        (|(K_p : ℝ)| * (|c| ^ p / ((p - 1)! : ℝ))) by ring]
  have hstepErr_le : stepErr ≤ B ^ p / ((p - 1)! : ℝ) := by
    dsimp only [stepErr, K_p, edeg]
    push_cast
    rw [abs_pow, mul_comm p F.natDegree, pow_mul]
    have hnum : (|(L : ℝ)| ^ F.natDegree) ^ p * |c| ^ p ≤ B ^ p := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      refine (mul_le_mul_of_nonneg_left (le_max_left |c| 1) (by positivity)).trans ?_
      exact le_max_left _ _
    have hrew : (|(L : ℝ)| ^ F.natDegree) ^ p * (|c| ^ p / ((p - 1)! : ℝ)) =
        ((|(L : ℝ)| ^ F.natDegree) ^ p * |c| ^ p) / ((p - 1)! : ℝ) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hB_lt : B ^ p / ((p - 1)! : ℝ) < 1 / (W + 1) :=
    hN_bound p hp_ge_N hp_prime.one_le
  have hZ_lt_one : ‖(Z_p : ℂ)‖ < 1 := by
    have h1 : W * stepErr ≤ W * (B ^ p / ((p - 1)! : ℝ)) :=
      mul_le_mul_of_nonneg_left hstepErr_le hW_nn
    have h2 : W * (B ^ p / ((p - 1)! : ℝ)) ≤ W * (1 / (W + 1)) :=
      mul_le_mul_of_nonneg_left hB_lt.le hW_nn
    have h3 : W * (1 / (W + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    exact (hZ_norm_le.trans (h1.trans h2)).trans_lt h3
  linarith

end TruthMines.PiPlusEAndHermiteLindemann

end
