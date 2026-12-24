module

public import TruthMines.Results.FanoThreefold43Manin.PolyaVinogradov
public import TruthMines.Results.FanoThreefold43Manin.XZRegime2Inner

/-!
# Regime 2 (`Z_lo < X_lo`) Non-Principal Cancellation, Shifted `z`-Grid & Full Dyadic Assembly

Completes the Regime 2 (`Z_lo < X_lo`) hyperbola asymptotic and combines Regime 1 (`X_lo ≤ Z_lo`)
and Regime 2 (`Z_lo < X_lo`) into the universal dyadic hyperbola theorem `abs_discHypSum_sub_cont_le`:
1. Squarefull counting (`card_sqfull_Icc_le`) and `Squarefree + Coprime` Dual Pólya–Vinogradov
   (`abs_sum_sqfree_coprime_chiZ_div_le`),
2. Unified non-principal `quadSublatWeight` cancellation (`abs_regime2_quadWeight_nonPrincipal_le`)
   and its `W ≡ 1` specialization (`sum_Icc_zNsq_quadSublatWeight_le`, discharging `hQuadAvg`),
3. Total variation (`xContZSlice_variation_le`) and `ζ`-shift Lipschitz (`abs_xContZSlice_sub_of_z_shift_le`)
   bounds for `xContZSlice`,
4. Principal character (`u = 1`, `sqfullPart m ≤ M₂_cut B`) shifted `z`-grid comparison to
   `xzLocalDensity (M₀ * n) * contHypInt`, and
5. Unconditional dyadic hyperbola theorem `abs_discHypSum_sub_cont_le` across all `(X_lo, X_hi) × (Z_lo, Z_hi)`.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical
open MeasureTheory

namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Section 1: Cutoffs, Squarefull Counting & Dual Pólya–Vinogradov Sieve -/

/-- Squarefull cofactor cutoff `⌊(log B)³⁶⌋₊` in Regime 2. -/
def M₂_cut (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 36)

/-- Direct-to-Dual Pólya–Vinogradov crossover `Z_lo * ⌊(log B)³⁰⌋₊` in Regime 2. -/
def U_cross (B : ℝ) (Z_lo : ℕ) : ℕ :=
  Z_lo * Nat.floor ((Real.log B) ^ 30)

/-- Square-sieve cutoff `⌊(log B)¹⁰⌋₊` in Dual Pólya–Vinogradov. -/
def A_cut_pv (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 10)

/-- `z`-Möbius cutoff `⌊(log B)⁸⁰⌋₊` in Direct Pólya–Vinogradov. -/
def L_z_pv (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 80)

/-- `z`-Möbius cutoff `⌊(log B)²⁴⌋₊` in Step R2-5 (`u = 1` shifted `z`-grid). -/
def L_z_r2 (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 24)

lemma floor_log_pow_bounds {B : ℝ} (hB : Real.exp 32 ≤ B) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ Nat.floor ((Real.log B) ^ k) ∧
    ((Real.log B) ^ k) / 2 ≤ (Nat.floor ((Real.log B) ^ k) : ℝ) ∧
    (Nat.floor ((Real.log B) ^ k) : ℝ) ≤ (Real.log B) ^ k := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have h2 : (2 : ℝ) ≤ (Real.log B) ^ k := by
    calc (2 : ℝ) ≤ (32 : ℝ) ^ 1 := by norm_num
      _ ≤ (Real.log B) ^ 1 := pow_le_pow_left₀ (by norm_num) hL 1
      _ ≤ (Real.log B) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hpos : 1 ≤ Nat.floor ((Real.log B) ^ k) :=
    Nat.floor_pos.mpr (by linarith)
  have hhi : (Nat.floor ((Real.log B) ^ k) : ℝ) ≤ (Real.log B) ^ k :=
    Nat.floor_le (pow_nonneg hL_pos.le k)
  have hlo : ((Real.log B) ^ k) / 2 ≤ (Nat.floor ((Real.log B) ^ k) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log B) ^ k)
    linarith only [h2, hlt]
  exact ⟨hpos, hlo, hhi⟩

def r2SqfA (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors,
    p ^ ((m.factorization p - (if m.factorization p % 2 = 1 then 3 else 0)) / 2)

def r2SqfB (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors,
    p ^ (if m.factorization p % 2 = 1 then 1 else 0)

private lemma r2SqfAB_eq {m : ℕ} (hm : IsSquarefullNat m) :
    1 ≤ r2SqfA m ∧ 1 ≤ r2SqfB m ∧ (r2SqfA m) ^ 2 * (r2SqfB m) ^ 3 = m := by
  obtain ⟨hm1, hsqf⟩ := hm
  have hm0 : m ≠ 0 := by omega
  have ha1 : 1 ≤ r2SqfA m :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hb1 : 1 ≤ r2SqfB m :=
    Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have heq : (r2SqfA m) ^ 2 * (r2SqfB m) ^ 3 = m := by
    unfold r2SqfA r2SqfB
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    calc (∏ p ∈ m.primeFactors,
            (p ^ ((m.factorization p - (if m.factorization p % 2 = 1 then 3 else 0)) / 2)) ^ 2 *
              (p ^ (if m.factorization p % 2 = 1 then 1 else 0)) ^ 3)
        = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have h2 : 2 ≤ m.factorization p := hsqf p hp
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          by_cases hodd : m.factorization p % 2 = 1
          · simp only [hodd, ↓reduceIte]; omega
          · simp only [hodd, ↓reduceIte]; omega
      _ = m := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hm0
  exact ⟨ha1, hb1, heq⟩

/-- Number of squarefull integers in `[1, M]` is bounded by `√M · (1 + log M)`. -/
lemma card_sqfull_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    (((Finset.Icc 1 M).filter IsSquarefullNat).card : ℝ) ≤
      Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  set K := Nat.sqrt M
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr hM
  let Target : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K).biUnion fun a =>
      (Finset.Icc 1 (K / a)).image fun b => (a, b)
  let φ : ℕ → ℕ × ℕ := fun m => (r2SqfA m, r2SqfB m)
  have hφ_inj : Set.InjOn φ (((Finset.Icc 1 M).filter IsSquarefullNat : Finset ℕ) : Set ℕ) := by
    intro m₁ h₁ m₂ h₂ heq
    have e1 := (r2SqfAB_eq (Finset.mem_filter.mp h₁).2).2.2
    have e2 := (r2SqfAB_eq (Finset.mem_filter.mp h₂).2).2.2
    have ha : r2SqfA m₁ = r2SqfA m₂ := congrArg Prod.fst heq
    have hb : r2SqfB m₁ = r2SqfB m₂ := congrArg Prod.snd heq
    rw [← e1, ← e2, ha, hb]
  have hφ_sub : ((Finset.Icc 1 M).filter IsSquarefullNat).image φ ⊆ Target := by
    intro ab hab
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hab
    obtain ⟨hm_icc, hsqf⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hm_hi⟩ := Finset.mem_Icc.mp hm_icc
    obtain ⟨ha1, hb1, heq⟩ := r2SqfAB_eq hsqf
    have hab_sq : (r2SqfA m * r2SqfB m) * (r2SqfA m * r2SqfB m) ≤ M := by
      calc (r2SqfA m * r2SqfB m) * (r2SqfA m * r2SqfB m)
          = (r2SqfA m) ^ 2 * ((r2SqfB m) ^ 2 * 1) := by ring
        _ ≤ (r2SqfA m) ^ 2 * ((r2SqfB m) ^ 2 * r2SqfB m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb1)
        _ = (r2SqfA m) ^ 2 * (r2SqfB m) ^ 3 := by ring
        _ = m := heq
        _ ≤ M := hm_hi
    have hab_K : r2SqfA m * r2SqfB m ≤ K := Nat.le_sqrt.mpr hab_sq
    have ha_K : r2SqfA m ≤ K := (Nat.le_mul_of_pos_right _ hb1).trans hab_K
    have hb_Ka : r2SqfB m ≤ K / r2SqfA m :=
      (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hab_K)
    exact Finset.mem_biUnion.mpr ⟨r2SqfA m, Finset.mem_Icc.mpr ⟨ha1, ha_K⟩,
      Finset.mem_image.mpr ⟨r2SqfB m, Finset.mem_Icc.mpr ⟨hb1, hb_Ka⟩, rfl⟩⟩
  have hcard_le :
      (((Finset.Icc 1 M).filter IsSquarefullNat).card : ℝ) ≤ (Target.card : ℝ) := by
    have h1 : ((Finset.Icc 1 M).filter IsSquarefullNat).card ≤ Target.card := by
      rw [← Finset.card_image_of_injOn hφ_inj]
      exact Finset.card_le_card hφ_sub
    exact_mod_cast h1
  have htarget_le : (Target.card : ℝ) ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) := by
    have hc : Target.card ≤ ∑ a ∈ Finset.Icc 1 K, (K / a) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
      exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
    calc (Target.card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ ∑ a ∈ Finset.Icc 1 K, ((K : ℝ) / (a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
          rw [le_div_iff₀ ha_pos]
          exact_mod_cast Nat.div_mul_le_self K a
      _ = (K : ℝ) * ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hK1) (Nat.cast_nonneg K)
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (M : ℝ) := by
    have hsq : ((K : ℝ) ^ 2) ≤ (M : ℝ) := by
      have : K * K ≤ M := Nat.sqrt_le M
      calc ((K : ℝ) ^ 2) = ((K * K : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (M : ℝ) := by exact_mod_cast this
    calc (K : ℝ) = Real.sqrt ((K : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg K)).symm
      _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hsq
  have hK_le_M : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sqrt_le_self M
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlog_nn : 0 ≤ 1 + Real.log (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith [Real.log_nonneg this]
  exact (hcard_le.trans htarget_le).trans
    (mul_le_mul hK_le_sqrt
      (add_le_add le_rfl (Real.log_le_log hK_pos_r hK_le_M))
      hlog_nn (Real.sqrt_nonneg _))

private lemma ceilDiv_le_iff_le_mul {A B t : ℕ} (hB : 1 ≤ B) :
    (A + B - 1) / B ≤ t ↔ A ≤ B * t := by
  constructor
  · intro h
    have hdiv := Nat.div_add_mod (A + B - 1) B
    have hmod : (A + B - 1) % B < B := Nat.mod_lt _ (by omega)
    have hmul : B * ((A + B - 1) / B) ≤ B * t := Nat.mul_le_mul_left B h
    omega
  · intro h
    have hlt : A + B - 1 < B * (t + 1) := by
      have : B * (t + 1) = B * t + B := by ring
      omega
    have hdiv_lt : (A + B - 1) / B < t + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hlt)
    omega

/-- Square-divisor Möbius sieve `∑_{a=1}^K [a² ∣ k] μ(a) = [Squarefree k]` for `1 ≤ k ≤ K`. -/
lemma sum_moebius_sq_dvd_eq {k K : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (∑ a ∈ Finset.Icc 1 K,
        if a ^ 2 ∣ k then (ArithmeticFunction.moebius a : ℝ) else 0) =
      if Squarefree k then (1 : ℝ) else 0 := by
  obtain ⟨s, d₀, hsd_eq, hsqf₀⟩ := exists_sq_mul_squarefree k
  have hs_pos : 1 ≤ s := by
    by_contra h0; have hs0 : s = 0 := by omega
    rw [hs0] at hsd_eq; simp at hsd_eq; omega
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0; have hd0 : d₀ = 0 := by omega
    rw [hd0, mul_zero] at hsd_eq; omega
  have hs_le_k : s ≤ k := by
    rw [← hsd_eq]
    calc s ≤ s * s := Nat.le_mul_of_pos_right s hs_pos
      _ = s ^ 2 := (sq s).symm
      _ ≤ s ^ 2 * d₀ := Nat.le_mul_of_pos_right _ hd₀_pos
  have hdvd_iff : ∀ a : ℕ, 1 ≤ a → (a ^ 2 ∣ k ↔ a ∣ s) := by
    intro a ha1
    rw [← hsd_eq]
    constructor
    · intro h
      set g := Nat.gcd a s
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a s) ha1
      set a' := a / g
      set s' := s / g
      have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a s)).symm
      have hs_eq : s = g * s' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)).symm
      have hcop : Nat.Coprime a' s' := Nat.coprime_div_gcd_div_gcd hg_pos
      have h2 : (g ^ 2) * (a' ^ 2) ∣ (g ^ 2) * (s' ^ 2 * d₀) := by
        have h' : (g * a') ^ 2 ∣ (g * s') ^ 2 * d₀ := by rwa [← ha_eq, ← hs_eq]
        have l1 : (g * a') ^ 2 = (g ^ 2) * (a' ^ 2) := by ring
        have l2 : (g * s') ^ 2 * d₀ = (g ^ 2) * (s' ^ 2 * d₀) := by ring
        rwa [l1, l2] at h'
      have ha'2_dvd : a' ^ 2 ∣ s' ^ 2 * d₀ :=
        (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hg_pos)).mp h2
      have ha'2_d₀ : a' ^ 2 ∣ d₀ := (hcop.pow 2 2).dvd_of_dvd_mul_left ha'2_dvd
      have hunit : IsUnit a' := hsqf₀ a' (by rwa [← sq])
      have ha'1 : a' = 1 := Nat.isUnit_iff.mp hunit
      rw [ha_eq, ha'1, mul_one]
      exact Nat.gcd_dvd_right a s
    · intro h
      exact (pow_dvd_pow_of_dvd h 2).trans (dvd_mul_right (s ^ 2) d₀)
  have hfilt : (Finset.Icc 1 K).filter (fun a => a ^ 2 ∣ k) = s.divisors := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨ha1, _⟩, ha2⟩
      exact ⟨(hdvd_iff a ha1).mp ha2, by omega⟩
    · rintro ⟨has, _⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos has hs_pos
      exact ⟨⟨ha1, (Nat.le_of_dvd hs_pos has).trans (hs_le_k.trans hkK)⟩,
        (hdvd_iff a ha1).mpr has⟩
  have hsqf_iff : Squarefree k ↔ s = 1 := by
    rw [← hsd_eq]
    constructor
    · intro h
      have hu : IsUnit s := h s ⟨d₀, by ring⟩
      exact Nat.isUnit_iff.mp hu
    · intro hs1
      rw [hs1, one_pow, one_mul]
      exact hsqf₀
  rw [← Finset.sum_filter, hfilt]
  have hmz :=
    congrArg (fun f : ArithmeticFunction ℤ => f s) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
  have hc := congrArg (Int.cast (R := ℝ)) hmz
  by_cases hs1 : s = 1
  · have hsk : Squarefree k := hsqf_iff.mpr hs1
    simp only [hs1, hsk, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc
  · have hnsk : ¬ Squarefree k := fun h => hs1 (hsqf_iff.mp h)
    simp only [hs1, hnsk, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc

/-- Coprimality Möbius sieve `∑_{b ∣ Q} [b ∣ k] μ(b) = [Coprime k Q]` for `1 ≤ Q`. -/
lemma sum_moebius_coprime_dvd_eq (k : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ b ∈ Q.divisors,
        if b ∣ k then (ArithmeticFunction.moebius b : ℝ) else 0) =
      if Nat.Coprime k Q then (1 : ℝ) else 0 := by
  set g := Nat.gcd k Q
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right k Q) hQ
  have hfilt : Q.divisors.filter (fun b => b ∣ k) = g.divisors := by
    ext b
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hbQ, _⟩, hbk⟩
      exact ⟨Nat.dvd_gcd hbk hbQ, by omega⟩
    · rintro ⟨hbg, _⟩
      exact ⟨⟨hbg.trans (Nat.gcd_dvd_right k Q), by omega⟩, hbg.trans (Nat.gcd_dvd_left k Q)⟩
  rw [← Finset.sum_filter, hfilt]
  have hmz :=
    congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
  have hc := congrArg (Int.cast (R := ℝ)) hmz
  change _ = if g = 1 then (1 : ℝ) else 0
  by_cases hg1 : g = 1
  · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc
  · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc

/-- **Dual Pólya–Vinogradov on `Squarefree` + `Coprime` Multiples**:
For any nonzero non-square integer `D`, `1 ≤ M₁'`, `1 ≤ R₀`, `1 ≤ K₁`, and cutoff `1 ≤ A_cut`,
summing `chiZ D (M₁' * k') / (M₁' * k')` over `k' ∈ [K₁, K₂]` with `Squarefree (M₁' * k')` and
`Nat.Coprime (M₁' * k') R₀` cancels to `O(A_cut * τ(M₁' * R₀) * √|D| log|D| / (M₁' * K₁) + log K₂ / (M₁' * A_cut))`. -/
lemma abs_sum_sqfree_coprime_chiZ_div_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D)
    {M₁' R₀ K₁ K₂ A_cut : ℕ} (hM₁' : 1 ≤ M₁') (hR₀ : 1 ≤ R₀)
    (hK₁ : 1 ≤ K₁) (hA : 1 ≤ A_cut) :
    |(∑ k' ∈ (Finset.Icc K₁ K₂).filter
          (fun k' => Squarefree (M₁' * k') ∧ Nat.Coprime (M₁' * k') R₀),
        (chiZ D (M₁' * k') : ℝ) / ((M₁' * k' : ℕ) : ℝ))| ≤
      (if K₁ ≤ K₂ then
        ((A_cut : ℝ) * (((M₁' * R₀).divisors.card : ℕ) : ℝ) *
          (16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ))))) /
          ((M₁' : ℝ) * (K₁ : ℝ)) +
        (1 + Real.log (K₂ : ℝ)) / ((M₁' : ℝ) * (A_cut : ℝ))
      else 0) := by
  by_cases hK12 : K₁ ≤ K₂
  · simp only [hK12, ↓reduceIte]
    have hK₂_ge1 : 1 ≤ K₂ := hK₁.trans hK12
    have hD_pos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
    have hlogD_nn : 0 ≤ 1 + Real.log (4 * (D.natAbs : ℝ)) := by
      have : (1 : ℝ) ≤ 4 * (D.natAbs : ℝ) := by
        have : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast hD_pos
        linarith
      linarith [Real.log_nonneg this]
    have hlogK_nn : 0 ≤ 1 + Real.log (K₂ : ℝ) := by
      have : (1 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂_ge1
      linarith [Real.log_nonneg this]
    have hM₁'_r : (0 : ℝ) < (M₁' : ℝ) := by exact_mod_cast hM₁'
    have hK₁_r : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁
    have hA_r : (0 : ℝ) < (A_cut : ℝ) := by exact_mod_cast hA
    by_cases hM_ok : Squarefree M₁' ∧ Nat.Coprime M₁' R₀
    · obtain ⟨hM_sqf, hM_cop⟩ := hM_ok
      set Q := M₁' * R₀
      have hQ1 : 1 ≤ Q := Nat.mul_pos hM₁' hR₀
      have hfilt_eq :
          (Finset.Icc K₁ K₂).filter
            (fun k' => Squarefree (M₁' * k') ∧ Nat.Coprime (M₁' * k') R₀) =
          (Finset.Icc K₁ K₂).filter
            (fun k' => Squarefree k' ∧ Nat.Coprime k' Q) := by
        refine Finset.filter_congr fun k' _ => ?_
        constructor
        · rintro ⟨hsqf_mk, hcop_mk⟩
          have hsqf_k : Squarefree k' := hsqf_mk.squarefree_of_dvd (dvd_mul_left k' M₁')
          have hcop_R : Nat.Coprime k' R₀ := hcop_mk.coprime_dvd_left (dvd_mul_left k' M₁')
          have hcop_M : Nat.Coprime k' M₁' := by
            refine Nat.coprime_of_dvd' fun p _ hpk hpM => ?_
            have hu : IsUnit p := hsqf_mk p ⟨(M₁' / p) * (k' / p), by
              calc M₁' * k' = (p * (M₁' / p)) * (p * (k' / p)) := by
                    rw [Nat.mul_div_cancel' hpM, Nat.mul_div_cancel' hpk]
                _ = p * p * ((M₁' / p) * (k' / p)) := by ring⟩
            exact dvd_of_eq (Nat.isUnit_iff.mp hu)
          exact ⟨hsqf_k, hcop_M.mul_right hcop_R⟩
        · rintro ⟨hsqf_k, hcop_Q⟩
          have hcop_M : Nat.Coprime k' M₁' := hcop_Q.coprime_dvd_right (dvd_mul_right M₁' R₀)
          have hcop_R : Nat.Coprime k' R₀ := hcop_Q.coprime_dvd_right (dvd_mul_left R₀ M₁')
          exact ⟨(Nat.squarefree_mul hcop_M.symm).mpr ⟨hM_sqf, hsqf_k⟩,
            hM_cop.mul_left hcop_R⟩
      rw [hfilt_eq]
      let f_k (k' : ℕ) : ℝ := (chiZ D (M₁' * k') : ℝ) / ((M₁' * k' : ℕ) : ℝ)
      have hexpand_a :
          (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => Squarefree k' ∧ Nat.Coprime k' Q), f_k k') =
            ∑ a ∈ Finset.Icc 1 K₂,
              (ArithmeticFunction.moebius a : ℝ) *
                (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                  f_k k') := by
        rw [Finset.sum_filter]
        calc (∑ k' ∈ Finset.Icc K₁ K₂, if Squarefree k' ∧ Nat.Coprime k' Q then f_k k' else 0)
            = ∑ k' ∈ Finset.Icc K₁ K₂,
                (if Squarefree k' then (1 : ℝ) else 0) *
                  (if Nat.Coprime k' Q then f_k k' else 0) := by
              refine Finset.sum_congr rfl fun k' _ => ?_
              by_cases h1 : Squarefree k' <;> by_cases h2 : Nat.Coprime k' Q <;> simp [h1, h2]
          _ = ∑ k' ∈ Finset.Icc K₁ K₂,
                ∑ a ∈ Finset.Icc 1 K₂,
                  (ArithmeticFunction.moebius a : ℝ) *
                    (if a ^ 2 ∣ k' ∧ Nat.Coprime k' Q then f_k k' else 0) := by
              refine Finset.sum_congr rfl fun k' hk' => ?_
              obtain ⟨hk'1, hk'2⟩ := Finset.mem_Icc.mp hk'
              rw [← sum_moebius_sq_dvd_eq (hK₁.trans hk'1) hk'2, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases h1 : a ^ 2 ∣ k' <;> by_cases h2 : Nat.Coprime k' Q <;> simp [h1, h2]
          _ = ∑ a ∈ Finset.Icc 1 K₂,
                (ArithmeticFunction.moebius a : ℝ) *
                  (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                    f_k k') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.mul_sum, ← Finset.sum_filter]
      rw [hexpand_a]
      set A_min := min A_cut K₂
      have hunion_a : Finset.Icc 1 K₂ = Finset.Icc 1 A_min ∪ Finset.Ioc A_min K₂ := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, A_min]; omega
      have hdisj_a : Disjoint (Finset.Icc 1 A_min) (Finset.Ioc A_min K₂) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hunion_a, Finset.sum_union hdisj_a]
      -- Head `1 ≤ a ≤ min A_cut K₂`
      let B_pv : ℝ := 16 * Real.sqrt (D.natAbs : ℝ) * (1 + Real.log (4 * (D.natAbs : ℝ)))
      have hBpv_nn : 0 ≤ B_pv := by dsimp [B_pv]; positivity
      have hhead_pt : ∀ a ∈ Finset.Icc 1 A_min,
          |(ArithmeticFunction.moebius a : ℝ) *
              (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                f_k k')| ≤
            (((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ)) := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        by_cases ha_cop : Nat.Coprime a Q
        · have hexp_b :
              (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                  f_k k') =
                ∑ b ∈ Q.divisors,
                  (ArithmeticFunction.moebius b : ℝ) *
                    ((chiZ D (M₁' * (a ^ 2 * b)) : ℝ) / ((M₁' * (a ^ 2 * b) : ℕ) : ℝ)) *
                    (∑ k₂ ∈ Finset.Icc ((K₁ + (a ^ 2 * b) - 1) / (a ^ 2 * b))
                        (K₂ / (a ^ 2 * b)),
                      (chiZ D k₂ : ℝ) / (k₂ : ℝ)) := by
            have ha2_pos : 1 ≤ a ^ 2 := Nat.pow_pos ha1
            let L₁ := (K₁ + a ^ 2 - 1) / (a ^ 2)
            let L₂ := K₂ / (a ^ 2)
            have hbij1 :
                (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                    f_k k') =
                  ∑ k₁ ∈ Finset.Icc L₁ L₂,
                    (if Nat.Coprime k₁ Q then (1 : ℝ) else 0) * f_k (a ^ 2 * k₁) := by
              simp_rw [ite_mul, one_mul, zero_mul]
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun k' _ => k' / (a ^ 2)) ?_ ?_ ?_ ?_
              · intro k' hk'
                obtain ⟨hk'_icc, ha2_dvd, hcop_k'⟩ := Finset.mem_filter.mp hk'
                obtain ⟨hk'1, hk'2⟩ := Finset.mem_Icc.mp hk'_icc
                have hmul : a ^ 2 * (k' / (a ^ 2)) = k' := Nat.mul_div_cancel' ha2_dvd
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨(ceilDiv_le_iff_le_mul ha2_pos).mpr (hmul.symm ▸ hk'1),
                   Nat.div_le_div_right hk'2⟩, ?_⟩
                exact hcop_k'.coprime_dvd_left ⟨a ^ 2, by rw [mul_comm, hmul]⟩
              · intro k₁' h₁ k₂' h₂ heq
                have hd1 := (Finset.mem_filter.mp h₁).2.1
                have hd2 := (Finset.mem_filter.mp h₂).2.1
                calc k₁' = a ^ 2 * (k₁' / (a ^ 2)) := (Nat.mul_div_cancel' hd1).symm
                  _ = a ^ 2 * (k₂' / (a ^ 2)) := by rw [heq]
                  _ = k₂' := Nat.mul_div_cancel' hd2
              · intro k₁ hk₁
                obtain ⟨hk₁_icc, hcop_k₁⟩ := Finset.mem_filter.mp hk₁
                obtain ⟨hk₁_lo, hk₁_hi⟩ := Finset.mem_Icc.mp hk₁_icc
                refine ⟨a ^ 2 * k₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨(ceilDiv_le_iff_le_mul ha2_pos).mp hk₁_lo, ?_⟩,
                  dvd_mul_right (a ^ 2) k₁, (ha_cop.pow_left 2).mul_left hcop_k₁⟩,
                  Nat.mul_div_right k₁ ha2_pos⟩
                calc a ^ 2 * k₁ ≤ a ^ 2 * (K₂ / (a ^ 2)) := Nat.mul_le_mul_left _ hk₁_hi
                  _ ≤ K₂ := Nat.mul_div_le K₂ (a ^ 2)
              · intro k' hk'
                rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk').2.1]
            rw [hbij1]
            have hswap_b :
                (∑ k₁ ∈ Finset.Icc L₁ L₂,
                    (if Nat.Coprime k₁ Q then (1 : ℝ) else 0) * f_k (a ^ 2 * k₁)) =
                  ∑ b ∈ Q.divisors,
                    (ArithmeticFunction.moebius b : ℝ) *
                      ∑ k₁ ∈ (Finset.Icc L₁ L₂).filter (fun k₁ => b ∣ k₁), f_k (a ^ 2 * k₁) := by
              calc (∑ k₁ ∈ Finset.Icc L₁ L₂,
                      (if Nat.Coprime k₁ Q then (1 : ℝ) else 0) * f_k (a ^ 2 * k₁))
                  = ∑ k₁ ∈ Finset.Icc L₁ L₂,
                      ∑ b ∈ Q.divisors,
                        (ArithmeticFunction.moebius b : ℝ) *
                          (if b ∣ k₁ then f_k (a ^ 2 * k₁) else 0) := by
                    refine Finset.sum_congr rfl fun k₁ _ => ?_
                    rw [← sum_moebius_coprime_dvd_eq k₁ hQ1, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    by_cases hb : b ∣ k₁ <;> simp [hb]
                _ = ∑ b ∈ Q.divisors,
                      (ArithmeticFunction.moebius b : ℝ) *
                        ∑ k₁ ∈ (Finset.Icc L₁ L₂).filter (fun k₁ => b ∣ k₁), f_k (a ^ 2 * k₁) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [← Finset.mul_sum, ← Finset.sum_filter]
            rw [hswap_b]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
            have hab_pos : 1 ≤ a ^ 2 * b := Nat.mul_pos ha2_pos hb_pos
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k₁ _ => k₁ / b) ?_ ?_ ?_ ?_
            · intro k₁ hk₁
              obtain ⟨hk₁_icc, hb_dvd⟩ := Finset.mem_filter.mp hk₁
              obtain ⟨hk₁_lo, hk₁_hi⟩ := Finset.mem_Icc.mp hk₁_icc
              have hmul_b : b * (k₁ / b) = k₁ := Nat.mul_div_cancel' hb_dvd
              have hlo_k : K₁ ≤ (a ^ 2 * b) * (k₁ / b) := by
                rw [mul_assoc, hmul_b]
                exact (ceilDiv_le_iff_le_mul ha2_pos).mp hk₁_lo
              have hhi_k : k₁ / b ≤ K₂ / (a ^ 2 * b) := by
                rw [← Nat.div_div_eq_div_mul]
                exact Nat.div_le_div_right hk₁_hi
              exact Finset.mem_Icc.mpr ⟨(ceilDiv_le_iff_le_mul hab_pos).mpr hlo_k, hhi_k⟩
            · intro u₁ h₁ u₂ h₂ heq
              have hd1 := (Finset.mem_filter.mp h₁).2
              have hd2 := (Finset.mem_filter.mp h₂).2
              calc u₁ = b * (u₁ / b) := (Nat.mul_div_cancel' hd1).symm
                _ = b * (u₂ / b) := by rw [heq]
                _ = u₂ := Nat.mul_div_cancel' hd2
            · intro k₂ hk₂
              obtain ⟨hk₂_lo, hk₂_hi⟩ := Finset.mem_Icc.mp hk₂
              have hlo_ab : K₁ ≤ a ^ 2 * (b * k₂) := by
                rw [← mul_assoc]
                exact (ceilDiv_le_iff_le_mul hab_pos).mp hk₂_lo
              have hhi_b : b * k₂ ≤ L₂ := by
                dsimp [L₂]
                have : k₂ ≤ L₂ / b := by
                  dsimp [L₂]; rwa [Nat.div_div_eq_div_mul]
                calc b * k₂ ≤ b * (L₂ / b) := Nat.mul_le_mul_left b this
                  _ ≤ L₂ := Nat.mul_div_le L₂ b
              refine ⟨b * k₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                ⟨(ceilDiv_le_iff_le_mul ha2_pos).mpr hlo_ab, hhi_b⟩, dvd_mul_right b k₂⟩,
                Nat.mul_div_right k₂ hb_pos⟩
            · intro k₁ hk₁
              have hb_dvd := (Finset.mem_filter.mp hk₁).2
              have hmul_b : b * (k₁ / b) = k₁ := Nat.mul_div_cancel' hb_dvd
              dsimp only [f_k]
              have hmk : M₁' * (a ^ 2 * k₁) = (M₁' * (a ^ 2 * b)) * (k₁ / b) := by
                calc M₁' * (a ^ 2 * k₁) = M₁' * (a ^ 2 * (b * (k₁ / b))) := by rw [hmul_b]
                  _ = (M₁' * (a ^ 2 * b)) * (k₁ / b) := by ring
              rw [hmk, chiZ_mul]
              push_cast; ring
          rw [abs_mul, hexp_b]
          have hb_pt : ∀ b ∈ Q.divisors,
              |(ArithmeticFunction.moebius b : ℝ) *
                  ((chiZ D (M₁' * (a ^ 2 * b)) : ℝ) / ((M₁' * (a ^ 2 * b) : ℕ) : ℝ)) *
                  (∑ k₂ ∈ Finset.Icc ((K₁ + (a ^ 2 * b) - 1) / (a ^ 2 * b))
                      (K₂ / (a ^ 2 * b)),
                    (chiZ D k₂ : ℝ) / (k₂ : ℝ))| ≤
                B_pv / ((M₁' : ℝ) * (K₁ : ℝ)) := by
            intro b hb
            have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
            have hab_pos : 1 ≤ a ^ 2 * b := Nat.mul_pos (Nat.pow_pos ha1) hb_pos
            set K₁' := (K₁ + (a ^ 2 * b) - 1) / (a ^ 2 * b)
            have hK₁'_mul : K₁ ≤ (a ^ 2 * b) * K₁' :=
              (ceilDiv_le_iff_le_mul hab_pos).mp le_rfl
            have hK₁'_pos : 1 ≤ K₁' :=
              Nat.pos_of_ne_zero fun hk0 => by
                rw [hk0, mul_zero] at hK₁'_mul; exact (by omega : K₁ ≠ 0) (Nat.eq_zero_of_le_zero hK₁'_mul)
            have hpv := abs_sum_chiZ_div_Icc_polya_le hD hnsq hK₁'_pos (K₂ / (a ^ 2 * b))
            have hχ_le :
                |((chiZ D (M₁' * (a ^ 2 * b)) : ℝ) / ((M₁' * (a ^ 2 * b) : ℕ) : ℝ))| ≤
                  1 / ((M₁' * (a ^ 2 * b) : ℕ) : ℝ) := by
              rw [abs_div, (abs_of_nonneg (Nat.cast_nonneg (M₁' * (a ^ 2 * b))) : |((M₁' * (a ^ 2 * b) : ℕ) : ℝ)| = _)]
              exact div_le_div_of_nonneg_right (abs_chiZ_le_one D _) (Nat.cast_nonneg _)
            have hden_ge : (M₁' : ℝ) * (K₁ : ℝ) ≤ ((M₁' * (a ^ 2 * b) : ℕ) : ℝ) * (K₁' : ℝ) := by
              have : M₁' * K₁ ≤ (M₁' * (a ^ 2 * b)) * K₁' := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left M₁' hK₁'_mul
              exact_mod_cast this
            rw [abs_mul, abs_mul]
            calc |(ArithmeticFunction.moebius b : ℝ)| *
                    |((chiZ D (M₁' * (a ^ 2 * b)) : ℝ) / ((M₁' * (a ^ 2 * b) : ℕ) : ℝ))| *
                    |(∑ k₂ ∈ Finset.Icc K₁' (K₂ / (a ^ 2 * b)), (chiZ D k₂ : ℝ) / (k₂ : ℝ))|
                ≤ 1 * (1 / ((M₁' * (a ^ 2 * b) : ℕ) : ℝ)) * (B_pv / (K₁' : ℝ)) :=
                  mul_le_mul
                    (mul_le_mul (abs_moebius_cast_le_one b) hχ_le (abs_nonneg _) zero_le_one)
                    hpv (abs_nonneg _) (by positivity)
              _ = B_pv / (((M₁' * (a ^ 2 * b) : ℕ) : ℝ) * (K₁' : ℝ)) := by ring
              _ ≤ B_pv / ((M₁' : ℝ) * (K₁ : ℝ)) :=
                  div_le_div_of_nonneg_left hBpv_nn (by positivity) hden_ge
          calc |(ArithmeticFunction.moebius a : ℝ)| * |(∑ b ∈ Q.divisors, _)|
              ≤ 1 * (∑ b ∈ Q.divisors, B_pv / ((M₁' : ℝ) * (K₁ : ℝ))) :=
                mul_le_mul (abs_moebius_cast_le_one a)
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb_pt))
                  (abs_nonneg _) zero_le_one
            _ = (((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ)) := by
                rw [one_mul, Finset.sum_const, nsmul_eq_mul]; ring
        · have hempty :
              (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro k' hk'
            obtain ⟨_, ha2_dvd, hcop_k'⟩ := Finset.mem_filter.mp hk'
            have ha_dvd_a2 : a ∣ a ^ 2 := ⟨a, sq a⟩
            exact ha_cop (hcop_k'.coprime_dvd_left (ha_dvd_a2.trans ha2_dvd))
          rw [hempty, Finset.sum_empty, mul_zero, abs_zero]
          positivity
      have hhead_le :
          |(∑ a ∈ Finset.Icc 1 A_min,
              (ArithmeticFunction.moebius a : ℝ) *
                (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                  f_k k'))| ≤
            ((A_cut : ℝ) * ((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ)) := by
        have hcard_Amin : ((Finset.Icc 1 A_min).card : ℝ) ≤ (A_cut : ℝ) := by
          have : (Finset.Icc 1 A_min).card ≤ A_cut := by
            rw [Nat.card_Icc]; have : A_min ≤ A_cut := min_le_left _ _; omega
          exact_mod_cast this
        calc |(∑ a ∈ Finset.Icc 1 A_min, _)|
            ≤ ∑ _a ∈ Finset.Icc 1 A_min,
                (((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hhead_pt)
          _ = ((Finset.Icc 1 A_min).card : ℝ) *
                ((((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A_cut : ℝ) * ((((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_Amin (by positivity)
          _ = ((A_cut : ℝ) * ((Q.divisors.card : ℕ) : ℝ) * B_pv) / ((M₁' : ℝ) * (K₁ : ℝ)) := by
              ring
      -- Tail `a > min A_cut K₂`
      have htail_le :
          |(∑ a ∈ Finset.Ioc A_min K₂,
              (ArithmeticFunction.moebius a : ℝ) *
                (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                  f_k k'))| ≤
            (1 + Real.log (K₂ : ℝ)) / ((M₁' : ℝ) * (A_cut : ℝ)) := by
        by_cases hAK : A_cut < K₂
        · have hAmin_eq : A_min = A_cut := min_eq_left hAK.le
          rw [hAmin_eq]
          have htail_pt : ∀ a ∈ Finset.Ioc A_cut K₂,
              |(ArithmeticFunction.moebius a : ℝ) *
                  (∑ k' ∈ (Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                    f_k k')| ≤
                ((1 + Real.log (K₂ : ℝ)) / (M₁' : ℝ)) * ((1 : ℝ) / ((a : ℝ) ^ 2)) := by
            intro a ha
            obtain ⟨ha_gt, ha_hi⟩ := Finset.mem_Ioc.mp ha
            have ha1 : 1 ≤ a := le_trans hA ha_gt.le
            have ha2_pos : 1 ≤ a ^ 2 := Nat.pow_pos ha1
            let φ_a : ℕ → ℕ := fun k' => k' / (a ^ 2)
            have hφ_inj :
                Set.InjOn φ_a
                  (((Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q) :
                    Finset ℕ) : Set ℕ) := by
              intro u₁ h₁ u₂ h₂ heq
              have hd1 := (Finset.mem_filter.mp h₁).2.1
              have hd2 := (Finset.mem_filter.mp h₂).2.1
              calc u₁ = a ^ 2 * (u₁ / (a ^ 2)) := (Nat.mul_div_cancel' hd1).symm
                _ = a ^ 2 * (u₂ / (a ^ 2)) := by dsimp only [φ_a] at heq; rw [heq]
                _ = u₂ := Nat.mul_div_cancel' hd2
            have hφ_sub :
                ((Finset.Icc K₁ K₂).filter (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q)).image φ_a ⊆
                  Finset.Icc 1 K₂ := by
              intro k₁ hk₁
              obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk₁
              obtain ⟨hk'_icc, ha2_dvd, _⟩ := Finset.mem_filter.mp hk'
              obtain ⟨hk'1, hk'2⟩ := Finset.mem_Icc.mp hk'_icc
              exact Finset.mem_Icc.mpr
                ⟨Nat.div_pos (Nat.le_of_dvd (hK₁.trans hk'1) ha2_dvd) ha2_pos,
                 (Nat.div_le_self k' (a ^ 2)).trans hk'2⟩
            have hfk_le : ∀ k' ∈ (Finset.Icc K₁ K₂).filter
                (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                |f_k k'| ≤ ((1 : ℝ) / ((M₁' : ℝ) * ((a : ℝ) ^ 2))) * ((1 : ℝ) / (φ_a k' : ℝ)) := by
              intro k' hk'
              have ha2_dvd := (Finset.mem_filter.mp hk').2.1
              have hk'_eq : k' = a ^ 2 * φ_a k' := (Nat.mul_div_cancel' ha2_dvd).symm
              dsimp only [f_k]
              rw [abs_div, (abs_of_nonneg (Nat.cast_nonneg (M₁' * k')) : |((M₁' * k' : ℕ) : ℝ)| = _)]
              calc |(chiZ D (M₁' * k') : ℝ)| / ((M₁' * k' : ℕ) : ℝ)
                  ≤ 1 / ((M₁' * (a ^ 2 * φ_a k') : ℕ) : ℝ) := by
                    rw [← hk'_eq]
                    exact div_le_div_of_nonneg_right (abs_chiZ_le_one D _) (Nat.cast_nonneg _)
                _ = ((1 : ℝ) / ((M₁' : ℝ) * ((a : ℝ) ^ 2))) * ((1 : ℝ) / (φ_a k' : ℝ)) := by
                    push_cast; ring
            rw [abs_mul]
            calc |(ArithmeticFunction.moebius a : ℝ)| * |(∑ k' ∈ _, f_k k')|
                ≤ 1 * (∑ k' ∈ (Finset.Icc K₁ K₂).filter
                    (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q),
                    ((1 : ℝ) / ((M₁' : ℝ) * ((a : ℝ) ^ 2))) * ((1 : ℝ) / (φ_a k' : ℝ))) :=
                  mul_le_mul (abs_moebius_cast_le_one a)
                    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hfk_le))
                    (abs_nonneg _) zero_le_one
              _ = ((1 : ℝ) / ((M₁' : ℝ) * ((a : ℝ) ^ 2))) *
                    (∑ k₁ ∈ ((Finset.Icc K₁ K₂).filter
                      (fun k' => a ^ 2 ∣ k' ∧ Nat.Coprime k' Q)).image φ_a,
                      (1 : ℝ) / (k₁ : ℝ)) := by
                  rw [one_mul, ← Finset.mul_sum, Finset.sum_image hφ_inj]
              _ ≤ ((1 : ℝ) / ((M₁' : ℝ) * ((a : ℝ) ^ 2))) *
                    (∑ k₁ ∈ Finset.Icc 1 K₂, (1 : ℝ) / (k₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => by positivity))
                    (by positivity)
              _ ≤ ((1 : ℝ) / ((M₁' : ℝ) * ((a : ℝ) ^ 2))) * (1 + Real.log (K₂ : ℝ)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hK₂_ge1) (by positivity)
              _ = ((1 + Real.log (K₂ : ℝ)) / (M₁' : ℝ)) * ((1 : ℝ) / ((a : ℝ) ^ 2)) := by ring
          calc |(∑ a ∈ Finset.Ioc A_cut K₂, _)|
              ≤ ∑ a ∈ Finset.Ioc A_cut K₂,
                  ((1 + Real.log (K₂ : ℝ)) / (M₁' : ℝ)) * ((1 : ℝ) / ((a : ℝ) ^ 2)) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum htail_pt)
            _ = ((1 + Real.log (K₂ : ℝ)) / (M₁' : ℝ)) *
                  (∑ a ∈ Finset.Ioc A_cut K₂, (1 : ℝ) / ((a : ℝ) ^ 2)) := by
                rw [← Finset.mul_sum]
            _ ≤ ((1 + Real.log (K₂ : ℝ)) / (M₁' : ℝ)) * (1 / (A_cut : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hA) (by positivity)
            _ = (1 + Real.log (K₂ : ℝ)) / ((M₁' : ℝ) * (A_cut : ℝ)) := by ring
        · have hAmin_eq : A_min = K₂ := min_eq_right (le_of_not_gt hAK)
          rw [hAmin_eq, Finset.Ioc_self, Finset.sum_empty, abs_zero]
          positivity
      exact (abs_add_le _ _).trans (add_le_add hhead_le htail_le)
    · have hempty :
          (Finset.Icc K₁ K₂).filter
            (fun k' => Squarefree (M₁' * k') ∧ Nat.Coprime (M₁' * k') R₀) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k' hk'
        obtain ⟨_, hsqf_mk, hcop_mk⟩ := Finset.mem_filter.mp hk'
        exact hM_ok ⟨hsqf_mk.squarefree_of_dvd (dvd_mul_right M₁' k'),
          hcop_mk.coprime_dvd_left (dvd_mul_right M₁' k')⟩
      rw [hempty, Finset.sum_empty, abs_zero]
      positivity
  · simp only [hK12, ↓reduceIte, Finset.Icc_eq_empty hK12, Finset.filter_empty,
      Finset.sum_empty, abs_zero, le_refl]

/-! ### Section 2: Unified Non-Principal `quadSublatWeight` Cancellation & `hQuadAvg` -/

/-- Uniqueness of the `sqfreeUnitary * sqfullPart` factorization:
if `Squarefree m₁`, `IsSquarefullNat m₂`, and `Nat.Coprime m₁ m₂`, then
`sqfreeUnitary (m₁ * m₂) = m₁` and `sqfullPart (m₁ * m₂) = m₂`. -/
lemma sqfreeUnitary_sqfullPart_of_coprime {m₁ m₂ : ℕ}
    (hm₁_pos : 1 ≤ m₁) (hm₁_sqf : Squarefree m₁)
    (hm₂_sqfull : IsSquarefullNat m₂) (hcop : Nat.Coprime m₁ m₂) :
    sqfreeUnitary (m₁ * m₂) = m₁ ∧ sqfullPart (m₁ * m₂) = m₂ := by
  obtain ⟨hm₂_pos, hm₂_val⟩ := hm₂_sqfull
  have hm_pos : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁_pos hm₂_pos
  have hm10 : m₁ ≠ 0 := by omega
  have hm20 : m₂ ≠ 0 := by omega
  have hm0 : m₁ * m₂ ≠ 0 := by omega
  have hfac_mul := Nat.factorization_mul hm10 hm20
  have hP1 : (m₁ * m₂).primeFactors.filter (fun p => (m₁ * m₂).factorization p = 1) =
      m₁.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp_pr, hp_dvd, _⟩, hval1⟩
      rcases hp_pr.dvd_mul.mp hp_dvd with hp1 | hp2
      · exact ⟨hp_pr, hp1, hm10⟩
      · exfalso
        have hp_m2 : p ∈ m₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp2, hm20⟩
        have hge2 : 2 ≤ m₂.factorization p := hm₂_val p hp_m2
        have hadd : (m₁ * m₂).factorization p = m₁.factorization p + m₂.factorization p := by
          rw [hfac_mul, Finsupp.add_apply]
        omega
    · rintro ⟨hp_pr, hp1, _⟩
      have hp_not2 : ¬ (p ∣ m₂) := fun hp2 =>
        hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2)
      have hv1 : m₁.factorization p = 1 := by
        have hge1 : 1 ≤ m₁.factorization p := hp_pr.factorization_pos_of_dvd hm10 hp1
        by_contra hne1
        have hge2 : 2 ≤ m₁.factorization p := by omega
        have hp2_dvd : p ^ 2 ∣ m₁ :=
          (Nat.pow_dvd_pow p hge2).trans (Nat.ordProj_dvd m₁ p)
        rcases hp2_dvd with ⟨c, hc⟩
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hm₁_sqf p ⟨c, by rw [sq] at hc; exact hc⟩))
      have hv2 : m₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not2
      have hadd : (m₁ * m₂).factorization p = 1 := by
        rw [hfac_mul, Finsupp.add_apply, hv1, hv2]
      exact ⟨⟨hp_pr, dvd_mul_of_dvd_left hp1 m₂, hm0⟩, hadd⟩
  have h1 : sqfreeUnitary (m₁ * m₂) = m₁ := by
    unfold sqfreeUnitary
    rw [hP1]
    have hpow1 : (∏ p ∈ m₁.primeFactors, p) = ∏ p ∈ m₁.primeFactors, p ^ (m₁.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp1 := Nat.dvd_of_mem_primeFactors hp
      have hv1 : m₁.factorization p = 1 := by
        have hge1 : 1 ≤ m₁.factorization p := hp_pr.factorization_pos_of_dvd hm10 hp1
        by_contra hne1
        have hge2 : 2 ≤ m₁.factorization p := by omega
        rcases (Nat.pow_dvd_pow p hge2).trans (Nat.ordProj_dvd m₁ p) with ⟨c, hc⟩
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hm₁_sqf p ⟨c, by rw [sq] at hc; exact hc⟩))
      rw [hv1, pow_one]
    rw [hpow1]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm10
  have h2 : sqfullPart (m₁ * m₂) = m₂ := by
    have hmul := (sqfreeUnitary_sqfullPart_props hm_pos).2.2.1
    rw [h1] at hmul
    exact Nat.eq_of_mul_eq_mul_left hm₁_pos hmul
  exact ⟨h1, h2⟩

/-- **Part A (`sqfullPart (M₁ * n) > M₂_cut B`)**:
Total contribution of all `1 ≤ n ≤ N₁` whose modulus `M₁ * n` has large squarefull part
`sqfullPart (M₁ * n) > M₂_cut B` is `O(divisorsPow16Const * Z_lo² * W_sup / (log B)⁶)`. -/
private lemma abs_regime2_sqfull_tail_le {B W_sup : ℝ}
    (hB : Real.exp 32 ≤ B) (hW_sup_nn : 0 ≤ W_sup)
    {X_hi Z_lo Z_hi M₁ N₁ : ℕ}
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_lo : 1 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₁ : 1 ≤ M₁) (hN₁ : N₁ ≤ hypNMax X_hi Z_hi M₁)
    (W : ℕ → (ℤ × ℤ) → ℝ)
    (hW_sup : ∀ n ∈ Finset.Icc 1 N₁, ∀ z ∈ canonNonSqZFinset Z_lo Z_hi, |W n z| ≤ W_sup) :
    |(∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => M₂_cut B < sqfullPart (M₁ * n)),
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          quadSublatWeight z (M₁ * n) * W n z)| ≤
      (6000 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  rcases eq_zero_or_pos N₁ with rfl | hN₁_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.filter_empty,
      Finset.sum_empty, abs_zero]
    positivity
  · let M_max : ℕ := 2 * (Nat.floor B + 1) ^ 3
    have hMmax_pos : 1 ≤ M_max := Nat.succ_le_of_lt (by dsimp [M_max]; positivity)
    have hMn_le : ∀ n ∈ Finset.Icc 1 N₁, M₁ * n ≤ M_max := by
      intro n hn
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hsq : (n * n) * M₁ ≤ 2 * X_hi ^ 2 * Z_hi :=
        (Nat.le_div_iff_mul_le hM₁).mp (Nat.le_sqrt.mp (hn_hi.trans hN₁))
      calc M₁ * n ≤ M₁ * (n * n) := Nat.mul_le_mul_left M₁ (Nat.le_mul_of_pos_left n hn1)
        _ = (n * n) * M₁ := mul_comm _ _
        _ ≤ 2 * X_hi ^ 2 * Z_hi := hsq
        _ ≤ 2 * (Nat.floor B) ^ 2 * Nat.floor B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B
        _ ≤ M_max := by
            dsimp [M_max]
            have h1 : Nat.floor B ≤ Nat.floor B + 1 := Nat.le_succ _
            calc 2 * (Nat.floor B) ^ 2 * Nat.floor B
                ≤ 2 * (Nat.floor B + 1) ^ 2 * (Nat.floor B + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)) h1
              _ = 2 * (Nat.floor B + 1) ^ 3 := by ring
    have hlogM : 1 + Real.log (M_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : (Nat.floor B + 1 : ℝ) ≤ 2 * B := by
        have hb1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
        linarith
      have hM_le : (M_max : ℝ) ≤ 16 * (B ^ 3) := by
        dsimp [M_max]
        calc ((2 * (Nat.floor B + 1) ^ 3 : ℕ) : ℝ)
            = 2 * (((Nat.floor B : ℝ) + 1) ^ 3) := by push_cast; ring
          _ ≤ 2 * ((2 * B) ^ 3) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) zero_le_two
          _ = 16 * (B ^ 3) := by ring
      have hlog16 : Real.log 16 ≤ 4 := by
        have : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 :=
            (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
          _ = 4 := Real.log_exp 4
      have hl : Real.log (M_max : ℝ) ≤ 4 + 3 * Real.log B := by
        calc Real.log (M_max : ℝ) ≤ Real.log (16 * (B ^ 3)) :=
              Real.log_le_log (by exact_mod_cast hMmax_pos) hM_le
          _ = Real.log 16 + Real.log (B ^ 3) :=
              Real.log_mul (by norm_num) (pow_ne_zero 3 hB_pos.ne')
          _ = Real.log 16 + 3 * Real.log B := by rw [Real.log_pow]; ring
          _ ≤ 4 + 3 * Real.log B := by linarith only [hlog16]
      linarith only [hl, hL]
    have hS_box : canonNonSqZFinset Z_lo Z_hi ⊆ intBox2 Z_hi := fun z hz =>
      (canonNonSqZFinset_props hZ_lo hz).1
    have hS_prim : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
        Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 := fun z hz => by
      obtain ⟨_, _, hc, h1, h2, _, _, _⟩ := canonNonSqZFinset_props hZ_lo hz
      exact ⟨hc, h1, h2⟩
    have hZhi_sq : ((Z_hi : ℝ) ^ 2) ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
      have h1 : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      linarith only [h2]
    let N_filt := (Finset.Icc 1 N₁).filter (fun n => M₂_cut B < sqfullPart (M₁ * n))
    let ψ : ℕ → ℕ × ℕ := fun n => (sqfullPart (M₁ * n), sqfreeUnitary (M₁ * n))
    let Grid_tail : Finset (ℕ × ℕ) :=
      ((Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max
    have hψ_inj : Set.InjOn ψ (N_filt : Set ℕ) := by
      intro n₁ h₁ n₂ h₂ heq
      have hm1 : 1 ≤ M₁ * n₁ := Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).1
      have hm2 : 1 ≤ M₁ * n₂ := Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).1
      have hmul1 := (sqfreeUnitary_sqfullPart_props hm1).2.2.1
      have hmul2 := (sqfreeUnitary_sqfullPart_props hm2).2.2.1
      have ha : sqfullPart (M₁ * n₁) = sqfullPart (M₁ * n₂) := congrArg Prod.fst heq
      have hb : sqfreeUnitary (M₁ * n₁) = sqfreeUnitary (M₁ * n₂) := congrArg Prod.snd heq
      have hM_eq : M₁ * n₁ = M₁ * n₂ := by rw [← hmul1, ← hmul2, ha, hb]
      exact Nat.eq_of_mul_eq_mul_left hM₁ hM_eq
    have hψ_sub : N_filt.image ψ ⊆ Grid_tail := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hn_icc, hgt⟩ := Finset.mem_filter.mp hn
      have hm1 : 1 ≤ M₁ * n := Nat.mul_pos hM₁ (Finset.mem_Icc.mp hn_icc).1
      obtain ⟨hu1, hf1, hmul, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm1
      have hMn : M₁ * n ≤ M_max := hMn_le n hn_icc
      have hf_hi : sqfullPart (M₁ * n) ≤ M_max :=
        (Nat.le_mul_of_pos_left _ hu1).trans (hmul.trans_le hMn)
      have hu_hi : sqfreeUnitary (M₁ * n) ≤ M_max :=
        (Nat.le_mul_of_pos_right _ hf1).trans (hmul.trans_le hMn)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hgt, hf_hi⟩,
          isSquarefullNat_sqfullPart hm1⟩,
         Finset.mem_Icc.mpr ⟨hu1, hu_hi⟩⟩
    have hpt_n : ∀ n ∈ N_filt,
        |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z)| ≤
          (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
            (((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4) / ((ψ n).1 : ℝ)) *
            ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) := by
      intro n hn
      obtain ⟨hn_icc, _⟩ := Finset.mem_filter.mp hn
      have hm1 : 1 ≤ M₁ * n := Nat.mul_pos hM₁ (Finset.mem_Icc.mp hn_icc).1
      obtain ⟨hu_pos, hf_pos, _, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm1
      have hpt_z : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
          |quadSublatWeight z (M₁ * n) * W n z| ≤
            quadSublatWeight z (ψ n).1 *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) * W_sup := by
        intro z hz
        obtain ⟨_, _, hcop, hz1, hz2, _, _, _⟩ := canonNonSqZFinset_props hZ_lo hz
        have hqw_nn : 0 ≤ quadSublatWeight z (M₁ * n) := by
          unfold quadSublatWeight; exact quadSublatListWeight_nonneg _
        rw [abs_mul, (abs_of_nonneg hqw_nn : |quadSublatWeight z (M₁ * n)| = _),
            quadSublatWeight_eq_sqfull_mul_sum_chiZ hcop hz1 hz2 hm1]
        have hχ_sum :
            (∑ u ∈ (ψ n).2.divisors, (chiZ (z.1 * z.2) u : ℝ)) ≤
              (((ψ n).2.divisors.card : ℕ) : ℝ) := by
          calc (∑ u ∈ (ψ n).2.divisors, (chiZ (z.1 * z.2) u : ℝ))
              ≤ ∑ u ∈ (ψ n).2.divisors, |(chiZ (z.1 * z.2) u : ℝ)| :=
                Finset.sum_le_sum fun u _ => le_abs_self _
            _ ≤ ∑ _u ∈ (ψ n).2.divisors, (1 : ℝ) :=
                Finset.sum_le_sum fun u _ => abs_chiZ_le_one _ u
            _ = (((ψ n).2.divisors.card : ℕ) : ℝ) := by simp
        have hqw_le :
            quadSublatWeight z (sqfullPart (M₁ * n)) *
              ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors, (chiZ (z.1 * z.2) u : ℝ)) ≤
            quadSublatWeight z (ψ n).1 *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) := by
          dsimp only [ψ]
          calc quadSublatWeight z (sqfullPart (M₁ * n)) *
                  ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
                  (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors, (chiZ (z.1 * z.2) u : ℝ))
              ≤ quadSublatWeight z (sqfullPart (M₁ * n)) *
                  ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
                  (((sqfreeUnitary (M₁ * n)).divisors.card : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hχ_sum
                  (mul_nonneg (quadSublatListWeight_nonneg _) (by positivity))
            _ = quadSublatWeight z (sqfullPart (M₁ * n)) *
                  ((((sqfreeUnitary (M₁ * n)).divisors.card : ℕ) : ℝ) /
                    (sqfreeUnitary (M₁ * n) : ℝ)) := by ring
        exact mul_le_mul hqw_le (hW_sup n hn_icc z hz) (abs_nonneg _)
          (mul_nonneg (quadSublatListWeight_nonneg _) (by positivity))
      have hz_box := sum_zBox_quadSublatWeight_le hf_pos Z_hi hS_box hS_prim
      calc |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z)|
          ≤ ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              quadSublatWeight z (ψ n).1 *
                ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) * W_sup :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_z)
        _ = (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (ψ n).1) *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) * W_sup := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ ((4 * ((Z_hi : ℝ) ^ 2) * ((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4)) / ((ψ n).1 : ℝ)) *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) * W_sup :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hz_box (by positivity)) hW_sup_nn
        _ ≤ ((16 * ((Z_lo : ℝ) ^ 2) * ((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4)) / ((ψ n).1 : ℝ)) *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) * W_sup :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [hZhi_sq]) (by positivity))
                  (Nat.cast_nonneg _))
                (by positivity))
              hW_sup_nn
        _ = (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
              (((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4) / ((ψ n).1 : ℝ)) *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) := by ring
    have hq4_M2 : (Real.log B) ^ 9 ≤ Real.sqrt (Real.sqrt ((M₂_cut B + 1 : ℕ) : ℝ)) := by
      set q := Real.sqrt (Real.sqrt ((M₂_cut B + 1 : ℕ) : ℝ))
      have hq4 : q ^ 4 = ((M₂_cut B + 1 : ℕ) : ℝ) := by
        have : q ^ 4 = (q ^ 2) ^ 2 := by ring
        dsimp [q]
        rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      have hl4 : ((Real.log B) ^ 9) ^ 4 ≤ q ^ 4 := by
        rw [pow_mul_eq_r2 (m := 9) (n := 4) (k := 36) (by omega), hq4]
        unfold M₂_cut
        push_cast
        exact (Nat.lt_floor_add_one ((Real.log B) ^ 36)).le
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
        (by omega : 4 ≠ 0)).not_ge hl4
    have hm₂_sum :
        (∑ m₂ ∈ (Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat,
            (((m₂.divisors.card : ℕ) : ℝ) ^ 4) / (m₂ : ℝ)) ≤
          (15 * divisorsPow16Const) / ((Real.log B) ^ 8) := by
      have h1 := sum_sqfull_divisors_pow4_div_le (M := M₂_cut B + 1) (N := M_max)
        (by omega) hMmax_pos
      calc (∑ m₂ ∈ (Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat,
              (((m₂.divisors.card : ℕ) : ℝ) ^ 4) / (m₂ : ℝ))
          ≤ (3 * divisorsPow16Const * (1 + Real.log (M_max : ℝ))) /
              Real.sqrt (Real.sqrt ((M₂_cut B + 1 : ℕ) : ℝ)) := h1
        _ ≤ (3 * divisorsPow16Const * (5 * Real.log B)) / ((Real.log B) ^ 9) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hlogM (by positivity))
              (pow_pos hL_pos 9) hq4_M2
        _ = (15 * divisorsPow16Const) / ((Real.log B) ^ 8) := by
            have h9 : (Real.log B) ^ 9 = ((Real.log B) ^ 8) * Real.log B := by
              rw [← pow_succ]
            rw [h9]
            have h8_ne : (Real.log B) ^ 8 ≠ 0 := pow_ne_zero 8 hL_pos.ne'
            field_simp [h8_ne, hL_pos.ne']; ring
    have hm₁_sum :
        (∑ m₁ ∈ Finset.Icc 1 M_max, ((m₁.divisors.card : ℕ) : ℝ) / (m₁ : ℝ)) ≤
          25 * ((Real.log B) ^ 2) := by
      have h1 := sum_divisors_pow_div_Icc_le 1 hMmax_pos
      simp only [pow_one] at h1
      have hnn : 0 ≤ 1 + Real.log (M_max : ℝ) := by
        have : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hMmax_pos
        linarith [Real.log_nonneg this]
      calc (∑ m₁ ∈ Finset.Icc 1 M_max, ((m₁.divisors.card : ℕ) : ℝ) / (m₁ : ℝ))
          ≤ (1 + Real.log (M_max : ℝ)) ^ 2 := h1
        _ ≤ (5 * Real.log B) ^ 2 := pow_le_pow_left₀ hnn hlogM 2
        _ = 25 * ((Real.log B) ^ 2) := by ring
    calc |(∑ n ∈ N_filt, ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z)|
        ≤ ∑ n ∈ N_filt,
            (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
              (((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4) / ((ψ n).1 : ℝ)) *
              ((((ψ n).2.divisors.card : ℕ) : ℝ) / ((ψ n).2 : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_n)
      _ = (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
            (∑ p ∈ N_filt.image ψ,
              ((((p.1.divisors.card : ℕ) : ℝ) ^ 4) / (p.1 : ℝ)) *
                (((p.2.divisors.card : ℕ) : ℝ) / (p.2 : ℝ))) := by
          rw [Finset.sum_image hψ_inj, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
            (∑ p ∈ Grid_tail,
              ((((p.1.divisors.card : ℕ) : ℝ) ^ 4) / (p.1 : ℝ)) *
                (((p.2.divisors.card : ℕ) : ℝ) / (p.2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hψ_sub (fun _ _ _ => by positivity))
            (by positivity)
      _ = (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
            ((∑ m₂ ∈ (Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat,
                (((m₂.divisors.card : ℕ) : ℝ) ^ 4) / (m₂ : ℝ)) *
              (∑ m₁ ∈ Finset.Icc 1 M_max, ((m₁.divisors.card : ℕ) : ℝ) / (m₁ : ℝ))) := by
          dsimp only [Grid_tail]
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (16 * ((Z_lo : ℝ) ^ 2) * W_sup) *
            (((15 * divisorsPow16Const) / ((Real.log B) ^ 8)) * (25 * ((Real.log B) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hm₂_sum hm₁_sum
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
            (by positivity)
      _ = (6000 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6) := by
          have h8 : (Real.log B) ^ 8 = ((Real.log B) ^ 6) * ((Real.log B) ^ 2) :=
            (pow_add_eq_r2 (m := 6) (n := 2) (k := 8) (by omega)).symm
          rw [h8]
          have h6_ne : (Real.log B) ^ 6 ≠ 0 := pow_ne_zero 6 hL_pos.ne'
          have h2_ne : (Real.log B) ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
          field_simp [h6_ne, h2_ne]; ring

/-- General Abel-summation inequality on `Finset.Icc 1 N`:
`|∑_{n=1}^N c(n) w(n)| ≤ P_max * (W_sup + W_var)`. -/
lemma abs_abel_sum_Icc_le (c w : ℕ → ℝ) {N : ℕ} {P_max W_sup W_var : ℝ}
    (hP_nn : 0 ≤ P_max) (hWs_nn : 0 ≤ W_sup) (hWv_nn : 0 ≤ W_var)
    (hP : ∀ T ∈ Finset.Icc 1 N, |(∑ n ∈ Finset.Icc 1 T, c n)| ≤ P_max)
    (hWs : ∀ n ∈ Finset.Icc 1 N, |w n| ≤ W_sup)
    (hWv : (∑ j ∈ Finset.Icc 1 (N - 1), |w (j + 1) - w j|) ≤ W_var) :
    |(∑ n ∈ Finset.Icc 1 N, c n * w n)| ≤ P_max * (W_sup + W_var) := by
  rcases N with _ | K
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, abs_zero]
    positivity
  · let P (t : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 t, c n
    have hident : ∀ k : ℕ,
        (∑ n ∈ Finset.Icc 1 (k + 1), c n * w n) =
          P (k + 1) * w (k + 1) +
            ∑ j ∈ Finset.Icc 1 k, P j * (w j - w (j + 1)) := by
      intro k
      induction k with
      | zero =>
        simp [P]
      | succ k ih =>
        have hsplit_n : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_n : (k + 2) ∉ Finset.Icc 1 (k + 1) := by simp
        have hsplit_j : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_j : (k + 1) ∉ Finset.Icc 1 k := by simp
        have hP_step : P (k + 2) = c (k + 2) + P (k + 1) := by
          dsimp only [P]
          rw [hsplit_n, Finset.sum_insert hnot_n]
        rw [hsplit_n, Finset.sum_insert hnot_n, ih, hsplit_j, Finset.sum_insert hnot_j, hP_step]
        ring
    rw [hident K]
    have h1 : |P (K + 1) * w (K + 1)| ≤ P_max * W_sup := by
      rw [abs_mul]
      have hmem : K + 1 ∈ Finset.Icc 1 (K + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      exact mul_le_mul (hP (K + 1) hmem) (hWs (K + 1) hmem) (abs_nonneg _) hP_nn
    have h2 : |(∑ j ∈ Finset.Icc 1 K, P j * (w j - w (j + 1)))| ≤ P_max * W_var := by
      calc |(∑ j ∈ Finset.Icc 1 K, P j * (w j - w (j + 1)))|
          ≤ ∑ j ∈ Finset.Icc 1 K, |P j * (w j - w (j + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 K, P_max * |w (j + 1) - w j| := by
            refine Finset.sum_le_sum fun j hj => ?_
            obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right
              (hP j (Finset.mem_Icc.mpr ⟨hj1, hjK.trans (Nat.le_succ K)⟩))
              (abs_nonneg _)
        _ = P_max * ∑ j ∈ Finset.Icc 1 (K + 1 - 1), |w (j + 1) - w j| := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ P_max * W_var := mul_le_mul_of_nonneg_left hWv hP_nn
    calc |P (K + 1) * w (K + 1) + ∑ j ∈ Finset.Icc 1 K, P j * (w j - w (j + 1))|
        ≤ |P (K + 1) * w (K + 1)| + |(∑ j ∈ Finset.Icc 1 K, P j * (w j - w (j + 1)))| :=
          abs_add_le _ _
      _ ≤ P_max * W_sup + P_max * W_var := add_le_add h1 h2
      _ = P_max * (W_sup + W_var) := by ring

/-- Exact `(n, u) ↔ ((m₂, v), k')` partial-sum reindexing for Dual Pólya–Vinogradov (Part C). -/
private lemma dual_pv_partial_sum_eq_mv_sum (B : ℝ)
    {Z_lo M₁ N₁ M_max T : ℕ}
    (hM₁ : 1 ≤ M₁) (hT_hi : T ≤ N₁)
    (hMn_le : ∀ n ∈ Finset.Icc 1 N₁, M₁ * n ≤ M_max)
    (z : ℤ × ℤ) :
    let MV_set : Finset (ℕ × ℕ) :=
      (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ
        ((Finset.Icc 1 M_max).filter Squarefree)).filter
        fun mv => Nat.Coprime mv.2 mv.1
    let g_mv (mv : ℕ × ℕ) : ℕ := Nat.gcd M₁ (mv.1 * mv.2)
    let M₁'_mv (mv : ℕ × ℕ) : ℕ := M₁ / g_mv mv
    let q_mv (mv : ℕ × ℕ) : ℕ := (mv.1 * mv.2) / g_mv mv
    let K₁_mv (mv : ℕ × ℕ) : ℕ := U_cross B Z_lo / M₁'_mv mv + 1
    let K₂_mv (mv : ℕ × ℕ) : ℕ := T / q_mv mv
    (∑ n ∈ Finset.Icc 1 T,
      (if sqfullPart (M₁ * n) ≤ M₂_cut B then
        modQuadWeight (sqfullPart (M₁ * n)) z *
          ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
          (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
            (chiZ (z.1 * z.2) u : ℝ))
      else 0)) =
    ∑ mv ∈ MV_set,
      modQuadWeight mv.1 z * ((1 : ℝ) / (mv.2 : ℝ)) *
        (∑ k' ∈ (Finset.Icc (K₁_mv mv) (K₂_mv mv)).filter
            (fun k' => Squarefree (M₁'_mv mv * k') ∧
              Nat.Coprime (M₁'_mv mv * k') (mv.1 * mv.2)),
          (chiZ (z.1 * z.2) (M₁'_mv mv * k') : ℝ) /
            ((M₁'_mv mv * k' : ℕ) : ℝ)) := by
  intro MV_set g_mv M₁'_mv q_mv K₁_mv K₂_mv
  let cTerm (z₀ : ℤ × ℤ) (n : ℕ) : ℝ :=
    if sqfullPart (M₁ * n) ≤ M₂_cut B then
      modQuadWeight (sqfullPart (M₁ * n)) z₀ *
        ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
        (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
          (chiZ (z₀.1 * z₀.2) u : ℝ))
    else 0
  change (∑ n ∈ Finset.Icc 1 T, cTerm z n) = _
  let LeftPairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 T).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B)).biUnion fun n =>
      ((sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u)).image
        fun u => (n, u)
  let RightPairs : Finset ((ℕ × ℕ) × ℕ) :=
    MV_set.biUnion fun mv =>
      ((Finset.Icc (K₁_mv mv) (K₂_mv mv)).filter
        (fun k' => Squarefree (M₁'_mv mv * k') ∧
          Nat.Coprime (M₁'_mv mv * k') (mv.1 * mv.2))).image
        fun k' => (mv, k')
  have hlhs_eq :
      (∑ n ∈ Finset.Icc 1 T, cTerm z n) =
        ∑ nu ∈ LeftPairs,
          modQuadWeight (sqfullPart (M₁ * nu.1)) z *
            ((1 : ℝ) / (sqfreeUnitary (M₁ * nu.1) : ℝ)) *
            (chiZ (z.1 * z.2) nu.2 : ℝ) := by
    dsimp only [LeftPairs, cTerm]
    rw [← Finset.sum_filter, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
    · intro n₁ _ n₂ _ hne
      unfold Function.onFun; rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst heq).symm
  have hrhs_eq :
      (∑ mv ∈ MV_set,
        modQuadWeight mv.1 z * ((1 : ℝ) / (mv.2 : ℝ)) *
          (∑ k' ∈ (Finset.Icc (K₁_mv mv) (K₂_mv mv)).filter
              (fun k' => Squarefree (M₁'_mv mv * k') ∧
                Nat.Coprime (M₁'_mv mv * k') (mv.1 * mv.2)),
            (chiZ (z.1 * z.2) (M₁'_mv mv * k') : ℝ) /
              ((M₁'_mv mv * k' : ℕ) : ℝ))) =
      ∑ mvk ∈ RightPairs,
        modQuadWeight mvk.1.1 z * ((1 : ℝ) / (mvk.1.2 : ℝ)) *
          ((chiZ (z.1 * z.2) (M₁'_mv mvk.1 * mvk.2) : ℝ) /
            ((M₁'_mv mvk.1 * mvk.2 : ℕ) : ℝ)) := by
    dsimp only [RightPairs]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun mv _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
    · intro p₁ _ p₂ _ hne
      unfold Function.onFun; rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst heq).symm
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_bij
    (fun nu _ =>
      let m₂ := sqfullPart (M₁ * nu.1)
      let v := sqfreeUnitary (M₁ * nu.1) / nu.2
      ((m₂, v), nu.2 / M₁'_mv (m₂, v)))
    ?_ ?_ ?_ ?_
  · intro ⟨n, u⟩ hnu
    obtain ⟨n₀, hn₀, himg⟩ := Finset.mem_biUnion.mp hnu
    obtain ⟨u₀, hu₀, heq⟩ := Finset.mem_image.mp himg
    rw [(Prod.mk.inj heq).1] at hn₀ hu₀
    rw [(Prod.mk.inj heq).2] at hu₀
    obtain ⟨hn_icc, hm₂_le⟩ := Finset.mem_filter.mp hn₀
    obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn_icc
    obtain ⟨hu_div, hu_gt⟩ := Finset.mem_filter.mp hu₀
    have hm_pos : 1 ≤ M₁ * n := Nat.mul_pos hM₁ hn1
    obtain ⟨hm₁_pos, hm₂_pos, hmul_m, hcop_12, hm₁_sqf, _⟩ :=
      sqfreeUnitary_sqfullPart_props hm_pos
    set m₁ := sqfreeUnitary (M₁ * n)
    set m₂ := sqfullPart (M₁ * n)
    have hu_dvd : u ∣ m₁ := Nat.dvd_of_mem_divisors hu_div
    have hu_pos : 1 ≤ u := Nat.pos_of_mem_divisors hu_div
    set v := m₁ / u
    have hv_mul : u * v = m₁ := Nat.mul_div_cancel' hu_dvd
    have hv_pos : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hm₁_pos hu_dvd) hu_pos
    have hv_hi : v ≤ M_max := by
      have hn_N1 : n ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨hn1, hnT.trans hT_hi⟩
      calc v ≤ u * v := Nat.le_mul_of_pos_left v hu_pos
        _ = m₁ := hv_mul
        _ ≤ m₁ * m₂ := Nat.le_mul_of_pos_right m₁ hm₂_pos
        _ = M₁ * n := hmul_m
        _ ≤ M_max := hMn_le n hn_N1
    have hv_sqf : Squarefree v := hm₁_sqf.squarefree_of_dvd ⟨u, by rw [mul_comm, hv_mul]⟩
    have hu_sqf : Squarefree u := hm₁_sqf.squarefree_of_dvd hu_dvd
    have hcop_uv : Nat.Coprime u v := by
      refine Nat.coprime_of_dvd' fun p _ hpu hpv => ?_
      have hu_p : IsUnit p := hm₁_sqf p ⟨(u / p) * (v / p), by
        calc m₁ = u * v := hv_mul.symm
          _ = (p * (u / p)) * (p * (v / p)) := by
              rw [Nat.mul_div_cancel' hpu, Nat.mul_div_cancel' hpv]
          _ = p * p * ((u / p) * (v / p)) := by ring⟩
      exact dvd_of_eq (Nat.isUnit_iff.mp hu_p)
    have hcop_vm₂ : Nat.Coprime v m₂ :=
      hcop_12.coprime_dvd_left ⟨u, by rw [mul_comm, hv_mul]⟩
    have hcop_um₂ : Nat.Coprime u m₂ := hcop_12.coprime_dvd_left hu_dvd
    have hmv_mem : (m₂, v) ∈ MV_set :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₂_pos, hm₂_le⟩,
            isSquarefullNat_sqfullPart hm_pos⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv_pos, hv_hi⟩, hv_sqf⟩⟩,
         hcop_vm₂⟩
    have hg_pos : 1 ≤ g_mv (m₂, v) :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₁ (m₂ * v)) hM₁
    have hM₁'_pos : 1 ≤ M₁'_mv (m₂, v) :=
      Nat.div_pos (Nat.le_of_dvd hM₁ (Nat.gcd_dvd_left M₁ (m₂ * v))) hg_pos
    have hcop_Mq : Nat.Coprime (M₁'_mv (m₂, v)) (q_mv (m₂, v)) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hrel : M₁'_mv (m₂, v) * n = q_mv (m₂, v) * u := by
      have h1 : (g_mv (m₂, v) * M₁'_mv (m₂, v)) * n = (g_mv (m₂, v) * q_mv (m₂, v)) * u := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left M₁ (m₂ * v)),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right M₁ (m₂ * v))]
        calc M₁ * n = m₁ * m₂ := hmul_m.symm
          _ = (u * v) * m₂ := by rw [← hv_mul]
          _ = (m₂ * v) * u := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
    have hM₁'_dvd_u : M₁'_mv (m₂, v) ∣ u :=
      hcop_Mq.dvd_of_dvd_mul_left ⟨n, hrel.symm⟩
    set k' := u / M₁'_mv (m₂, v)
    have hu_eq : M₁'_mv (m₂, v) * k' = u := Nat.mul_div_cancel' hM₁'_dvd_u
    have hn_eq : q_mv (m₂, v) * k' = n := by
      apply Nat.eq_of_mul_eq_mul_left hM₁'_pos
      calc M₁'_mv (m₂, v) * (q_mv (m₂, v) * k')
          = q_mv (m₂, v) * (M₁'_mv (m₂, v) * k') := by ring
        _ = q_mv (m₂, v) * u := by rw [hu_eq]
        _ = M₁'_mv (m₂, v) * n := hrel.symm
    have hq_pos : 1 ≤ q_mv (m₂, v) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm₂_pos hv_pos)
        (Nat.gcd_dvd_right M₁ (m₂ * v))) hg_pos
    have hk'_lo : K₁_mv (m₂, v) ≤ k' := by
      dsimp [K₁_mv]
      have hlt : U_cross B Z_lo / M₁'_mv (m₂, v) < k' :=
        Nat.div_lt_of_lt_mul (by rw [hu_eq]; exact hu_gt)
      omega
    have hk'_hi : k' ≤ K₂_mv (m₂, v) :=
      (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm, hn_eq]; exact hnT)
    refine Finset.mem_biUnion.mpr ⟨(m₂, v), hmv_mem, Finset.mem_image.mpr ⟨k', ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_lo, hk'_hi⟩, ?_, ?_⟩
    · rwa [hu_eq]
    · rw [hu_eq]; exact hcop_um₂.mul_right hcop_uv
  · intro ⟨n₁, u₁⟩ h₁ ⟨n₂, u₂⟩ h₂ heq
    obtain ⟨n₁', hn₁', hi₁⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨u₁', hu₁', he₁⟩ := Finset.mem_image.mp hi₁
    rw [(Prod.mk.inj he₁).1] at hn₁' hu₁'; rw [(Prod.mk.inj he₁).2] at hu₁'
    obtain ⟨n₂', hn₂', hi₂⟩ := Finset.mem_biUnion.mp h₂
    obtain ⟨u₂', hu₂', he₂⟩ := Finset.mem_image.mp hi₂
    rw [(Prod.mk.inj he₂).1] at hn₂' hu₂'; rw [(Prod.mk.inj he₂).2] at hu₂'
    have hm1_pos : 1 ≤ M₁ * n₁ := Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁').1).1
    have hm2_pos : 1 ≤ M₁ * n₂ := Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂').1).1
    have hmv_eq : (sqfullPart (M₁ * n₁), sqfreeUnitary (M₁ * n₁) / u₁) =
        (sqfullPart (M₁ * n₂), sqfreeUnitary (M₁ * n₂) / u₂) := congrArg Prod.fst heq
    have hk_eq := congrArg Prod.snd heq
    dsimp only at hk_eq
    -- Recover `u₁ = u₂` from `M₁'_mv ∣ uᵢ`
    have hM_dvd : ∀ (n₀ u₀ : ℕ), 1 ≤ M₁ * n₀ → u₀ ∣ sqfreeUnitary (M₁ * n₀) →
        M₁'_mv (sqfullPart (M₁ * n₀), sqfreeUnitary (M₁ * n₀) / u₀) ∣ u₀ := by
      intro n₀ u₀ hm₀ hu₀_dvd
      set m₂₀ := sqfullPart (M₁ * n₀)
      set v₀ := sqfreeUnitary (M₁ * n₀) / u₀
      have hg₀ : 1 ≤ g_mv (m₂₀, v₀) :=
        Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₁ (m₂₀ * v₀)) hM₁
      have hcop₀ : Nat.Coprime (M₁'_mv (m₂₀, v₀)) (q_mv (m₂₀, v₀)) :=
        Nat.coprime_div_gcd_div_gcd hg₀
      have hmul₀ := (sqfreeUnitary_sqfullPart_props hm₀).2.2.1
      have hv₀ := Nat.mul_div_cancel' hu₀_dvd
      have hrel₀ : M₁'_mv (m₂₀, v₀) * n₀ = q_mv (m₂₀, v₀) * u₀ := by
        have h1 : (g_mv (m₂₀, v₀) * M₁'_mv (m₂₀, v₀)) * n₀ =
            (g_mv (m₂₀, v₀) * q_mv (m₂₀, v₀)) * u₀ := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left M₁ (m₂₀ * v₀)),
              Nat.mul_div_cancel' (Nat.gcd_dvd_right M₁ (m₂₀ * v₀))]
          calc M₁ * n₀ = sqfreeUnitary (M₁ * n₀) * m₂₀ := hmul₀.symm
            _ = (u₀ * v₀) * m₂₀ := by rw [← hv₀]
            _ = (m₂₀ * v₀) * u₀ := by ring
        exact Nat.eq_of_mul_eq_mul_left hg₀ (by linarith)
      exact hcop₀.dvd_of_dvd_mul_left ⟨n₀, hrel₀.symm⟩
    have hd1 := hM_dvd n₁ u₁ hm1_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₁').1)
    have hd2 := hM_dvd n₂ u₂ hm2_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₂').1)
    have hm₂_eq : sqfullPart (M₁ * n₁) = sqfullPart (M₁ * n₂) := (Prod.mk.inj hmv_eq).1
    have hv_eq : sqfreeUnitary (M₁ * n₁) / u₁ = sqfreeUnitary (M₁ * n₂) / u₂ :=
      (Prod.mk.inj hmv_eq).2
    have hu_eq : u₁ = u₂ := by
      calc u₁ = M₁'_mv (sqfullPart (M₁ * n₁), sqfreeUnitary (M₁ * n₁) / u₁) *
            (u₁ / M₁'_mv (sqfullPart (M₁ * n₁), sqfreeUnitary (M₁ * n₁) / u₁)) :=
          (Nat.mul_div_cancel' hd1).symm
        _ = M₁'_mv (sqfullPart (M₁ * n₂), sqfreeUnitary (M₁ * n₂) / u₂) *
            (u₂ / M₁'_mv (sqfullPart (M₁ * n₂), sqfreeUnitary (M₁ * n₂) / u₂)) := by
          rw [hk_eq, hmv_eq]
        _ = u₂ := Nat.mul_div_cancel' hd2
    have hm1_eq : sqfreeUnitary (M₁ * n₁) = sqfreeUnitary (M₁ * n₂) := by
      calc sqfreeUnitary (M₁ * n₁)
          = u₁ * (sqfreeUnitary (M₁ * n₁) / u₁) :=
            (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₁').1)).symm
        _ = u₂ * (sqfreeUnitary (M₁ * n₂) / u₂) := by
            rw [hv_eq, hu_eq]
        _ = sqfreeUnitary (M₁ * n₂) :=
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₂').1)
    have hMn_eq : M₁ * n₁ = M₁ * n₂ := by
      rw [← (sqfreeUnitary_sqfullPart_props hm1_pos).2.2.1,
          ← (sqfreeUnitary_sqfullPart_props hm2_pos).2.2.1,
          hm1_eq, hm₂_eq]
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hM₁ hMn_eq) hu_eq
  · intro ⟨⟨m₂, v⟩, k'⟩ hmvk
    obtain ⟨mv₀, hmv₀, himg⟩ := Finset.mem_biUnion.mp hmvk
    obtain ⟨k₀', hk₀', heq⟩ := Finset.mem_image.mp himg
    rw [(Prod.mk.inj heq).1] at hmv₀ hk₀'
    rw [(Prod.mk.inj heq).2] at hk₀'
    obtain ⟨hmv_prod, hcop_vm₂⟩ := Finset.mem_filter.mp hmv₀
    obtain ⟨hm₂_f, hv_f⟩ := Finset.mem_product.mp hmv_prod
    obtain ⟨hm₂_icc, hm₂_sqfull⟩ := Finset.mem_filter.mp hm₂_f
    obtain ⟨hm₂_pos, hm₂_le⟩ := Finset.mem_Icc.mp hm₂_icc
    obtain ⟨hv_icc, hv_sqf⟩ := Finset.mem_filter.mp hv_f
    obtain ⟨hv_pos, _⟩ := Finset.mem_Icc.mp hv_icc
    obtain ⟨hk'_icc, hu_sqf, hu_cop⟩ := Finset.mem_filter.mp hk₀'
    obtain ⟨hk'_lo, hk'_hi⟩ := Finset.mem_Icc.mp hk'_icc
    have hg_pos : 1 ≤ g_mv (m₂, v) :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₁ (m₂ * v)) hM₁
    have hM₁'_pos : 1 ≤ M₁'_mv (m₂, v) :=
      Nat.div_pos (Nat.le_of_dvd hM₁ (Nat.gcd_dvd_left M₁ (m₂ * v))) hg_pos
    have hq_pos : 1 ≤ q_mv (m₂, v) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm₂_pos hv_pos)
        (Nat.gcd_dvd_right M₁ (m₂ * v))) hg_pos
    have hk'_pos : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'_lo
    let n := q_mv (m₂, v) * k'
    let u := M₁'_mv (m₂, v) * k'
    have hn1 : 1 ≤ n := Nat.mul_pos hq_pos hk'_pos
    have hnT : n ≤ T := by
      dsimp [n]; rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq_pos).mp hk'_hi
    have hMn_eq : M₁ * n = (u * v) * m₂ := by
      have h1 : M₁ * q_mv (m₂, v) = (m₂ * v) * M₁'_mv (m₂, v) := by
        have : (g_mv (m₂, v) * M₁'_mv (m₂, v)) * q_mv (m₂, v) =
            (g_mv (m₂, v) * q_mv (m₂, v)) * M₁'_mv (m₂, v) := by ring
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left M₁ (m₂ * v)),
             Nat.mul_div_cancel' (Nat.gcd_dvd_right M₁ (m₂ * v))] at this
      dsimp [n, u]
      calc M₁ * (q_mv (m₂, v) * k') = (M₁ * q_mv (m₂, v)) * k' := (mul_assoc _ _ _).symm
        _ = ((m₂ * v) * M₁'_mv (m₂, v)) * k' := by rw [h1]
        _ = ((M₁'_mv (m₂, v) * k') * v) * m₂ := by ring
    have hu_pos : 1 ≤ u := Nat.mul_pos hM₁'_pos hk'_pos
    have hcop_uv : Nat.Coprime u v := hu_cop.coprime_dvd_right (dvd_mul_left v m₂)
    have hcop_um₂ : Nat.Coprime u m₂ := hu_cop.coprime_dvd_right (dvd_mul_right m₂ v)
    have huv_sqf : Squarefree (u * v) := (Nat.squarefree_mul hcop_uv).mpr ⟨hu_sqf, hv_sqf⟩
    have huv_cop : Nat.Coprime (u * v) m₂ := hcop_um₂.mul_left hcop_vm₂
    obtain ⟨hsqf_part, hsqfull_part⟩ :=
      sqfreeUnitary_sqfullPart_of_coprime (Nat.mul_pos hu_pos hv_pos) huv_sqf hm₂_sqfull huv_cop
    rw [← hMn_eq] at hsqf_part hsqfull_part
    have hu_gt : U_cross B Z_lo < u := by
      dsimp [u]
      have hdiv := Nat.div_add_mod (U_cross B Z_lo) (M₁'_mv (m₂, v))
      have hmod := Nat.mod_lt (U_cross B Z_lo) hM₁'_pos
      have hstep : U_cross B Z_lo <
          M₁'_mv (m₂, v) * (U_cross B Z_lo / M₁'_mv (m₂, v) + 1) := by
        rw [mul_add, mul_one]; omega
      exact hstep.trans_le (Nat.mul_le_mul_left (M₁'_mv (m₂, v)) hk'_lo)
    refine ⟨(n, u), Finset.mem_biUnion.mpr ⟨n,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnT⟩, by rw [hsqfull_part]; exact hm₂_le⟩,
      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨v, hsqf_part⟩,
          by rw [hsqf_part]; exact (Nat.mul_pos hu_pos hv_pos).ne'⟩, hu_gt⟩, rfl⟩⟩, ?_⟩
    have hv_div : sqfreeUnitary (M₁ * n) / u = v := by
      rw [hsqf_part]; exact Nat.mul_div_right v hu_pos
    have hk_div : u / M₁'_mv (m₂, v) = k' := Nat.mul_div_right k' hM₁'_pos
    dsimp only
    rw [hsqfull_part, hv_div, hk_div]
  · intro ⟨n, u⟩ hnu
    obtain ⟨n₀, hn₀, himg⟩ := Finset.mem_biUnion.mp hnu
    obtain ⟨u₀, hu₀, heq⟩ := Finset.mem_image.mp himg
    rw [(Prod.mk.inj heq).1] at hn₀ hu₀; rw [(Prod.mk.inj heq).2] at hu₀
    have hm_pos : 1 ≤ M₁ * n :=
      Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₀).1).1
    have hu_dvd : u ∣ sqfreeUnitary (M₁ * n) :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₀).1
    set m₂ := sqfullPart (M₁ * n)
    set v := sqfreeUnitary (M₁ * n) / u
    have hg_pos : 1 ≤ g_mv (m₂, v) :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₁ (m₂ * v)) hM₁
    have hcop_Mq : Nat.Coprime (M₁'_mv (m₂, v)) (q_mv (m₂, v)) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hv_mul : u * v = sqfreeUnitary (M₁ * n) := Nat.mul_div_cancel' hu_dvd
    have hrel : M₁'_mv (m₂, v) * n = q_mv (m₂, v) * u := by
      have h1 : (g_mv (m₂, v) * M₁'_mv (m₂, v)) * n = (g_mv (m₂, v) * q_mv (m₂, v)) * u := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left M₁ (m₂ * v)),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right M₁ (m₂ * v))]
        calc M₁ * n = sqfreeUnitary (M₁ * n) * m₂ :=
              (sqfreeUnitary_sqfullPart_props hm_pos).2.2.1.symm
          _ = (u * v) * m₂ := by rw [← hv_mul]
          _ = (m₂ * v) * u := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
    have hM₁'_dvd_u : M₁'_mv (m₂, v) ∣ u :=
      hcop_Mq.dvd_of_dvd_mul_left ⟨n, hrel.symm⟩
    have hu_eq : M₁'_mv (m₂, v) * (u / M₁'_mv (m₂, v)) = u :=
      Nat.mul_div_cancel' hM₁'_dvd_u
    dsimp only
    rw [hu_eq, ← hv_mul]
    push_cast; ring

/-- **Part C (`sqfullPart (M₁ * n) ≤ M₂_cut B`, `u > U_cross B Z_lo`)**:
Dual Pólya–Vinogradov + Abel summation over `n` bounds the large-modulus character tail
`u > U_cross B Z_lo` by `O(divisorsPow16Const * Z_lo² * (W_sup + W_var) / (log B)⁶)`. -/
private lemma abs_regime2_dual_pv_le {B W_sup W_var : ℝ}
    (hB : Real.exp 32 ≤ B) (hWs_nn : 0 ≤ W_sup) (hWv_nn : 0 ≤ W_var)
    {X_hi Z_lo Z_hi M₁ N₁ : ℕ}
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₁ : 1 ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (Real.log B) ^ 120)
    (hN₁ : N₁ ≤ hypNMax X_hi Z_hi M₁)
    (W : ℕ → (ℤ × ℤ) → ℝ)
    (hWs : ∀ n ∈ Finset.Icc 1 N₁, ∀ z ∈ canonNonSqZFinset Z_lo Z_hi, |W n z| ≤ W_sup)
    (hWv : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
      (∑ j ∈ Finset.Icc 1 (N₁ - 1), |W (j + 1) z - W j z|) ≤ W_var) :
    |(∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B),
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          modQuadWeight (sqfullPart (M₁ * n)) z *
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
            (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
              (chiZ (z.1 * z.2) u : ℝ)) *
            W n z)| ≤
      ((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
        ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  by_cases hne_all : 1 ≤ N₁ ∧ Z_lo < Z_hi
  · obtain ⟨hN₁_pos, hZ_lt⟩ := hne_all
    have hZ_ge2 : 2 ≤ Z_lo := by
      refine le_trans ?_ hZ_cut; unfold Z_cut
      exact Nat.le_floor
        (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
    obtain ⟨hM2_pos, _, hM2_hi⟩ := floor_log_pow_bounds hB (k := 36) (by omega)
    obtain ⟨hU30_pos, hU30_lo, _⟩ := floor_log_pow_bounds hB (k := 30) (by omega)
    obtain ⟨hA_pos, hA_lo, hA_hi⟩ := floor_log_pow_bounds hB (k := 10) (by omega)
    have hUcross_lo : ((Z_lo : ℝ) * ((Real.log B) ^ 30)) / 2 ≤ (U_cross B Z_lo : ℝ) := by
      unfold U_cross; push_cast
      calc ((Z_lo : ℝ) * ((Real.log B) ^ 30)) / 2
          = (Z_lo : ℝ) * (((Real.log B) ^ 30) / 2) := by ring
        _ ≤ (Z_lo : ℝ) * (Nat.floor ((Real.log B) ^ 30) : ℝ) :=
            mul_le_mul_of_nonneg_left hU30_lo hZ_pos.le
    let M_max : ℕ := 2 * (Nat.floor B + 1) ^ 3
    have hMmax_pos : 1 ≤ M_max := Nat.succ_le_of_lt (by dsimp [M_max]; positivity)
    have hMn_le : ∀ n ∈ Finset.Icc 1 N₁, M₁ * n ≤ M_max := by
      intro n hn
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hsq : (n * n) * M₁ ≤ 2 * X_hi ^ 2 * Z_hi :=
        (Nat.le_div_iff_mul_le hM₁).mp (Nat.le_sqrt.mp (hn_hi.trans hN₁))
      calc M₁ * n ≤ M₁ * (n * n) := Nat.mul_le_mul_left M₁ (Nat.le_mul_of_pos_left n hn1)
        _ = (n * n) * M₁ := mul_comm _ _
        _ ≤ 2 * X_hi ^ 2 * Z_hi := hsq
        _ ≤ 2 * (Nat.floor B) ^ 2 * Nat.floor B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B
        _ ≤ M_max := by
            dsimp [M_max]
            have h1 : Nat.floor B ≤ Nat.floor B + 1 := Nat.le_succ _
            calc 2 * (Nat.floor B) ^ 2 * Nat.floor B
                ≤ 2 * (Nat.floor B + 1) ^ 2 * (Nat.floor B + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)) h1
              _ = 2 * (Nat.floor B + 1) ^ 3 := by ring
    have hlogM : 1 + Real.log (M_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : (Nat.floor B + 1 : ℝ) ≤ 2 * B := by
        have hb1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        linarith [Nat.floor_le hB_pos.le]
      have hM_le : (M_max : ℝ) ≤ 16 * (B ^ 3) := by
        dsimp [M_max]
        calc ((2 * (Nat.floor B + 1) ^ 3 : ℕ) : ℝ)
            = 2 * (((Nat.floor B : ℝ) + 1) ^ 3) := by push_cast; ring
          _ ≤ 2 * ((2 * B) ^ 3) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) zero_le_two
          _ = 16 * (B ^ 3) := by ring
      have hlog16 : Real.log 16 ≤ 4 := by
        have : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 :=
            (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
          _ = 4 := Real.log_exp 4
      have hl : Real.log (M_max : ℝ) ≤ 4 + 3 * Real.log B := by
        calc Real.log (M_max : ℝ) ≤ Real.log (16 * (B ^ 3)) :=
              Real.log_le_log (by exact_mod_cast hMmax_pos) hM_le
          _ = Real.log 16 + Real.log (B ^ 3) :=
              Real.log_mul (by norm_num) (pow_ne_zero 3 hB_pos.ne')
          _ = Real.log 16 + 3 * Real.log B := by rw [Real.log_pow]; ring
          _ ≤ 4 + 3 * Real.log B := by linarith only [hlog16]
      linarith only [hl, hL]
    have hM₁_tau : ((M₁.divisors.card : ℕ) : ℝ) ≤ divisorsPow16Const * ((Real.log B) ^ 8) := by
      have hp4 := divisors_card_pow4_le_q4_reg hM₁
      have hq4_le : Real.sqrt (Real.sqrt (M₁ : ℝ)) ≤ (Real.log B) ^ 30 := by
        set q := Real.sqrt (Real.sqrt (M₁ : ℝ))
        have hq4 : q ^ 4 = (M₁ : ℝ) := by
          have : q ^ 4 = (q ^ 2) ^ 2 := by ring
          dsimp [q]; rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
        have hl4 : q ^ 4 ≤ ((Real.log B) ^ 30) ^ 4 := by
          rw [hq4, pow_mul_eq_r2 (m := 30) (n := 4) (k := 120) (by omega)]; exact hM₁_hi
        by_contra hgt
        exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
          (by omega : 4 ≠ 0)).not_ge hl4
      have hpow4 : (((M₁.divisors.card : ℕ) : ℝ) ^ 4) ≤
          (divisorsPow16Const * ((Real.log B) ^ 8)) ^ 4 := by
        calc (((M₁.divisors.card : ℕ) : ℝ) ^ 4)
            ≤ divisorsPow16Const * Real.sqrt (Real.sqrt (M₁ : ℝ)) := hp4
          _ ≤ divisorsPow16Const * ((Real.log B) ^ 30) :=
              mul_le_mul_of_nonneg_left hq4_le hC16_nn
          _ ≤ (divisorsPow16Const ^ 4) * ((Real.log B) ^ 32) :=
              mul_le_mul
                (by have := pow_le_pow_right₀ hC16 (by omega : 1 ≤ 4); simpa only [pow_one] using this)
                (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 30 ≤ 32))
                (pow_nonneg hL_pos.le 30) (pow_nonneg hC16_nn 4)
          _ = (divisorsPow16Const * ((Real.log B) ^ 8)) ^ 4 := by
              rw [mul_pow, pow_mul_eq_r2 (m := 8) (n := 4) (k := 32) (by omega)]
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
        (by omega : 4 ≠ 0)).not_ge hpow4
    let MV_set : Finset (ℕ × ℕ) :=
      (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ
        ((Finset.Icc 1 M_max).filter Squarefree)).filter
        fun mv => Nat.Coprime mv.2 mv.1
    let cTerm (z : ℤ × ℤ) (n : ℕ) : ℝ :=
      if sqfullPart (M₁ * n) ≤ M₂_cut B then
        modQuadWeight (sqfullPart (M₁ * n)) z *
          ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
          (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
            (chiZ (z.1 * z.2) u : ℝ))
      else 0
    let P_bound (z : ℤ × ℤ) : ℝ :=
      ∑ m₂ ∈ Finset.Icc 1 (M₂_cut B),
        modQuadWeight m₂ z *
          (((12800 * divisorsPow16Const * (((m₂.divisors.card : ℕ) : ℝ))) /
              ((Real.log B) ^ 9)) +
            ((50 / ((Real.log B) ^ 8))))
    have hP_coeff_nn : ∀ m₂ : ℕ,
        0 ≤ ((12800 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) / ((Real.log B) ^ 9)) +
              (50 / ((Real.log B) ^ 8)) := fun m₂ =>
      add_nonneg
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn) (Nat.cast_nonneg _))
          (pow_nonneg hL_pos.le 9))
        (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 8))
    have hP_nn : ∀ z, 0 ≤ P_bound z := fun z =>
      Finset.sum_nonneg fun m₂ _ =>
        mul_nonneg (modQuadWeight_nonneg m₂ z) (hP_coeff_nn m₂)
    -- Partial-sum bound `|∑_{n=1}^T cTerm z n| ≤ P_bound z` for every `1 ≤ T ≤ N₁`
    have hP_partial : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi, ∀ T ∈ Finset.Icc 1 N₁,
        |(∑ n ∈ Finset.Icc 1 T, cTerm z n)| ≤ P_bound z := by
      intro z hz T hT
      obtain ⟨hT1, hT_hi⟩ := Finset.mem_Icc.mp hT
      obtain ⟨_, _, _, hz1, hz2, _, hz_hi, hnsq⟩ :=
        canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz
      have hD_ne0 : z.1 * z.2 ≠ 0 := mul_ne_zero hz1 hz2
      have hD_le : ((z.1 * z.2).natAbs : ℝ) ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
        have h1 : (z.1 * z.2).natAbs ≤ Z_hi * Z_hi := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul ((le_max_left _ _).trans hz_hi) ((le_max_right _ _).trans hz_hi)
        have h2 : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
        calc ((z.1 * z.2).natAbs : ℝ) ≤ ((Z_hi * Z_hi : ℕ) : ℝ) := by exact_mod_cast h1
          _ = (Z_hi : ℝ) ^ 2 := by push_cast; ring
          _ ≤ (2 * (Z_lo : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
          _ = 4 * ((Z_lo : ℝ) ^ 2) := by ring
      have hsqrtD_le : Real.sqrt ((z.1 * z.2).natAbs : ℝ) ≤ 2 * (Z_lo : ℝ) := by
        calc Real.sqrt ((z.1 * z.2).natAbs : ℝ)
            ≤ Real.sqrt (4 * ((Z_lo : ℝ) ^ 2)) := Real.sqrt_le_sqrt hD_le
          _ = Real.sqrt ((2 * (Z_lo : ℝ)) ^ 2) := by congr 1; ring
          _ = 2 * (Z_lo : ℝ) := Real.sqrt_sq (by positivity)
      have hlog4D : 1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)) ≤ 4 * Real.log B := by
        have h4D_B : 4 * ((z.1 * z.2).natAbs : ℝ) ≤ 16 * (B ^ 2) := by
          have hZ_le_B : (Z_lo : ℝ) ≤ B :=
            (by exact_mod_cast (hZ_lt.le.trans hZ_B) : (Z_lo : ℝ) ≤ (Nat.floor B : ℝ)).trans
              (Nat.floor_le hB_pos.le)
          have hZ2_B2 : ((Z_lo : ℝ) ^ 2) ≤ B ^ 2 := pow_le_pow_left₀ hZ_pos.le hZ_le_B 2
          linarith only [hD_le, hZ2_B2]
        have hlog16 : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 :=
              (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
            calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
            _ = 4 := Real.log_exp 4
        have hpos4D : (0 : ℝ) < 4 * ((z.1 * z.2).natAbs : ℝ) := by
          have : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr hD_ne0
          have hr : (1 : ℝ) ≤ ((z.1 * z.2).natAbs : ℝ) := by exact_mod_cast this
          linarith
        have hl : Real.log (4 * ((z.1 * z.2).natAbs : ℝ)) ≤ 4 + 2 * Real.log B := by
          calc Real.log (4 * ((z.1 * z.2).natAbs : ℝ))
              ≤ Real.log (16 * (B ^ 2)) := Real.log_le_log hpos4D h4D_B
            _ = Real.log 16 + Real.log (B ^ 2) :=
                Real.log_mul (by norm_num) (pow_ne_zero 2 hB_pos.ne')
            _ = Real.log 16 + 2 * Real.log B := by rw [Real.log_pow]; ring
            _ ≤ 4 + 2 * Real.log B := by linarith only [hlog16]
        linarith only [hl, hL]
      let g_mv (mv : ℕ × ℕ) : ℕ := Nat.gcd M₁ (mv.1 * mv.2)
      let M₁'_mv (mv : ℕ × ℕ) : ℕ := M₁ / g_mv mv
      let q_mv (mv : ℕ × ℕ) : ℕ := (mv.1 * mv.2) / g_mv mv
      let K₁_mv (mv : ℕ × ℕ) : ℕ := U_cross B Z_lo / M₁'_mv mv + 1
      let K₂_mv (mv : ℕ × ℕ) : ℕ := T / q_mv mv
      have hbij_T :
          (∑ n ∈ Finset.Icc 1 T, cTerm z n) =
            ∑ mv ∈ MV_set,
              modQuadWeight mv.1 z * ((1 : ℝ) / (mv.2 : ℝ)) *
                (∑ k' ∈ (Finset.Icc (K₁_mv mv) (K₂_mv mv)).filter
                    (fun k' => Squarefree (M₁'_mv mv * k') ∧
                      Nat.Coprime (M₁'_mv mv * k') (mv.1 * mv.2)),
                  (chiZ (z.1 * z.2) (M₁'_mv mv * k') : ℝ) /
                    ((M₁'_mv mv * k' : ℕ) : ℝ)) :=
        dual_pv_partial_sum_eq_mv_sum B hM₁ hT_hi hMn_le z
      rw [hbij_T]
      -- Apply `abs_sum_sqfree_coprime_chiZ_div_le` to each `mv ∈ MV_set`
      have hmv_pt : ∀ mv ∈ MV_set,
          |modQuadWeight mv.1 z * ((1 : ℝ) / (mv.2 : ℝ)) *
              (∑ k' ∈ (Finset.Icc (K₁_mv mv) (K₂_mv mv)).filter
                  (fun k' => Squarefree (M₁'_mv mv * k') ∧
                    Nat.Coprime (M₁'_mv mv * k') (mv.1 * mv.2)),
                (chiZ (z.1 * z.2) (M₁'_mv mv * k') : ℝ) /
                  ((M₁'_mv mv * k' : ℕ) : ℝ))| ≤
            modQuadWeight mv.1 z *
              (((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                  ((Real.log B) ^ 11)) *
                (((mv.2.divisors.card : ℕ) : ℝ) / (mv.2 : ℝ)) +
               ((10 / ((Real.log B) ^ 9)) * ((1 : ℝ) / (mv.2 : ℝ)))) := by
        intro mv hmv
        obtain ⟨hmv_prod, _⟩ := Finset.mem_filter.mp hmv
        obtain ⟨hm₂_f, hv_f⟩ := Finset.mem_product.mp hmv_prod
        have hm₂_pos : 1 ≤ mv.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂_f).1).1
        have hv_pos : 1 ≤ mv.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv_f).1).1
        have hg_pos : 1 ≤ g_mv mv :=
          Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₁ (mv.1 * mv.2)) hM₁
        have hM₁'_pos : 1 ≤ M₁'_mv mv :=
          Nat.div_pos (Nat.le_of_dvd hM₁ (Nat.gcd_dvd_left M₁ (mv.1 * mv.2))) hg_pos
        have hq_pos : 1 ≤ q_mv mv :=
          Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm₂_pos hv_pos)
            (Nat.gcd_dvd_right M₁ (mv.1 * mv.2))) hg_pos
        have hK₁_pos : 1 ≤ K₁_mv mv := Nat.le_add_left 1 _
        have hdual := abs_sum_sqfree_coprime_chiZ_div_le hD_ne0 hnsq hM₁'_pos
          (Nat.mul_pos hm₂_pos hv_pos) hK₁_pos hA_pos (K₂ := K₂_mv mv)
        rw [abs_mul, abs_mul, abs_of_nonneg (modQuadWeight_nonneg mv.1 z),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (mv.2 : ℝ)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (modQuadWeight_nonneg mv.1 z)
        by_cases hK12 : K₁_mv mv ≤ K₂_mv mv
        · simp only [hK12, ↓reduceIte] at hdual
          have hK₂_pos : 1 ≤ K₂_mv mv := hK₁_pos.trans hK12
          have hK₂_le_M : (K₂_mv mv : ℝ) ≤ (M_max : ℝ) := by
            have : K₂_mv mv ≤ M_max := by
              calc K₂_mv mv ≤ T := Nat.div_le_self T (q_mv mv)
                _ ≤ N₁ := hT_hi
                _ ≤ M₁ * N₁ := Nat.le_mul_of_pos_left N₁ hM₁
                _ ≤ M_max := hMn_le N₁ (Finset.mem_Icc.mpr ⟨hN₁_pos, le_rfl⟩)
            exact_mod_cast this
          have hlogK₂ : 1 + Real.log (K₂_mv mv : ℝ) ≤ 5 * Real.log B :=
            (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hK₂_pos) hK₂_le_M)).trans hlogM
          have hMK₁_lo : ((Z_lo : ℝ) * ((Real.log B) ^ 30)) / 2 ≤
              (M₁'_mv mv : ℝ) * (K₁_mv mv : ℝ) := by
            have h1 : U_cross B Z_lo < M₁'_mv mv * K₁_mv mv := by
              dsimp [K₁_mv]
              have hdiv := Nat.div_add_mod (U_cross B Z_lo) (M₁'_mv mv)
              have hmod := Nat.mod_lt (U_cross B Z_lo) hM₁'_pos
              rw [mul_add, mul_one]; omega
            exact hUcross_lo.trans (by exact_mod_cast h1.le)
          have htau_Q :
              (((M₁'_mv mv * (mv.1 * mv.2)).divisors.card : ℕ) : ℝ) ≤
                divisorsPow16Const * ((Real.log B) ^ 8) *
                  ((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ) := by
            have hM'_dvd : M₁'_mv mv ∣ M₁ :=
              Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M₁ (mv.1 * mv.2))
            have hM'_le_M₁ : (((M₁'_mv mv).divisors.card : ℕ) : ℝ) ≤
                ((M₁.divisors.card : ℕ) : ℝ) := by
              exact_mod_cast Finset.card_le_card
                (Nat.divisors_subset_of_dvd (by omega) hM'_dvd)
            have hM'_tau : (((M₁'_mv mv).divisors.card : ℕ) : ℝ) ≤
                divisorsPow16Const * ((Real.log B) ^ 8) :=
              hM'_le_M₁.trans hM₁_tau
            have hm_mul : (((M₁'_mv mv * (mv.1 * mv.2)).divisors.card : ℕ) : ℝ) ≤
                (((M₁'_mv mv).divisors.card : ℕ) : ℝ) *
                  (((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ)) := by
              have h1 := divisors_card_mul_le (M₁'_mv mv) (mv.1 * mv.2)
              have h2 := divisors_card_mul_le mv.1 mv.2
              exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
            refine hm_mul.trans ?_
            calc (((M₁'_mv mv).divisors.card : ℕ) : ℝ) *
                    (((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ))
                ≤ (divisorsPow16Const * ((Real.log B) ^ 8)) *
                    (((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hM'_tau (by positivity)
              _ = _ := by ring
          have hhead_term :
              ((A_cut_pv B : ℝ) * (((M₁'_mv mv * (mv.1 * mv.2)).divisors.card : ℕ) : ℝ) *
                (16 * Real.sqrt ((z.1 * z.2).natAbs : ℝ) *
                  (1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))))) /
                ((M₁'_mv mv : ℝ) * (K₁_mv mv : ℝ)) ≤
              ((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                ((Real.log B) ^ 11)) * ((mv.2.divisors.card : ℕ) : ℝ) := by
            have hpv_hi :
                16 * Real.sqrt ((z.1 * z.2).natAbs : ℝ) *
                  (1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) ≤
                128 * (Z_lo : ℝ) * Real.log B := by
              have hlog_nn : 0 ≤ 1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)) := by
                have : (1 : ℝ) ≤ 4 * ((z.1 * z.2).natAbs : ℝ) := by
                  have : (1 : ℝ) ≤ ((z.1 * z.2).natAbs : ℝ) := by
                    exact_mod_cast Int.natAbs_pos.mpr hD_ne0
                  linarith
                linarith [Real.log_nonneg this]
              calc 16 * Real.sqrt ((z.1 * z.2).natAbs : ℝ) *
                      (1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)))
                  ≤ (16 * (2 * (Z_lo : ℝ))) * (4 * Real.log B) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hsqrtD_le (by norm_num))
                      hlog4D hlog_nn (by positivity)
                _ = 128 * (Z_lo : ℝ) * Real.log B := by ring
            have hnum_hi :
                (A_cut_pv B : ℝ) * (((M₁'_mv mv * (mv.1 * mv.2)).divisors.card : ℕ) : ℝ) *
                  (16 * Real.sqrt ((z.1 * z.2).natAbs : ℝ) *
                    (1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)))) ≤
                128 * divisorsPow16Const * (Z_lo : ℝ) * ((Real.log B) ^ 19) *
                  ((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ) := by
              have hlog4D_nn : 0 ≤ 1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)) := by
                have h1 : (1 : ℝ) ≤ 4 * ((z.1 * z.2).natAbs : ℝ) := by
                  have : (1 : ℝ) ≤ ((z.1 * z.2).natAbs : ℝ) := by
                    exact_mod_cast Int.natAbs_pos.mpr hD_ne0
                  linarith
                linarith [Real.log_nonneg h1]
              calc (A_cut_pv B : ℝ) * (((M₁'_mv mv * (mv.1 * mv.2)).divisors.card : ℕ) : ℝ) *
                      (16 * Real.sqrt ((z.1 * z.2).natAbs : ℝ) *
                        (1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))))
                  ≤ (((Real.log B) ^ 10) *
                      (divisorsPow16Const * ((Real.log B) ^ 8) *
                        ((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ))) *
                      (128 * (Z_lo : ℝ) * Real.log B) :=
                    mul_le_mul (mul_le_mul hA_hi htau_Q (Nat.cast_nonneg _)
                      (pow_nonneg hL_pos.le 10)) hpv_hi
                      (mul_nonneg (by positivity) hlog4D_nn)
                      (mul_nonneg (pow_nonneg hL_pos.le 10)
                        (mul_nonneg (mul_nonneg (mul_nonneg hC16_nn (pow_nonneg hL_pos.le 8))
                          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
                _ = 128 * divisorsPow16Const * (Z_lo : ℝ) *
                      (((Real.log B) ^ 10) * ((Real.log B) ^ 8) * Real.log B) *
                      ((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ) := by ring
                _ = 128 * divisorsPow16Const * (Z_lo : ℝ) * ((Real.log B) ^ 19) *
                      ((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ) := by
                    rw [pow_add_eq_r2 (m := 10) (n := 8) (k := 18) (by omega), ← pow_succ]
            calc ((A_cut_pv B : ℝ) * (((M₁'_mv mv * (mv.1 * mv.2)).divisors.card : ℕ) : ℝ) *
                    (16 * Real.sqrt ((z.1 * z.2).natAbs : ℝ) *
                      (1 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))))) /
                    ((M₁'_mv mv : ℝ) * (K₁_mv mv : ℝ))
                ≤ (128 * divisorsPow16Const * (Z_lo : ℝ) * ((Real.log B) ^ 19) *
                    ((mv.1.divisors.card : ℕ) : ℝ) * ((mv.2.divisors.card : ℕ) : ℝ)) /
                    (((Z_lo : ℝ) * ((Real.log B) ^ 30)) / 2) :=
                  div_le_div₀
                    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                      (mul_nonneg (by norm_num) hC16_nn) hZ_pos.le) (pow_nonneg hL_pos.le 19))
                      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                    hnum_hi
                    (div_pos (mul_pos hZ_pos (pow_pos hL_pos 30)) zero_lt_two) hMK₁_lo
              _ = ((256 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 11)) * ((mv.2.divisors.card : ℕ) : ℝ) := by
                  have h30 : (Real.log B) ^ 30 = ((Real.log B) ^ 11) * ((Real.log B) ^ 19) :=
                    (pow_add_eq_r2 (m := 11) (n := 19) (k := 30) (by omega)).symm
                  rw [div_mul_eq_mul_div,
                      div_eq_div_iff
                        (div_pos (mul_pos hZ_pos (pow_pos hL_pos 30)) zero_lt_two).ne'
                        (pow_ne_zero 11 hL_pos.ne'),
                      h30]
                  ring
              _ ≤ ((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 11)) * ((mv.2.divisors.card : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (by norm_num) hC16_nn)
                        (Nat.cast_nonneg _))
                      (pow_nonneg hL_pos.le 11))
                    (Nat.cast_nonneg _)
          have htail_term :
              (1 + Real.log (K₂_mv mv : ℝ)) / ((M₁'_mv mv : ℝ) * (A_cut_pv B : ℝ)) ≤
                10 / ((Real.log B) ^ 9) := by
            have hden : (((Real.log B) ^ 10) / 2) ≤ (M₁'_mv mv : ℝ) * (A_cut_pv B : ℝ) := by
              have hM1r : (1 : ℝ) ≤ (M₁'_mv mv : ℝ) := by exact_mod_cast hM₁'_pos
              calc (((Real.log B) ^ 10) / 2) = 1 * (((Real.log B) ^ 10) / 2) := (one_mul _).symm
                _ ≤ (M₁'_mv mv : ℝ) * (A_cut_pv B : ℝ) :=
                    mul_le_mul hM1r hA_lo (by positivity) (by positivity)
            calc (1 + Real.log (K₂_mv mv : ℝ)) / ((M₁'_mv mv : ℝ) * (A_cut_pv B : ℝ))
                ≤ (5 * Real.log B) / (((Real.log B) ^ 10) / 2) :=
                  div_le_div₀ (by positivity) hlogK₂
                    (div_pos (pow_pos hL_pos 10) zero_lt_two) hden
              _ = 10 / ((Real.log B) ^ 9) := by
                  have h10 : (Real.log B) ^ 10 = ((Real.log B) ^ 9) * Real.log B := by
                    rw [← pow_succ]
                  rw [div_eq_div_iff (div_pos (pow_pos hL_pos 10) zero_lt_two).ne'
                    (pow_ne_zero 9 hL_pos.ne'), h10]
                  ring
          calc ((1 : ℝ) / (mv.2 : ℝ)) * |(∑ k' ∈ _, _)|
              ≤ ((1 : ℝ) / (mv.2 : ℝ)) *
                  ((((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                      ((Real.log B) ^ 11)) * ((mv.2.divisors.card : ℕ) : ℝ)) +
                    (10 / ((Real.log B) ^ 9))) :=
                mul_le_mul_of_nonneg_left
                  (hdual.trans (add_le_add hhead_term htail_term)) (by positivity)
            _ = (((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                  ((Real.log B) ^ 11)) *
                  (((mv.2.divisors.card : ℕ) : ℝ) / (mv.2 : ℝ))) +
                ((10 / ((Real.log B) ^ 9)) * ((1 : ℝ) / (mv.2 : ℝ))) := by ring
        · simp only [hK12, ↓reduceIte] at hdual
          refine (le_trans (mul_le_mul_of_nonneg_left hdual (by positivity))
            (by rw [mul_zero])).trans ?_
          exact add_nonneg
            (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn)
              (Nat.cast_nonneg _)) (pow_nonneg hL_pos.le 11)) (by positivity))
            (by positivity)
      have hMV_sub : MV_set ⊆ Finset.Icc 1 (M₂_cut B) ×ˢ Finset.Icc 1 M_max := by
        intro mv hmv
        obtain ⟨hp, _⟩ := Finset.mem_filter.mp hmv
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
      have hv_tau_sum :
          (∑ v ∈ Finset.Icc 1 M_max, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)) ≤
            25 * ((Real.log B) ^ 2) := by
        have h1 := sum_divisors_pow_div_Icc_le 1 hMmax_pos
        simp only [pow_one] at h1
        have hnn : 0 ≤ 1 + Real.log (M_max : ℝ) := by
          have : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hMmax_pos
          linarith [Real.log_nonneg this]
        calc (∑ v ∈ Finset.Icc 1 M_max, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ))
            ≤ (1 + Real.log (M_max : ℝ)) ^ 2 := h1
          _ ≤ (5 * Real.log B) ^ 2 := pow_le_pow_left₀ hnn hlogM 2
          _ = 25 * ((Real.log B) ^ 2) := by ring
      have hv_inv_sum :
          (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ)) ≤ 5 * Real.log B :=
        (sum_inv_Icc_le_one_add_log hMmax_pos).trans hlogM
      calc |(∑ mv ∈ MV_set, _)|
          ≤ ∑ mv ∈ MV_set,
              modQuadWeight mv.1 z *
                (((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 11)) *
                  (((mv.2.divisors.card : ℕ) : ℝ) / (mv.2 : ℝ)) +
                 ((10 / ((Real.log B) ^ 9)) * ((1 : ℝ) / (mv.2 : ℝ)))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hmv_pt)
        _ ≤ ∑ mv ∈ Finset.Icc 1 (M₂_cut B) ×ˢ Finset.Icc 1 M_max,
              modQuadWeight mv.1 z *
                (((512 * divisorsPow16Const * ((mv.1.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 11)) *
                  (((mv.2.divisors.card : ℕ) : ℝ) / (mv.2 : ℝ)) +
                 ((10 / ((Real.log B) ^ 9)) * ((1 : ℝ) / (mv.2 : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hMV_sub
              (fun mv _ _ => mul_nonneg (modQuadWeight_nonneg mv.1 z)
                (add_nonneg
                  (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn)
                    (Nat.cast_nonneg _)) (pow_nonneg hL_pos.le 11)) (by positivity))
                  (by positivity)))
        _ = ∑ m₂ ∈ Finset.Icc 1 (M₂_cut B),
              modQuadWeight m₂ z *
                (((512 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 11)) *
                  (∑ v ∈ Finset.Icc 1 M_max, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)) +
                 ((10 / ((Real.log B) ^ 9)) *
                  (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ)))) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            dsimp only
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ P_bound z := by
            dsimp only [P_bound]
            refine Finset.sum_le_sum fun m₂ _ =>
              mul_le_mul_of_nonneg_left ?_ (modQuadWeight_nonneg m₂ z)
            have ht1 :
                ((512 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 11)) *
                  (∑ v ∈ Finset.Icc 1 M_max, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)) ≤
                (12800 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                  ((Real.log B) ^ 9) := by
              calc ((512 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                      ((Real.log B) ^ 11)) *
                    (∑ v ∈ Finset.Icc 1 M_max, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ))
                  ≤ ((512 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                      ((Real.log B) ^ 11)) * (25 * ((Real.log B) ^ 2)) :=
                    mul_le_mul_of_nonneg_left hv_tau_sum
                      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn)
                        (Nat.cast_nonneg _)) (pow_nonneg hL_pos.le 11))
                _ = (12800 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                      ((Real.log B) ^ 9) := by
                    have h11 : (Real.log B) ^ 11 = ((Real.log B) ^ 9) * ((Real.log B) ^ 2) :=
                      (pow_add_eq_r2 (m := 9) (n := 2) (k := 11) (by omega)).symm
                    rw [div_mul_eq_mul_div,
                        div_eq_div_iff (pow_ne_zero 11 hL_pos.ne') (pow_ne_zero 9 hL_pos.ne'), h11]
                    ring
            have ht2 :
                (10 / ((Real.log B) ^ 9)) *
                  (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ)) ≤
                50 / ((Real.log B) ^ 8) := by
              calc (10 / ((Real.log B) ^ 9)) *
                    (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ))
                  ≤ (10 / ((Real.log B) ^ 9)) * (5 * Real.log B) :=
                    mul_le_mul_of_nonneg_left hv_inv_sum (by positivity)
                _ = 50 / ((Real.log B) ^ 8) := by
                    have h9 : (Real.log B) ^ 9 = ((Real.log B) ^ 8) * Real.log B := by
                      rw [← pow_succ]
                    rw [div_mul_eq_mul_div,
                        div_eq_div_iff (pow_ne_zero 9 hL_pos.ne') (pow_ne_zero 8 hL_pos.ne'), h9]
                    ring
            exact add_le_add ht1 ht2
    -- Sum `P_bound z * (W_sup + W_var)` over `z ∈ canonNonSqZFinset Z_lo Z_hi`
    have hM2_le_Zhi : M₂_cut B ≤ Z_hi := by
      have h1 : M₂_cut B ≤ Z_cut B := by
        unfold M₂_cut Z_cut
        refine Nat.floor_mono ?_
        calc (Real.log B) ^ 36 ≤ (Real.log B) ^ 160 := pow_le_pow_right₀ (by linarith) (by omega)
          _ ≤ 32 * (Real.log B) ^ 160 := by
              have : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
              linarith
      exact h1.trans (hZ_cut.trans hZ_lt.le)
    have hlogM2 : 1 + Real.log (M₂_cut B : ℝ) ≤ 37 * Real.log B := by
      have hll : Real.log (Real.log B) ≤ Real.log B := by
        have := Real.add_one_le_exp (Real.log (Real.log B))
        rw [Real.exp_log hL_pos] at this; linarith
      have hl : Real.log (M₂_cut B : ℝ) ≤ 36 * Real.log B := by
        calc Real.log (M₂_cut B : ℝ) ≤ Real.log ((Real.log B) ^ 36) :=
              Real.log_le_log (by exact_mod_cast hM2_pos) hM2_hi
          _ = 36 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
          _ ≤ 36 * Real.log B := mul_le_mul_of_nonneg_left hll (by norm_num)
      linarith only [hl, hL]
    have hP_sum_z :
        (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, P_bound z) ≤
          ((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 6) := by
      have hS_box : canonNonSqZFinset Z_lo Z_hi ⊆ intBox2 Z_hi := fun z hz =>
        (canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz).1
      have hZhi_sq : ((Z_hi : ℝ) ^ 2) ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
        have h1 : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        linarith only [h2]
      have hm₂_tau_sum :
          (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B), ((m₂.divisors.card : ℕ) : ℝ) / (m₂ : ℝ)) ≤
            1369 * ((Real.log B) ^ 2) := by
        have h1 := sum_divisors_pow_div_Icc_le 1 hM2_pos
        simp only [pow_one] at h1
        have hnn : 0 ≤ 1 + Real.log (M₂_cut B : ℝ) := by
          have : (1 : ℝ) ≤ (M₂_cut B : ℝ) := by exact_mod_cast hM2_pos
          linarith [Real.log_nonneg this]
        calc (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B), ((m₂.divisors.card : ℕ) : ℝ) / (m₂ : ℝ))
            ≤ (1 + Real.log (M₂_cut B : ℝ)) ^ 2 := h1
          _ ≤ (37 * Real.log B) ^ 2 := pow_le_pow_left₀ hnn hlogM2 2
          _ = 1369 * ((Real.log B) ^ 2) := by ring
      have hm₂_inv_sum :
          (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B), (1 : ℝ) / (m₂ : ℝ)) ≤ 37 * Real.log B :=
        (sum_inv_Icc_le_one_add_log hM2_pos).trans hlogM2
      dsimp only [P_bound]
      rw [Finset.sum_comm]
      calc (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B),
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight m₂ z *
                  (((12800 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                      ((Real.log B) ^ 9)) +
                    (50 / ((Real.log B) ^ 8))))
          ≤ ∑ m₂ ∈ Finset.Icc 1 (M₂_cut B),
              ((64 * ((Z_lo : ℝ) ^ 2)) / (m₂ : ℝ)) *
                (((12800 * divisorsPow16Const * ((m₂.divisors.card : ℕ) : ℝ)) /
                    ((Real.log B) ^ 9)) +
                  (50 / ((Real.log B) ^ 8))) := by
            refine Finset.sum_le_sum fun m₂ hm₂ => ?_
            obtain ⟨hm₂1, hm₂_hi⟩ := Finset.mem_Icc.mp hm₂
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hP_coeff_nn m₂)
            calc (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z)
                ≤ ∑ z ∈ intBox2 Z_hi, modQuadWeight m₂ z :=
                  Finset.sum_le_sum_of_subset_of_nonneg hS_box
                    (fun z _ _ => modQuadWeight_nonneg m₂ z)
              _ ≤ (16 * ((Z_hi : ℝ) ^ 2)) / (m₂ : ℝ) :=
                  sum_intBox2_modQuadWeight_le hm₂1 (hm₂_hi.trans hM2_le_Zhi)
              _ ≤ (64 * ((Z_lo : ℝ) ^ 2)) / (m₂ : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith only [hZhi_sq]) (Nat.cast_nonneg _)
        _ = (((64 * 12800 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 9)) *
              (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B), ((m₂.divisors.card : ℕ) : ℝ) / (m₂ : ℝ))) +
            (((64 * 50 * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 8)) *
              (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B), (1 : ℝ) / (m₂ : ℝ))) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun m₂ _ => by ring
        _ ≤ (((64 * 12800 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 9)) *
              (1369 * ((Real.log B) ^ 2))) +
            (((64 * 50 * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 8)) *
              (37 * Real.log B)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hm₂_tau_sum
                (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn) (sq_nonneg _))
                  (pow_nonneg hL_pos.le 9)))
              (mul_le_mul_of_nonneg_left hm₂_inv_sum (by positivity))
        _ ≤ ((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 6) := by
            have h9 : (Real.log B) ^ 9 = ((Real.log B) ^ 7) * ((Real.log B) ^ 2) :=
              (pow_add_eq_r2 (m := 7) (n := 2) (k := 9) (by omega)).symm
            have h8 : (Real.log B) ^ 8 = ((Real.log B) ^ 7) * Real.log B := by
              rw [← pow_succ]
            have heq1 :
                ((64 * 12800 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 9)) *
                  (1369 * ((Real.log B) ^ 2)) =
                (1121484800 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 7) := by
              rw [div_mul_eq_mul_div,
                  div_eq_div_iff (pow_ne_zero 9 hL_pos.ne') (pow_ne_zero 7 hL_pos.ne'), h9]
              ring
            have heq2 :
                ((64 * 50 * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 8)) * (37 * Real.log B) =
                (118400 * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 7) := by
              rw [div_mul_eq_mul_div,
                  div_eq_div_iff (pow_ne_zero 8 hL_pos.ne') (pow_ne_zero 7 hL_pos.ne'), h8]
              ring
            have heq :
                (((64 * 12800 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 9)) *
                  (1369 * ((Real.log B) ^ 2))) +
                (((64 * 50 * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 8)) * (37 * Real.log B)) =
                ((1121484800 * divisorsPow16Const + 118400) * ((Z_lo : ℝ) ^ 2)) /
                  ((Real.log B) ^ 7) := by
              rw [heq1, heq2, ← add_div]; congr 1; ring
            rw [heq]
            have hnum :
                (1121484800 * divisorsPow16Const + 118400) * ((Z_lo : ℝ) ^ 2) ≤
                  (10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              linarith only [hC16]
            exact div_le_div₀
              (mul_nonneg (mul_nonneg (h10_nn 11) hC16_nn) (sq_nonneg _))
              hnum (pow_pos hL_pos 6)
              (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 6 ≤ 7))
    have hswap_outer :
        (∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B),
          ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            modQuadWeight (sqfullPart (M₁ * n)) z *
              ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
                (chiZ (z.1 * z.2) u : ℝ)) *
              W n z) =
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          ∑ n ∈ Finset.Icc 1 N₁, cTerm z n * W n z := by
      rw [Finset.sum_filter]
      calc (∑ n ∈ Finset.Icc 1 N₁,
              if sqfullPart (M₁ * n) ≤ M₂_cut B then
                ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                  modQuadWeight (sqfullPart (M₁ * n)) z *
                    ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
                    (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
                      (chiZ (z.1 * z.2) u : ℝ)) *
                    W n z
              else 0)
          = ∑ n ∈ Finset.Icc 1 N₁,
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, cTerm z n * W n z := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [cTerm]
            by_cases h : sqfullPart (M₁ * n) ≤ M₂_cut B <;> simp [h]
        _ = ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              ∑ n ∈ Finset.Icc 1 N₁, cTerm z n * W n z := Finset.sum_comm
    rw [hswap_outer]
    calc |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi, ∑ n ∈ Finset.Icc 1 N₁, cTerm z n * W n z)|
        ≤ ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, P_bound z * (W_sup + W_var) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun z hz =>
              abs_abel_sum_Icc_le (cTerm z) (fun n => W n z)
                (hP_nn z) hWs_nn hWv_nn
                (hP_partial z hz)
                (fun n hn => hWs n hn z hz)
                (hWv z hz))
      _ = (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, P_bound z) * (W_sup + W_var) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 6)) *
            (W_sup + W_var) :=
          mul_le_mul_of_nonneg_right hP_sum_z (add_nonneg hWs_nn hWv_nn)
      _ = ((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
            ((Real.log B) ^ 6) := by ring
  · have hrhs_nn :
        0 ≤ ((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
              ((Real.log B) ^ 6) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (h10_nn 11) hC16_nn) (sq_nonneg _))
          (add_nonneg hWs_nn hWv_nn))
        (pow_nonneg hL_pos.le 6)
    by_cases hN₁_pos : 1 ≤ N₁
    · have hZ_ge : ¬ (Z_lo < Z_hi) := fun h => hne_all ⟨hN₁_pos, h⟩
      have hempty : canonNonSqZFinset Z_lo Z_hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨ha, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp ha
        exact hZ_ge (lt_of_lt_of_le hlo hhi)
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
      exact hrhs_nn
    · have hN0 : N₁ = 0 := by omega
      subst hN0
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.filter_empty,
        Finset.sum_empty, abs_zero]
      exact hrhs_nn


/-! ## Section 2b: Direct Pólya–Vinogradov (`2 ≤ u ≤ U_cross`), Non-Principal Assembly & `hQuadAvg` -/

/-- Upper half-plane discrete `z`-annulus `Z_lo < ‖z‖_∞ ≤ Z_hi` with `0 < z₂` (prior to
primitive `gcd(z₁, z₂) = 1` and `¬ IsSquare (z₁ z₂)` filtering). -/
def discZAnnulus (Z_lo Z_hi : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 Z_hi).filter fun z =>
    0 < z.2 ∧ Z_lo < MaxNorm2 z ∧ MaxNorm2 z ≤ Z_hi

lemma canonAnnulus_eq_filter_discZAnnulus {Z_lo : ℕ} (hZ_lo : 1 ≤ Z_lo) (Z_hi : ℕ) :
    canonAnnulusFinset Z_lo Z_hi =
      (discZAnnulus Z_lo Z_hi).filter (fun z => Int.gcd z.1 z.2 = 1) := by
  ext z
  simp only [canonAnnulusFinset, discZAnnulus, Finset.mem_filter]
  constructor
  · rintro ⟨hbox, hcan, hlo, hhi⟩
    have hgt1 : 1 < MaxNorm2 z := lt_of_le_of_lt hZ_lo hlo
    obtain ⟨hgcd, hz2⟩ := (isCanon2_iff_of_one_lt_maxNorm2 hgt1).mp hcan
    exact ⟨⟨hbox, hz2, hlo, hhi⟩, hgcd⟩
  · rintro ⟨⟨hbox, hz2, hlo, hhi⟩, hgcd⟩
    exact ⟨hbox, ⟨hgcd, Or.inl hz2⟩, hlo, hhi⟩

/-- Restoring `IsSquare (z₁ z₂)` points inside `canonAnnulusFinset Z_lo Z_hi` changes a
`modQuadWeight m₂`-weighted sum of `|f z| ≤ F_sup` by at most `m₂ * Z_hi * F_sup`. -/
lemma abs_sum_canonNonSq_sub_canonAnnulus_le {Z_lo Z_hi m₂ : ℕ}
    (hZ_lo : 1 ≤ Z_lo) (hm₂ : 1 ≤ m₂) (f : (ℤ × ℤ) → ℝ) {F_sup : ℝ}
    (hF_nn : 0 ≤ F_sup)
    (hF : ∀ z ∈ canonAnnulusFinset Z_lo Z_hi, |f z| ≤ F_sup) :
    |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z * f z) -
      (∑ z ∈ canonAnnulusFinset Z_lo Z_hi, modQuadWeight m₂ z * f z)| ≤
      (m₂ : ℝ) * (Z_hi : ℝ) * F_sup := by
  unfold canonNonSqZFinset
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (canonAnnulusFinset Z_lo Z_hi) (fun z => IsSquare (z.1 * z.2))
    (fun z => modQuadWeight m₂ z * f z)
  have hdiff :
      (∑ z ∈ (canonAnnulusFinset Z_lo Z_hi).filter (fun z => ¬ IsSquare (z.1 * z.2)),
        modQuadWeight m₂ z * f z) -
      (∑ z ∈ canonAnnulusFinset Z_lo Z_hi, modQuadWeight m₂ z * f z) =
      -(∑ z ∈ (canonAnnulusFinset Z_lo Z_hi).filter (fun z => IsSquare (z.1 * z.2)),
        modQuadWeight m₂ z * f z) := by
    linarith only [hsplit]
  rw [hdiff, abs_neg]
  let SqSet := (intBox2 Z_hi).filter fun z =>
    IsCanon2 z ∧ 1 < MaxNorm2 z ∧ IsSquare (z.1 * z.2)
  have hsub : (canonAnnulusFinset Z_lo Z_hi).filter (fun z => IsSquare (z.1 * z.2)) ⊆ SqSet := by
    intro z hz
    obtain ⟨hcan_mem, hsq⟩ := Finset.mem_filter.mp hz
    obtain ⟨hbox, hcan, hlo, _⟩ := Finset.mem_filter.mp hcan_mem
    exact Finset.mem_filter.mpr ⟨hbox, hcan, lt_of_le_of_lt hZ_lo hlo, hsq⟩
  calc |(∑ z ∈ (canonAnnulusFinset Z_lo Z_hi).filter (fun z => IsSquare (z.1 * z.2)),
          modQuadWeight m₂ z * f z)|
      ≤ ∑ z ∈ (canonAnnulusFinset Z_lo Z_hi).filter (fun z => IsSquare (z.1 * z.2)),
          |modQuadWeight m₂ z * f z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ (canonAnnulusFinset Z_lo Z_hi).filter (fun z => IsSquare (z.1 * z.2)),
          ((m₂ : ℝ) * F_sup) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [abs_mul, (abs_of_nonneg (modQuadWeight_nonneg m₂ z) : |modQuadWeight m₂ z| = _)]
        exact mul_le_mul (modQuadWeight_le_self hm₂ z)
          (hF z (Finset.mem_filter.mp hz).1) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ((((canonAnnulusFinset Z_lo Z_hi).filter (fun z => IsSquare (z.1 * z.2))).card : ℕ) : ℝ) *
          ((m₂ : ℝ) * F_sup) := by simp
    _ ≤ ((SqSet.card : ℕ) : ℝ) * ((m₂ : ℝ) * F_sup) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card hsub)
          (mul_nonneg (Nat.cast_nonneg _) hF_nn)
    _ ≤ (Z_hi : ℝ) * ((m₂ : ℝ) * F_sup) :=
        mul_le_mul_of_nonneg_right (card_canon_isSquare_intBox2_le Z_hi)
          (mul_nonneg (Nat.cast_nonneg _) hF_nn)
    _ = (m₂ : ℝ) * (Z_hi : ℝ) * F_sup := by ring

/-- Exact Möbius expansion of any sum over `canonAnnulusFinset Z_lo Z_hi` into scaled grids
`z = (ℓ_z * z'.1, ℓ_z * z'.2)` with `z' ∈ intBox2 Z_hi`. -/
lemma sum_canonAnnulus_eq_sum_moebius_smul {Z_lo : ℕ} (hZ_lo : 1 ≤ Z_lo) (Z_hi : ℕ)
    (F : (ℤ × ℤ) → ℝ) :
    (∑ z ∈ canonAnnulusFinset Z_lo Z_hi, F z) =
      ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
        (ArithmeticFunction.moebius ℓ_z : ℝ) *
          ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
              (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
            F (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) := by
  rw [canonAnnulus_eq_filter_discZAnnulus hZ_lo Z_hi]
  have hmoeb : ∀ z ∈ discZAnnulus Z_lo Z_hi,
      (if Int.gcd z.1 z.2 = 1 then (1 : ℝ) else 0) =
        ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
          if ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2) then
            (ArithmeticFunction.moebius ℓ_z : ℝ)
          else 0 := by
    intro z hz
    obtain ⟨_, hz2_pos, _, hz_hi⟩ := Finset.mem_filter.mp hz
    set g := Int.gcd z.1 z.2
    have hg_pos : 1 ≤ g := by
      apply Nat.pos_of_ne_zero; intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).2; omega
    have hg_hi : g ≤ Z_hi := by
      have h1 : g ≤ z.2.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz2_pos.ne')
        (Int.gcd_dvd_natAbs_right z.1 z.2)
      exact h1.trans ((le_max_right _ _).trans hz_hi)
    have hfilt : (Finset.Icc (1 : ℕ) Z_hi).filter
        (fun ℓ_z : ℕ => ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2)) = g.divisors := by
      ext ℓ_z
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2), by omega⟩
      · rintro ⟨hdvd, _⟩
        have hd1 : ℓ_z ∣ z.1.natAbs := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
        have hd2 : ℓ_z ∣ z.2.natAbs := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hg_pos, (Nat.le_of_dvd hg_pos hdvd).trans hg_hi⟩,
          Int.ofNat_dvd_left.mpr hd1, Int.ofNat_dvd_left.mpr hd2⟩
    rw [← Finset.sum_filter, hfilt]
    have hmz :=
      congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hc := congrArg (Int.cast (R := ℝ)) hmz
    by_cases hg1 : g = 1
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
  calc (∑ z ∈ (discZAnnulus Z_lo Z_hi).filter (fun z => Int.gcd z.1 z.2 = 1), F z)
      = ∑ z ∈ discZAnnulus Z_lo Z_hi,
          (if Int.gcd z.1 z.2 = 1 then (1 : ℝ) else 0) * F z := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h : Int.gcd z.1 z.2 = 1 <;> simp [h]
    _ = ∑ z ∈ discZAnnulus Z_lo Z_hi,
          (∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
            if ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2) then
              (ArithmeticFunction.moebius ℓ_z : ℝ)
            else 0) * F z := by
          refine Finset.sum_congr rfl fun z hz => by rw [hmoeb z hz]
    _ = ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            ∑ z ∈ (discZAnnulus Z_lo Z_hi).filter
                (fun z => (ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2),
              F z := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ_z _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h : ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2) <;> simp [h]
    _ = ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
              F (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) := by
          refine Finset.sum_congr rfl fun ℓ_z hℓ => ?_
          congr 1
          have hℓ_pos : 1 ≤ ℓ_z := (Finset.mem_Icc.mp hℓ).1
          have hℓ_z : (ℓ_z : ℤ) ≠ 0 := by exact_mod_cast (by omega : ℓ_z ≠ 0)
          symm
          refine Finset.sum_bij (fun z' _ => (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)))
            ?_ ?_ ?_ ?_
          · intro z' hz'
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').2,
              ⟨z'.1, rfl⟩, ⟨z'.2, rfl⟩⟩
          · intro a _ b _ heq
            exact Prod.ext
              (mul_left_cancel₀ hℓ_z (congrArg Prod.fst heq))
              (mul_left_cancel₀ hℓ_z (congrArg Prod.snd heq))
          · intro z hz
            obtain ⟨hz_ann, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := Finset.mem_filter.mp hz
            have hz_hi : MaxNorm2 z ≤ Z_hi := (Finset.mem_filter.mp hz_ann).2.2.2
            have hq_box : (q₁, q₂) ∈ intBox2 Z_hi := by
              rw [mem_intBox2_iff]
              have h1 : q₁.natAbs ≤ z.1.natAbs := by
                rw [hq₁, Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.le_mul_of_pos_left _ hℓ_pos
              have h2 : q₂.natAbs ≤ z.2.natAbs := by
                rw [hq₂, Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.le_mul_of_pos_left _ hℓ_pos
              exact (max_le_max h1 h2).trans hz_hi
            refine ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨hq_box, ?_⟩, Prod.ext hq₁.symm hq₂.symm⟩
            simpa [← hq₁, ← hq₂] using hz_ann
          · intro _ _; rfl

/-- Period-tiling bound for `modQuadWeight m₂ (ℓ • z')` over `intBox2 R` (valid for all `R ≥ 0`,
including `R < m₂`): at most `4 * (R / m₂ + 1)² * m₂`. -/
lemma sum_intBox2_modQuadWeight_smul_le {m₂ ℓ : ℕ} (hm₂ : 1 ≤ m₂)
    (hcop : Nat.Coprime ℓ m₂) (R : ℕ) :
    (∑ z' ∈ intBox2 R, modQuadWeight m₂ (((ℓ : ℤ) * z'.1, (ℓ : ℤ) * z'.2))) ≤
      4 * ((((R / m₂ + 1 : ℕ) : ℝ) ^ 2)) * (m₂ : ℝ) := by
  let K : ℕ := R / m₂
  let Q_box : Finset (ℤ × ℤ) :=
    Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ)
  let R_box : Finset (ℕ × ℕ) := Finset.range m₂ ×ˢ Finset.range m₂
  let Φ (z : ℤ × ℤ) : (ℤ × ℤ) × (ℕ × ℕ) :=
    ((z.1 / (m₂ : ℤ), z.2 / (m₂ : ℤ)), (intModNat m₂ z.1, intModNat m₂ z.2))
  have hm₂_z : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
  have hdecomp : ∀ x : ℤ, (m₂ : ℤ) * (x / (m₂ : ℤ)) + (intModNat m₂ x : ℤ) = x := by
    intro x
    unfold intModNat
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x hm₂_z.ne'), add_comm]
    exact Int.emod_add_mul_ediv x (m₂ : ℤ)
  have hΦ_maps : (intBox2 R).image Φ ⊆ Q_box ×ˢ R_box := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz_norm := mem_intBox2_iff.mp hz
    have h1_abs : z.1.natAbs ≤ R := (le_max_left _ _).trans hz_norm
    have h2_abs : z.2.natAbs ≤ R := (le_max_right _ _).trans hz_norm
    have hq_mem : ∀ x : ℤ, x.natAbs ≤ R →
        x / (m₂ : ℤ) ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) := by
      intro x hx
      have hlo : -(R : ℤ) ≤ x := by omega
      have hhi : x ≤ (R : ℤ) := by omega
      have hdiv_eq := hdecomp x
      have hr_nn : (0 : ℤ) ≤ (intModNat m₂ x : ℤ) := Nat.cast_nonneg _
      have hr_lt : (intModNat m₂ x : ℤ) < (m₂ : ℤ) := by exact_mod_cast intModNat_lt hm₂ x
      have hR_lt : (R : ℤ) < (m₂ : ℤ) * ((K + 1 : ℕ) : ℤ) := by
        dsimp [K]
        have hlt_nat : R < m₂ * (R / m₂ + 1) := by
          have h1 := Nat.mod_add_div R m₂
          have h2 := Nat.mod_lt R (by omega : 0 < m₂)
          rw [mul_add, mul_one]; omega
        exact_mod_cast hlt_nat
      have hK_mul : (m₂ : ℤ) * (K : ℤ) ≤ (R : ℤ) := by
        dsimp [K]; exact_mod_cast Nat.mul_div_le R m₂
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra hlt_q
        push Not at hlt_q
        have hq_le : x / (m₂ : ℤ) ≤ -((K + 1 : ℕ) : ℤ) - 1 := by omega
        have hm_le : (m₂ : ℤ) * (x / (m₂ : ℤ)) ≤ (m₂ : ℤ) * (-((K + 1 : ℕ) : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left hq_le hm₂_z.le
        linarith
      · by_contra hgt_q
        push Not at hgt_q
        have hq_ge : (K : ℤ) + 1 ≤ x / (m₂ : ℤ) := by omega
        have hm_ge : (m₂ : ℤ) * ((K : ℤ) + 1) ≤ (m₂ : ℤ) * (x / (m₂ : ℤ)) :=
          mul_le_mul_of_nonneg_left hq_ge hm₂_z.le
        push_cast at hR_lt
        linarith
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hq_mem z.1 h1_abs, hq_mem z.2 h2_abs⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr (intModNat_lt hm₂ z.1),
         Finset.mem_range.mpr (intModNat_lt hm₂ z.2)⟩⟩
  have hΦ_inj : Set.InjOn Φ (intBox2 R : Set (ℤ × ℤ)) := by
    intro z₁ _ z₂ _ heq
    have hq_eq := congrArg Prod.fst heq
    have hr_eq := congrArg Prod.snd heq
    have hcoord : ∀ a b : ℤ,
        a / (m₂ : ℤ) = b / (m₂ : ℤ) → intModNat m₂ a = intModNat m₂ b → a = b := by
      intro a b hq hr
      calc a = (m₂ : ℤ) * (a / (m₂ : ℤ)) + (intModNat m₂ a : ℤ) := (hdecomp a).symm
        _ = (m₂ : ℤ) * (b / (m₂ : ℤ)) + (intModNat m₂ b : ℤ) := by rw [hq, hr]
        _ = b := hdecomp b
    exact Prod.ext
      (hcoord z₁.1 z₂.1 (congrArg Prod.fst hq_eq) (congrArg Prod.fst hr_eq))
      (hcoord z₁.2 z₂.2 (congrArg Prod.snd hq_eq) (congrArg Prod.snd hr_eq))
  have hper : ∀ z : ℤ × ℤ,
      modQuadWeight m₂ (((ℓ : ℤ) * z.1, (ℓ : ℤ) * z.2)) =
        modQuadWeight m₂ (((ℓ : ℤ) * ((Φ z).2.1 : ℤ), (ℓ : ℤ) * ((Φ z).2.2 : ℤ))) := by
    intro z
    refine modQuadWeight_periodic hm₂ ?_ ?_
    · dsimp [Φ]
      have : (ℓ : ℤ) * z.1 - (ℓ : ℤ) * (intModNat m₂ z.1 : ℤ) =
          (ℓ : ℤ) * (z.1 - (intModNat m₂ z.1 : ℤ)) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_sub_intModNat hm₂ z.1) (ℓ : ℤ)
    · dsimp [Φ]
      have : (ℓ : ℤ) * z.2 - (ℓ : ℤ) * (intModNat m₂ z.2 : ℤ) =
          (ℓ : ℤ) * (z.2 - (intModNat m₂ z.2 : ℤ)) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_sub_intModNat hm₂ z.2) (ℓ : ℤ)
  have hcard_Q : ((Q_box.card : ℕ) : ℝ) = 4 * (((K + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp [Q_box]
    rw [Finset.card_product, Int.card_Icc]
    have hto : ((K : ℤ) + 1 - -((K : ℤ) + 1)).toNat = 2 * (K + 1) := by omega
    rw [hto]; push_cast; ring
  have hR_sum :
      (∑ r ∈ R_box, modQuadWeight m₂ (((ℓ : ℤ) * (r.1 : ℤ), (ℓ : ℤ) * (r.2 : ℤ)))) ≤
        (m₂ : ℝ) := by
    dsimp [R_box]
    rw [sum_modQuadWeight_smul_period_eq hm₂ hcop]
    have hprod_le : (∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1 := by
      refine Finset.induction_on m₂.primeFactors le_rfl fun p s hp ih => ?_
      rw [Finset.prod_insert hp]
      have hp1 : (1 - 1 / ((p : ℝ) ^ 2)) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
        linarith
      have hs_nn : 0 ≤ ∏ q ∈ s, (1 - 1 / ((q : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg fun q _ => ?_
        rcases eq_zero_or_pos q with rfl | hq_pos
        · norm_num
        · have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq_pos)
          have : 1 / ((q : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ hq1 (sq_nonneg _)
          linarith
      exact (mul_le_mul hp1 ih hs_nn zero_le_one).trans (by norm_num)
    calc (m₂ : ℝ) * ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))
        ≤ (m₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = (m₂ : ℝ) := mul_one _
  calc (∑ z' ∈ intBox2 R, modQuadWeight m₂ (((ℓ : ℤ) * z'.1, (ℓ : ℤ) * z'.2)))
      = ∑ z' ∈ intBox2 R,
          modQuadWeight m₂ (((ℓ : ℤ) * ((Φ z').2.1 : ℤ), (ℓ : ℤ) * ((Φ z').2.2 : ℤ))) :=
        Finset.sum_congr rfl fun z' _ => hper z'
    _ = ∑ qr ∈ (intBox2 R).image Φ,
          modQuadWeight m₂ (((ℓ : ℤ) * (qr.2.1 : ℤ), (ℓ : ℤ) * (qr.2.2 : ℤ))) :=
        (Finset.sum_image (f := fun qr : (ℤ × ℤ) × (ℕ × ℕ) =>
          modQuadWeight m₂ (((ℓ : ℤ) * (qr.2.1 : ℤ), (ℓ : ℤ) * (qr.2.2 : ℤ)))) hΦ_inj).symm
    _ ≤ ∑ qr ∈ Q_box ×ˢ R_box,
          modQuadWeight m₂ (((ℓ : ℤ) * (qr.2.1 : ℤ), (ℓ : ℤ) * (qr.2.2 : ℤ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hΦ_maps
          (fun _ _ _ => modQuadWeight_nonneg m₂ _)
    _ = ((Q_box.card : ℕ) : ℝ) *
          (∑ r ∈ R_box, modQuadWeight m₂ (((ℓ : ℤ) * (r.1 : ℤ), (ℓ : ℤ) * (r.2 : ℤ)))) := by
        rw [Finset.sum_product]; simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (((K + 1 : ℕ) : ℝ) ^ 2)) * (m₂ : ℝ) := by
        rw [hcard_Q]
        exact mul_le_mul_of_nonneg_left hR_sum (by positivity)

/-- Inverse-square tail bound `∑_{ℓ = L + 1}^R 1 / ℓ² ≤ 1 / L` for `1 ≤ L`. -/
private lemma sum_Icc_inv_sq_tail_le {L : ℕ} (hL : 1 ≤ L) (R : ℕ) :
    (∑ ℓ ∈ Finset.Icc (L + 1) R, (1 : ℝ) / ((ℓ : ℝ) ^ 2)) ≤ 1 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  by_cases hLR : L ≤ R
  · have htel : ∀ M : ℕ, L ≤ M →
        (∑ ℓ ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
          1 / (L : ℝ) - 1 / (M : ℝ) := by
      intro M hLM
      induction M with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le hLM with hEq | hLt
        · simp only [Finset.Icc_eq_empty (by omega : ¬ (L + 1 ≤ m + 1)), Finset.sum_empty]
          rw [hEq, sub_self]
        · have hLm : L ≤ m := by omega
          have hu2 : Finset.Icc (L + 1) (m + 1) = insert (m + 1) (Finset.Icc (L + 1) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn2 : m + 1 ∉ Finset.Icc (L + 1) m := by simp only [Finset.mem_Icc]; omega
          rw [hu2, Finset.sum_insert hn2]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le (by omega : 0 < L) hLm)
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hterm : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
                1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
              rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
              push_cast; ring_nf
            rw [hdiff]
            exact div_le_div₀ zero_le_one le_rfl (mul_pos hm_pos hm1_pos)
              (by push_cast; nlinarith)
          linarith [ihm hLm, hterm]
    have hmain := htel R hLR
    have hnn : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (L + 1 ≤ R)), Finset.sum_empty]
    positivity

/-- Möbius truncation bound (`ℓ_z > L_z`) for any `modQuadWeight m₂`-weighted sum on
`discZAnnulus Z_lo Z_hi` when `1 ≤ m₂ ≤ (log B)^36` and `1 ≤ L_z ≤ (log B)^80`:
error at most `(36 * Z_lo² * F_sup) / (L_z * m₂)`. -/
lemma abs_moebius_tail_modQuadWeight_le {B F_sup : ℝ}
    (hB : Real.exp 32 ≤ B) (hF_nn : 0 ≤ F_sup)
    {Z_lo Z_hi m₂ L_z : ℕ}
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hm₂ : 1 ≤ m₂) (hm₂_hi : (m₂ : ℝ) ≤ (Real.log B) ^ 36)
    (hLz : 1 ≤ L_z) (hLz_hi : (L_z : ℝ) ≤ (Real.log B) ^ 80)
    (f : (ℤ × ℤ) → ℝ)
    (hf : ∀ z ∈ discZAnnulus Z_lo Z_hi, |f z| ≤ F_sup) :
    |(∑ ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi,
        (ArithmeticFunction.moebius ℓ_z : ℝ) *
          ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
              (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
            modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
              f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)))| ≤
      (36 * ((Z_lo : ℝ) ^ 2) * F_sup) / ((L_z : ℝ) * (m₂ : ℝ)) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
    have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
      unfold Z_cut
      have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
      have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
      linarith
    exact h1.trans (by exact_mod_cast hZ_cut)
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := lt_of_lt_of_le (by positivity) hZ_lo_r
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
  have hLz_pos : (0 : ℝ) < (L_z : ℝ) := by exact_mod_cast hLz
  have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  have hpt_ℓ : ∀ ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi,
      |(ArithmeticFunction.moebius ℓ_z : ℝ) *
          ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
              (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
            modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
              f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))| ≤
        (((32 * ((Z_lo : ℝ) ^ 2)) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) + 8 * (m₂ : ℝ)) * F_sup := by
    intro ℓ_z hℓ
    have hℓ_pos : 1 ≤ ℓ_z := le_trans (by omega : 1 ≤ L_z + 1) (Finset.mem_Icc.mp hℓ).1
    have hℓ_r_pos : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ_pos
    have hμ_le : |(ArithmeticFunction.moebius ℓ_z : ℝ)| ≤ 1 := abs_moebius_cast_le_one ℓ_z
    by_cases hcop : Nat.Coprime ℓ_z m₂
    · have hsub : (intBox2 Z_hi).filter (fun z' =>
          (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi) ⊆
          intBox2 (Z_hi / ℓ_z) := by
        intro z' hz'
        have hz_hi : MaxNorm2 (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ≤ Z_hi :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz').2).2.2.2
        rw [mem_intBox2_iff]
        have h1 : z'.1.natAbs ≤ Z_hi / ℓ_z :=
          (Nat.le_div_iff_mul_le hℓ_pos).mpr
            (by rw [mul_comm, ← Int.natAbs_natCast ℓ_z, ← Int.natAbs_mul]
                exact (le_max_left _ _).trans hz_hi)
        have h2 : z'.2.natAbs ≤ Z_hi / ℓ_z :=
          (Nat.le_div_iff_mul_le hℓ_pos).mpr
            (by rw [mul_comm, ← Int.natAbs_natCast ℓ_z, ← Int.natAbs_mul]
                exact (le_max_right _ _).trans hz_hi)
        exact max_le h1 h2
      have hbox_sum :
          (∑ z' ∈ intBox2 (Z_hi / ℓ_z),
            modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))) ≤
          ((32 * ((Z_lo : ℝ) ^ 2)) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) + 8 * (m₂ : ℝ) := by
        have h1 := sum_intBox2_modQuadWeight_smul_le hm₂ hcop (Z_hi / ℓ_z)
        have hK_le : (((Z_hi / ℓ_z) / m₂ : ℕ) : ℝ) ≤
            (2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by
          rw [Nat.div_div_eq_div_mul]
          have hmul_le : ((Z_hi / (ℓ_z * m₂) : ℕ) : ℝ) * ((ℓ_z : ℝ) * (m₂ : ℝ)) ≤
              2 * (Z_lo : ℝ) := by
            have hn : (Z_hi / (ℓ_z * m₂)) * (ℓ_z * m₂) ≤ Z_hi := Nat.div_mul_le_self _ _
            exact (by exact_mod_cast hn : ((Z_hi / (ℓ_z * m₂) : ℕ) : ℝ) *
              ((ℓ_z : ℝ) * (m₂ : ℝ)) ≤ (Z_hi : ℝ)).trans hZhi_r
          exact (le_div_iff₀ (mul_pos hℓ_r_pos hm₂_pos)).mpr hmul_le
        have hsq_le : ((((Z_hi / ℓ_z) / m₂ + 1 : ℕ) : ℝ) ^ 2) ≤
            2 * (((2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) ^ 2) + 2 := by
          set a := (((Z_hi / ℓ_z) / m₂ : ℕ) : ℝ)
          set b := (2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))
          have ha_nn : 0 ≤ a := Nat.cast_nonneg _
          have h2ab : (a + 1) ^ 2 ≤ 2 * (a ^ 2) + 2 := by nlinarith [sq_nonneg (a - 1)]
          have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha_nn hK_le 2
          push_cast
          linarith
        refine h1.trans ?_
        calc (4 * ((((Z_hi / ℓ_z) / m₂ + 1 : ℕ) : ℝ) ^ 2)) * (m₂ : ℝ)
            ≤ (4 * (2 * (((2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) ^ 2) + 2)) * (m₂ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hm₂_pos.le
          _ = ((32 * ((Z_lo : ℝ) ^ 2)) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) + 8 * (m₂ : ℝ) := by
              have hden : ((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ) ≠ 0 :=
                mul_ne_zero (pow_ne_zero 2 hℓ_r_pos.ne') hm₂_pos.ne'
              have hd1 : (ℓ_z : ℝ) * (m₂ : ℝ) ≠ 0 := mul_ne_zero hℓ_r_pos.ne' hm₂_pos.ne'
              rw [div_pow, mul_pow]
              field_simp [hℓ_r_pos.ne', hm₂_pos.ne']; ring
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius ℓ_z : ℝ)| *
              |(∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                  (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
                modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
                  f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)))|
          ≤ 1 * (∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                  (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
                modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) * F_sup) := by
              refine mul_le_mul hμ_le ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun z' hz' => ?_)) (abs_nonneg _) zero_le_one
              rw [abs_mul, (abs_of_nonneg (modQuadWeight_nonneg m₂ _) :
                |modQuadWeight m₂ _| = _)]
              exact mul_le_mul_of_nonneg_left
                (hf _ (Finset.mem_filter.mp hz').2) (modQuadWeight_nonneg m₂ _)
        _ ≤ (∑ z' ∈ intBox2 (Z_hi / ℓ_z),
              modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))) * F_sup := by
              rw [one_mul, ← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ => modQuadWeight_nonneg m₂ _)) hF_nn
        _ ≤ (((32 * ((Z_lo : ℝ) ^ 2)) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) + 8 * (m₂ : ℝ)) * F_sup :=
              mul_le_mul_of_nonneg_right hbox_sum hF_nn
    · have hzero : ∀ z' : ℤ × ℤ,
          modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) = 0 :=
        modQuadWeight_smul_eq_zero_of_not_coprime hm₂ hcop
      simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
      positivity
  have hconst_sum :
      (∑ _ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi, (8 * (m₂ : ℝ))) ≤
        (4 * ((Z_lo : ℝ) ^ 2)) / ((L_z : ℝ) * (m₂ : ℝ)) := by
    have hcard : (((Finset.Icc (L_z + 1) Z_hi).card : ℕ) : ℝ) ≤ (Z_hi : ℝ) := by
      rw [Nat.card_Icc]
      have : Z_hi + 1 - (L_z + 1) ≤ Z_hi := by omega
      exact_mod_cast this
    have h16 : 16 * (m₂ : ℝ) * (Z_lo : ℝ) ≤
        (4 * ((Z_lo : ℝ) ^ 2)) / ((L_z : ℝ) * (m₂ : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hLz_pos hm₂_pos)]
      have hprod_hi : (L_z : ℝ) * ((m₂ : ℝ) ^ 2) ≤ (Real.log B) ^ 152 := by
        calc (L_z : ℝ) * ((m₂ : ℝ) ^ 2)
            ≤ ((Real.log B) ^ 80) * (((Real.log B) ^ 36) ^ 2) :=
              mul_le_mul hLz_hi (pow_le_pow_left₀ hm₂_pos.le hm₂_hi 2)
                (sq_nonneg _) (pow_nonneg hL_pos.le 80)
          _ = (Real.log B) ^ 152 := by
              rw [pow_mul_eq_r2 (m := 36) (n := 2) (k := 72) (by omega),
                  pow_add_eq_r2 (m := 80) (n := 72) (k := 152) (by omega)]
      have h152_le : 4 * (L_z : ℝ) * ((m₂ : ℝ) ^ 2) ≤ (Z_lo : ℝ) := by
        calc 4 * (L_z : ℝ) * ((m₂ : ℝ) ^ 2)
            ≤ 4 * ((Real.log B) ^ 152) := by linarith only [hprod_hi]
          _ ≤ 16 * ((Real.log B) ^ 160) :=
              mul_le_mul (by norm_num)
                (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 152 ≤ 160))
                (pow_nonneg hL_pos.le 152) (by norm_num)
          _ ≤ (Z_lo : ℝ) := hZ_lo_r
      have hmulZ := mul_le_mul_of_nonneg_left h152_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hZ_pos.le)
      linarith
    calc (∑ _ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi, (8 * (m₂ : ℝ)))
        = (((Finset.Icc (L_z + 1) Z_hi).card : ℕ) : ℝ) * (8 * (m₂ : ℝ)) := by simp
      _ ≤ (2 * (Z_lo : ℝ)) * (8 * (m₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right (hcard.trans hZhi_r) (by positivity)
      _ = 16 * (m₂ : ℝ) * (Z_lo : ℝ) := by ring
      _ ≤ (4 * ((Z_lo : ℝ) ^ 2)) / ((L_z : ℝ) * (m₂ : ℝ)) := h16
  calc |(∑ ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi, _)|
      ≤ ∑ ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi,
          (((32 * ((Z_lo : ℝ) ^ 2)) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) + 8 * (m₂ : ℝ)) * F_sup :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_ℓ)
    _ = (((32 * ((Z_lo : ℝ) ^ 2)) / (m₂ : ℝ)) *
          (∑ ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi, (1 : ℝ) / ((ℓ_z : ℝ) ^ 2)) +
          (∑ _ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi, (8 * (m₂ : ℝ)))) * F_sup := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun ℓ_z _ => by ring
    _ ≤ ((((32 * ((Z_lo : ℝ) ^ 2)) / (m₂ : ℝ)) * (1 / (L_z : ℝ))) +
          ((4 * ((Z_lo : ℝ) ^ 2)) / ((L_z : ℝ) * (m₂ : ℝ)))) * F_sup :=
        mul_le_mul_of_nonneg_right
          (add_le_add
            (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le hLz Z_hi) (by positivity))
            hconst_sum)
          hF_nn
    _ = (36 * ((Z_lo : ℝ) ^ 2) * F_sup) / ((L_z : ℝ) * (m₂ : ℝ)) := by
        rw [div_mul_div_comm, mul_one, mul_comm (m₂ : ℝ) (L_z : ℝ), ← add_div]
        ring

/-- Single-block 1D Jacobi progression bound on `Finset.range L_b` with Lipschitz weight
`|g (q_lo + j) - g q_lo| ≤ W_lip`. -/
private lemma abs_prog_jacobi_single_block_le
    {u m₂ : ℕ}
    (hu2 : 2 ≤ u) (hu_odd : Odd u) (hu_sqf : Squarefree u)
    (hcop_m₂u : Nat.Coprime m₂ u)
    (c : ℤ) (q_lo r₂ L_b : ℕ) (g : ℕ → ℝ) {W_sup W_lip : ℝ}
    (hWs_nn : 0 ≤ W_sup) (_hWl_nn : 0 ≤ W_lip)
    (hg_sup : ∀ j < L_b, |g (q_lo + j)| ≤ W_sup)
    (hg_lip : ∀ j < L_b, |g (q_lo + j) - g q_lo| ≤ W_lip) :
    |(∑ j ∈ Finset.range L_b,
        (jacobiSym (c * ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) * g (q_lo + j))| ≤
      ((L_b : ℝ) * W_lip) +
        (Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup) := by
  have hpv_nn : 0 ≤ Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hl : 0 ≤ 1 + Real.log (u : ℝ) := by linarith [Real.log_nonneg hu1]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl) hWs_nn
  rcases eq_zero_or_pos L_b with rfl | hLb_pos
  · simp only [Finset.range_zero, Finset.sum_empty, abs_zero, Nat.cast_zero, zero_mul, zero_add]
    exact hpv_nn
  · have hjac_abs : ∀ a : ℤ, |(jacobiSym a u : ℝ)| ≤ 1 := fun a => by
      rcases jacobiSym.trichotomy a u with h | h | h <;> rw [h] <;> norm_num
    have hsplit :
        (∑ j ∈ Finset.range L_b,
          (jacobiSym (c * ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) * g (q_lo + j)) =
        (∑ j ∈ Finset.range L_b,
          (jacobiSym (c * ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) *
            (g (q_lo + j) - g q_lo)) +
        (g q_lo * (jacobiSym c u : ℝ) *
          ∑ j ∈ Finset.range L_b,
            (jacobiSym ((((q_lo * m₂ + r₂ : ℕ) : ℤ) + (m₂ : ℤ) * (j : ℤ))) u : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ)) =
          ((q_lo * m₂ + r₂ : ℕ) : ℤ) + (m₂ : ℤ) * (j : ℤ) := by
        push_cast; ring
      rw [harg, jacobiSym.mul_left]
      push_cast; ring
    have h1 :
        |(∑ j ∈ Finset.range L_b,
          (jacobiSym (c * ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) *
            (g (q_lo + j) - g q_lo))| ≤ (L_b : ℝ) * W_lip := by
      calc |(∑ j ∈ Finset.range L_b, _)|
          ≤ ∑ j ∈ Finset.range L_b,
              |(jacobiSym (c * ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) *
                (g (q_lo + j) - g q_lo)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range L_b, W_lip := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            calc |(jacobiSym _ u : ℝ)| * |g (q_lo + j) - g q_lo|
                ≤ 1 * W_lip := mul_le_mul (hjac_abs _)
                    (hg_lip j (Finset.mem_range.mp hj)) (abs_nonneg _) zero_le_one
              _ = W_lip := one_mul _
        _ = (L_b : ℝ) * W_lip := by simp
    have h2 :
        |g q_lo * (jacobiSym c u : ℝ) *
          ∑ j ∈ Finset.range L_b,
            (jacobiSym ((((q_lo * m₂ + r₂ : ℕ) : ℤ) + (m₂ : ℤ) * (j : ℤ))) u : ℝ)| ≤
        Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup := by
      rw [abs_mul, abs_mul]
      have hpv := abs_sum_jacobiSym_prog_odd_sqfree_le hu2 hu_odd hu_sqf
        ((q_lo * m₂ + r₂ : ℕ) : ℤ) (m₂ : ℤ)
        (by simpa only [Int.natAbs_natCast] using hcop_m₂u) L_b
      have hg0 : |g q_lo| ≤ W_sup := by
        simpa only [add_zero] using hg_sup 0 hLb_pos
      calc (|g q_lo| * |(jacobiSym c u : ℝ)|) * |(∑ j ∈ Finset.range L_b, _)|
          ≤ (W_sup * 1) * (Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ))) :=
            mul_le_mul
              (mul_le_mul hg0 (hjac_abs c) (abs_nonneg _) hWs_nn)
              hpv (abs_nonneg _) (mul_nonneg hWs_nn zero_le_one)
        _ = Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Multi-block 1D Jacobi progression bound on `Finset.Icc q_lo q_hi` by strong induction on length,
chopping into blocks of length `1 ≤ B_len`. -/
private lemma abs_prog_jacobi_block_lipschitz_le
    {u m₂ B_len q_lo q_hi : ℕ}
    (hu2 : 2 ≤ u) (hu_odd : Odd u) (hu_sqf : Squarefree u)
    (hcop_m₂u : Nat.Coprime m₂ u) (hB_len : 1 ≤ B_len)
    (c : ℤ) (r₂ : ℕ) (g : ℕ → ℝ) {W_sup W_lip : ℝ}
    (hWs_nn : 0 ≤ W_sup) (hWl_nn : 0 ≤ W_lip)
    (hg_sup : ∀ q ∈ Finset.Icc q_lo q_hi, |g q| ≤ W_sup)
    (hg_lip : ∀ q₀ ∈ Finset.Icc q_lo q_hi, ∀ q ∈ Finset.Icc q_lo q_hi,
      q₀ ≤ q → q < q₀ + B_len → |g q - g q₀| ≤ W_lip) :
    |(∑ q ∈ Finset.Icc q_lo q_hi,
        (jacobiSym (c * (((q * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) * g q)| ≤
      (((q_hi + 1 - q_lo : ℕ) : ℝ) * W_lip) +
        ((((q_hi + 1 - q_lo) / B_len + 1 : ℕ) : ℝ) *
          Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup) := by
  have hpv_nn : 0 ≤ Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hl : 0 ≤ 1 + Real.log (u : ℝ) := by linarith [Real.log_nonneg hu1]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl) hWs_nn
  by_cases hle : q_lo ≤ q_hi
  · have hreindex :
        (∑ q ∈ Finset.Icc q_lo q_hi,
          (jacobiSym (c * (((q * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) * g q) =
        ∑ j ∈ Finset.range (q_hi + 1 - q_lo),
          (jacobiSym (c * ((((q_lo + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) * g (q_lo + j) := by
      symm
      refine Finset.sum_bij (fun j _ => q_lo + j) ?_ ?_ ?_ ?_
      · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro q hq; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
        exact ⟨q - q_lo, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreindex]
    let L_tot := q_hi + 1 - q_lo
    have hrng : ∀ L : ℕ, L ≤ L_tot →
        ∀ a : ℕ, q_lo ≤ a → a + L ≤ q_lo + L_tot →
          |(∑ j ∈ Finset.range L,
              (jacobiSym (c * ((((a + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) * g (a + j))| ≤
            ((L : ℝ) * W_lip) +
              (((L / B_len + 1 : ℕ) : ℝ) *
                Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup) := by
      intro L
      induction L using Nat.strong_induction_on with
      | h L ih =>
        intro hL_tot a ha_lo ha_hi
        have ha_mem : ∀ j < L, a + j ∈ Finset.Icc q_lo q_hi := fun j hj =>
          Finset.mem_Icc.mpr ⟨by omega, by dsimp [L_tot] at ha_hi; omega⟩
        by_cases hLB : L ≤ B_len
        · have h1 := abs_prog_jacobi_single_block_le hu2 hu_odd hu_sqf hcop_m₂u c a r₂ L g
            hWs_nn hWl_nn
            (fun j hj => hg_sup (a + j) (ha_mem j hj))
            (fun j hj => hg_lip a (ha_mem 0 (lt_of_le_of_lt (Nat.zero_le j) hj))
              (a + j) (ha_mem j hj) (Nat.le_add_right a j) (by omega))
          refine h1.trans (add_le_add le_rfl ?_)
          have hge1 : (1 : ℝ) ≤ ((L / B_len + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.le_add_left 1 (L / B_len))
          calc Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup
              = 1 * (Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup) := (one_mul _).symm
            _ ≤ ((L / B_len + 1 : ℕ) : ℝ) *
                  (Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup) :=
                mul_le_mul_of_nonneg_right hge1 hpv_nn
            _ = _ := by ring
        · have hBL_lt : B_len < L := by omega
          have hsplit_L : L = B_len + (L - B_len) := by omega
          conv_lhs => rw [hsplit_L, Finset.sum_range_add]
          have hblk1 := abs_prog_jacobi_single_block_le hu2 hu_odd hu_sqf hcop_m₂u c a r₂ B_len g
            hWs_nn hWl_nn
            (fun j hj => hg_sup (a + j) (ha_mem j (lt_trans hj hBL_lt)))
            (fun j hj => hg_lip a (ha_mem 0 (lt_of_le_of_lt (Nat.zero_le _) hBL_lt))
              (a + j) (ha_mem j (lt_trans hj hBL_lt)) (Nat.le_add_right a j) (by omega))
          have hshift_sum :
              (∑ j ∈ Finset.range (L - B_len),
                (jacobiSym (c * ((((a + (B_len + j)) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) *
                  g (a + (B_len + j))) =
              ∑ j ∈ Finset.range (L - B_len),
                (jacobiSym (c * (((((a + B_len) + j) * m₂ + r₂ : ℕ) : ℤ))) u : ℝ) *
                  g ((a + B_len) + j) :=
            Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc a B_len j]
          rw [hshift_sum]
          have hblk2 := ih (L - B_len) (by omega) (by omega) (a + B_len) (by omega) (by omega)
          have hdiv_eq : (L - B_len) / B_len + 1 + 1 = L / B_len + 1 := by
            have : L / B_len = (L - B_len) / B_len + 1 := by
              conv_lhs => rw [show L = (L - B_len) + B_len by omega]
              exact Nat.add_div_right (L - B_len) hB_len
            omega
          calc |(_ + _)|
              ≤ |(∑ j ∈ Finset.range B_len, _)| + |(∑ j ∈ Finset.range (L - B_len), _)| :=
                abs_add_le _ _
            _ ≤ (((B_len : ℝ) * W_lip) +
                  (Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup)) +
                ((((L - B_len : ℕ) : ℝ) * W_lip) +
                  ((((L - B_len) / B_len + 1 : ℕ) : ℝ) *
                    Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup)) :=
                add_le_add hblk1 hblk2
            _ = (((B_len + (L - B_len) : ℕ) : ℝ) * W_lip) +
                (((((L - B_len) / B_len + 1 + 1 : ℕ) : ℝ) *
                  Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup)) := by
                push_cast; ring
            _ = ((L : ℝ) * W_lip) +
                (((L / B_len + 1 : ℕ) : ℝ) *
                  Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup) := by
                rw [← hsplit_L, hdiv_eq]
    exact hrng L_tot le_rfl q_lo le_rfl le_rfl
  · simp only [Finset.Icc_eq_empty hle, Finset.sum_empty, abs_zero]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hl : 0 ≤ 1 + Real.log (u : ℝ) := by linarith [Real.log_nonneg hu1]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hWl_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hl) hWs_nn)

/-- Exact residue-class partition of `Finset.Icc a b` modulo `m₂ ≥ 1`. -/
private lemma sum_Icc_mod_partition_eq {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (a b : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ Finset.Icc a b, f y) =
      ∑ r₂ ∈ Finset.range m₂,
        if r₂ ≤ b then
          ∑ q ∈ Finset.Icc (if a ≤ r₂ then 0 else (a - r₂ - 1) / m₂ + 1) ((b - r₂) / m₂),
            f (q * m₂ + r₂)
        else 0 := by
  let Pairs := (Finset.range m₂ ×ˢ Finset.Icc 0 (b / m₂)).filter
    fun rq : ℕ × ℕ => a ≤ rq.2 * m₂ + rq.1 ∧ rq.2 * m₂ + rq.1 ≤ b
  have hbij : (∑ y ∈ Finset.Icc a b, f y) =
      ∑ rq ∈ Pairs, f (rq.2 * m₂ + rq.1) := by
    refine Finset.sum_bij (fun y _ => (y % m₂, y / m₂)) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hy
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt y (by omega)),
           Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hb⟩⟩, ?_⟩
      dsimp only
      have heq : (y / m₂) * m₂ + y % m₂ = y := by
        have := Nat.div_add_mod y m₂; linarith
      rw [heq]; exact ⟨ha, hb⟩
    · intro y₁ _ y₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      have hd1 := Nat.div_add_mod y₁ m₂
      have hd2 := Nat.div_add_mod y₂ m₂
      rw [h1, h2] at hd1
      linarith
    · intro ⟨r₂, q⟩ hrq
      obtain ⟨hprod, ha, hb⟩ := Finset.mem_filter.mp hrq
      have hr₂ : r₂ < m₂ := Finset.mem_range.mp (Finset.mem_product.mp hprod).1
      refine ⟨q * m₂ + r₂, Finset.mem_Icc.mpr ⟨ha, hb⟩, ?_⟩
      have hmod : (q * m₂ + r₂) % m₂ = r₂ := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
      have hdiv : (q * m₂ + r₂) / m₂ = q := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < m₂), Nat.div_eq_of_lt hr₂, add_zero]
      exact Prod.ext hmod hdiv
    · intro y _
      dsimp only
      have heq : (y / m₂) * m₂ + y % m₂ = y := by
        have := Nat.div_add_mod y m₂; linarith
      rw [heq]
  rw [hbij]
  dsimp only [Pairs]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun r₂ hr₂_mem => ?_
  have hr₂_lt : r₂ < m₂ := Finset.mem_range.mp hr₂_mem
  dsimp only
  by_cases hrb : r₂ ≤ b
  · simp only [hrb, ↓reduceIte, ← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨_, ha_q, hb_q⟩
      refine ⟨?_, (Nat.le_div_iff_mul_le (by omega : 0 < m₂)).mpr (by omega)⟩
      by_cases har : a ≤ r₂
      · simp [har]
      · simp only [har, ↓reduceIte]
        have hgt : a - r₂ - 1 < q * m₂ := by omega
        have hlt_div : (a - r₂ - 1) / m₂ < q :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hgt)
        omega
    · rintro ⟨hq_lo, hq_hi⟩
      have hb_q : q * m₂ + r₂ ≤ b := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < m₂)).mp hq_hi; omega
      have hq_b : q ≤ b / m₂ :=
        (Nat.le_div_iff_mul_le (by omega : 0 < m₂)).mpr (by omega)
      refine ⟨hq_b, ?_, hb_q⟩
      by_cases har : a ≤ r₂
      · omega
      · simp only [har, ↓reduceIte] at hq_lo
        have hdiv := Nat.div_add_mod (a - r₂ - 1) m₂
        have hmod := Nat.mod_lt (a - r₂ - 1) (by omega : 0 < m₂)
        have hstep : a - r₂ - 1 < ((a - r₂ - 1) / m₂ + 1) * m₂ := by
          rw [add_mul, one_mul]; linarith
        have hmul := Nat.mul_le_mul_right m₂ hq_lo
        omega
  · simp only [hrb, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ => ?_
    have : ¬ (a ≤ q * m₂ + r₂ ∧ q * m₂ + r₂ ≤ b) := by omega
    simp [this]

/-- 1D `z₁'`-tiling combined with full `r₂` period sum of `modQuadWeight m₂ (ℓ_z • (r₁, r₂))`. -/
private lemma sum_Icc_int_modQuadWeight_smul_period_le {m₂ ℓ_z : ℕ}
    (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime ℓ_z m₂) (R₁ : ℕ) :
    (∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
      ∑ r₂ ∈ Finset.range m₂,
        modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) ≤
      2 * (((R₁ / m₂ + 1 : ℕ) : ℝ)) * (m₂ : ℝ) := by
  let K : ℕ := R₁ / m₂
  let Q₁ : Finset ℤ := Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ)
  let Φ₁ (x : ℤ) : ℤ × ℕ := (x / (m₂ : ℤ), intModNat m₂ x)
  have hm₂_z : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
  have hdecomp : ∀ x : ℤ, (m₂ : ℤ) * (x / (m₂ : ℤ)) + (intModNat m₂ x : ℤ) = x := by
    intro x; unfold intModNat
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x hm₂_z.ne'), add_comm]
    exact Int.emod_add_mul_ediv x (m₂ : ℤ)
  have hmaps : (Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ)).image Φ₁ ⊆ Q₁ ×ˢ Finset.range m₂ := by
    intro qr hqr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
    have hdiv_eq := hdecomp x
    have hr_nn : (0 : ℤ) ≤ (intModNat m₂ x : ℤ) := Nat.cast_nonneg _
    have hr_lt : (intModNat m₂ x : ℤ) < (m₂ : ℤ) := by exact_mod_cast intModNat_lt hm₂ x
    have hR_lt : (R₁ : ℤ) < (m₂ : ℤ) * ((K + 1 : ℕ) : ℤ) := by
      dsimp [K]
      have h1 := Nat.mod_add_div R₁ m₂
      have h2 := Nat.mod_lt R₁ (by omega : 0 < m₂)
      have hn : R₁ < m₂ * (R₁ / m₂ + 1) := by rw [mul_add, mul_one]; omega
      exact_mod_cast hn
    have hK_mul : (m₂ : ℤ) * (K : ℤ) ≤ (R₁ : ℤ) := by
      dsimp [K]; exact_mod_cast Nat.mul_div_le R₁ m₂
    dsimp only [Φ₁]
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_range.mpr (intModNat_lt hm₂ x)⟩
    · by_contra hlt
      push Not at hlt
      have hq_le : x / (m₂ : ℤ) ≤ -((K + 1 : ℕ) : ℤ) - 1 := by omega
      have hm_le := mul_le_mul_of_nonneg_left hq_le hm₂_z.le
      linarith
    · by_contra hgt
      push Not at hgt
      have hq_ge : (K : ℤ) + 1 ≤ x / (m₂ : ℤ) := by omega
      have hm_ge := mul_le_mul_of_nonneg_left hq_ge hm₂_z.le
      push_cast at hR_lt; linarith
  have hinj : Set.InjOn Φ₁ (Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ) : Set ℤ) := by
    intro a _ b _ heq
    dsimp only [Φ₁] at heq
    calc a = (m₂ : ℤ) * (a / (m₂ : ℤ)) + (intModNat m₂ a : ℤ) := (hdecomp a).symm
      _ = (m₂ : ℤ) * (b / (m₂ : ℤ)) + (intModNat m₂ b : ℤ) := by
          rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      _ = b := hdecomp b
  have hcard_Q₁ : ((Q₁.card : ℕ) : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) := by
    dsimp [Q₁]; rw [Int.card_Icc]
    have hto : ((K : ℤ) + 1 - -((K : ℤ) + 1)).toNat = 2 * (K + 1) := by omega
    rw [hto]; push_cast; ring
  have hper_sum :
      (∑ r₁ ∈ Finset.range m₂, ∑ r₂ ∈ Finset.range m₂,
        modQuadWeight m₂ (((ℓ_z : ℤ) * (r₁ : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) ≤ (m₂ : ℝ) := by
    have hprod_sum :
        (∑ r₁ ∈ Finset.range m₂, ∑ r₂ ∈ Finset.range m₂,
          modQuadWeight m₂ (((ℓ_z : ℤ) * (r₁ : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) =
        ∑ u ∈ Finset.range m₂ ×ˢ Finset.range m₂,
          modQuadWeight m₂ (((ℓ_z : ℤ) * (u.1 : ℤ), (ℓ_z : ℤ) * (u.2 : ℤ))) :=
      (Finset.sum_product (s := Finset.range m₂) (t := Finset.range m₂)
        (f := fun u : ℕ × ℕ => modQuadWeight m₂ (((ℓ_z : ℤ) * (u.1 : ℤ), (ℓ_z : ℤ) * (u.2 : ℤ))))).symm
    rw [hprod_sum, sum_modQuadWeight_smul_period_eq hm₂ hcop]
    have hprod_le : (∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1 := by
      refine Finset.induction_on m₂.primeFactors le_rfl fun p s hp ih => ?_
      rw [Finset.prod_insert hp]
      have hp1 : (1 - 1 / ((p : ℝ) ^ 2)) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
        linarith
      have hs_nn : 0 ≤ ∏ q ∈ s, (1 - 1 / ((q : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg fun q _ => ?_
        rcases eq_zero_or_pos q with rfl | hq_pos
        · norm_num
        · have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq_pos)
          have : 1 / ((q : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ hq1 (sq_nonneg _)
          linarith
      exact (mul_le_mul hp1 ih hs_nn zero_le_one).trans (by norm_num)
    calc (m₂ : ℝ) * ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))
        ≤ (m₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = (m₂ : ℝ) := mul_one _
  calc (∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
          ∑ r₂ ∈ Finset.range m₂,
            modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ))))
      = ∑ qr ∈ (Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ)).image Φ₁,
          ∑ r₂ ∈ Finset.range m₂,
            modQuadWeight m₂ (((ℓ_z : ℤ) * (qr.2 : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ))) :=
        (Finset.sum_image (f := fun qr : ℤ × ℕ =>
          ∑ r₂ ∈ Finset.range m₂,
            modQuadWeight m₂ (((ℓ_z : ℤ) * (qr.2 : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) hinj).symm
    _ ≤ ∑ qr ∈ Q₁ ×ˢ Finset.range m₂,
          ∑ r₂ ∈ Finset.range m₂,
            modQuadWeight m₂ (((ℓ_z : ℤ) * (qr.2 : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hmaps
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => modQuadWeight_nonneg m₂ _)
    _ = ((Q₁.card : ℕ) : ℝ) *
          (∑ r₁ ∈ Finset.range m₂, ∑ r₂ ∈ Finset.range m₂,
            modQuadWeight m₂ (((ℓ_z : ℤ) * (r₁ : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) := by
        rw [Finset.sum_product]; simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((K + 1 : ℕ) : ℝ)) * (m₂ : ℝ) := by
        rw [hcard_Q₁]
        exact mul_le_mul_of_nonneg_left hper_sum (by positivity)

/-- **Fixed-`(ℓ_z, m₂, u)` 2D Direct Pólya–Vinogradov + Block-Lipschitz Sum**:
For `1 ≤ ℓ_z ≤ L_z_pv B` (`Coprime ℓ_z m₂`), `1 ≤ m₂ ≤ M₂_cut B`, and `2 ≤ u ≤ U_cross B Z_lo`
(`Squarefree u`, `Coprime u m₂`), `m₂` cancels out of the character sum and leaves `1 / m₂` in the
Lipschitz error! -/
private lemma abs_smul_modQuadWeight_chiZ_le {B W_sup W_lip : ℝ}
    (hB : Real.exp 32 ≤ B) (hWs_nn : 0 ≤ W_sup) (hWl_nn : 0 ≤ W_lip)
    {Z_lo Z_hi ℓ_z m₂ u : ℕ}
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hℓ : 1 ≤ ℓ_z) (hℓ_hi : ℓ_z ≤ L_z_pv B)
    (hm₂ : 1 ≤ m₂) (hm₂_hi : m₂ ≤ M₂_cut B)
    (hcop_ℓm₂ : Nat.Coprime ℓ_z m₂)
    (hu2 : 2 ≤ u) (hu_hi : u ≤ U_cross B Z_lo)
    (hu_sqf : Squarefree u) (hcop_um₂ : Nat.Coprime u m₂)
    (w : (ℤ × ℤ) → ℝ)
    (hw_sup : ∀ z ∈ discZAnnulus Z_lo Z_hi, |w z| ≤ W_sup)
    (hw_lip : ∀ z₀ ∈ discZAnnulus Z_lo Z_hi, ∀ z ∈ discZAnnulus Z_lo Z_hi,
      z.1 = z₀.1 → |(z.2 : ℝ) - (z₀.2 : ℝ)| ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25) →
      |w z - w z₀| ≤ W_lip) :
    |(∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
          (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
        modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
          (chiZ ((((ℓ_z : ℤ) * z'.1) * ((ℓ_z : ℤ) * z'.2))) u : ℝ) *
          w (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)))| ≤
      ((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) +
        ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) / (ℓ_z : ℝ)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
  by_cases hZ_lt : Z_lo < Z_hi
  · by_cases hu_odd : Odd u
    · have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
        have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
          unfold Z_cut
          have h1_160 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
          have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
          linarith
        exact h1.trans (by exact_mod_cast hZ_cut)
      have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := lt_of_lt_of_le (by positivity) hZ_lo_r
      have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
      have hℓ_r_hi : (ℓ_z : ℝ) ≤ (Real.log B) ^ 80 :=
        (by exact_mod_cast hℓ_hi : (ℓ_z : ℝ) ≤ (L_z_pv B : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hm₂_r_hi : (m₂ : ℝ) ≤ (Real.log B) ^ 36 :=
        (by exact_mod_cast hm₂_hi : (m₂ : ℝ) ≤ (M₂_cut B : ℝ)).trans
          (Nat.floor_le (by positivity))
      let F25 : ℕ := Nat.floor ((Real.log B) ^ 25) + 1
      have hF25_pos : 1 ≤ F25 := Nat.le_add_left 1 _
      have hF25_lo : (Real.log B) ^ 25 ≤ (F25 : ℝ) := by
        dsimp [F25]; push_cast
        exact (Nat.lt_floor_add_one ((Real.log B) ^ 25)).le
      have hF25_hi : (F25 : ℝ) ≤ 2 * ((Real.log B) ^ 25) := by
        dsimp [F25]; push_cast
        have h1 : (Nat.floor ((Real.log B) ^ 25) : ℝ) ≤ (Real.log B) ^ 25 :=
          Nat.floor_le (by positivity)
        have h2 : (1 : ℝ) ≤ (Real.log B) ^ 25 := one_le_pow₀ (by linarith)
        linarith
      let D_step : ℕ := ℓ_z * m₂ * F25
      have hD_pos : 1 ≤ D_step := Nat.mul_pos (Nat.mul_pos hℓ hm₂) hF25_pos
      have hD_hi_r : (D_step : ℝ) ≤ 2 * ((Real.log B) ^ 141) := by
        dsimp [D_step]; push_cast
        calc (ℓ_z : ℝ) * (m₂ : ℝ) * (F25 : ℝ)
            ≤ ((Real.log B) ^ 80) * ((Real.log B) ^ 36) * (2 * ((Real.log B) ^ 25)) :=
              mul_le_mul (mul_le_mul hℓ_r_hi hm₂_r_hi hm₂_pos.le (pow_nonneg hL_pos.le 80))
                hF25_hi (by positivity) (by positivity)
          _ = 2 * (((Real.log B) ^ 80) * ((Real.log B) ^ 36) * ((Real.log B) ^ 25)) := by ring
          _ = 2 * ((Real.log B) ^ 141) := by
              rw [pow_add_eq_r2 (m := 80) (n := 36) (k := 116) (by omega),
                  pow_add_eq_r2 (m := 116) (n := 25) (k := 141) (by omega)]
      have h2D_le_Z : 2 * (D_step : ℝ) ≤ (Z_lo : ℝ) := by
        calc 2 * (D_step : ℝ) ≤ 4 * ((Real.log B) ^ 141) := by linarith only [hD_hi_r]
          _ ≤ 16 * ((Real.log B) ^ 160) :=
              mul_le_mul (by norm_num)
                (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 141 ≤ 160))
                (pow_nonneg hL_pos.le 141) (by norm_num)
          _ ≤ (Z_lo : ℝ) := hZ_lo_r
      let B_len : ℕ := Z_lo / D_step
      have hB_len_pos : 1 ≤ B_len := by
        have hDZ : D_step ≤ Z_lo := by
          have : (D_step : ℝ) ≤ (Z_lo : ℝ) := by
            linarith [h2D_le_Z, (by positivity : (0 : ℝ) ≤ D_step)]
          exact_mod_cast this
        exact Nat.div_pos hDZ hD_pos
      have hB_len_step : (ℓ_z : ℝ) * (m₂ : ℝ) * (B_len : ℝ) ≤
          (Z_lo : ℝ) / ((Real.log B) ^ 25) := by
        rw [le_div_iff₀ (pow_pos hL_pos 25)]
        calc ((ℓ_z : ℝ) * (m₂ : ℝ) * (B_len : ℝ)) * ((Real.log B) ^ 25)
            ≤ ((ℓ_z : ℝ) * (m₂ : ℝ) * (B_len : ℝ)) * (F25 : ℝ) :=
              mul_le_mul_of_nonneg_left hF25_lo (by positivity)
          _ = ((B_len * D_step : ℕ) : ℝ) := by dsimp [D_step]; push_cast; ring
          _ ≤ (Z_lo : ℝ) := by exact_mod_cast Nat.div_mul_le_self Z_lo D_step
      have hB_len_lo : (Z_lo : ℝ) / (2 * (D_step : ℝ)) ≤ (B_len : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : (Z_lo : ℝ) < ((B_len + 1 : ℕ) : ℝ) * (D_step : ℝ) := by
          dsimp [B_len]
          have h1 := Nat.div_add_mod Z_lo D_step
          have h2 := Nat.mod_lt Z_lo hD_pos
          have hn : Z_lo < (Z_lo / D_step + 1) * D_step := by
            rw [add_mul, one_mul, mul_comm (Z_lo / D_step) D_step]; omega
          exact_mod_cast hn
        have hge1 : (1 : ℝ) ≤ (B_len : ℝ) := by exact_mod_cast hB_len_pos
        have h2B : ((B_len + 1 : ℕ) : ℝ) ≤ 2 * (B_len : ℝ) := by push_cast; linarith
        calc (Z_lo : ℝ) ≤ ((B_len + 1 : ℕ) : ℝ) * (D_step : ℝ) := hlt.le
          _ ≤ (2 * (B_len : ℝ)) * (D_step : ℝ) :=
              mul_le_mul_of_nonneg_right h2B (by positivity)
          _ = (B_len : ℝ) * (2 * (D_step : ℝ)) := by ring
      have hlogu : 1 + Real.log (u : ℝ) ≤ 32 * Real.log B := by
        have hZ_le_B : (Z_lo : ℝ) ≤ B :=
          (by exact_mod_cast (hZ_lt.le.trans hZ_B) : (Z_lo : ℝ) ≤ (Nat.floor B : ℝ)).trans
            (Nat.floor_le hB_pos.le)
        have hu_le : (u : ℝ) ≤ B * ((Real.log B) ^ 30) := by
          calc (u : ℝ) ≤ (U_cross B Z_lo : ℝ) := by exact_mod_cast hu_hi
            _ ≤ (Z_lo : ℝ) * ((Real.log B) ^ 30) := by
                unfold U_cross; push_cast
                exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hZ_pos.le
            _ ≤ B * ((Real.log B) ^ 30) :=
                mul_le_mul_of_nonneg_right hZ_le_B (by positivity)
        have hll : Real.log (Real.log B) ≤ Real.log B := by
          have := Real.add_one_le_exp (Real.log (Real.log B))
          rw [Real.exp_log hL_pos] at this; linarith
        have hl : Real.log (u : ℝ) ≤ 31 * Real.log B := by
          calc Real.log (u : ℝ)
              ≤ Real.log (B * ((Real.log B) ^ 30)) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) hu_le
            _ = Real.log B + Real.log ((Real.log B) ^ 30) :=
                Real.log_mul hB_pos.ne' (pow_ne_zero 30 hL_pos.ne')
            _ = Real.log B + 30 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
            _ ≤ Real.log B + 30 * Real.log B := by linarith only [hll]
            _ = 31 * Real.log B := by ring
        linarith only [hl, hL]
      have hℓm₂_le_Z : (ℓ_z : ℝ) * (m₂ : ℝ) ≤ (Z_lo : ℝ) := by
        calc (ℓ_z : ℝ) * (m₂ : ℝ)
            ≤ ((Real.log B) ^ 80) * ((Real.log B) ^ 36) :=
              mul_le_mul hℓ_r_hi hm₂_r_hi hm₂_pos.le (pow_nonneg hL_pos.le 80)
          _ = (Real.log B) ^ 116 := pow_add_eq_r2 (m := 80) (n := 36) (k := 116) (by omega)
          _ ≤ 16 * ((Real.log B) ^ 160) := by
              have h1 := pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 116 ≤ 160)
              have h2 : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
              linarith
          _ ≤ (Z_lo : ℝ) := hZ_lo_r
      -- Reindex 2D `z'` sum into `z₁' ∈ Icc (-R₁) R₁` and `y ∈ Icc (a₂ z₁') R₁`
      let R₁ : ℕ := Z_hi / ℓ_z
      have hR₁_pos : 1 ≤ R₁ := by
        have hℓZ : ℓ_z ≤ Z_hi := by
          have : (ℓ_z : ℝ) ≤ (Z_hi : ℝ) := by
            have h1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
            have h2 : (ℓ_z : ℝ) ≤ (ℓ_z : ℝ) * (m₂ : ℝ) := le_mul_of_one_le_right hℓ_pos.le h1
            have h3 : (Z_lo : ℝ) ≤ (Z_hi : ℝ) := by exact_mod_cast hZ_lt.le
            linarith
          exact_mod_cast this
        exact Nat.div_pos hℓZ hℓ
      let a₂ (z₁' : ℤ) : ℕ := if Z_lo < ℓ_z * z₁'.natAbs then 1 else Z_lo / ℓ_z + 1
      have ha₂_pos : ∀ z₁' : ℤ, 1 ≤ a₂ z₁' := fun z₁' => by
        dsimp [a₂]; split_ifs
        · exact le_rfl
        · exact Nat.le_add_left 1 _
      have hmem_iff : ∀ (z₁' : ℤ) (y : ℕ),
          (z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ) ∧ y ∈ Finset.Icc (a₂ z₁') R₁) ↔
            ((z₁', (y : ℤ)) ∈ intBox2 Z_hi ∧
              (((ℓ_z : ℤ) * z₁', (ℓ_z : ℤ) * (y : ℤ))) ∈ discZAnnulus Z_lo Z_hi) := by
        intro z₁' y
        unfold discZAnnulus
        rw [Finset.mem_Icc, Finset.mem_Icc, Finset.mem_filter, mem_intBox2_iff, mem_intBox2_iff]
        dsimp only [MaxNorm2]
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        constructor
        · rintro ⟨⟨h1_lo, h1_hi⟩, ⟨hy_lo, hy_hi⟩⟩
          have hy_pos : 1 ≤ y := (ha₂_pos z₁').trans hy_lo
          have h1_abs : z₁'.natAbs ≤ R₁ := by omega
          have h1_Z : ℓ_z * z₁'.natAbs ≤ Z_hi := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hℓ).mp h1_abs
          have hy_Z : ℓ_z * y ≤ Z_hi := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hℓ).mp hy_hi
          have h1_le_Z : z₁'.natAbs ≤ Z_hi :=
            (Nat.le_mul_of_pos_left _ hℓ).trans h1_Z
          have hy_le_Z : y ≤ Z_hi :=
            (Nat.le_mul_of_pos_left _ hℓ).trans hy_Z
          have hlo_max : Z_lo < max (ℓ_z * z₁'.natAbs) (ℓ_z * y) := by
            dsimp [a₂] at hy_lo
            by_cases hgt : Z_lo < ℓ_z * z₁'.natAbs
            · exact lt_of_lt_of_le hgt (le_max_left _ _)
            · simp only [hgt, ↓reduceIte] at hy_lo
              refine lt_of_lt_of_le ?_ (le_max_right _ _)
              have hd := Nat.div_add_mod Z_lo ℓ_z
              have hm := Nat.mod_lt Z_lo hℓ
              have hstep : Z_lo < ℓ_z * (Z_lo / ℓ_z + 1) := by rw [mul_add, mul_one]; omega
              exact hstep.trans_le (Nat.mul_le_mul_left ℓ_z hy_lo)
          exact ⟨max_le h1_le_Z hy_le_Z, max_le h1_Z hy_Z,
            Int.mul_pos (by exact_mod_cast hℓ) (by exact_mod_cast hy_pos),
            hlo_max, max_le h1_Z hy_Z⟩
        · rintro ⟨_, _, hz2_pos, hlo_max, hhi_max⟩
          have hy_pos : 1 ≤ y := by
            have hℓz : (0 : ℤ) < (ℓ_z : ℤ) := by exact_mod_cast hℓ
            have hyz : (0 : ℤ) < (y : ℤ) := by
              by_contra hnp
              have : (ℓ_z : ℤ) * (y : ℤ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hℓz.le (by omega)
              omega
            omega
          have h1_abs : z₁'.natAbs ≤ R₁ :=
            (Nat.le_div_iff_mul_le hℓ).mpr
              (by rw [mul_comm]; exact (le_max_left _ _).trans hhi_max)
          have hy_hi : y ≤ R₁ :=
            (Nat.le_div_iff_mul_le hℓ).mpr
              (by rw [mul_comm]; exact (le_max_right _ _).trans hhi_max)
          have hy_lo : a₂ z₁' ≤ y := by
            dsimp [a₂]
            by_cases hgt : Z_lo < ℓ_z * z₁'.natAbs
            · simp [hgt, hy_pos]
            · simp only [hgt, ↓reduceIte]
              have hy_gt : Z_lo < ℓ_z * y := by
                rcases lt_max_iff.mp hlo_max with h1 | h2
                · exact absurd h1 hgt
                · exact h2
              have hlt_div : Z_lo / ℓ_z < y := Nat.div_lt_of_lt_mul hy_gt
              omega
          exact ⟨⟨by omega, by omega⟩, ⟨hy_lo, hy_hi⟩⟩
      let Term (z' : ℤ × ℤ) : ℝ :=
        modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
          (chiZ ((((ℓ_z : ℤ) * z'.1) * ((ℓ_z : ℤ) * z'.2))) u : ℝ) *
          w (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))
      have h2d_eq :
          (∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
              (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi), Term z') =
          ∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
            ∑ y ∈ Finset.Icc (a₂ z₁') R₁, Term (z₁', (y : ℤ)) := by
        let Grid2 : Finset (ℤ × ℕ) :=
          (Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ) ×ˢ Finset.Icc 1 R₁).filter
            fun p => a₂ p.1 ≤ p.2
        have hbij2 :
            (∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi), Term z') =
            ∑ p ∈ Grid2, Term (p.1, (p.2 : ℤ)) := by
          symm
          refine Finset.sum_bij (fun p _ => (p.1, (p.2 : ℤ))) ?_ ?_ ?_ ?_
          · intro ⟨z₁', y⟩ hp
            obtain ⟨hprod, hay⟩ := Finset.mem_filter.mp hp
            obtain ⟨hz1, hy1⟩ := Finset.mem_product.mp hprod
            have hm := (hmem_iff z₁' y).mp ⟨hz1, Finset.mem_Icc.mpr ⟨hay, (Finset.mem_Icc.mp hy1).2⟩⟩
            exact Finset.mem_filter.mpr hm
          · intro ⟨a₁, b₁⟩ _ ⟨a₂', b₂'⟩ _ heq
            dsimp only at heq
            exact Prod.ext (Prod.mk.inj heq).1 (Int.ofNat.inj (Prod.mk.inj heq).2)
          · intro ⟨z₁', z₂'⟩ hz'
            obtain ⟨hbox, hann⟩ := Finset.mem_filter.mp hz'
            have hz2_pos : 0 < (ℓ_z : ℤ) * z₂' := (Finset.mem_filter.mp hann).2.1
            have hy_pos_z : 0 < z₂' := by
              by_contra hnp
              have hℓz : (0 : ℤ) < (ℓ_z : ℤ) := by exact_mod_cast hℓ
              have : (ℓ_z : ℤ) * z₂' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hℓz.le (by omega)
              omega
            let y : ℕ := z₂'.toNat
            have hy_cast : (y : ℤ) = z₂' := Int.toNat_of_nonneg hy_pos_z.le
            rw [← hy_cast] at hbox hann
            obtain ⟨hz1_mem, hy_icc⟩ := (hmem_iff z₁' y).mpr ⟨hbox, hann⟩
            obtain ⟨hay, hyR⟩ := Finset.mem_Icc.mp hy_icc
            exact ⟨(z₁', y), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hz1_mem, Finset.mem_Icc.mpr ⟨(ha₂_pos z₁').trans hay, hyR⟩⟩,
               hay⟩, Prod.ext rfl hy_cast⟩
          · intro _ _; rfl
        rw [hbij2]
        dsimp only [Grid2]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun z₁' _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have := ha₂_pos z₁'
        omega
      change |(∑ z' ∈ _, Term z')| ≤ _
      rw [h2d_eq]
      -- Bound each `(z₁', r₂)` residue progression via `abs_prog_jacobi_block_lipschitz_le`
      have hrow_pt : ∀ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
          |(∑ y ∈ Finset.Icc (a₂ z₁') R₁, Term (z₁', (y : ℤ)))| ≤
            (∑ r₂ ∈ Finset.range m₂,
              modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) *
            ((((5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) * W_lip) +
              (700 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup)) := by
        intro z₁' hz₁'
        rw [sum_Icc_mod_partition_eq hm₂ (a₂ z₁') R₁ (fun y => Term (z₁', (y : ℤ))),
            Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
        by_cases hrb : r₂ ≤ R₁
        · simp only [hrb, ↓reduceIte]
          set q_lo := if a₂ z₁' ≤ r₂ then 0 else (a₂ z₁' - r₂ - 1) / m₂ + 1
          set q_hi := (R₁ - r₂) / m₂
          have hpull :
              (∑ q ∈ Finset.Icc q_lo q_hi, Term (z₁', ((q * m₂ + r₂ : ℕ) : ℤ))) =
              modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ))) *
                ∑ q ∈ Finset.Icc q_lo q_hi,
                  (jacobiSym ((((ℓ_z : ℤ) ^ 2 * z₁') * (((q * m₂ + r₂ : ℕ) : ℤ)))) u : ℝ) *
                    w (((ℓ_z : ℤ) * z₁', (ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            dsimp only [Term]
            have hmw :
                modQuadWeight m₂ (((ℓ_z : ℤ) * z₁', (ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ))) =
                modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ))) := by
              refine modQuadWeight_periodic hm₂ ?_ ?_
              · have : (ℓ_z : ℤ) * z₁' - (ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ) =
                    (ℓ_z : ℤ) * (z₁' - (intModNat m₂ z₁' : ℤ)) := by ring
                rw [this]; exact dvd_mul_of_dvd_right (dvd_sub_intModNat hm₂ z₁') (ℓ_z : ℤ)
              · refine ⟨(ℓ_z : ℤ) * (q : ℤ), ?_⟩; push_cast; ring
            have hchi :
                chiZ ((((ℓ_z : ℤ) * z₁') * ((ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ)))) u =
                jacobiSym ((((ℓ_z : ℤ) ^ 2 * z₁') * (((q * m₂ + r₂ : ℕ) : ℤ)))) u := by
              rw [chiZ_eq_jacobiSym_of_odd _ hu_odd]
              congr 1; ring
            rw [hmw, hchi]; ring
          rw [hpull, abs_mul,
              (abs_of_nonneg (modQuadWeight_nonneg m₂ _) : |modQuadWeight m₂ _| = _)]
          refine mul_le_mul_of_nonneg_left ?_ (modQuadWeight_nonneg m₂ _)
          have hq_mem_ann : ∀ q ∈ Finset.Icc q_lo q_hi,
              (((ℓ_z : ℤ) * z₁', (ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ))) ∈ discZAnnulus Z_lo Z_hi := by
            intro q hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
            have hy_hi : q * m₂ + r₂ ≤ R₁ := by
              have := (Nat.le_div_iff_mul_le hm₂).mp hq2; omega
            have hy_lo : a₂ z₁' ≤ q * m₂ + r₂ := by
              dsimp [q_lo] at hq1
              by_cases har : a₂ z₁' ≤ r₂
              · omega
              · simp only [har, ↓reduceIte] at hq1
                have hd := Nat.div_add_mod (a₂ z₁' - r₂ - 1) m₂
                have hm := Nat.mod_lt (a₂ z₁' - r₂ - 1) hm₂
                have hstep : a₂ z₁' - r₂ - 1 < ((a₂ z₁' - r₂ - 1) / m₂ + 1) * m₂ := by
                  rw [add_mul, one_mul]; linarith
                have hmul := Nat.mul_le_mul_right m₂ hq1
                omega
            exact ((hmem_iff z₁' (q * m₂ + r₂)).mp ⟨hz₁', Finset.mem_Icc.mpr ⟨hy_lo, hy_hi⟩⟩).2
          have hprog := abs_prog_jacobi_block_lipschitz_le hu2 hu_odd hu_sqf hcop_um₂.symm
            hB_len_pos ((ℓ_z : ℤ) ^ 2 * z₁') r₂
            (fun q => w (((ℓ_z : ℤ) * z₁', (ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ))))
            hWs_nn hWl_nn
            (fun q hq => hw_sup _ (hq_mem_ann q hq))
            (fun q₀ hq₀ q hq hle_q hlt_q => by
              refine hw_lip _ (hq_mem_ann q₀ hq₀) _ (hq_mem_ann q hq) rfl ?_
              have hdiff :
                  |(((ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ) : ℤ) : ℝ) -
                    (((ℓ_z : ℤ) * ((q₀ * m₂ + r₂ : ℕ) : ℤ) : ℤ) : ℝ)| =
                  (ℓ_z : ℝ) * (m₂ : ℝ) * ((q - q₀ : ℕ) : ℝ) := by
                have hsub_nat : ((q : ℝ) - (q₀ : ℝ)) = ((q - q₀ : ℕ) : ℝ) :=
                  (Nat.cast_sub hle_q).symm
                have heq_r :
                    (((ℓ_z : ℤ) * ((q * m₂ + r₂ : ℕ) : ℤ) : ℤ) : ℝ) -
                      (((ℓ_z : ℤ) * ((q₀ * m₂ + r₂ : ℕ) : ℤ) : ℤ) : ℝ) =
                    (ℓ_z : ℝ) * (m₂ : ℝ) * ((q : ℝ) - (q₀ : ℝ)) := by
                  push_cast; ring
                rw [heq_r, hsub_nat, abs_of_nonneg (by positivity)]
              rw [hdiff]
              have hqb : ((q - q₀ : ℕ) : ℝ) ≤ (B_len : ℝ) := by
                exact_mod_cast (by omega : q - q₀ ≤ B_len)
              exact (mul_le_mul_of_nonneg_left hqb (by positivity)).trans hB_len_step)
          refine hprog.trans ?_
          have hL_len_hi : ((q_hi + 1 - q_lo : ℕ) : ℝ) ≤
              (5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by
            have h1 : q_hi + 1 - q_lo ≤ R₁ / m₂ + 1 :=
              (Nat.sub_le (q_hi + 1) q_lo).trans
                (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le R₁ r₂)) 1)
            have h2 : ((R₁ / m₂ : ℕ) : ℝ) ≤ (2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by
              dsimp [R₁]; rw [Nat.div_div_eq_div_mul]
              rw [le_div_iff₀ (mul_pos hℓ_pos hm₂_pos)]
              have hn : (Z_hi / (ℓ_z * m₂)) * (ℓ_z * m₂) ≤ Z_hi := Nat.div_mul_le_self _ _
              exact (by exact_mod_cast hn :
                ((Z_hi / (ℓ_z * m₂) : ℕ) : ℝ) * ((ℓ_z : ℝ) * (m₂ : ℝ)) ≤ (Z_hi : ℝ)).trans hZhi_r
            have h1_le : (1 : ℝ) ≤ (Z_lo : ℝ) / ((ℓ_z : ℝ) * (m₂ : ℝ)) :=
              (one_le_div (mul_pos hℓ_pos hm₂_pos)).mpr hℓm₂_le_Z
            calc ((q_hi + 1 - q_lo : ℕ) : ℝ)
                ≤ ((R₁ / m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
              _ = ((R₁ / m₂ : ℕ) : ℝ) + 1 := by push_cast; ring
              _ ≤ (2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) +
                    (Z_lo : ℝ) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := add_le_add h2 h1_le
              _ ≤ (5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by
                  rw [← add_div]
                  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hblk_cnt : (((q_hi + 1 - q_lo) / B_len + 1 : ℕ) : ℝ) ≤
              21 * ((Real.log B) ^ 25) := by
            have hdiv_le : (((q_hi + 1 - q_lo) / B_len : ℕ) : ℝ) ≤
                ((q_hi + 1 - q_lo : ℕ) : ℝ) / (B_len : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hB_len_pos)]
              exact_mod_cast Nat.div_mul_le_self (q_hi + 1 - q_lo) B_len
            have hrat : ((q_hi + 1 - q_lo : ℕ) : ℝ) / (B_len : ℝ) ≤
                20 * ((Real.log B) ^ 25) := by
              calc ((q_hi + 1 - q_lo : ℕ) : ℝ) / (B_len : ℝ)
                  ≤ ((5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) /
                      ((Z_lo : ℝ) / (2 * (D_step : ℝ))) :=
                    div_le_div₀ (by positivity) hL_len_hi (by positivity) hB_len_lo
                _ = 10 * (F25 : ℝ) := by
                    dsimp [D_step]; push_cast
                    rw [div_div_div_eq]
                    have hden : ((ℓ_z : ℝ) * (m₂ : ℝ)) * (Z_lo : ℝ) ≠ 0 :=
                      mul_ne_zero (mul_ne_zero hℓ_pos.ne' hm₂_pos.ne') hZ_pos.ne'
                    rw [div_eq_iff hden]; ring
                _ ≤ 20 * ((Real.log B) ^ 25) := by linarith only [hF25_hi]
            have h1_le25 : (1 : ℝ) ≤ (Real.log B) ^ 25 := one_le_pow₀ (by linarith)
            push_cast
            linarith only [hdiv_le, hrat, h1_le25]
          have hlogu_nn : 0 ≤ 1 + Real.log (u : ℝ) := by
            have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
            linarith [Real.log_nonneg hu1]
          have hpv_term :
              (((q_hi + 1 - q_lo) / B_len + 1 : ℕ) : ℝ) *
                Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup ≤
              700 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup := by
            calc (((q_hi + 1 - q_lo) / B_len + 1 : ℕ) : ℝ) *
                    Real.sqrt (u : ℝ) * (1 + Real.log (u : ℝ)) * W_sup
                ≤ ((21 * ((Real.log B) ^ 25)) * Real.sqrt (u : ℝ) * (32 * Real.log B)) * W_sup :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul
                      (mul_le_mul_of_nonneg_right hblk_cnt (Real.sqrt_nonneg _))
                      hlogu hlogu_nn (by positivity))
                    hWs_nn
              _ = 672 * (((Real.log B) ^ 25) * Real.log B) * Real.sqrt (u : ℝ) * W_sup := by ring
              _ = 672 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup := by rw [← pow_succ]
              _ ≤ 700 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hL_pos.le 26))
                      (Real.sqrt_nonneg _))
                    hWs_nn
          exact add_le_add (mul_le_mul_of_nonneg_right hL_len_hi hWl_nn) hpv_term
        · simp only [hrb, ↓reduceIte, abs_zero]
          exact mul_nonneg (modQuadWeight_nonneg m₂ _)
            (add_nonneg (mul_nonneg (by positivity) hWl_nn) (by positivity))
      -- Sum `hrow_pt` over `z₁' ∈ Icc (-R₁) R₁` via `sum_Icc_int_modQuadWeight_smul_period_le`
      have hper_1d :
          (∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
            ∑ r₂ ∈ Finset.range m₂,
              modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) ≤
          (6 * (Z_lo : ℝ)) / (ℓ_z : ℝ) := by
        have h1 := sum_Icc_int_modQuadWeight_smul_period_le hm₂ hcop_ℓm₂ R₁
        have hK_le : ((R₁ / m₂ + 1 : ℕ) : ℝ) ≤
            (3 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by
          have h2 : ((R₁ / m₂ : ℕ) : ℝ) ≤ (2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by
            dsimp [R₁]; rw [Nat.div_div_eq_div_mul]
            rw [le_div_iff₀ (mul_pos hℓ_pos hm₂_pos)]
            have hn : (Z_hi / (ℓ_z * m₂)) * (ℓ_z * m₂) ≤ Z_hi := Nat.div_mul_le_self _ _
            exact (by exact_mod_cast hn :
              ((Z_hi / (ℓ_z * m₂) : ℕ) : ℝ) * ((ℓ_z : ℝ) * (m₂ : ℝ)) ≤ (Z_hi : ℝ)).trans hZhi_r
          have h1_le : (1 : ℝ) ≤ (Z_lo : ℝ) / ((ℓ_z : ℝ) * (m₂ : ℝ)) :=
            (one_le_div (mul_pos hℓ_pos hm₂_pos)).mpr hℓm₂_le_Z
          push_cast
          calc ((R₁ / m₂ : ℕ) : ℝ) + 1
              ≤ (2 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) +
                  (Z_lo : ℝ) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := add_le_add h2 h1_le
            _ = (3 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)) := by rw [← add_div]; ring
        refine h1.trans ?_
        calc (2 * ((R₁ / m₂ + 1 : ℕ) : ℝ)) * (m₂ : ℝ)
            ≤ (2 * ((3 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ)))) * (m₂ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK_le zero_le_two) hm₂_pos.le
          _ = (6 * (Z_lo : ℝ)) / (ℓ_z : ℝ) := by
              rw [mul_div_assoc', div_mul_eq_mul_div,
                  div_eq_div_iff (mul_ne_zero hℓ_pos.ne' hm₂_pos.ne') hℓ_pos.ne']
              ring
      calc |(∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
              ∑ y ∈ Finset.Icc (a₂ z₁') R₁, Term (z₁', (y : ℤ)))|
          ≤ ∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
              (∑ r₂ ∈ Finset.range m₂,
                modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) *
              ((((5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) * W_lip) +
                (700 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow_pt)
        _ = (∑ z₁' ∈ Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ),
              ∑ r₂ ∈ Finset.range m₂,
                modQuadWeight m₂ (((ℓ_z : ℤ) * (intModNat m₂ z₁' : ℤ), (ℓ_z : ℤ) * (r₂ : ℤ)))) *
              ((((5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) * W_lip) +
                (700 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((6 * (Z_lo : ℝ)) / (ℓ_z : ℝ)) *
              ((((5 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (m₂ : ℝ))) * W_lip) +
                (700 * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup)) :=
            mul_le_mul_of_nonneg_right hper_1d (by positivity)
        _ ≤ ((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) +
              ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) / (ℓ_z : ℝ)) := by
            rw [mul_add]
            refine add_le_add ?_ ?_
            · rw [← mul_assoc, div_mul_div_comm]
              exact le_of_eq (by
                rw [div_mul_eq_mul_div, div_eq_div_iff
                  (mul_ne_zero hℓ_pos.ne' (mul_ne_zero hℓ_pos.ne' hm₂_pos.ne'))
                  (mul_ne_zero (pow_ne_zero 2 hℓ_pos.ne') hm₂_pos.ne')]
                ring)
            · rw [div_mul_eq_mul_div]
              refine div_le_div_of_nonneg_right ?_ hℓ_pos.le
              have : 0 ≤ (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup := by positivity
              linarith only [this]
    · have hzero : ∀ a : ℤ, (chiZ a u : ℝ) = 0 := fun a => by
        rw [chiZ_eq_zero_of_even a hu_odd]; simp
      simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
  · have hempty : (intBox2 Z_hi).filter (fun z' =>
        (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z' hz'
      obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz').2
      exact hZ_lt (lt_of_lt_of_le hlo hhi)
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity


/-- Elementary sum bound `∑_{u = 1}^N √u / u ≤ 2 √N`. -/
private lemma sum_Icc_sqrt_div_self_le (N : ℕ) :
    (∑ u ∈ Finset.Icc 1 N, Real.sqrt (u : ℝ) / (u : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    have hunion : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_insert hnot]
    set s1 := Real.sqrt ((k + 1 : ℕ) : ℝ)
    set s0 := Real.sqrt (k : ℝ)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hk1_pos
    have hs1_sq : s1 * s1 = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1_pos.le
    have hprod_le : 2 * (s0 * s1) ≤ 2 * (k : ℝ) + 1 := by
      have hsq : (2 * (s0 * s1)) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
        have hmul_sq : (s0 * s1) ^ 2 = (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hk1_pos.le]
        calc (2 * (s0 * s1)) ^ 2 = 4 * ((s0 * s1) ^ 2) := by ring
          _ = 4 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by rw [hmul_sq]
          _ ≤ (2 * (k : ℝ) + 1) ^ 2 := by push_cast; nlinarith
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) (by omega : 2 ≠ 0)).not_ge hsq
    have hstep_mul : (s1 / ((k + 1 : ℕ) : ℝ) + 2 * s0) * s1 ≤ (2 * s1) * s1 := by
      have hdiv_s1 : (s1 / ((k + 1 : ℕ) : ℝ)) * s1 = 1 := by
        rw [div_mul_eq_mul_div, hs1_sq, div_self hk1_pos.ne']
      calc (s1 / ((k + 1 : ℕ) : ℝ) + 2 * s0) * s1
          = (s1 / ((k + 1 : ℕ) : ℝ)) * s1 + 2 * (s0 * s1) := by ring
        _ = 1 + 2 * (s0 * s1) := by rw [hdiv_s1]
        _ ≤ 1 + (2 * (k : ℝ) + 1) := by linarith only [hprod_le]
        _ = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        _ = (2 * s1) * s1 := by rw [mul_assoc, hs1_sq]
    have hstep : s1 / ((k + 1 : ℕ) : ℝ) + 2 * s0 ≤ 2 * s1 :=
      le_of_mul_le_mul_right hstep_mul hs1_pos
    linarith only [ih, hstep]

/-- Fixed-`(m₂, u)` bound on `∑_{z ∈ canonNonSqZFinset Z_lo Z_hi} modQuadWeight m₂ z * chiZ (z₁ z₂) u * w z`
combining `IsSquare` restoration, `ℓ_z` Möbius truncation at `L_z_pv B`, and `abs_smul_modQuadWeight_chiZ_le`. -/
private lemma abs_direct_pv_single_pair_le {B W_sup W_lip : ℝ}
    (hB : Real.exp 32 ≤ B) (hWs_nn : 0 ≤ W_sup) (hWl_nn : 0 ≤ W_lip)
    {Z_lo Z_hi m₂ u : ℕ}
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hm₂ : 1 ≤ m₂) (hm₂_hi : m₂ ≤ M₂_cut B)
    (hu2 : 2 ≤ u) (hu_hi : u ≤ U_cross B Z_lo)
    (hu_sqf : Squarefree u) (hcop_um₂ : Nat.Coprime u m₂)
    (w : (ℤ × ℤ) → ℝ)
    (hw_sup : ∀ z ∈ discZAnnulus Z_lo Z_hi, |w z| ≤ W_sup)
    (hw_lip : ∀ z₀ ∈ discZAnnulus Z_lo Z_hi, ∀ z ∈ discZAnnulus Z_lo Z_hi,
      z.1 = z₀.1 → |(z.2 : ℝ) - (z₀.2 : ℝ)| ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25) →
      |w z - w z₀| ≤ W_lip) :
    |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        modQuadWeight m₂ z * (chiZ (z.1 * z.2) u : ℝ) * w z)| ≤
      ((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) +
        ((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
        (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  by_cases hZ_lt : Z_lo < Z_hi
  · have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
      have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
        unfold Z_cut
        have h1_160 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
        have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
        linarith
      exact h1.trans (by exact_mod_cast hZ_cut)
    have hZ_ge1 : 1 ≤ Z_lo := by
      have : (1 : ℝ) ≤ (Z_lo : ℝ) :=
        le_trans (by have := one_le_pow₀ (n := 160) (by linarith : (1 : ℝ) ≤ Real.log B); linarith) hZ_lo_r
      exact_mod_cast this
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast hZ_ge1
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
    have hm₂_r_hi : (m₂ : ℝ) ≤ (Real.log B) ^ 36 :=
      (by exact_mod_cast hm₂_hi : (m₂ : ℝ) ≤ (M₂_cut B : ℝ)).trans (Nat.floor_le (by positivity))
    obtain ⟨hLz_pos, hLz_lo, hLz_hi⟩ := floor_log_pow_bounds hB (k := 80) (by omega)
    have hLz_le_Zhi : L_z_pv B ≤ Z_hi := by
      have h1 : (L_z_pv B : ℝ) ≤ (Z_lo : ℝ) := by
        calc (L_z_pv B : ℝ) ≤ (Real.log B) ^ 80 := hLz_hi
          _ ≤ 16 * ((Real.log B) ^ 160) := by
              have hp := pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 80 ≤ 160)
              have hnn : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
              linarith
          _ ≤ (Z_lo : ℝ) := hZ_lo_r
      exact (by exact_mod_cast h1 : L_z_pv B ≤ Z_lo).trans hZ_lt.le
    let f (z : ℤ × ℤ) : ℝ := (chiZ (z.1 * z.2) u : ℝ) * w z
    have hf_sup : ∀ z ∈ discZAnnulus Z_lo Z_hi, |f z| ≤ W_sup := fun z hz => by
      dsimp [f]; rw [abs_mul]
      calc |(chiZ (z.1 * z.2) u : ℝ)| * |w z|
          ≤ 1 * W_sup := mul_le_mul (abs_chiZ_le_one _ _) (hw_sup z hz) (abs_nonneg _) zero_le_one
        _ = W_sup := one_mul _
    have hcan_sub : canonAnnulusFinset Z_lo Z_hi ⊆ discZAnnulus Z_lo Z_hi := by
      rw [canonAnnulus_eq_filter_discZAnnulus hZ_ge1 Z_hi]
      exact Finset.filter_subset _ _
    have hrew :
        (∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          modQuadWeight m₂ z * (chiZ (z.1 * z.2) u : ℝ) * w z) =
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z * f z :=
      Finset.sum_congr rfl fun z _ => by dsimp [f]; ring
    rw [hrew]
    -- Step 1: Restore `IsSquare`
    have hsq_err :
        |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z * f z) -
          (∑ z ∈ canonAnnulusFinset Z_lo Z_hi, modQuadWeight m₂ z * f z)| ≤
          (2 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80) := by
      have h1 := abs_sum_canonNonSq_sub_canonAnnulus_le hZ_ge1 hm₂ f hWs_nn
        (fun z hz => hf_sup z (hcan_sub hz))
      have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
      have hm₂_Z : (m₂ : ℝ) * ((Real.log B) ^ 80) ≤ (Z_lo : ℝ) := by
        calc (m₂ : ℝ) * ((Real.log B) ^ 80)
            ≤ ((Real.log B) ^ 36) * ((Real.log B) ^ 80) :=
              mul_le_mul_of_nonneg_right hm₂_r_hi (by positivity)
          _ = (Real.log B) ^ 116 := pow_add_eq_r2 (m := 36) (n := 80) (k := 116) (by omega)
          _ ≤ 16 * ((Real.log B) ^ 160) := by
              have hp := pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 116 ≤ 160)
              have hnn : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
              linarith
          _ ≤ (Z_lo : ℝ) := hZ_lo_r
      refine h1.trans ?_
      rw [le_div_iff₀ (pow_pos hL_pos 80)]
      calc ((m₂ : ℝ) * (Z_hi : ℝ) * W_sup) * ((Real.log B) ^ 80)
          ≤ ((m₂ : ℝ) * (2 * (Z_lo : ℝ)) * W_sup) * ((Real.log B) ^ 80) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZhi_r hm₂_pos.le) hWs_nn)
              (by positivity)
        _ = 2 * ((Z_lo : ℝ) * W_sup) * ((m₂ : ℝ) * ((Real.log B) ^ 80)) := by ring
        _ ≤ 2 * ((Z_lo : ℝ) * W_sup) * (Z_lo : ℝ) :=
            mul_le_mul_of_nonneg_left hm₂_Z (by positivity)
        _ = 2 * ((Z_lo : ℝ) ^ 2) * W_sup := by ring
    -- Step 2: Expand `canonAnnulusFinset` via `ℓ_z` Möbius and split at `L_z_pv B`
    rw [show (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z * f z) =
        ((∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z * f z) -
          (∑ z ∈ canonAnnulusFinset Z_lo Z_hi, modQuadWeight m₂ z * f z)) +
        (∑ z ∈ canonAnnulusFinset Z_lo Z_hi, modQuadWeight m₂ z * f z) by ring]
    refine ((abs_add_le _ _).trans (add_le_add hsq_err le_rfl)).trans ?_
    rw [sum_canonAnnulus_eq_sum_moebius_smul hZ_ge1 Z_hi (fun z => modQuadWeight m₂ z * f z)]
    have hLz_ge1 : 1 ≤ L_z_pv B := hLz_pos
    have hunion : Finset.Icc 1 Z_hi =
        Finset.Icc 1 (L_z_pv B) ∪ Finset.Icc (L_z_pv B + 1) Z_hi := by
      ext ℓ_z; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (L_z_pv B)) (Finset.Icc (L_z_pv B + 1) Z_hi) := by
      rw [Finset.disjoint_left]; intro ℓ_z h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
    -- Tail `ℓ_z > L_z_pv B`
    have hmoeb_tail :
        |(∑ ℓ_z ∈ Finset.Icc (L_z_pv B + 1) Z_hi,
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
              modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
                f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)))| ≤
        (72 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80) := by
      have ht := abs_moebius_tail_modQuadWeight_le hB hWs_nn hZ_cut hZ_hi hm₂ hm₂_r_hi
        hLz_pos hLz_hi f hf_sup
      have hden : ((Real.log B) ^ 80) / 2 ≤ (L_z_pv B : ℝ) * (m₂ : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
        calc ((Real.log B) ^ 80) / 2 = (((Real.log B) ^ 80) / 2) * 1 := (mul_one _).symm
          _ ≤ (L_z_pv B : ℝ) * (m₂ : ℝ) := mul_le_mul hLz_lo hm1 zero_le_one (by positivity)
      refine ht.trans ?_
      calc (36 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((L_z_pv B : ℝ) * (m₂ : ℝ))
          ≤ (36 * ((Z_lo : ℝ) ^ 2) * W_sup) / (((Real.log B) ^ 80) / 2) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hden
        _ = (72 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80) := by
            rw [div_eq_div_iff (div_pos (pow_pos hL_pos 80) zero_lt_two).ne'
              (pow_ne_zero 80 hL_pos.ne')]
            ring
    -- Head `1 ≤ ℓ_z ≤ L_z_pv B`
    have hmoeb_head :
        |(∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B),
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
              modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
                f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)))| ≤
        ((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) +
          (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup) := by
      have hpt : ∀ ℓ_z ∈ Finset.Icc 1 (L_z_pv B),
          |(ArithmeticFunction.moebius ℓ_z : ℝ) *
            ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
              modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
                f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))| ≤
          (((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) * ((1 : ℝ) / ((ℓ_z : ℝ) ^ 2))) +
            ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) *
              ((1 : ℝ) / (ℓ_z : ℝ))) := by
        intro ℓ_z hℓ_mem
        obtain ⟨hℓ1, hℓ_hi⟩ := Finset.mem_Icc.mp hℓ_mem
        by_cases hcop : Nat.Coprime ℓ_z m₂
        · rw [abs_mul]
          have h1 := abs_smul_modQuadWeight_chiZ_le hB hWs_nn hWl_nn hZ_cut hZ_hi hZ_B
            hℓ1 hℓ_hi hm₂ hm₂_hi hcop hu2 hu_hi hu_sqf hcop_um₂ w hw_sup hw_lip
          have heq_sum :
              (∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                  (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
                modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
                  f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))) =
              ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
                  (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
                modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
                  (chiZ ((((ℓ_z : ℤ) * z'.1) * ((ℓ_z : ℤ) * z'.2))) u : ℝ) *
                  w (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) :=
            Finset.sum_congr rfl fun z' _ => by dsimp [f]; ring
          rw [heq_sum]
          calc |(ArithmeticFunction.moebius ℓ_z : ℝ)| * |(∑ z' ∈ _, _)|
              ≤ 1 * (((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (((ℓ_z : ℝ) ^ 2) * (m₂ : ℝ))) +
                  ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) /
                    (ℓ_z : ℝ))) :=
                mul_le_mul (abs_moebius_cast_le_one ℓ_z) h1 (abs_nonneg _) zero_le_one
            _ = (((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) * ((1 : ℝ) / ((ℓ_z : ℝ) ^ 2))) +
                  ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) *
                    ((1 : ℝ) / (ℓ_z : ℝ))) := by
                rw [one_mul, div_mul_div_comm, mul_one, mul_comm (m₂ : ℝ) ((ℓ_z : ℝ) ^ 2),
                    mul_one_div]
        · have hzero : ∀ z' : ℤ × ℤ,
              modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) = 0 :=
            modQuadWeight_smul_eq_zero_of_not_coprime hm₂ hcop
          simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
          positivity
      have hinv_sq_2 : (∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B), (1 : ℝ) / ((ℓ_z : ℝ) ^ 2)) ≤ 2 := by
        have hu1 : Finset.Icc 1 (L_z_pv B) = insert 1 (Finset.Icc 2 (L_z_pv B)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : (1 : ℕ) ∉ Finset.Icc 2 (L_z_pv B) := by simp only [Finset.mem_Icc]; omega
        rw [hu1, Finset.sum_insert hn1]
        have ht := sum_Icc_inv_sq_tail_le (L := 1) le_rfl (L_z_pv B)
        norm_num at ht ⊢
        linarith [ht]
      have hinv_Lz : (∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B), (1 : ℝ) / (ℓ_z : ℝ)) ≤
          81 * Real.log B := by
        have hll : Real.log (Real.log B) ≤ Real.log B := by
          have := Real.add_one_le_exp (Real.log (Real.log B))
          rw [Real.exp_log hL_pos] at this; linarith
        have hl : Real.log (L_z_pv B : ℝ) ≤ 80 * Real.log B := by
          calc Real.log (L_z_pv B : ℝ) ≤ Real.log ((Real.log B) ^ 80) :=
                Real.log_le_log (by exact_mod_cast hLz_pos) hLz_hi
            _ = 80 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
            _ ≤ 80 * Real.log B := mul_le_mul_of_nonneg_left hll (by norm_num)
        refine (sum_inv_Icc_le_one_add_log hLz_ge1).trans ?_
        linarith only [hl, hL]
      calc |(∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B), _)|
          ≤ ∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B),
              ((((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) * ((1 : ℝ) / ((ℓ_z : ℝ) ^ 2))) +
                ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) *
                  ((1 : ℝ) / (ℓ_z : ℝ)))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
        _ = (((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) *
              (∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B), (1 : ℝ) / ((ℓ_z : ℝ) ^ 2))) +
            ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) *
              (∑ ℓ_z ∈ Finset.Icc 1 (L_z_pv B), (1 : ℝ) / (ℓ_z : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (((30 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) * 2) +
            ((5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) *
              (81 * Real.log B)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hinv_sq_2 (by positivity))
              (mul_le_mul_of_nonneg_left hinv_Lz (by positivity))
        _ ≤ ((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) +
              (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup) := by
            refine add_le_add (le_of_eq (by ring)) ?_
            have heq :
                (5000 * (Z_lo : ℝ) * ((Real.log B) ^ 26) * Real.sqrt (u : ℝ) * W_sup) *
                  (81 * Real.log B) =
                405000 * (Z_lo : ℝ) * (((Real.log B) ^ 26) * Real.log B) *
                  Real.sqrt (u : ℝ) * W_sup := by ring
            have h27 : ((Real.log B) ^ 26) * Real.log B = (Real.log B) ^ 27 := by
              rw [← pow_succ]
            rw [heq, h27]
            have : 0 ≤ (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup := by positivity
            linarith only [this]
    refine (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add hmoeb_head hmoeb_tail))).trans
      (le_of_eq ?_)
    rw [show (2 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80) +
          (((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) +
            (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup) +
            ((72 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80))) =
        ((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (m₂ : ℝ)) +
          (((2 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
            ((72 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80))) +
          (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup) by ring]
    rw [← add_div]; ring
  · have hempty : canonNonSqZFinset Z_lo Z_hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨ha, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp ha
      exact hZ_lt (lt_of_lt_of_le hlo hhi)
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity

/-- **Part B (`sqfullPart (M₁ * n) ≤ M₂_cut B`, `2 ≤ u ≤ U_cross B Z_lo`)**:
Direct Pólya–Vinogradov + block Lipschitz summation bounds the small/medium character moduli
by `O(Z_lo² * W_sup / (log B)⁶) + O((log B)³ * Z_lo² * W_lip)`. -/
private lemma abs_regime2_direct_pv_le {B W_sup W_lip : ℝ}
    (hB : Real.exp 32 ≤ B) (hWs_nn : 0 ≤ W_sup) (hWl_nn : 0 ≤ W_lip)
    {X_hi Z_lo Z_hi M₁ N₁ : ℕ}
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₁ : 1 ≤ M₁) (hN₁ : N₁ ≤ hypNMax X_hi Z_hi M₁)
    (W : ℕ → (ℤ × ℤ) → ℝ)
    (hWs : ∀ n ∈ Finset.Icc 1 N₁, ∀ z ∈ discZAnnulus Z_lo Z_hi, |W n z| ≤ W_sup)
    (hWl : ∀ n ∈ Finset.Icc 1 N₁, ∀ z₀ ∈ discZAnnulus Z_lo Z_hi, ∀ z ∈ discZAnnulus Z_lo Z_hi,
      z.1 = z₀.1 → |(z.2 : ℝ) - (z₀.2 : ℝ)| ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25) →
      |W n z - W n z₀| ≤ W_lip) :
    |(∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B),
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          modQuadWeight (sqfullPart (M₁ * n)) z *
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
            (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter
                (fun u => 2 ≤ u ∧ u ≤ U_cross B Z_lo),
              (chiZ (z.1 * z.2) u : ℝ)) *
            W n z)| ≤
      (((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
        ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  by_cases hne : 1 ≤ N₁ ∧ Z_lo < Z_hi
  · obtain ⟨hN₁_pos, hZ_lt⟩ := hne
    have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
      have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
        unfold Z_cut
        have h1_160 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
        have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
        linarith
      exact h1.trans (by exact_mod_cast hZ_cut)
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := lt_of_lt_of_le (by positivity) hZ_lo_r
    obtain ⟨hM2_pos, _, hM2_hi⟩ := floor_log_pow_bounds hB (k := 36) (by omega)
    obtain ⟨hU30_pos, _, hU30_hi⟩ := floor_log_pow_bounds hB (k := 30) (by omega)
    have hUcross_pos : 1 ≤ U_cross B Z_lo :=
      Nat.mul_pos (by have : (1 : ℝ) ≤ (Z_lo : ℝ) := le_trans (by have := one_le_pow₀ (n := 160) (by linarith : (1 : ℝ) ≤ Real.log B); linarith) hZ_lo_r; exact_mod_cast this) hU30_pos
    let M_max : ℕ := 2 * (Nat.floor B + 1) ^ 3
    have hMmax_pos : 1 ≤ M_max := Nat.succ_le_of_lt (by dsimp [M_max]; positivity)
    have hMn_le : ∀ n ∈ Finset.Icc 1 N₁, M₁ * n ≤ M_max := by
      intro n hn
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hsq : (n * n) * M₁ ≤ 2 * X_hi ^ 2 * Z_hi :=
        (Nat.le_div_iff_mul_le hM₁).mp (Nat.le_sqrt.mp (hn_hi.trans hN₁))
      calc M₁ * n ≤ M₁ * (n * n) := Nat.mul_le_mul_left M₁ (Nat.le_mul_of_pos_left n hn1)
        _ = (n * n) * M₁ := mul_comm _ _
        _ ≤ 2 * X_hi ^ 2 * Z_hi := hsq
        _ ≤ 2 * (Nat.floor B) ^ 2 * Nat.floor B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B
        _ ≤ M_max := by
            dsimp [M_max]
            have h1 : Nat.floor B ≤ Nat.floor B + 1 := Nat.le_succ _
            calc 2 * (Nat.floor B) ^ 2 * Nat.floor B
                ≤ 2 * (Nat.floor B + 1) ^ 2 * (Nat.floor B + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)) h1
              _ = 2 * (Nat.floor B + 1) ^ 3 := by ring
    have hlogM : 1 + Real.log (M_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : (Nat.floor B + 1 : ℝ) ≤ 2 * B := by
        have hb1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        linarith [Nat.floor_le hB_pos.le]
      have hM_le : (M_max : ℝ) ≤ 16 * (B ^ 3) := by
        dsimp [M_max]
        calc ((2 * (Nat.floor B + 1) ^ 3 : ℕ) : ℝ)
            = 2 * (((Nat.floor B : ℝ) + 1) ^ 3) := by push_cast; ring
          _ ≤ 2 * ((2 * B) ^ 3) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) zero_le_two
          _ = 16 * (B ^ 3) := by ring
      have hlog16 : Real.log 16 ≤ 4 := by
        have : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 :=
            (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
          _ = 4 := Real.log_exp 4
      have hl : Real.log (M_max : ℝ) ≤ 4 + 3 * Real.log B := by
        calc Real.log (M_max : ℝ) ≤ Real.log (16 * (B ^ 3)) :=
              Real.log_le_log (by exact_mod_cast hMmax_pos) hM_le
          _ = Real.log 16 + Real.log (B ^ 3) :=
              Real.log_mul (by norm_num) (pow_ne_zero 3 hB_pos.ne')
          _ = Real.log 16 + 3 * Real.log B := by rw [Real.log_pow]; ring
          _ ≤ 4 + 3 * Real.log B := by linarith only [hlog16]
      linarith only [hl, hL]
    have hlogM2 : 1 + Real.log (M₂_cut B : ℝ) ≤ 37 * Real.log B := by
      have hll : Real.log (Real.log B) ≤ Real.log B := by
        have := Real.add_one_le_exp (Real.log (Real.log B))
        rw [Real.exp_log hL_pos] at this; linarith
      have hl : Real.log (M₂_cut B : ℝ) ≤ 36 * Real.log B := by
        calc Real.log (M₂_cut B : ℝ) ≤ Real.log ((Real.log B) ^ 36) :=
              Real.log_le_log (by exact_mod_cast hM2_pos) hM2_hi
          _ = 36 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
          _ ≤ 36 * Real.log B := mul_le_mul_of_nonneg_left hll (by norm_num)
      linarith only [hl, hL]
    have hlogU : 1 + Real.log (U_cross B Z_lo : ℝ) ≤ 32 * Real.log B := by
      have hZ_le_B : (Z_lo : ℝ) ≤ B :=
        (by exact_mod_cast (hZ_lt.le.trans hZ_B) : (Z_lo : ℝ) ≤ (Nat.floor B : ℝ)).trans
          (Nat.floor_le hB_pos.le)
      have hU_le : (U_cross B Z_lo : ℝ) ≤ B * ((Real.log B) ^ 30) := by
        unfold U_cross; push_cast
        exact (mul_le_mul_of_nonneg_left hU30_hi hZ_pos.le).trans
          (mul_le_mul_of_nonneg_right hZ_le_B (by positivity))
      have hll : Real.log (Real.log B) ≤ Real.log B := by
        have := Real.add_one_le_exp (Real.log (Real.log B))
        rw [Real.exp_log hL_pos] at this; linarith
      have hl : Real.log (U_cross B Z_lo : ℝ) ≤ 31 * Real.log B := by
        calc Real.log (U_cross B Z_lo : ℝ)
            ≤ Real.log (B * ((Real.log B) ^ 30)) :=
              Real.log_le_log (by exact_mod_cast hUcross_pos) hU_le
          _ = Real.log B + Real.log ((Real.log B) ^ 30) :=
              Real.log_mul hB_pos.ne' (pow_ne_zero 30 hL_pos.ne')
          _ = Real.log B + 30 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
          _ ≤ Real.log B + 30 * Real.log B := by linarith only [hll]
          _ = 31 * Real.log B := by ring
      linarith only [hl, hL]
    -- Index active `(n, u)` pairs without `biUnion` via product + filter
    let NUPairs : Finset (ℕ × ℕ) :=
      (((Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B)) ×ˢ
        Finset.Icc 2 (U_cross B Z_lo)).filter
        fun nu => nu.2 ∣ sqfreeUnitary (M₁ * nu.1)
    let TripleGrid : Finset ((ℕ × ℕ) × ℕ) :=
      (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max) ×ˢ
        Finset.Icc 1 (U_cross B Z_lo)
    let ψ₂ (nu : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
      ((sqfullPart (M₁ * nu.1), sqfreeUnitary (M₁ * nu.1) / nu.2), nu.2)
    have hsum_eq :
        (∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B),
          ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            modQuadWeight (sqfullPart (M₁ * n)) z *
              ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter
                  (fun u => 2 ≤ u ∧ u ≤ U_cross B Z_lo),
                (chiZ (z.1 * z.2) u : ℝ)) *
              W n z) =
        ∑ nu ∈ NUPairs,
          ((1 : ℝ) / (sqfreeUnitary (M₁ * nu.1) : ℝ)) *
            (∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              modQuadWeight (sqfullPart (M₁ * nu.1)) z *
                (chiZ (z.1 * z.2) nu.2 : ℝ) * W nu.1 z) := by
      symm
      dsimp only [NUPairs]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm_pos : 1 ≤ M₁ * n :=
        Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hm₁_pos : 1 ≤ sqfreeUnitary (M₁ * n) := (sqfreeUnitary_sqfullPart_props hm_pos).1
      rw [← Finset.sum_filter]
      have hdiv_eq :
          (Finset.Icc 2 (U_cross B Z_lo)).filter (fun u => u ∣ sqfreeUnitary (M₁ * n)) =
          (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => 2 ≤ u ∧ u ≤ U_cross B Z_lo) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨h2, hU⟩, hdvd⟩; exact ⟨⟨hdvd, by omega⟩, h2, hU⟩
        · rintro ⟨⟨hdvd, _⟩, h2, hU⟩; exact ⟨⟨h2, hU⟩, hdvd⟩
      rw [hdiv_eq]
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hψ₂_inj : Set.InjOn ψ₂ (NUPairs : Set (ℕ × ℕ)) := by
      intro ⟨n₁, u₁⟩ h₁ ⟨n₂, u₂⟩ h₂ heq
      have hu_eq : u₁ = u₂ := congrArg Prod.snd heq
      have hmv_eq := congrArg Prod.fst heq
      have hm₂_eq : sqfullPart (M₁ * n₁) = sqfullPart (M₁ * n₂) := congrArg Prod.fst hmv_eq
      have hv_eq : sqfreeUnitary (M₁ * n₁) / u₁ = sqfreeUnitary (M₁ * n₂) / u₂ :=
        congrArg Prod.snd hmv_eq
      obtain ⟨hp1, hd1⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hp2, hd2⟩ := Finset.mem_filter.mp h₂
      have hm1_pos : 1 ≤ M₁ * n₁ :=
        Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1).1
      have hm2_pos : 1 ≤ M₁ * n₂ :=
        Nat.mul_pos hM₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1).1
      have hm₁_eq : sqfreeUnitary (M₁ * n₁) = sqfreeUnitary (M₁ * n₂) := by
        calc sqfreeUnitary (M₁ * n₁)
            = u₁ * (sqfreeUnitary (M₁ * n₁) / u₁) := (Nat.mul_div_cancel' hd1).symm
          _ = u₂ * (sqfreeUnitary (M₁ * n₂) / u₂) := by rw [hv_eq, hu_eq]
          _ = sqfreeUnitary (M₁ * n₂) := Nat.mul_div_cancel' hd2
      have hMn_eq : M₁ * n₁ = M₁ * n₂ := by
        rw [← (sqfreeUnitary_sqfullPart_props hm1_pos).2.2.1,
            ← (sqfreeUnitary_sqfullPart_props hm2_pos).2.2.1, hm₁_eq, hm₂_eq]
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hM₁ hMn_eq) hu_eq
    have hψ₂_maps : NUPairs.image ψ₂ ⊆ TripleGrid := by
      intro q hq
      obtain ⟨⟨n, u⟩, hnu, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hprod, hu_dvd⟩ := Finset.mem_filter.mp hnu
      obtain ⟨hn_f, hu_icc⟩ := Finset.mem_product.mp hprod
      dsimp only at hu_dvd hn_f hu_icc
      obtain ⟨hn_icc, hm₂_hi⟩ := Finset.mem_filter.mp hn_f
      obtain ⟨hu2, hu_hi⟩ := Finset.mem_Icc.mp hu_icc
      have hm_pos : 1 ≤ M₁ * n := Nat.mul_pos hM₁ (Finset.mem_Icc.mp hn_icc).1
      obtain ⟨hm₁_pos, hm₂_pos, hmul_m, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm_pos
      have hv_pos : 1 ≤ sqfreeUnitary (M₁ * n) / u :=
        Nat.div_pos (Nat.le_of_dvd hm₁_pos hu_dvd) (by omega)
      have hv_hi : sqfreeUnitary (M₁ * n) / u ≤ M_max :=
        (Nat.div_le_self _ _).trans
          ((Nat.le_mul_of_pos_right _ hm₂_pos).trans (hmul_m.trans_le (hMn_le n hn_icc)))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₂_pos, hm₂_hi⟩,
            isSquarefullNat_sqfullPart hm_pos⟩,
           Finset.mem_Icc.mpr ⟨hv_pos, hv_hi⟩⟩,
         Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ u), hu_hi⟩⟩
    let BoundTriple (t : (ℕ × ℕ) × ℕ) : ℝ :=
      ((60 * ((Z_lo : ℝ) ^ 2) * W_lip) /
        (((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)))) +
      ((((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
        (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (t.2 : ℝ) * W_sup)) *
        ((1 : ℝ) / ((t.1.2 : ℝ) * (t.2 : ℝ))))
    have hpt_nu : ∀ nu ∈ NUPairs,
        |((1 : ℝ) / (sqfreeUnitary (M₁ * nu.1) : ℝ)) *
          (∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            modQuadWeight (sqfullPart (M₁ * nu.1)) z *
              (chiZ (z.1 * z.2) nu.2 : ℝ) * W nu.1 z)| ≤
        BoundTriple (ψ₂ nu) := by
      intro ⟨n, u⟩ hnu
      obtain ⟨hprod, hu_dvd⟩ := Finset.mem_filter.mp hnu
      obtain ⟨hn_f, hu_icc⟩ := Finset.mem_product.mp hprod
      dsimp only at hu_dvd hn_f hu_icc
      obtain ⟨hn_icc, hm₂_hi⟩ := Finset.mem_filter.mp hn_f
      obtain ⟨hu2, hu_hi⟩ := Finset.mem_Icc.mp hu_icc
      have hm_pos : 1 ≤ M₁ * n := Nat.mul_pos hM₁ (Finset.mem_Icc.mp hn_icc).1
      obtain ⟨hm₁_pos, hm₂_pos, _, hcop_12, hm₁_sqf, _⟩ := sqfreeUnitary_sqfullPart_props hm_pos
      have hu_sqf : Squarefree u := hm₁_sqf.squarefree_of_dvd hu_dvd
      have hcop_um₂ : Nat.Coprime u (sqfullPart (M₁ * n)) := hcop_12.coprime_dvd_left hu_dvd
      have hsingle := abs_direct_pv_single_pair_le hB hWs_nn hWl_nn hZ_cut hZ_hi hZ_B
        hm₂_pos hm₂_hi hu2 hu_hi hu_sqf hcop_um₂ (W n) (hWs n hn_icc) (hWl n hn_icc)
      have hmul_uv : ((sqfreeUnitary (M₁ * n) : ℝ)) =
          ((sqfreeUnitary (M₁ * n) / u : ℕ) : ℝ) * (u : ℝ) := by
        have : (sqfreeUnitary (M₁ * n) / u) * u = sqfreeUnitary (M₁ * n) :=
          Nat.div_mul_cancel hu_dvd
        exact_mod_cast this.symm
      rw [abs_mul,
          (abs_of_nonneg (by positivity) : |(1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)| = _)]
      calc ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) * |(∑ z ∈ _, _)|
          ≤ ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              (((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (sqfullPart (M₁ * n) : ℝ)) +
                ((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
                (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup)) :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)
        _ = BoundTriple (ψ₂ (n, u)) := by
            dsimp only [BoundTriple, ψ₂]
            rw [hmul_uv]
            have hm₂_ne : (sqfullPart (M₁ * n) : ℝ) ≠ 0 := by exact_mod_cast (by omega : sqfullPart (M₁ * n) ≠ 0)
            have hv_pos : 1 ≤ sqfreeUnitary (M₁ * n) / u :=
              Nat.div_pos (Nat.le_of_dvd hm₁_pos hu_dvd) (by omega)
            have hv_ne : ((sqfreeUnitary (M₁ * n) / u : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : sqfreeUnitary (M₁ * n) / u ≠ 0)
            have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
            have hfirst :
                ((1 : ℝ) / (((sqfreeUnitary (M₁ * n) / u : ℕ) : ℝ) * (u : ℝ))) *
                  ((60 * ((Z_lo : ℝ) ^ 2) * W_lip) / (sqfullPart (M₁ * n) : ℝ)) =
                (60 * ((Z_lo : ℝ) ^ 2) * W_lip) /
                  ((sqfullPart (M₁ * n) : ℝ) * ((sqfreeUnitary (M₁ * n) / u : ℕ) : ℝ) * (u : ℝ)) := by
              rw [one_div_mul_eq_div, div_div,
                  div_eq_div_iff
                    (mul_ne_zero hm₂_ne (mul_ne_zero hv_ne hu_ne))
                    (mul_ne_zero (mul_ne_zero hm₂_ne hv_ne) hu_ne)]
              ring
            rw [mul_add, mul_add, hfirst]; ring
    rw [hsum_eq]
    have hgrid_bound :
        (∑ t ∈ TripleGrid, BoundTriple t) ≤
          (((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
            ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) := by
      dsimp only [TripleGrid, BoundTriple]
      rw [Finset.sum_add_distrib]
      -- First sum: Lipschitz term `≤ 10^6 * (log B)^3 * Z_lo^2 * W_lip`
      have hlip_sum :
          (∑ t ∈ (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max) ×ˢ
              Finset.Icc 1 (U_cross B Z_lo),
            (60 * ((Z_lo : ℝ) ^ 2) * W_lip) /
              ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) ≤
          (10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip := by
        have hsub_full :
            (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max) ×ˢ
              Finset.Icc 1 (U_cross B Z_lo) ⊆
            (Finset.Icc 1 (M₂_cut B) ×ˢ Finset.Icc 1 M_max) ×ˢ Finset.Icc 1 (U_cross B Z_lo) :=
          Finset.product_subset_product_left (Finset.product_subset_product_left (Finset.filter_subset _ _))
        calc (∑ t ∈ (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max) ×ˢ
                Finset.Icc 1 (U_cross B Z_lo),
              (60 * ((Z_lo : ℝ) ^ 2) * W_lip) / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)))
            ≤ ∑ t ∈ (Finset.Icc 1 (M₂_cut B) ×ˢ Finset.Icc 1 M_max) ×ˢ Finset.Icc 1 (U_cross B Z_lo),
                (60 * ((Z_lo : ℝ) ^ 2) * W_lip) *
                  (((1 : ℝ) / (t.1.1 : ℝ)) * ((1 : ℝ) / (t.1.2 : ℝ)) * ((1 : ℝ) / (t.2 : ℝ))) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_full
                (fun _ _ _ => by positivity)).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun t _ => by
                rw [one_div_mul_one_div, one_div_mul_one_div, mul_one_div]
          _ = (60 * ((Z_lo : ℝ) ^ 2) * W_lip) *
                (∑ m₂ ∈ Finset.Icc 1 (M₂_cut B), (1 : ℝ) / (m₂ : ℝ)) *
                (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ)) *
                (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), (1 : ℝ) / (u : ℝ)) := by
              rw [Finset.sum_product, Finset.sum_product]
              dsimp only
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ (60 * ((Z_lo : ℝ) ^ 2) * W_lip) *
                (37 * Real.log B) * (5 * Real.log B) * (32 * Real.log B) := by
              have hm₂_s := (sum_inv_Icc_le_one_add_log hM2_pos).trans hlogM2
              have hv_s := (sum_inv_Icc_le_one_add_log hMmax_pos).trans hlogM
              have hu_s := (sum_inv_Icc_le_one_add_log hUcross_pos).trans hlogU
              refine mul_le_mul
                (mul_le_mul
                  (mul_le_mul_of_nonneg_left hm₂_s (by positivity))
                  hv_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
                hu_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ ≤ (10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip := by
              have : 0 ≤ ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip := by positivity
              nlinarith only [this]
      -- Second sum: PV + tail term `≤ 10^9 * Z_lo^2 * W_sup / (log B)^6`
      have hpv_sum :
          (∑ t ∈ (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max) ×ˢ
              Finset.Icc 1 (U_cross B Z_lo),
            (((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
              (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (t.2 : ℝ) * W_sup)) *
              ((1 : ℝ) / ((t.1.2 : ℝ) * (t.2 : ℝ)))) ≤
          ((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6) := by
        have hsqfull_card :
            ((((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat).card : ℕ) : ℝ) ≤
              37 * ((Real.log B) ^ 19) := by
          have hc := card_sqfull_Icc_le hM2_pos
          have hsqrtM2 : Real.sqrt (M₂_cut B : ℝ) ≤ (Real.log B) ^ 18 := by
            calc Real.sqrt (M₂_cut B : ℝ) ≤ Real.sqrt ((Real.log B) ^ 36) :=
                  Real.sqrt_le_sqrt hM2_hi
              _ = Real.sqrt (((Real.log B) ^ 18) ^ 2) := by
                  rw [pow_mul_eq_r2 (m := 18) (n := 2) (k := 36) (by omega)]
              _ = (Real.log B) ^ 18 := Real.sqrt_sq (by positivity)
          calc ((((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat).card : ℕ) : ℝ)
              ≤ Real.sqrt (M₂_cut B : ℝ) * (1 + Real.log (M₂_cut B : ℝ)) := hc
            _ ≤ ((Real.log B) ^ 18) * (37 * Real.log B) :=
                mul_le_mul hsqrtM2 hlogM2
                  (by have : (1 : ℝ) ≤ (M₂_cut B : ℝ) := (by exact_mod_cast hM2_pos); linarith [Real.log_nonneg this])
                  (by positivity)
            _ = 37 * (((Real.log B) ^ 18) * Real.log B) := by ring
            _ = 37 * ((Real.log B) ^ 19) := by rw [← pow_succ]
        have hu_inner :
            (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo),
              (((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) * ((1 : ℝ) / (u : ℝ)) +
                (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * W_sup) *
                  (Real.sqrt (u : ℝ) / (u : ℝ)))) ≤
            ((10 : ℝ) ^ 6 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hu_inv := (sum_inv_Icc_le_one_add_log hUcross_pos).trans hlogU
          have hu_sqrt :
              (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), Real.sqrt (u : ℝ) / (u : ℝ)) ≤
                2 * Real.sqrt (Z_lo : ℝ) * ((Real.log B) ^ 15) := by
            calc (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), Real.sqrt (u : ℝ) / (u : ℝ))
                ≤ 2 * Real.sqrt (U_cross B Z_lo : ℝ) := sum_Icc_sqrt_div_self_le _
              _ ≤ 2 * Real.sqrt ((Z_lo : ℝ) * ((Real.log B) ^ 30)) := by
                  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
                  unfold U_cross; push_cast
                  exact mul_le_mul_of_nonneg_left hU30_hi hZ_pos.le
              _ = 2 * (Real.sqrt (Z_lo : ℝ) * Real.sqrt (((Real.log B) ^ 15) ^ 2)) := by
                  rw [Real.sqrt_mul hZ_pos.le,
                      pow_mul_eq_r2 (m := 15) (n := 2) (k := 30) (by omega)]
              _ = 2 * Real.sqrt (Z_lo : ℝ) * ((Real.log B) ^ 15) := by
                  rw [Real.sqrt_sq (by positivity)]; ring
          have hsqrtZ_lo : 4 * ((Real.log B) ^ 80) ≤ Real.sqrt (Z_lo : ℝ) := by
            have h1 : Real.sqrt ((4 * ((Real.log B) ^ 80)) ^ 2) ≤ Real.sqrt (Z_lo : ℝ) := by
              refine Real.sqrt_le_sqrt ?_
              have : (4 * ((Real.log B) ^ 80)) ^ 2 = 16 * ((Real.log B) ^ 160) := by
                rw [mul_pow, pow_mul_eq_r2 (m := 80) (n := 2) (k := 160) (by omega)]; norm_num
              rw [this]; exact hZ_lo_r
            rwa [Real.sqrt_sq (by positivity)] at h1
          have ht1 :
              ((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) *
                (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), (1 : ℝ) / (u : ℝ)) ≤
              (2400 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38) := by
            calc ((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) *
                    (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), (1 : ℝ) / (u : ℝ))
                ≤ ((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) * (32 * Real.log B) :=
                  mul_le_mul_of_nonneg_left hu_inv (by positivity)
              _ = (2368 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 79) := by
                  have h80 : (Real.log B) ^ 80 = ((Real.log B) ^ 79) * Real.log B := by
                    rw [← pow_succ]
                  rw [div_mul_eq_mul_div,
                      div_eq_div_iff (pow_ne_zero 80 hL_pos.ne') (pow_ne_zero 79 hL_pos.ne'), h80]
                  ring
              _ ≤ (2400 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38) :=
                  div_le_div₀ (by positivity)
                    (by have : 0 ≤ ((Z_lo : ℝ) ^ 2) * W_sup := (by positivity); linarith)
                    (pow_pos hL_pos 38)
                    (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 38 ≤ 79))
          have ht2 :
              (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * W_sup) *
                (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), Real.sqrt (u : ℝ) / (u : ℝ)) ≤
              (210000 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38) := by
            have hZ32 : (Z_lo : ℝ) * Real.sqrt (Z_lo : ℝ) ≤
                ((Z_lo : ℝ) ^ 2) / (4 * ((Real.log B) ^ 80)) := by
              rw [le_div_iff₀ (by positivity)]
              have hsqZ : Real.sqrt (Z_lo : ℝ) * Real.sqrt (Z_lo : ℝ) = (Z_lo : ℝ) :=
                Real.mul_self_sqrt hZ_pos.le
              calc ((Z_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) * (4 * ((Real.log B) ^ 80))
                  ≤ ((Z_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) * Real.sqrt (Z_lo : ℝ) :=
                    mul_le_mul_of_nonneg_left hsqrtZ_lo (by positivity)
                _ = (Z_lo : ℝ) * (Real.sqrt (Z_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) := by ring
                _ = (Z_lo : ℝ) ^ 2 := by rw [hsqZ]; ring
            calc (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * W_sup) *
                    (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), Real.sqrt (u : ℝ) / (u : ℝ))
                ≤ (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * W_sup) *
                    (2 * Real.sqrt (Z_lo : ℝ) * ((Real.log B) ^ 15)) :=
                  mul_le_mul_of_nonneg_left hu_sqrt (by positivity)
              _ = (820000 * (((Real.log B) ^ 27) * ((Real.log B) ^ 15)) * W_sup) *
                    ((Z_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) := by ring
              _ ≤ (820000 * ((Real.log B) ^ 42) * W_sup) *
                    (((Z_lo : ℝ) ^ 2) / (4 * ((Real.log B) ^ 80))) := by
                  rw [pow_add_eq_r2 (m := 27) (n := 15) (k := 42) (by omega)]
                  exact mul_le_mul_of_nonneg_left hZ32 (by positivity)
              _ = (205000 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38) := by
                  have h80 : (Real.log B) ^ 80 = ((Real.log B) ^ 38) * ((Real.log B) ^ 42) :=
                    (pow_add_eq_r2 (m := 38) (n := 42) (k := 80) (by omega)).symm
                  rw [mul_div_assoc',
                      div_eq_div_iff
                        (mul_ne_zero (by norm_num) (pow_ne_zero 80 hL_pos.ne'))
                        (pow_ne_zero 38 hL_pos.ne'), h80]
                  ring
              _ ≤ (210000 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38) :=
                  div_le_div_of_nonneg_right
                    (by have : 0 ≤ ((Z_lo : ℝ) ^ 2) * W_sup := (by positivity); linarith)
                    (by positivity)
          refine (add_le_add ht1 ht2).trans ?_
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ((Z_lo : ℝ) ^ 2) * W_sup := by positivity
          nlinarith only [this]
        -- Factor triple product over `m₂`, `v`, `u`
        have hfac :
            (∑ t ∈ (((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max) ×ˢ
                Finset.Icc 1 (U_cross B Z_lo),
              (((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
                (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (t.2 : ℝ) * W_sup)) *
                ((1 : ℝ) / ((t.1.2 : ℝ) * (t.2 : ℝ)))) =
            ((((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat).card : ℕ) : ℝ) *
              (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ)) *
              (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo),
                (((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) * ((1 : ℝ) / (u : ℝ)) +
                  (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * W_sup) *
                    (Real.sqrt (u : ℝ) / (u : ℝ)))) := by
          rw [Finset.sum_product, Finset.sum_product]
          dsimp only
          have hinner_v : ∀ v : ℕ,
              (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo),
                (((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) +
                  (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * Real.sqrt (u : ℝ) * W_sup)) *
                  ((1 : ℝ) / ((v : ℝ) * (u : ℝ)))) =
              ((1 : ℝ) / (v : ℝ)) *
                (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo),
                  (((74 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 80)) * ((1 : ℝ) / (u : ℝ)) +
                    (410000 * (Z_lo : ℝ) * ((Real.log B) ^ 27) * W_sup) *
                      (Real.sqrt (u : ℝ) / (u : ℝ)))) := fun v => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← one_div_mul_one_div]; ring
          simp_rw [hinner_v, ← Finset.sum_mul]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rw [hfac]
        have hv_s := (sum_inv_Icc_le_one_add_log hMmax_pos).trans hlogM
        calc ((((Finset.Icc 1 (M₂_cut B)).filter IsSquarefullNat).card : ℕ) : ℝ) *
                (∑ v ∈ Finset.Icc 1 M_max, (1 : ℝ) / (v : ℝ)) *
                (∑ u ∈ Finset.Icc 1 (U_cross B Z_lo), _)
            ≤ ((37 * ((Real.log B) ^ 19)) * (5 * Real.log B)) *
                (((10 : ℝ) ^ 6 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 38)) :=
              mul_le_mul
                (mul_le_mul hsqfull_card hv_s
                  (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
                hu_inner
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = ((185 * (10 : ℝ) ^ 6) * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 18) := by
              have h38 : (Real.log B) ^ 38 =
                  ((Real.log B) ^ 18) * (((Real.log B) ^ 19) * Real.log B) := by
                rw [← pow_succ, pow_add_eq_r2 (m := 18) (n := 20) (k := 38) (by omega)]
              rw [mul_div_assoc',
                  div_eq_div_iff (pow_ne_zero 38 hL_pos.ne') (pow_ne_zero 18 hL_pos.ne'), h38]
              ring
          _ ≤ ((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6) :=
              div_le_div₀ (by positivity)
                (by have : 0 ≤ ((Z_lo : ℝ) ^ 2) * W_sup := (by positivity); nlinarith only [this])
                (pow_pos hL_pos 6)
                (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 6 ≤ 18))
      linarith only [hlip_sum, hpv_sum]
    calc |(∑ nu ∈ NUPairs, _)|
        ≤ ∑ nu ∈ NUPairs, BoundTriple (ψ₂ nu) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_nu)
      _ = ∑ t ∈ NUPairs.image ψ₂, BoundTriple t :=
          (Finset.sum_image hψ₂_inj).symm
      _ ≤ ∑ t ∈ TripleGrid, BoundTriple t :=
          Finset.sum_le_sum_of_subset_of_nonneg hψ₂_maps
            (fun t _ _ => by dsimp only [BoundTriple]; positivity)
      _ ≤ (((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
            ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) := hgrid_bound
  · by_cases hN₁_pos : 1 ≤ N₁
    · have hZ_ge : ¬ (Z_lo < Z_hi) := fun h => hne ⟨hN₁_pos, h⟩
      have hempty : canonNonSqZFinset Z_lo Z_hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨ha, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp ha
        exact hZ_ge (lt_of_lt_of_le hlo hhi)
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
      positivity
    · have hN0 : N₁ = 0 := by omega
      subst hN0
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.filter_empty,
        Finset.sum_empty, abs_zero]
      positivity

/-- **Unified Non-Principal Quadratic-Weight Bound (Parts A + B + C)**:
Isolates the principal term (`sqfullPart (M₁ * n) ≤ M₂_cut B`, `u = 1`) from
`∑_{n=1}^{N₁} ∑_{z ∈ canonNonSqZFinset} quadSublatWeight z (M₁ * n) * W n z`. -/
lemma abs_regime2_quadWeight_nonPrincipal_le {B W_sup W_var W_lip : ℝ}
    (hB : Real.exp 32 ≤ B) (hWs_nn : 0 ≤ W_sup) (hWv_nn : 0 ≤ W_var) (hWl_nn : 0 ≤ W_lip)
    {X_hi Z_lo Z_hi M₁ N₁ : ℕ}
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₁ : 1 ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (Real.log B) ^ 120)
    (hN₁ : N₁ ≤ hypNMax X_hi Z_hi M₁)
    (W : ℕ → (ℤ × ℤ) → ℝ)
    (hWs : ∀ n ∈ Finset.Icc 1 N₁, ∀ z ∈ discZAnnulus Z_lo Z_hi, |W n z| ≤ W_sup)
    (hWv : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
      (∑ j ∈ Finset.Icc 1 (N₁ - 1), |W (j + 1) z - W j z|) ≤ W_var)
    (hWl : ∀ n ∈ Finset.Icc 1 N₁, ∀ z₀ ∈ discZAnnulus Z_lo Z_hi, ∀ z ∈ discZAnnulus Z_lo Z_hi,
      z.1 = z₀.1 → |(z.2 : ℝ) - (z₀.2 : ℝ)| ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25) →
      |W n z - W n z₀| ≤ W_lip) :
    |(∑ n ∈ Finset.Icc 1 N₁,
        ((∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z) -
          (if sqfullPart (M₁ * n) ≤ M₂_cut B then
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight (sqfullPart (M₁ * n)) z * W n z
          else 0)))| ≤
      (((10 : ℝ) ^ 12 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
        ((Real.log B) ^ 6)) +
      ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have hZ_ge1 : 1 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith)
  have hnonSq_sub : canonNonSqZFinset Z_lo Z_hi ⊆ discZAnnulus Z_lo Z_hi := by
    unfold canonNonSqZFinset
    refine (Finset.filter_subset _ _).trans ?_
    rw [canonAnnulus_eq_filter_discZAnnulus hZ_ge1 Z_hi]
    exact Finset.filter_subset _ _
  have hWs_nonSq : ∀ n ∈ Finset.Icc 1 N₁, ∀ z ∈ canonNonSqZFinset Z_lo Z_hi, |W n z| ≤ W_sup :=
    fun n hn z hz => hWs n hn z (hnonSq_sub hz)
  have hpartA := abs_regime2_sqfull_tail_le hB hWs_nn hX_B hZ_ge1 hZ_hi hZ_B hM₁ hN₁ W hWs_nonSq
  have hpartB := abs_regime2_direct_pv_le hB hWs_nn hWl_nn hX_B hZ_cut hZ_hi hZ_B hM₁ hN₁ W hWs hWl
  have hpartC := abs_regime2_dual_pv_le hB hWs_nn hWv_nn hX_B hZ_cut hZ_hi hZ_B
    hM₁ hM₁_hi hN₁ W hWs_nonSq hWv
  -- Exact algebraic decomposition into Part A + Part B + Part C
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 N₁,
        ((∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z) -
          (if sqfullPart (M₁ * n) ≤ M₂_cut B then
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight (sqfullPart (M₁ * n)) z * W n z
          else 0))) =
      (∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => M₂_cut B < sqfullPart (M₁ * n)),
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z) +
      ((∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B),
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          modQuadWeight (sqfullPart (M₁ * n)) z *
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
            (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter
                (fun u => 2 ≤ u ∧ u ≤ U_cross B Z_lo),
              (chiZ (z.1 * z.2) u : ℝ)) *
            W n z) +
       (∑ n ∈ (Finset.Icc 1 N₁).filter (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B),
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          modQuadWeight (sqfullPart (M₁ * n)) z *
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
            (∑ u ∈ (sqfreeUnitary (M₁ * n)).divisors.filter (fun u => U_cross B Z_lo < u),
              (chiZ (z.1 * z.2) u : ℝ)) *
            W n z)) := by
    have hsplit_n := (Finset.sum_filter_add_sum_filter_not
      (Finset.Icc 1 N₁) (fun n => sqfullPart (M₁ * n) ≤ M₂_cut B)
      (fun n => (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n) * W n z) -
          (if sqfullPart (M₁ * n) ≤ M₂_cut B then
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight (sqfullPart (M₁ * n)) z * W n z
          else 0))).symm
    rw [hsplit_n, add_comm]
    congr 1
    · have hf_not : (Finset.Icc 1 N₁).filter (fun n => ¬ (sqfullPart (M₁ * n) ≤ M₂_cut B)) =
          (Finset.Icc 1 N₁).filter (fun n => M₂_cut B < sqfullPart (M₁ * n)) := by
        ext n; simp only [Finset.mem_filter, Nat.not_le]
      rw [hf_not]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hgt : ¬ (sqfullPart (M₁ * n) ≤ M₂_cut B) := not_le_of_gt (Finset.mem_filter.mp hn).2
      simp [hgt]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn_icc, hle⟩ := Finset.mem_filter.mp hn
      simp only [hle, ↓reduceIte]
      have hm_pos : 1 ≤ M₁ * n := Nat.mul_pos hM₁ (Finset.mem_Icc.mp hn_icc).1
      obtain ⟨hm₁_pos, hm₂_pos, _, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm_pos
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨_, _, hcop, hz1, hz2, _, _, _⟩ := canonNonSqZFinset_props hZ_ge1 hz
      rw [quadSublatWeight_eq_sqfull_mul_sum_chiZ hcop hz1 hz2 hm_pos,
          quadSublatWeight_eq_modQuadWeight hcop hz1 hz2 hm₂_pos]
      -- Partition `(sqfreeUnitary (M₁ * n)).divisors` into `{1} ∪ [2, U_cross] ∪ (U_cross, ∞)`
      set m₁ := sqfreeUnitary (M₁ * n)
      have h1_mem : (1 : ℕ) ∈ m₁.divisors := Nat.one_mem_divisors.mpr (by omega)
      have hdiv_part :
          (∑ u ∈ m₁.divisors, (chiZ (z.1 * z.2) u : ℝ)) =
          1 +
          (∑ u ∈ m₁.divisors.filter (fun u => 2 ≤ u ∧ u ≤ U_cross B Z_lo),
            (chiZ (z.1 * z.2) u : ℝ)) +
          (∑ u ∈ m₁.divisors.filter (fun u => U_cross B Z_lo < u),
            (chiZ (z.1 * z.2) u : ℝ)) := by
        have hp1 := (Finset.sum_filter_add_sum_filter_not m₁.divisors
          (fun u => u = 1) (fun u => (chiZ (z.1 * z.2) u : ℝ))).symm
        have hf1 : m₁.divisors.filter (fun u => u = 1) = {1} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h1_mem, rfl⟩⟩
        have hp2 := (Finset.sum_filter_add_sum_filter_not
          (m₁.divisors.filter (fun u => ¬ (u = 1)))
          (fun u => u ≤ U_cross B Z_lo)
          (fun u => (chiZ (z.1 * z.2) u : ℝ))).symm
        have hf2 : (m₁.divisors.filter (fun u => ¬ (u = 1))).filter
            (fun u => u ≤ U_cross B Z_lo) =
            m₁.divisors.filter (fun u => 2 ≤ u ∧ u ≤ U_cross B Z_lo) := by
          ext u; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hd, hne1⟩, hU⟩
            have hpos := Nat.pos_of_mem_divisors hd
            exact ⟨hd, by omega, hU⟩
          · rintro ⟨hd, h2, hU⟩; exact ⟨⟨hd, by omega⟩, hU⟩
        have hf3 : (m₁.divisors.filter (fun u => ¬ (u = 1))).filter
            (fun u => ¬ (u ≤ U_cross B Z_lo)) =
            m₁.divisors.filter (fun u => U_cross B Z_lo < u) := by
          ext u; simp only [Finset.mem_filter]
          have hU1 : 1 ≤ U_cross B Z_lo := by
            unfold U_cross
            exact Nat.mul_pos hZ_ge1 (floor_log_pow_bounds hB (k := 30) (by omega)).1
          constructor
          · rintro ⟨⟨hd, _⟩, hgt⟩; exact ⟨hd, by omega⟩
          · rintro ⟨hd, hgt⟩; exact ⟨⟨hd, by omega⟩, by omega⟩
        rw [hp1, hf1, Finset.sum_singleton, chiZ_one, Int.cast_one, hp2, hf2, hf3, add_assoc]
      rw [hdiv_part]; ring
  rw [hdecomp]
  refine ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans ((add_le_add hpartA (add_le_add hpartB hpartC)).trans ?_)
  have hcomb :
      ((6000 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
      ((((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
        ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) +
       (((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
          ((Real.log B) ^ 6))) =
      ((((6000 * divisorsPow16Const + (10 : ℝ) ^ 9) * W_sup +
          (10 : ℝ) ^ 11 * divisorsPow16Const * (W_sup + W_var)) * ((Z_lo : ℝ) ^ 2)) /
        ((Real.log B) ^ 6)) +
      ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) := by
    rw [show ((6000 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
          ((((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
            ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) +
           (((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
              ((Real.log B) ^ 6))) =
        (((6000 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
         (((10 : ℝ) ^ 9 * ((Z_lo : ℝ) ^ 2) * W_sup) / ((Real.log B) ^ 6)) +
         (((10 : ℝ) ^ 11 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
            ((Real.log B) ^ 6))) +
        ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) by ring]
    rw [← add_div, ← add_div]
    congr 1; congr 1; ring
  rw [hcomb]
  refine add_le_add ?_ le_rfl
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hL_pos.le 6)
  have hcoef :
      (6000 * divisorsPow16Const + (10 : ℝ) ^ 9) * W_sup +
        (10 : ℝ) ^ 11 * divisorsPow16Const * (W_sup + W_var) ≤
      (10 : ℝ) ^ 12 * divisorsPow16Const * (W_sup + W_var) := by
    nlinarith only [hC16, hWs_nn, hWv_nn]
  calc (((6000 * divisorsPow16Const + (10 : ℝ) ^ 9) * W_sup +
          (10 : ℝ) ^ 11 * divisorsPow16Const * (W_sup + W_var)) * ((Z_lo : ℝ) ^ 2))
      ≤ ((10 : ℝ) ^ 12 * divisorsPow16Const * (W_sup + W_var)) * ((Z_lo : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = (10 : ℝ) ^ 12 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var) := by ring

/-- **Discharging `hQuadAvg` (`W ≡ 1` Specialization of `abs_regime2_quadWeight_nonPrincipal_le`)**:
For any `1 ≤ M₁ ≤ (log B)^120` and `N₁ ≤ hypNMax X_hi Z_hi M₁`,
`∑_{n=1}^{N₁} ∑_{z ∈ canonNonSqZFinset Z_lo Z_hi} quadSublatWeight z (M₁ * n) ≤ 320 Z_lo² log B / M₁ + (10^12 * divisorsPow16Const) * Z_lo² / (log B)⁴`. -/
theorem sum_Icc_zNsq_quadSublatWeight_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_hi Z_lo Z_hi M₁ N₁ : ℕ}
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₁ : 1 ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (Real.log B) ^ 120)
    (hN₁ : N₁ ≤ hypNMax X_hi Z_hi M₁) :
    (∑ n ∈ Finset.Icc 1 N₁,
      ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n)) ≤
    (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₁ : ℝ) +
      (((10 : ℝ) ^ 12 * divisorsPow16Const) * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one divisorsPow16Const_ge_one
  by_cases hne : 1 ≤ N₁ ∧ Z_lo < Z_hi
  · obtain ⟨hN₁_pos, hZ_lt⟩ := hne
    have hZ_ge1 : 1 ≤ Z_lo := by
      refine le_trans ?_ hZ_cut; unfold Z_cut
      exact Nat.floor_pos.mpr
        (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith)
    have hnp := abs_regime2_quadWeight_nonPrincipal_le hB zero_le_one le_rfl le_rfl
      hX_B hZ_cut hZ_hi hZ_B hM₁ hM₁_hi hN₁ (fun _ _ => (1 : ℝ))
      (fun _ _ _ _ => by norm_num)
      (fun _ _ => by simp)
      (fun _ _ _ _ _ _ _ _ => by norm_num)
    simp only [mul_one, add_zero, mul_zero] at hnp
    have hprinc :
        (∑ n ∈ Finset.Icc 1 N₁,
          (if sqfullPart (M₁ * n) ≤ M₂_cut B then
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight (sqfullPart (M₁ * n)) z
          else 0)) ≤
        (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₁ : ℝ) := by
      have hM2_le_Zhi : M₂_cut B ≤ Z_hi := by
        have h1 : M₂_cut B ≤ Z_cut B := by
          unfold M₂_cut Z_cut
          refine Nat.floor_mono ?_
          calc (Real.log B) ^ 36 ≤ (Real.log B) ^ 160 :=
                pow_le_pow_right₀ (a := Real.log B) (by linarith) (by omega)
            _ ≤ 32 * (Real.log B) ^ 160 := by
                have : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
                linarith
        exact h1.trans (hZ_cut.trans hZ_lt.le)
      have hS_box : canonNonSqZFinset Z_lo Z_hi ⊆ intBox2 Z_hi := fun z hz =>
        (canonNonSqZFinset_props hZ_ge1 hz).1
      have hZhi_sq : ((Z_hi : ℝ) ^ 2) ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
        have h1 : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        linarith only [h2]
      have hpt_n : ∀ n ∈ Finset.Icc 1 N₁,
          (if sqfullPart (M₁ * n) ≤ M₂_cut B then
            ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight (sqfullPart (M₁ * n)) z
          else 0) ≤
          ((64 * ((Z_lo : ℝ) ^ 2)) / (M₁ : ℝ)) * ((1 : ℝ) / (n : ℝ)) := by
        intro n hn
        have hm_pos : 1 ≤ M₁ * n := Nat.mul_pos hM₁ (Finset.mem_Icc.mp hn).1
        obtain ⟨_, hm₂_pos, hmul_m, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm_pos
        by_cases hle : sqfullPart (M₁ * n) ≤ M₂_cut B
        · simp only [hle, ↓reduceIte]
          have hmod_le :
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart (M₁ * n)) z) ≤
              (64 * ((Z_lo : ℝ) ^ 2)) / (sqfullPart (M₁ * n) : ℝ) := by
            calc (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart (M₁ * n)) z)
                ≤ ∑ z ∈ intBox2 Z_hi, modQuadWeight (sqfullPart (M₁ * n)) z :=
                  Finset.sum_le_sum_of_subset_of_nonneg hS_box
                    (fun z _ _ => modQuadWeight_nonneg _ z)
              _ ≤ (16 * ((Z_hi : ℝ) ^ 2)) / (sqfullPart (M₁ * n) : ℝ) :=
                  sum_intBox2_modQuadWeight_le hm₂_pos (hle.trans hM2_le_Zhi)
              _ ≤ (64 * ((Z_lo : ℝ) ^ 2)) / (sqfullPart (M₁ * n) : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith only [hZhi_sq]) (Nat.cast_nonneg _)
          have hmul_cast :
              (sqfreeUnitary (M₁ * n) : ℝ) * (sqfullPart (M₁ * n) : ℝ) =
                (M₁ : ℝ) * (n : ℝ) := by
            exact_mod_cast hmul_m
          calc ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
                  (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart (M₁ * n)) z)
              ≤ ((1 : ℝ) / (sqfreeUnitary (M₁ * n) : ℝ)) *
                  ((64 * ((Z_lo : ℝ) ^ 2)) / (sqfullPart (M₁ * n) : ℝ)) :=
                mul_le_mul_of_nonneg_left hmod_le (by positivity)
            _ = (64 * ((Z_lo : ℝ) ^ 2)) /
                  ((sqfreeUnitary (M₁ * n) : ℝ) * (sqfullPart (M₁ * n) : ℝ)) := by
                rw [div_mul_div_comm, one_mul]
            _ = ((64 * ((Z_lo : ℝ) ^ 2)) / (M₁ : ℝ)) * ((1 : ℝ) / (n : ℝ)) := by
                rw [hmul_cast, div_mul_div_comm, mul_one]
        · simp only [hle, ↓reduceIte]; positivity
      have hlogN1 : 1 + Real.log (N₁ : ℝ) ≤ 5 * Real.log B := by
        let M_max : ℕ := 2 * (Nat.floor B + 1) ^ 3
        have hMmax_pos : 1 ≤ M_max := Nat.succ_le_of_lt (by dsimp [M_max]; positivity)
        have hN1_M : N₁ ≤ M_max := by
          have hsq : (N₁ * N₁) * M₁ ≤ 2 * X_hi ^ 2 * Z_hi :=
            (Nat.le_div_iff_mul_le hM₁).mp (Nat.le_sqrt.mp hN₁)
          calc N₁ ≤ M₁ * (N₁ * N₁) :=
                (Nat.le_mul_of_pos_left N₁ hN₁_pos).trans (Nat.le_mul_of_pos_left _ hM₁)
            _ = (N₁ * N₁) * M₁ := mul_comm _ _
            _ ≤ 2 * (Nat.floor B) ^ 2 * Nat.floor B :=
                hsq.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B)
            _ ≤ M_max := by
                dsimp [M_max]
                have h1 : Nat.floor B ≤ Nat.floor B + 1 := Nat.le_succ _
                calc 2 * (Nat.floor B) ^ 2 * Nat.floor B
                    ≤ 2 * (Nat.floor B + 1) ^ 2 * (Nat.floor B + 1) :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)) h1
                  _ = 2 * (Nat.floor B + 1) ^ 3 := by ring
        have h1 : (Nat.floor B + 1 : ℝ) ≤ 2 * B := by
          have hb1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
          linarith [Nat.floor_le hB_pos.le]
        have hM_le : (N₁ : ℝ) ≤ 16 * (B ^ 3) := by
          calc (N₁ : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hN1_M
            _ = 2 * (((Nat.floor B : ℝ) + 1) ^ 3) := by dsimp [M_max]; push_cast; ring
            _ ≤ 2 * ((2 * B) ^ 3) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) zero_le_two
            _ = 16 * (B ^ 3) := by ring
        have hlog16 : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 :=
              (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
            calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
            _ = 4 := Real.log_exp 4
        have hl : Real.log (N₁ : ℝ) ≤ 4 + 3 * Real.log B := by
          calc Real.log (N₁ : ℝ) ≤ Real.log (16 * (B ^ 3)) :=
                Real.log_le_log (by exact_mod_cast hN₁_pos) hM_le
            _ = Real.log 16 + Real.log (B ^ 3) :=
                Real.log_mul (by norm_num) (pow_ne_zero 3 hB_pos.ne')
            _ = Real.log 16 + 3 * Real.log B := by rw [Real.log_pow]; ring
            _ ≤ 4 + 3 * Real.log B := by linarith only [hlog16]
        linarith only [hl, hL]
      calc (∑ n ∈ Finset.Icc 1 N₁, _)
          ≤ ∑ n ∈ Finset.Icc 1 N₁,
              (((64 * ((Z_lo : ℝ) ^ 2)) / (M₁ : ℝ)) * ((1 : ℝ) / (n : ℝ))) :=
            Finset.sum_le_sum hpt_n
        _ = ((64 * ((Z_lo : ℝ) ^ 2)) / (M₁ : ℝ)) *
              (∑ n ∈ Finset.Icc 1 N₁, (1 : ℝ) / (n : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((64 * ((Z_lo : ℝ) ^ 2)) / (M₁ : ℝ)) * (5 * Real.log B) :=
            mul_le_mul_of_nonneg_left
              ((sum_inv_Icc_le_one_add_log hN₁_pos).trans hlogN1) (by positivity)
        _ = (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₁ : ℝ) := by
            rw [div_mul_eq_mul_div]; ring
    have h6_to_4 :
        ((10 : ℝ) ^ 12 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 6) ≤
        ((10 : ℝ) ^ 12 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4) :=
      div_le_div₀
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 12) hC16_nn) (sq_nonneg _))
        le_rfl (pow_pos hL_pos 4)
        (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 4 ≤ 6))
    rw [Finset.sum_sub_distrib] at hnp
    have hdiff := (le_abs_self _).trans (hnp.trans h6_to_4)
    linarith only [hdiff, hprinc]
  · have hrhs_nn :
        0 ≤ (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₁ : ℝ) +
          (((10 : ℝ) ^ 12 * divisorsPow16Const) * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4) :=
      add_nonneg (by positivity)
        (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 12) hC16_nn) (sq_nonneg _))
          (pow_nonneg hL_pos.le 4))
    by_cases hN₁_pos : 1 ≤ N₁
    · have hZ_ge : ¬ (Z_lo < Z_hi) := fun h => hne ⟨hN₁_pos, h⟩
      have hempty : canonNonSqZFinset Z_lo Z_hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨ha, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp ha
        exact hZ_ge (lt_of_lt_of_le hlo hhi)
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]
      exact hrhs_nn
    · have hN0 : N₁ = 0 := by omega
      subst hN0
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
      exact hrhs_nn

end TruthMines.Results.FanoThreefold43Manin

end
