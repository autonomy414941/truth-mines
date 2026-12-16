import TruthMines.UnconditionalPrimeGaps.ProbedEulerOneSite

/-!
# Multi-Site Joint Euler–Bromwich Convergence Theorem

Combines uniform `O_n(1 / w₀)` cross-site prime decoupling, active-site polynomial growth bounds
for configurations with at most `4` active sites, rapid `(1 + τ²)^{-500}` Bromwich contour decay
for smooth exponential-simplex atoms (`order ≥ 1000`), and 1-site Euler-Laplace convergence on
compact frequency boxes to prove `multiSite_euler_bromwich_approx`.
-/

set_option autoImplicit false

open scoped BigOperators Interval Classical
open Complex MeasureTheory Set Filter Topology TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 4d: Multi-Site Joint Euler-Bromwich Convergence -/

private lemma one_le_one_add_sq_pow (m : ℕ) (τ : ℝ) : (1 : ℝ) ≤ (1 + τ ^ 2) ^ m :=
  one_le_pow₀ (by nlinarith [sq_nonneg τ])

private lemma one_le_prod_one_add_sq_pow2 (τ₁ τ₂ : ℝ) :
    (1 : ℝ) ≤ (1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2 := by
  simpa only [one_mul] using mul_le_mul (one_le_one_add_sq_pow 2 τ₁) (one_le_one_add_sq_pow 2 τ₂)
    zero_le_one (le_trans zero_le_one (one_le_one_add_sq_pow 2 τ₁))

private def poly768 (τ : ℝ) : ℝ := (1 + |τ|) ^ 768

private lemma one_le_poly768 (τ : ℝ) : 1 ≤ poly768 τ :=
  one_le_pow₀ (by linarith [abs_nonneg τ])

private lemma poly768_nonneg (τ : ℝ) : 0 ≤ poly768 τ :=
  le_trans zero_le_one (one_le_poly768 τ)

private def poly192 (x : ℝ) : ℝ := (1 + x) ^ 192

private lemma one_le_poly192 {x : ℝ} (hx : 0 ≤ x) : 1 ≤ poly192 x :=
  one_le_pow₀ (by linarith)

private lemma poly192_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly192 x :=
  le_trans zero_le_one (one_le_poly192 hx)

private lemma poly192_pow4_eq_poly768 (τ : ℝ) : (poly192 |τ|) ^ 4 = poly768 τ := by
  unfold poly192 poly768
  rw [← pow_mul]

private lemma prod_ite_none_le_pow4 {n : ℕ} (cfg : Fin n → SiteInsertion)
    (hactive : (Finset.univ.filter fun i : Fin n => cfg i ≠ SiteInsertion.none).card ≤ 4)
    {X : ℝ} (hX : 1 ≤ X) :
    (∏ i : Fin n, (if cfg i = SiteInsertion.none then (1 : ℝ) else X)) ≤ X ^ 4 := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  exact pow_le_pow_right₀ hX hactive

private lemma pow768_div_pow500_le (τ : ℝ) :
    poly768 τ / (1 + τ ^ 2) ^ 500 ≤ (2 : ℝ) ^ 384 / (1 + τ ^ 2) ^ 2 := by
  have hge1 : 1 ≤ 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hsq : (1 + |τ|) ^ 2 ≤ 2 * (1 + τ ^ 2) := by
    have h1 : |τ| ^ 2 = τ ^ 2 := sq_abs τ
    nlinarith [sq_nonneg (1 - |τ|)]
  have h768 : poly768 τ ≤ (2 : ℝ) ^ 384 * (1 + τ ^ 2) ^ 498 := by
    unfold poly768
    calc (1 + |τ|) ^ 768 = ((1 + |τ|) ^ 2) ^ 384 := by rw [← pow_mul]
      _ ≤ (2 * (1 + τ ^ 2)) ^ 384 := pow_le_pow_left₀ (by positivity) hsq 384
      _ = (2 : ℝ) ^ 384 * (1 + τ ^ 2) ^ 384 := mul_pow _ _ 384
      _ ≤ (2 : ℝ) ^ 384 * (1 + τ ^ 2) ^ 498 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (by omega)) (by positivity)
  calc poly768 τ / (1 + τ ^ 2) ^ 500
      ≤ ((2 : ℝ) ^ 384 * (1 + τ ^ 2) ^ 498) / (1 + τ ^ 2) ^ 500 :=
        div_le_div_of_nonneg_right h768 (by positivity)
    _ = (2 : ℝ) ^ 384 / (1 + τ ^ 2) ^ 2 := by
        have hsplit : (1 + τ ^ 2) ^ 500 = (1 + τ ^ 2) ^ 498 * (1 + τ ^ 2) ^ 2 := by
          rw [← pow_add]
        have hne1 : (1 + τ ^ 2) ^ 498 ≠ 0 := by positivity
        rw [hsplit, ← div_div, mul_div_cancel_right₀ _ hne1]

private noncomputable def bromwichDecayConst {n : ℕ} (A₁ A₂ : SmoothExpSimplexAtom n) : ℝ :=
  Real.exp A₁.cutoff * Real.exp A₂.cutoff * (2 : ℝ) ^ 768

private lemma bromwichDecayConst_pos {n : ℕ} (A₁ A₂ : SmoothExpSimplexAtom n) :
    0 < bromwichDecayConst A₁ A₂ := by
  unfold bromwichDecayConst; positivity

private lemma bromwich_weight_mul_poly768_le {n : ℕ} (A₁ A₂ : SmoothExpSimplexAtom n)
    (τ₁ τ₂ : ℝ) :
    ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
      (poly768 τ₁ * poly768 τ₂) ≤
    bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
  rw [norm_mul]
  have hb1 : ‖A₁.bromwichWeight 1 τ₁‖ ≤ Real.exp A₁.cutoff / (1 + τ₁ ^ 2) ^ 500 := by
    simpa [mul_one] using A₁.norm_bromwichWeight_le_inv_pow500 le_rfl τ₁
  have hb2 : ‖A₂.bromwichWeight 1 τ₂‖ ≤ Real.exp A₂.cutoff / (1 + τ₂ ^ 2) ^ 500 := by
    simpa [mul_one] using A₂.norm_bromwichWeight_le_inv_pow500 le_rfl τ₂
  have hp1 := pow768_div_pow500_le τ₁
  have hp2 := pow768_div_pow500_le τ₂
  have h1 : ‖A₁.bromwichWeight 1 τ₁‖ * poly768 τ₁ ≤
      (Real.exp A₁.cutoff * (2 : ℝ) ^ 384) / (1 + τ₁ ^ 2) ^ 2 := by
    calc ‖A₁.bromwichWeight 1 τ₁‖ * poly768 τ₁
        ≤ (Real.exp A₁.cutoff / (1 + τ₁ ^ 2) ^ 500) * poly768 τ₁ :=
          mul_le_mul_of_nonneg_right hb1 (poly768_nonneg τ₁)
      _ = Real.exp A₁.cutoff * (poly768 τ₁ / (1 + τ₁ ^ 2) ^ 500) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ Real.exp A₁.cutoff * ((2 : ℝ) ^ 384 / (1 + τ₁ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hp1 (Real.exp_nonneg _)
      _ = (Real.exp A₁.cutoff * (2 : ℝ) ^ 384) / (1 + τ₁ ^ 2) ^ 2 :=
          (mul_div_assoc _ _ _).symm
  have h2 : ‖A₂.bromwichWeight 1 τ₂‖ * poly768 τ₂ ≤
      (Real.exp A₂.cutoff * (2 : ℝ) ^ 384) / (1 + τ₂ ^ 2) ^ 2 := by
    calc ‖A₂.bromwichWeight 1 τ₂‖ * poly768 τ₂
        ≤ (Real.exp A₂.cutoff / (1 + τ₂ ^ 2) ^ 500) * poly768 τ₂ :=
          mul_le_mul_of_nonneg_right hb2 (poly768_nonneg τ₂)
      _ = Real.exp A₂.cutoff * (poly768 τ₂ / (1 + τ₂ ^ 2) ^ 500) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ Real.exp A₂.cutoff * ((2 : ℝ) ^ 384 / (1 + τ₂ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hp2 (Real.exp_nonneg _)
      _ = (Real.exp A₂.cutoff * (2 : ℝ) ^ 384) / (1 + τ₂ ^ 2) ^ 2 :=
          (mul_div_assoc _ _ _).symm
  calc (‖A₁.bromwichWeight 1 τ₁‖ * ‖A₂.bromwichWeight 1 τ₂‖) *
        (poly768 τ₁ * poly768 τ₂)
      = (‖A₁.bromwichWeight 1 τ₁‖ * poly768 τ₁) *
          (‖A₂.bromwichWeight 1 τ₂‖ * poly768 τ₂) := mul_mul_mul_comm _ _ _ _
    _ ≤ ((Real.exp A₁.cutoff * (2 : ℝ) ^ 384) / (1 + τ₁ ^ 2) ^ 2) *
          ((Real.exp A₂.cutoff * (2 : ℝ) ^ 384) / (1 + τ₂ ^ 2) ^ 2) :=
        mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (poly768_nonneg τ₂)) (by positivity)
    _ = bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
        unfold bromwichDecayConst
        rw [div_mul_div_comm]
        congr 1
        have h2pow : (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 = (2 : ℝ) ^ 768 := by rw [← pow_add]
        rw [mul_mul_mul_comm, h2pow]

private noncomputable def atomRateScale {n : ℕ} (A : SmoothExpSimplexAtom n) : ℝ :=
  2 + ∑ j : Fin n, A.rate j

private lemma two_le_atomRateScale {n : ℕ} (A : SmoothExpSimplexAtom n) :
    2 ≤ atomRateScale A := by
  unfold atomRateScale
  have : 0 ≤ ∑ j : Fin n, A.rate j := Finset.sum_nonneg (fun j _ => A.rate_nonneg j)
  linarith

private lemma one_add_norm_freq_le {n : ℕ} (A : SmoothExpSimplexAtom n) (τ : ℝ) (i : Fin n) :
    1 + ‖A.freq 1 τ i‖ ≤ atomRateScale A * (1 + |τ|) ∧
      ‖A.freq 1 τ i‖ ≤ atomRateScale A + |τ| := by
  have hri : A.rate i ≤ ∑ j : Fin n, A.rate j :=
    Finset.single_le_sum (fun j _ => A.rate_nonneg j) (Finset.mem_univ i)
  have hri_nn : 0 ≤ A.rate i := A.rate_nonneg i
  have hscale : 2 + A.rate i ≤ atomRateScale A := by unfold atomRateScale; linarith
  have hfn : ‖A.freq 1 τ i‖ ≤ (A.rate i + 1) + |τ| := by
    dsimp [SmoothExpSimplexAtom.freq]
    have h := norm_add_le (((A.rate i + 1 : ℝ) : ℂ)) ((τ : ℂ) * I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hle1 : ‖A.freq 1 τ i‖ ≤ atomRateScale A + |τ| := by linarith
  refine ⟨?_, hle1⟩
  have hge2 : 2 ≤ atomRateScale A := two_le_atomRateScale A
  nlinarith [abs_nonneg τ]


private lemma norm_oneSitePrimeProd_crude_le (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (ins : SiteInsertion) {s t u v : ℂ}
    (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    ‖oneSitePrimeProd W N logR ins s t u v‖ ≤ (8 : ℝ) ^ (primeUniverse W N).card := by
  unfold oneSitePrimeProd
  rw [norm_finset_prod_complex]
  have hconst : (∏ _p ∈ primeUniverse W N, (8 : ℝ)) = (8 : ℝ) ^ (primeUniverse W N).card := by simp
  rw [← hconst]
  refine prod_le_prod_finset (primeUniverse W N) (fun _ _ => norm_nonneg _) (fun p hp => ?_)
  have hp2 : 2 ≤ p := (mem_primeUniverse.mp hp).2.1.two_le
  have hp1 : 1 ≤ p := by omega
  have hpm1_ge1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by omega
    exact_mod_cast this
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hX : ‖(p : ℂ) ^ (-s / (logR : ℂ))‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR hs
  have hY : ‖(p : ℂ) ^ (-t / (logR : ℂ))‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR ht
  have hU : ‖(p : ℂ) ^ (-u / (logR : ℂ))‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR hu
  have hV : ‖(p : ℂ) ^ (-v / (logR : ℂ))‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR hv
  have hW_bd : ‖siteProbePrimeWeight logR ins p u v‖ ≤ 3 := by
    cases ins with
    | none => simp [siteProbePrimeWeight]
    | one _ =>
      dsimp [siteProbePrimeWeight]; rw [norm_neg]; linarith
    | two _ _ =>
      dsimp [siteProbePrimeWeight]
      have h1 := norm_add_le (-((p : ℂ) ^ (-u / (logR : ℂ))) - ((p : ℂ) ^ (-v / (logR : ℂ))))
        (((p : ℂ) ^ (-u / (logR : ℂ))) * ((p : ℂ) ^ (-v / (logR : ℂ))))
      have h2 := norm_sub_le (-((p : ℂ) ^ (-u / (logR : ℂ)))) ((p : ℂ) ^ (-v / (logR : ℂ)))
      rw [norm_neg] at h2
      rw [norm_mul] at h1
      nlinarith [norm_nonneg ((p : ℂ) ^ (-u / (logR : ℂ))),
        norm_nonneg ((p : ℂ) ^ (-v / (logR : ℂ)))]
  dsimp [oneSitePrimeFactor]
  have ht1 := norm_add_le
    (1 + (((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ)))) / (((p - 1 : ℕ) : ℂ)))
    (((1 - (p : ℂ) ^ (-s / (logR : ℂ))) * (1 - (p : ℂ) ^ (-t / (logR : ℂ))) *
      siteProbePrimeWeight logR ins p u v) / (p : ℂ))
  have ht2 := norm_add_le (1 : ℂ)
    ((((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ)))) / (((p - 1 : ℕ) : ℂ)))
  rw [norm_one, norm_div, norm_mul, Complex.norm_natCast] at ht2
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast] at ht1
  have h1X : ‖(1 : ℂ) - (p : ℂ) ^ (-s / (logR : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h1Y : ‖(1 : ℂ) - (p : ℂ) ^ (-t / (logR : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hxy_div : (‖(p : ℂ) ^ (-s / (logR : ℂ))‖ * ‖(p : ℂ) ^ (-t / (logR : ℂ))‖) /
      ((p - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hpm1_ge1)]
    nlinarith [norm_nonneg ((p : ℂ) ^ (-s / (logR : ℂ))),
      norm_nonneg ((p : ℂ) ^ (-t / (logR : ℂ)))]
  have h3_div : (‖(1 : ℂ) - (p : ℂ) ^ (-s / (logR : ℂ))‖ *
      ‖(1 : ℂ) - (p : ℂ) ^ (-t / (logR : ℂ))‖ *
      ‖siteProbePrimeWeight logR ins p u v‖) / (p : ℝ) ≤ 6 := by
    rw [div_le_iff₀ (by linarith)]
    have hm1 : ‖(1 : ℂ) - (p : ℂ) ^ (-s / (logR : ℂ))‖ *
        ‖(1 : ℂ) - (p : ℂ) ^ (-t / (logR : ℂ))‖ ≤ 4 :=
      (mul_le_mul h1X h1Y (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hm2 : ‖(1 : ℂ) - (p : ℂ) ^ (-s / (logR : ℂ))‖ *
        ‖(1 : ℂ) - (p : ℂ) ^ (-t / (logR : ℂ))‖ *
        ‖siteProbePrimeWeight logR ins p u v‖ ≤ 12 := by
      calc _ ≤ 4 * 3 := mul_le_mul hm1 hW_bd (norm_nonneg _) (by norm_num)
        _ = 12 := by norm_num
    linarith
  linarith

private noncomputable def siteOneProdConst {n : ℕ} (A₁ : SmoothExpSimplexAtom n) : ℝ :=
  (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * (atomRateScale A₁) ^ 192

private lemma eight_le_siteOneProdConst {n : ℕ} (A₁ : SmoothExpSimplexAtom n) :
    8 ≤ siteOneProdConst A₁ := by
  unfold siteOneProdConst
  have h1 : (1 : ℝ) ≤ Real.exp 1100 := Real.one_le_exp (by norm_num)
  have h2 : (1 : ℝ) ≤ (5 : ℝ) ^ 192 := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (atomRateScale A₁) ^ 192 :=
    one_le_pow₀ (le_trans (by norm_num) (two_le_atomRateScale A₁))
  have h12 : (1 : ℝ) ≤ Real.exp 1100 * (5 : ℝ) ^ 192 := by nlinarith
  nlinarith

private noncomputable def sitePrimeLaplaceConst {n : ℕ} (cfg : Fin n → SiteInsertion)
    (A₁ : SmoothExpSimplexAtom n) : ℝ :=
  (8 + ∑ j : Fin n, sitePrimePolyConst (cfg j)) * (atomRateScale A₁) ^ 192

private lemma eight_le_sitePrimeLaplaceConst {n : ℕ} (cfg : Fin n → SiteInsertion)
    (A₁ : SmoothExpSimplexAtom n) :
    8 ≤ sitePrimeLaplaceConst cfg A₁ := by
  unfold sitePrimeLaplaceConst
  have hsum : 0 ≤ ∑ j : Fin n, sitePrimePolyConst (cfg j) :=
    Finset.sum_nonneg (fun j _ => le_trans (by norm_num) (eight_le_sitePrimePolyConst (cfg j)))
  have hpow : (1 : ℝ) ≤ (atomRateScale A₁) ^ 192 :=
    one_le_pow₀ (le_trans (by norm_num) (two_le_atomRateScale A₁))
  nlinarith

private noncomputable def siteContLaplaceConst {n : ℕ} (cfg : Fin n → SiteInsertion)
    (A₁ A₂ : SmoothExpSimplexAtom n) : ℝ :=
  (1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j)) * (atomRateScale A₁) ^ 3 * atomRateScale A₂

private lemma one_le_siteContLaplaceConst {n : ℕ} (cfg : Fin n → SiteInsertion)
    (A₁ A₂ : SmoothExpSimplexAtom n) :
    1 ≤ siteContLaplaceConst cfg A₁ A₂ := by
  unfold siteContLaplaceConst
  have hsum : 0 ≤ ∑ j : Fin n, siteLaplacePolyConst (cfg j) :=
    Finset.sum_nonneg (fun j _ => siteLaplacePolyConst_nonneg (cfg j))
  have h1 : (1 : ℝ) ≤ (atomRateScale A₁) ^ 3 :=
    one_le_pow₀ (le_trans (by norm_num) (two_le_atomRateScale A₁))
  have h2 : (1 : ℝ) ≤ atomRateScale A₂ := le_trans (by norm_num) (two_le_atomRateScale A₂)
  have h12 : (1 : ℝ) ≤ (1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j)) * (atomRateScale A₁) ^ 3 := by
    nlinarith
  nlinarith

private lemma prod_oneSitePrimeProd_div_uW_le {n W ω_max w₀ : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (hw₀ : 16 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 2 ≤ logR) (N : ℕ)
    (huW : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    (cfg : Fin n → SiteInsertion)
    (hactive : (Finset.univ.filter fun i : Fin n => cfg i ≠ SiteInsertion.none).card ≤ 4)
    (A₁ A₂ : SmoothExpSimplexAtom n) (τ₁ τ₂ : ℝ)
    {u v : Fin n → ℂ} (hu : ∀ i : Fin n, 1 ≤ (u i).re) (hv : ∀ i : Fin n, 1 ≤ (v i).re) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    (∏ i : Fin n, ‖oneSitePrimeProd W N logR (cfg i)
        (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖) / (u_W ^ n) ≤
      (siteOneProdConst A₁) ^ n * poly768 τ₁ := by
  classical
  intro u_W
  have hC_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have huW_pos : 0 < u_W := by dsimp [u_W]; linarith
  have hdiv_prod :
      (∏ i : Fin n, ‖oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖) / (u_W ^ n) =
        ∏ i : Fin n, (‖oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖ / u_W) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv_prod]
  have hpt : ∀ i : Fin n,
      ‖oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖ / u_W ≤
        siteOneProdConst A₁ * (if cfg i = SiteInsertion.none then (1 : ℝ) else poly192 |τ₁|) := by
    intro i
    have hs1 : 1 ≤ (A₁.freq 1 τ₁ i).re := A₁.le_freq_re 1 τ₁ i
    have ht1 : 1 ≤ (A₂.freq 1 τ₂ i).re := A₂.le_freq_re 1 τ₂ i
    by_cases hnone : cfg i = SiteInsertion.none
    · rw [ite_eq_left hnone, mul_one, hnone,
        oneSitePrimeProd_none_eq W N (by linarith) _ _ _ _,
        div_le_iff₀ huW_pos]
      have htot := norm_totientEulerProd_le (logR := logR)
        (w := A₁.freq 1 τ₁ i + A₂.freq 1 τ₂ i) hW1 hω (by linarith) N (by linarith)
        (by simp [add_re]; linarith)
      have h8 := eight_le_siteOneProdConst A₁
      nlinarith
    · rw [ite_eq_right hnone, div_le_iff₀ huW_pos]
      have hbd := norm_oneSitePrimeProd_le hW1 hω hw₀ hW_wheel hlogR N (by linarith)
        (cfg i) hs1 ht1 (hu i) (hv i)
      have hfreq := (one_add_norm_freq_le A₁ τ₁ i).1
      have hpow : (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192 ≤
          (atomRateScale A₁) ^ 192 * poly192 |τ₁| := by
        calc (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192
            ≤ (atomRateScale A₁ * (1 + |τ₁|)) ^ 192 :=
              pow_le_pow_left₀ (by positivity) hfreq 192
          _ = (atomRateScale A₁) ^ 192 * poly192 |τ₁| := by unfold poly192; exact mul_pow _ _ 192
      refine hbd.trans ?_
      have hm := mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * u_W)
      refine hm.trans_eq ?_
      unfold siteOneProdConst
      ring
  calc (∏ i : Fin n, (‖oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖ / u_W))
      ≤ ∏ i : Fin n, (siteOneProdConst A₁ *
          (if cfg i = SiteInsertion.none then (1 : ℝ) else poly192 |τ₁|)) :=
        prod_le_prod_finset Finset.univ (fun _ _ => by positivity) (fun i _ => hpt i)
    _ = (siteOneProdConst A₁) ^ n *
          ∏ i : Fin n, (if cfg i = SiteInsertion.none then (1 : ℝ) else poly192 |τ₁|) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (siteOneProdConst A₁) ^ n * ((poly192 |τ₁|) ^ 4) := by
        refine mul_le_mul_of_nonneg_left
          (prod_ite_none_le_pow4 cfg hactive (one_le_poly192 (abs_nonneg τ₁))) ?_
        exact pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
    _ = (siteOneProdConst A₁) ^ n * poly768 τ₁ := by rw [poly192_pow4_eq_poly768]

private lemma prod_siteInsertionPrimeLaplace_div_uW_le {n W ω_max w₀ : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (hw₀ : 16 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 2 ≤ logR) (N : ℕ)
    (huW : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    (cfg : Fin n → SiteInsertion)
    (hactive : (Finset.univ.filter fun i : Fin n => cfg i ≠ SiteInsertion.none).card ≤ 4)
    (A₁ A₂ : SmoothExpSimplexAtom n) (τ₁ τ₂ : ℝ) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    ‖∏ i : Fin n, (siteInsertionPrimeLaplace W N logR (cfg i)
        (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))‖ ≤
      (sitePrimeLaplaceConst cfg A₁) ^ n * poly768 τ₁ := by
  classical
  intro u_W
  rw [norm_finset_prod_complex]
  have hpt : ∀ i : Fin n,
      ‖siteInsertionPrimeLaplace W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ)‖ ≤
        sitePrimeLaplaceConst cfg A₁ *
          (if cfg i = SiteInsertion.none then (1 : ℝ) else poly192 |τ₁|) := by
    intro i
    have hs1 : 1 ≤ (A₁.freq 1 τ₁ i).re := A₁.le_freq_re 1 τ₁ i
    have ht1 : 1 ≤ (A₂.freq 1 τ₂ i).re := A₂.le_freq_re 1 τ₂ i
    by_cases hnone : cfg i = SiteInsertion.none
    · rw [ite_eq_left hnone, mul_one, hnone]
      exact (norm_siteInsertionPrimeLaplace_none_div_uW_le hW1 hω (by linarith) N huW hs1 ht1).trans
        (eight_le_sitePrimeLaplaceConst cfg A₁)
    · rw [ite_eq_right hnone]
      have hbd := norm_siteInsertionPrimeLaplace_div_uW_le hW1 hω hw₀ hW_wheel hlogR N huW
        (cfg i) hs1 ht1
      have hfreq := (one_add_norm_freq_le A₁ τ₁ i).1
      have hpow : (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192 ≤
          (atomRateScale A₁) ^ 192 * poly192 |τ₁| := by
        calc (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192
            ≤ (atomRateScale A₁ * (1 + |τ₁|)) ^ 192 :=
              pow_le_pow_left₀ (by positivity) hfreq 192
          _ = (atomRateScale A₁) ^ 192 * poly192 |τ₁| := by unfold poly192; exact mul_pow _ _ 192
      have hsum_ge : sitePrimePolyConst (cfg i) ≤
          8 + ∑ j : Fin n, sitePrimePolyConst (cfg j) := by
        have h1 : sitePrimePolyConst (cfg i) ≤ ∑ j : Fin n, sitePrimePolyConst (cfg j) :=
          Finset.single_le_sum
            (fun j _ => le_trans (by norm_num) (eight_le_sitePrimePolyConst (cfg j)))
            (Finset.mem_univ i)
        linarith
      refine hbd.trans ?_
      calc sitePrimePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192
          ≤ (8 + ∑ j : Fin n, sitePrimePolyConst (cfg j)) *
              ((atomRateScale A₁) ^ 192 * poly192 |τ₁|) :=
            mul_le_mul hsum_ge hpow (by positivity) (by
              have : 0 ≤ sitePrimePolyConst (cfg i) :=
                le_trans (by norm_num) (eight_le_sitePrimePolyConst (cfg i))
              linarith)
        _ = sitePrimeLaplaceConst cfg A₁ * poly192 |τ₁| := by
            unfold sitePrimeLaplaceConst; ring
  calc (∏ i : Fin n, ‖siteInsertionPrimeLaplace W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ)‖)
      ≤ ∏ i : Fin n, (sitePrimeLaplaceConst cfg A₁ *
          (if cfg i = SiteInsertion.none then (1 : ℝ) else poly192 |τ₁|)) :=
        prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => hpt i)
    _ = (sitePrimeLaplaceConst cfg A₁) ^ n *
          ∏ i : Fin n, (if cfg i = SiteInsertion.none then (1 : ℝ) else poly192 |τ₁|) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (sitePrimeLaplaceConst cfg A₁) ^ n * ((poly192 |τ₁|) ^ 4) := by
        refine mul_le_mul_of_nonneg_left
          (prod_ite_none_le_pow4 cfg hactive (one_le_poly192 (abs_nonneg τ₁))) ?_
        exact pow_nonneg (le_trans (by norm_num) (eight_le_sitePrimeLaplaceConst cfg A₁)) n
    _ = (sitePrimeLaplaceConst cfg A₁) ^ n * poly768 τ₁ := by rw [poly192_pow4_eq_poly768]

private lemma prod_siteInsertionLaplace_le {n : ℕ} (cfg : Fin n → SiteInsertion)
    (hactive : (Finset.univ.filter fun i : Fin n => cfg i ≠ SiteInsertion.none).card ≤ 4)
    (A₁ A₂ : SmoothExpSimplexAtom n) (τ₁ τ₂ : ℝ) :
    ‖∏ i : Fin n, siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i)‖ ≤
      (siteContLaplaceConst cfg A₁ A₂) ^ n * (poly768 τ₁ * poly768 τ₂) := by
  classical
  rw [norm_finset_prod_complex]
  have hpt : ∀ i : Fin n,
      ‖siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i)‖ ≤
        siteContLaplaceConst cfg A₁ A₂ *
          (if cfg i = SiteInsertion.none then (1 : ℝ) else (1 + |τ₁|) ^ 3 * (1 + |τ₂|)) := by
    intro i
    have hs1 : 1 ≤ (A₁.freq 1 τ₁ i).re := A₁.le_freq_re 1 τ₁ i
    have ht1 : 1 ≤ (A₂.freq 1 τ₂ i).re := A₂.le_freq_re 1 τ₂ i
    by_cases hnone : cfg i = SiteInsertion.none
    · rw [ite_eq_left hnone, mul_one, hnone]
      dsimp [siteInsertionLaplace]
      have hst : 2 ≤ ‖A₁.freq 1 τ₁ i + A₂.freq 1 τ₂ i‖ :=
        (norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)).1
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) / ‖A₁.freq 1 τ₁ i + A₂.freq 1 τ₂ i‖ ≤ 1 :=
        (one_div_le_one_div_of_le (by norm_num) hst).trans (by norm_num)
      exact h1.trans (one_le_siteContLaplaceConst cfg A₁ A₂)
    · rw [ite_eq_right hnone]
      have hbd := norm_siteInsertionLaplace_le (cfg i) hs1 ht1
      have hf1 := (one_add_norm_freq_le A₁ τ₁ i).1
      have hf2 := (one_add_norm_freq_le A₂ τ₂ i).1
      have hpow1 : (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3 ≤ (atomRateScale A₁) ^ 3 * (1 + |τ₁|) ^ 3 := by
        calc (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3
            ≤ (atomRateScale A₁ * (1 + |τ₁|)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hf1 3
          _ = (atomRateScale A₁) ^ 3 * (1 + |τ₁|) ^ 3 := mul_pow _ _ 3
      have hsum_ge : siteLaplacePolyConst (cfg i) ≤
          1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j) := by
        have h1 : siteLaplacePolyConst (cfg i) ≤ ∑ j : Fin n, siteLaplacePolyConst (cfg j) :=
          Finset.single_le_sum (fun j _ => siteLaplacePolyConst_nonneg (cfg j))
            (Finset.mem_univ i)
        linarith
      refine hbd.trans ?_
      have hm1 : siteLaplacePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3 ≤
          (1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j)) *
            ((atomRateScale A₁) ^ 3 * (1 + |τ₁|) ^ 3) :=
        mul_le_mul hsum_ge hpow1 (by positivity) (by
          have := siteLaplacePolyConst_nonneg (cfg i); linarith)
      calc siteLaplacePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3 * (1 + ‖A₂.freq 1 τ₂ i‖)
          ≤ ((1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j)) *
              ((atomRateScale A₁) ^ 3 * (1 + |τ₁|) ^ 3)) *
              (atomRateScale A₂ * (1 + |τ₂|)) :=
            mul_le_mul hm1 hf2 (by positivity) (by
              have := one_le_siteContLaplaceConst cfg A₁ A₂
              have hsc1 : 0 ≤ (atomRateScale A₁) ^ 3 :=
                pow_nonneg (le_trans (by norm_num) (two_le_atomRateScale A₁)) 3
              have hsu : 0 ≤ 1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j) := by
                have := siteLaplacePolyConst_nonneg (cfg i); linarith
              positivity)
        _ = siteContLaplaceConst cfg A₁ A₂ * ((1 + |τ₁|) ^ 3 * (1 + |τ₂|)) := by
            unfold siteContLaplaceConst; ring
  have hX1 : 1 ≤ (1 + |τ₁|) ^ 3 * (1 + |τ₂|) := by
    have h1 : (1 : ℝ) ≤ (1 + |τ₁|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg τ₁])
    have h2 : (1 : ℝ) ≤ 1 + |τ₂| := by linarith [abs_nonneg τ₂]
    nlinarith
  have hpow_le : ((1 + |τ₁|) ^ 3 * (1 + |τ₂|)) ^ 4 ≤
      poly768 τ₁ * poly768 τ₂ := by
    unfold poly768
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul
      (pow_le_pow_right₀ (by linarith [abs_nonneg τ₁]) (by omega))
      (pow_le_pow_right₀ (by linarith [abs_nonneg τ₂]) (by omega))
      (by positivity) (by positivity)
  calc (∏ i : Fin n, ‖siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i)‖)
      ≤ ∏ i : Fin n, (siteContLaplaceConst cfg A₁ A₂ *
          (if cfg i = SiteInsertion.none then (1 : ℝ) else (1 + |τ₁|) ^ 3 * (1 + |τ₂|))) :=
        prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => hpt i)
    _ = (siteContLaplaceConst cfg A₁ A₂) ^ n *
          ∏ i : Fin n, (if cfg i = SiteInsertion.none then (1 : ℝ) else (1 + |τ₁|) ^ 3 * (1 + |τ₂|)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (siteContLaplaceConst cfg A₁ A₂) ^ n * (((1 + |τ₁|) ^ 3 * (1 + |τ₂|)) ^ 4) :=
        mul_le_mul_of_nonneg_left (prod_ite_none_le_pow4 cfg hactive hX1)
          (pow_nonneg (le_trans zero_le_one (one_le_siteContLaplaceConst cfg A₁ A₂)) n)
    _ ≤ (siteContLaplaceConst cfg A₁ A₂) ^ n * (poly768 τ₁ * poly768 τ₂) :=
        mul_le_mul_of_nonneg_left hpow_le
          (pow_nonneg (le_trans zero_le_one (one_le_siteContLaplaceConst cfg A₁ A₂)) n)

private lemma decouple_box_tail_algebra {C_dec w : ℝ} (hC : 0 ≤ C_dec) (hw : 0 < w) :
    (1 / (2 * Real.pi)) ^ 2 *
      (Real.pi ^ 2 * ((C_dec / w) * (1 + (1 : ℝ) ^ 2) ^ 2 + (C_dec / w) / (1 + (1 : ℝ) ^ 2))) ≤
      2 * C_dec / w := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hw_ne : w ≠ 0 := hw.ne'
  have heq : (1 / (2 * Real.pi)) ^ 2 *
      (Real.pi ^ 2 * ((C_dec / w) * (1 + (1 : ℝ) ^ 2) ^ 2 + (C_dec / w) / (1 + (1 : ℝ) ^ 2))) =
      (9 / 8) * (C_dec / w) := by
    field_simp [hpi, hw_ne]; ring
  rw [heq]
  have hc_nn : 0 ≤ C_dec / w := div_nonneg hC hw.le
  linarith [show 2 * C_dec / w = 2 * (C_dec / w) by ring]

set_option maxHeartbeats 800000 in
/-- **Uniform Multi-Site Joint Euler-Bromwich Asymptotic Theorem**:
For any `n`-site probe configuration `cfg : Fin n → SiteInsertion` with at most `4` active sites
(`cfg i ≠ SiteInsertion.none`) and any two smooth exponential-simplex atoms `A₁, A₂` (`order ≥ 1000`),
the normalized `n`-site joint prime Euler-Bromwich contour integral converges to the continuum
analytic pairing `multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)`,
uniformly across all wheel moduli `W` with `ω(W) ≤ ω_max` and `q ≤ w₀ ⟹ q ∣ W`. -/
theorem multiSite_euler_bromwich_approx
    (n ω_max : ℕ) (cfg : Fin n → SiteInsertion)
    (hactive : (Finset.univ.filter fun i : Fin n => cfg i ≠ SiteInsertion.none).card ≤ 4)
    (A₁ A₂ : SmoothExpSimplexAtom n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w₀_min J_min : ℕ) (R_min uW_min : ℝ),
      max 16 (12000 * (n + 1) ^ 2) ≤ w₀_min ∧ 1 ≤ J_min ∧ 2 ≤ R_min ∧
      totientLogErrConst ω_max 0 + 1 ≤ uW_min ∧
      ∀ {W w₀ N : ℕ} {logR : ℝ},
        1 ≤ W → W.primeFactors.card ≤ ω_max →
        w₀_min ≤ w₀ → (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W) →
        R_min ≤ logR → Real.exp ((J_min : ℝ) * logR) ≤ (N : ℝ) →
        uW_min ≤ ((W.totient : ℝ) / (W : ℝ)) * logR →
        let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
        ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 *
            ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
              (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
                (multiSiteFreqApply n cfg (fun u v =>
                  jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) /
                  ((u_W : ℂ) ^ n))) -
          (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))‖ ≤
          ε := by
  classical
  -- Step A: Quantitative constants independent of (W, w₀, N, logR)
  have hdec_const_pos : 0 < bromwichDecayConst A₁ A₂ := bromwichDecayConst_pos A₁ A₂
  let W_L1 : ℝ := ∏ i : Fin n, siteFreqL1Weight (cfg i)
  have hWL1_nn : 0 ≤ W_L1 := Finset.prod_nonneg (fun i _ => siteFreqL1Weight_nonneg (cfg i))
  let C_dec : ℝ :=
    1 + bromwichDecayConst A₁ A₂ * (12000 * ((n : ℝ) + 1) ^ 2) *
      (siteOneProdConst A₁) ^ n * W_L1
  have hCdec_pos : 0 < C_dec := by
    have : 0 ≤ bromwichDecayConst A₁ A₂ * (12000 * ((n : ℝ) + 1) ^ 2) *
        (siteOneProdConst A₁) ^ n * W_L1 := by
      have h1 : 0 ≤ (siteOneProdConst A₁) ^ n :=
        pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
      positivity
    dsimp [C_dec]; linarith
  let M_fprod : ℝ := bromwichDecayConst A₁ A₂ * (sitePrimeLaplaceConst cfg A₁) ^ n
  have hMfprod_pos : 0 < M_fprod := by
    have : 0 < (sitePrimeLaplaceConst cfg A₁) ^ n :=
      pow_pos (lt_of_lt_of_le (by norm_num) (eight_le_sitePrimeLaplaceConst cfg A₁)) n
    dsimp [M_fprod]; positivity
  let M_fcont : ℝ := bromwichDecayConst A₁ A₂ * (siteContLaplaceConst cfg A₁ A₂) ^ n
  have hMfcont_pos : 0 < M_fcont := by
    have : 0 < (siteContLaplaceConst cfg A₁ A₂) ^ n :=
      pow_pos (lt_of_lt_of_le zero_lt_one (one_le_siteContLaplaceConst cfg A₁ A₂)) n
    dsimp [M_fcont]; positivity
  let M_tail2 : ℝ := M_fprod + M_fcont
  have hMtail2_pos : 0 < M_tail2 := add_pos hMfprod_pos hMfcont_pos
  -- Step 2 box/tail cutoff for ε / 2
  have hε2 : 0 < ε / 2 := half_pos hε
  let T₁ : ℝ := 1 + M_tail2 / (ε / 2)
  have hT1_ge1 : 1 ≤ T₁ := (tail_cutoff_bound hMtail2_pos hε2).1
  have htail2_small : (1 / 4) * (M_tail2 / (1 + T₁ ^ 2)) ≤ (ε / 2) / 2 := by
    have hm : M_tail2 / (1 + T₁ ^ 2) ≤ ε / 2 := (tail_cutoff_bound hMtail2_pos hε2).2
    linarith
  let C_bw_box : ℝ := Real.exp A₁.cutoff * Real.exp A₂.cutoff
  have hCbw_pos : 0 < C_bw_box := by dsimp [C_bw_box]; positivity
  let δ_box2 : ℝ := (ε / 2) / (C_bw_box * (1 + T₁ ^ 2) ^ 2)
  have hδ_box2_pos : 0 < δ_box2 := by dsimp [δ_box2]; positivity
  let B_freq : ℝ := atomRateScale A₁ + atomRateScale A₂ + T₁ + 2
  have hB_ge2 : 2 ≤ B_freq := by
    have h1 := two_le_atomRateScale A₁
    have h2 := two_le_atomRateScale A₂
    dsimp [B_freq]; linarith
  -- Per-site uniform bound on `|τ₁| ≤ T₁, |τ₂| ≤ T₁`
  let M_site : ℝ :=
    max (sitePrimeLaplaceConst cfg A₁ * poly192 T₁)
      (siteContLaplaceConst cfg A₁ A₂ * ((1 + T₁) ^ 3 * (1 + T₁)))
  have hMsite_ge1 : 1 ≤ M_site := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 := one_le_siteContLaplaceConst cfg A₁ A₂
    have h2 : (1 : ℝ) ≤ (1 + T₁) ^ 3 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ 1 + T₁ := by linarith
    have h23 : (1 : ℝ) ≤ (1 + T₁) ^ 3 * (1 + T₁) := by nlinarith
    nlinarith
  let ε₁ : ℝ := δ_box2 / (((n : ℝ) + 1) * M_site ^ (n + 1))
  have hε₁_pos : 0 < ε₁ := by
    have : 0 < ((n : ℝ) + 1) * M_site ^ (n + 1) :=
      mul_pos (by positivity) (pow_pos (lt_of_lt_of_le zero_lt_one hMsite_ge1) (n + 1))
    dsimp [ε₁]; exact div_pos hδ_box2_pos this
  -- Choose 1-site thresholds across all `i : Fin n`
  have hsite_ex : ∀ i : Fin n,
      ∃ (w_i J_i : ℕ) (R_i u_i : ℝ),
        16 ≤ w_i ∧ 1 ≤ J_i ∧ 2 ≤ R_i ∧
        totientLogErrConst ω_max 0 + 1 ≤ u_i ∧
        ∀ {W w₀ N : ℕ} {logR : ℝ},
          1 ≤ W → W.primeFactors.card ≤ ω_max →
          w_i ≤ w₀ → (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W) →
          R_i ≤ logR → Real.exp ((J_i : ℝ) * logR) ≤ (N : ℝ) →
          u_i ≤ ((W.totient : ℝ) / (W : ℝ)) * logR →
          ∀ {s t : ℂ},
            1 ≤ s.re → 1 ≤ t.re → ‖s‖ ≤ B_freq → ‖t‖ ≤ B_freq →
            let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
            ‖siteInsertionPrimeLaplace W N logR (cfg i) s t / (u_W : ℂ) -
              siteInsertionLaplace (cfg i) s t‖ ≤ ε₁ :=
    fun i => siteInsertionPrimeLaplace_div_uW_approx (cfg i) ω_max hB_ge2 hε₁_pos
  choose w_site J_site R_site u_site hw_site hJ_site hR_site hu_site h_site_approx using hsite_ex
  let w₀_dec : ℕ := ⌈2 * C_dec / (ε / 2)⌉₊ + 1
  let w₀_min : ℕ := max (max 16 (12000 * (n + 1) ^ 2)) (w₀_dec + ∑ i : Fin n, w_site i)
  let J_min : ℕ := 1 + ∑ i : Fin n, J_site i
  let R_min : ℝ := 2 + ∑ i : Fin n, R_site i
  have hCtot_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx (W := 1) (ω_max := ω_max) le_rfl (by simp) 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  let uW_min : ℝ := (totientLogErrConst ω_max 0 + 1) + ∑ i : Fin n, u_site i
  have hw₀_base : max 16 (12000 * (n + 1) ^ 2) ≤ w₀_min := le_max_left _ _
  have hJ_ge1 : 1 ≤ J_min := by dsimp [J_min]; omega
  have hR_ge2 : 2 ≤ R_min := by
    have : 0 ≤ ∑ i : Fin n, R_site i :=
      Finset.sum_nonneg (fun i _ => le_trans (by norm_num) (hR_site i))
    dsimp [R_min]; linarith
  have huW_ge_base : totientLogErrConst ω_max 0 + 1 ≤ uW_min := by
    have : 0 ≤ ∑ i : Fin n, u_site i :=
      Finset.sum_nonneg (fun i _ => le_trans (by linarith) (hu_site i))
    dsimp [uW_min]; linarith
  refine ⟨w₀_min, J_min, R_min, uW_min, hw₀_base, hJ_ge1, hR_ge2, huW_ge_base, ?_⟩
  intro W w₀ N logR hW1 hω hw₀ hW_wheel hlogR hNJ huW u_W
  have hw₀16 : 16 ≤ w₀ := le_trans (le_trans (le_max_left 16 _) hw₀_base) hw₀
  have hw₀_12k : 12000 * (n + 1) ^ 2 ≤ w₀ :=
    le_trans (le_trans (le_max_right 16 _) hw₀_base) hw₀
  have hlogR2 : 2 ≤ logR := le_trans hR_ge2 hlogR
  have hlogR_pos : 0 < logR := by linarith
  have huW_base : totientLogErrConst ω_max 0 + 1 ≤ u_W := le_trans huW_ge_base huW
  have huW_pos : 0 < u_W := by linarith
  have huWC_ne : (u_W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huW_pos.ne'
  have huWC_pow_ne : ((u_W : ℂ) ^ n) ≠ 0 := pow_ne_zero n huWC_ne
  -- Define the three 2D contour integrands
  let f_joint : ℝ → ℝ → ℂ := fun τ₁ τ₂ =>
    (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
      (multiSiteFreqApply n cfg (fun u v =>
        jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) / ((u_W : ℂ) ^ n))
  let f_prod : ℝ → ℝ → ℂ := fun τ₁ τ₂ =>
    (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
      ∏ i : Fin n,
        (siteInsertionPrimeLaplace W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))
  let f_cont : ℝ → ℝ → ℂ := fun τ₁ τ₂ =>
    (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
      ∏ i : Fin n,
        siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i)
  -- Continuity of `f_joint` and `f_prod` on `ℝ × ℝ` via crude finite-product uniform bound
  let M_crude1 : ℝ := ((8 : ℝ) ^ (primeUniverse W N).card) ^ n
  let M_crudeJ : ℝ := 2 * M_crude1
  have hfreq1_cont : ∀ i : Fin n, Continuous (fun τ : ℝ => A₁.freq 1 τ i) := fun i => by
    dsimp [SmoothExpSimplexAtom.freq]; fun_prop
  have hfreq2_cont : ∀ i : Fin n, Continuous (fun τ : ℝ => A₂.freq 1 τ i) := fun i => by
    dsimp [SmoothExpSimplexAtom.freq]; fun_prop
  have hΨJ_cont : Continuous (fun q : (ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ) =>
      jointPrimeProd n W N logR cfg
        (A₁.freq 1 q.1.1) (A₂.freq 1 q.1.2) q.2.1 q.2.2) :=
    continuous_jointPrimeProd_param n W N hlogR_pos cfg
      (fun i => (hfreq1_cont i).comp (continuous_fst.comp continuous_fst))
      (fun i => (hfreq2_cont i).comp (continuous_snd.comp continuous_fst))
      (fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd))
      (fun i => (continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hΨP_cont : Continuous (fun q : (ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ) =>
      ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
        (A₁.freq 1 q.1.1 i) (A₂.freq 1 q.1.2 i) (q.2.1 i) (q.2.2 i)) :=
    continuous_finsetProd _ (fun i _ =>
      continuous_oneSitePrimeProd_param W N hlogR_pos (cfg i)
        ((hfreq1_cont i).comp (continuous_fst.comp continuous_fst))
        ((hfreq2_cont i).comp (continuous_snd.comp continuous_fst))
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  have hΨP_crude : ∀ (p : ℝ × ℝ) (u v : Fin n → ℂ),
      (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
      ‖∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i)‖ ≤ M_crude1 := by
    intro p u v huv
    rw [norm_finset_prod_complex]
    have hconst : (∏ _i : Fin n, (8 : ℝ) ^ (primeUniverse W N).card) = M_crude1 := by
      simp [M_crude1]
    rw [← hconst]
    refine prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    exact norm_oneSitePrimeProd_crude_le W N hlogR_pos (cfg i)
      (le_trans zero_le_one (A₁.le_freq_re 1 p.1 i))
      (le_trans zero_le_one (A₂.le_freq_re 1 p.2 i))
      (by linarith [(huv i).1]) (by linarith [(huv i).2])
  have hΨJ_crude : ∀ (p : ℝ × ℝ) (u v : Fin n → ℂ),
      (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
      ‖jointPrimeProd n W N logR cfg
          (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v‖ ≤ M_crudeJ := by
    intro p u v huv
    have hsub := norm_jointPrimeProd_sub_prod_oneSite_le (N := N) hw₀_12k hW_wheel hlogR_pos cfg
      (fun i => A₁.le_freq_re 1 p.1 i) (fun i => A₂.le_freq_re 1 p.2 i)
      (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
    have hratio : (12000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) ≤ 1 := by
      have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hw₀16)
      rw [div_le_iff₀ hw_pos, one_mul]
      exact_mod_cast hw₀_12k
    have hp_bd := hΨP_crude p u v huv
    rw [← norm_finset_prod_complex] at hsub
    have hsub' : ‖jointPrimeProd n W N logR cfg (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v -
        ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i)‖ ≤ M_crude1 :=
      hsub.trans ((mul_le_mul hratio hp_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have htri := norm_add_le
      (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
        (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i))
      (jointPrimeProd n W N logR cfg (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v -
        ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i))
    rw [add_sub_cancel] at htri
    dsimp [M_crudeJ]
    linarith
  have hbw_cont : Continuous (fun p : ℝ × ℝ =>
      A₁.bromwichWeight 1 p.1 * A₂.bromwichWeight 1 p.2) :=
    ((A₁.continuous_bromwichWeight zero_lt_one).comp continuous_fst).mul
      ((A₂.continuous_bromwichWeight zero_lt_one).comp continuous_snd)
  have hf_joint_cont : Continuous (fun p : ℝ × ℝ => f_joint p.1 p.2) := by
    dsimp [f_joint]
    have hm_cont := (continuous_and_norm_multiSiteFreqApply_param n (α := ℝ × ℝ) cfg
      (M := M_crudeJ) (by dsimp [M_crudeJ, M_crude1]; positivity) hΨJ_cont hΨJ_crude).1
    exact hbw_cont.mul (hm_cont.div_const _)
  have hprod_eq_multi : ∀ τ₁ τ₂ : ℝ,
      (∏ i : Fin n,
        (siteInsertionPrimeLaplace W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))) =
      multiSiteFreqApply n cfg (fun u v =>
        ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)) / ((u_W : ℂ) ^ n) := by
    intro τ₁ τ₂
    rw [multiSiteFreqApply_prod, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rfl
  have hf_prod_cont : Continuous (fun p : ℝ × ℝ => f_prod p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => f_prod p.1 p.2) =
        (fun p : ℝ × ℝ => (A₁.bromwichWeight 1 p.1 * A₂.bromwichWeight 1 p.2) *
          (multiSiteFreqApply n cfg (fun u v =>
            ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
              (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i)) / ((u_W : ℂ) ^ n))) := by
      ext p; dsimp [f_prod]; rw [hprod_eq_multi]
    rw [heq]
    have hm_cont := (continuous_and_norm_multiSiteFreqApply_param n (α := ℝ × ℝ) cfg
      (M := M_crude1) (by dsimp [M_crude1]; positivity) hΨP_cont hΨP_crude).1
    exact hbw_cont.mul (hm_cont.div_const _)
  -- Global quantitative bounds on `f_prod`, `f_cont`, `f_joint - f_prod`, and `f_joint`
  have hpoly2_ge1 : ∀ τ₂ : ℝ, (1 : ℝ) ≤ poly768 τ₂ := one_le_poly768
  have hf_prod_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_prod τ₁ τ₂‖ ≤ M_fprod / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    dsimp [f_prod]
    rw [norm_mul]
    have hp := prod_siteInsertionPrimeLaplace_div_uW_le hW1 hω hw₀16 hW_wheel hlogR2 N
      huW_base cfg hactive A₁ A₂ τ₁ τ₂
    have hp' : ‖∏ i : Fin n, (siteInsertionPrimeLaplace W N logR (cfg i)
        (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))‖ ≤
        (sitePrimeLaplaceConst cfg A₁) ^ n * (poly768 τ₁ * poly768 τ₂) := by
      refine hp.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hpoly2_ge1 τ₂)
        (mul_nonneg (pow_nonneg (le_trans (by norm_num) (eight_le_sitePrimeLaplaceConst cfg A₁)) n) (poly768_nonneg τ₁))
      linarith [show (sitePrimeLaplaceConst cfg A₁) ^ n * poly768 τ₁ * poly768 τ₂ =
        (sitePrimeLaplaceConst cfg A₁) ^ n * (poly768 τ₁ * poly768 τ₂) by ring]
    have hbw := bromwich_weight_mul_poly768_le A₁ A₂ τ₁ τ₂
    calc ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * _
        ≤ ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
            ((sitePrimeLaplaceConst cfg A₁) ^ n * (poly768 τ₁ * poly768 τ₂)) :=
          mul_le_mul_of_nonneg_left hp' (norm_nonneg _)
      _ = (sitePrimeLaplaceConst cfg A₁) ^ n *
            (‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
              (poly768 τ₁ * poly768 τ₂)) := by ring
      _ ≤ (sitePrimeLaplaceConst cfg A₁) ^ n *
            (bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbw
            (pow_nonneg (le_trans (by norm_num) (eight_le_sitePrimeLaplaceConst cfg A₁)) n)
      _ = M_fprod / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
          dsimp [M_fprod]; ring
  have hf_cont_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_cont τ₁ τ₂‖ ≤ M_fcont / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    dsimp [f_cont]
    rw [norm_mul]
    have hp := prod_siteInsertionLaplace_le cfg hactive A₁ A₂ τ₁ τ₂
    have hbw := bromwich_weight_mul_poly768_le A₁ A₂ τ₁ τ₂
    calc ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * _
        ≤ ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
            ((siteContLaplaceConst cfg A₁ A₂) ^ n * (poly768 τ₁ * poly768 τ₂)) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (siteContLaplaceConst cfg A₁ A₂) ^ n *
            (‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
              (poly768 τ₁ * poly768 τ₂)) := by ring
      _ ≤ (siteContLaplaceConst cfg A₁ A₂) ^ n *
            (bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbw
            (pow_nonneg (le_trans zero_le_one (one_le_siteContLaplaceConst cfg A₁ A₂)) n)
      _ = M_fcont / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
          dsimp [M_fcont]; ring
  have hf_dec_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_joint τ₁ τ₂ - f_prod τ₁ τ₂‖ ≤
        (C_dec / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hw₀16)
    have hfb_J : IsFreqBounded n (fun u v =>
        jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) :=
      ⟨continuous_jointPrimeProd_param n W N hlogR_pos cfg
          (fun _ => continuous_const) (fun _ => continuous_const)
          (fun i => (continuous_apply i).comp continuous_fst)
          (fun i => (continuous_apply i).comp continuous_snd),
        M_crudeJ, by dsimp [M_crudeJ, M_crude1]; positivity,
        fun u v huv => hΨJ_crude (τ₁, τ₂) u v huv⟩
    have hfb_P : IsFreqBounded n (fun u v =>
        ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)) :=
      ⟨continuous_finsetProd _ (fun i _ =>
          continuous_oneSitePrimeProd_param W N hlogR_pos (cfg i)
            continuous_const continuous_const
            ((continuous_apply i).comp continuous_fst)
            ((continuous_apply i).comp continuous_snd)),
        M_crude1, by dsimp [M_crude1]; positivity,
        fun u v huv => hΨP_crude (τ₁, τ₂) u v huv⟩
    have hdiff_eq : f_joint τ₁ τ₂ - f_prod τ₁ τ₂ =
        (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
          (multiSiteFreqApply n cfg (fun u v =>
            jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
              ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
                (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)) / ((u_W : ℂ) ^ n)) := by
      have hsub_m := multiSiteFreqApply_sub cfg hfb_J hfb_P
      dsimp only [f_joint, f_prod]
      rw [hprod_eq_multi, ← mul_sub, ← sub_div, ← hsub_m]
    rw [hdiff_eq, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
    let M_pt : ℝ := ((12000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) *
      ((siteOneProdConst A₁) ^ n * poly768 τ₁ * (u_W ^ n))
    have hMpt_nn : 0 ≤ M_pt := by
      have : 0 ≤ (siteOneProdConst A₁) ^ n :=
        pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
      have : 0 ≤ poly768 τ₁ := poly768_nonneg τ₁
      dsimp [M_pt]; positivity
    have hsub_cont : Continuous (fun q : (Fin n → ℂ) × (Fin n → ℂ) =>
        jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) q.1 q.2 -
          ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
            (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (q.1 i) (q.2 i)) :=
      hfb_J.1.sub hfb_P.1
    have hsub_pt : ∀ u v : Fin n → ℂ, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
        ‖jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
          ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
            (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖ ≤ M_pt := by
      intro u v huv
      have h1 := norm_jointPrimeProd_sub_prod_oneSite_le (N := N) hw₀_12k hW_wheel hlogR_pos cfg
        (fun i => A₁.le_freq_re 1 τ₁ i) (fun i => A₂.le_freq_re 1 τ₂ i)
        (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
      have h2 := prod_oneSitePrimeProd_div_uW_le hW1 hω hw₀16 hW_wheel hlogR2 N
        huW_base cfg hactive A₁ A₂ τ₁ τ₂
        (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
      have huWn_pos : 0 < u_W ^ n := pow_pos huW_pos n
      rw [div_le_iff₀ huWn_pos] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hm_le := norm_multiSiteFreqApply_le cfg hMpt_nn hsub_cont hsub_pt
    have hdiv_le :
        ‖multiSiteFreqApply n cfg (fun u v =>
          jointPrimeProd n W N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
            ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i)
              (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i))‖ / (u_W ^ n) ≤
        (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
          (poly768 τ₁ * poly768 τ₂) := by
      have huWn_pos : 0 < u_W ^ n := pow_pos huW_pos n
      have huWn_ne : u_W ^ n ≠ 0 := huWn_pos.ne'
      have h1 := div_le_div_of_nonneg_right hm_le huWn_pos.le
      have hrw : (M_pt * W_L1) / (u_W ^ n) =
          (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
            poly768 τ₁ := by
        dsimp [M_pt, W_L1]
        field_simp [huWn_ne, hw_pos.ne']
      rw [hrw] at h1
      refine h1.trans ?_
      have hcoeff_nn : 0 ≤ ((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ) := by
        have : 0 ≤ (siteOneProdConst A₁) ^ n :=
          pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
        positivity
      have hm2 := mul_le_mul_of_nonneg_left (hpoly2_ge1 τ₂)
        (mul_nonneg hcoeff_nn (poly768_nonneg τ₁))
      linarith [show (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
          poly768 τ₁ * poly768 τ₂ =
        (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
          (poly768 τ₁ * poly768 τ₂) by ring]
    have hbw := bromwich_weight_mul_poly768_le A₁ A₂ τ₁ τ₂
    have hcoeff_le :
        bromwichDecayConst A₁ A₂ *
          (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) ≤
        C_dec / (w₀ : ℝ) := by
      have hrw : bromwichDecayConst A₁ A₂ *
          (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) =
        (bromwichDecayConst A₁ A₂ * (12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) /
          (w₀ : ℝ) := by ring
      rw [hrw]
      exact div_le_div_of_nonneg_right (by dsimp [C_dec]; linarith) hw_pos.le
    calc ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * _
        ≤ ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
            ((((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
              (poly768 τ₁ * poly768 τ₂)) :=
          mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
      _ = (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
            (‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
              (poly768 τ₁ * poly768 τ₂)) := by ring
      _ ≤ (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
            (bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbw (by
            have : 0 ≤ (siteOneProdConst A₁) ^ n :=
              pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
            positivity)
      _ = (bromwichDecayConst A₁ A₂ *
            (((12000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ))) /
            ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by ring
      _ ≤ (C_dec / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hcoeff_le (by positivity)
  have hf_joint_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_joint τ₁ τ₂‖ ≤ (M_fprod + C_dec / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    have htri : ‖f_joint τ₁ τ₂‖ ≤ ‖f_prod τ₁ τ₂‖ + ‖f_joint τ₁ τ₂ - f_prod τ₁ τ₂‖ := by
      have h := norm_add_le (f_prod τ₁ τ₂) (f_joint τ₁ τ₂ - f_prod τ₁ τ₂)
      rw [add_sub_cancel] at h
      exact h
    calc ‖f_joint τ₁ τ₂‖ ≤ ‖f_prod τ₁ τ₂‖ + ‖f_joint τ₁ τ₂ - f_prod τ₁ τ₂‖ := htri
      _ ≤ M_fprod / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) +
            (C_dec / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) :=
          add_le_add (hf_prod_bd τ₁ τ₂) (hf_dec_bd τ₁ τ₂)
      _ = (M_fprod + C_dec / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by ring
  -- Step 1: Bound `‖I_joint - I_prod‖ ≤ ε / 2` via global `O(1/w₀)` decoupling at `T₁ = 1`
  have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hw₀16)
  have hstep1 :
      ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_joint τ₁ τ₂) -
        (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_prod τ₁ τ₂)‖ ≤ ε / 2 := by
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbox1 : ∀ τ₁ τ₂ : ℝ, |τ₁| ≤ 1 → |τ₂| ≤ 1 →
        ‖f_joint τ₁ τ₂ - f_prod τ₁ τ₂‖ ≤ C_dec / (w₀ : ℝ) := by
      intro τ₁ τ₂ _ _
      have hd1 : (1 : ℝ) ≤ (1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2 := one_le_prod_one_add_sq_pow2 τ₁ τ₂
      exact (hf_dec_bd τ₁ τ₂).trans
        ((div_le_div_of_nonneg_left (div_nonneg hCdec_pos.le hw_pos.le) zero_lt_one hd1).trans_eq (div_one _))
    have hint1 := (norm_double_integral_sub_of_measurable_le f_joint f_prod
      hf_joint_cont.measurable hf_prod_cont.measurable
      (add_nonneg hMfprod_pos.le (div_nonneg hCdec_pos.le hw_pos.le))
      hMfprod_pos.le (div_nonneg hCdec_pos.le hw_pos.le) le_rfl
      (div_nonneg hCdec_pos.le hw_pos.le) hf_joint_bd hf_prod_bd hbox1 hf_dec_bd).2
    have hm1 := (mul_le_mul_of_nonneg_left hint1 (by positivity : (0 : ℝ) ≤ (1 / (2 * Real.pi)) ^ 2)).trans
      (decouple_box_tail_algebra hCdec_pos.le hw_pos)
    refine hm1.trans ?_
    have hw_dec_le : w₀_dec ≤ w₀ := by
      have : w₀_dec + ∑ i : Fin n, w_site i ≤ w₀ := le_trans (le_max_right _ _) hw₀
      omega
    have hw_gt : 2 * C_dec / (ε / 2) ≤ (w₀ : ℝ) := by
      have h1 := Nat.le_ceil (2 * C_dec / (ε / 2))
      have h2 : (⌈2 * C_dec / (ε / 2)⌉₊ : ℝ) + 1 ≤ (w₀ : ℝ) := by
        dsimp [w₀_dec] at hw_dec_le; exact_mod_cast hw_dec_le
      linarith
    rw [div_le_iff₀ hw_pos]
    have := (div_le_iff₀ hε2).mp hw_gt
    linarith
  -- Step 2: Bound `‖I_prod - multiSitePairing‖ ≤ ε / 2` via 1-site Euler limits on `[-T₁, T₁]²`
  rcases hasBromwich2_multiSitePairing_atoms cfg A₁ A₂ (σ := 1) zero_lt_one with ⟨_, hB2⟩
  have hbox2 : ∀ τ₁ τ₂ : ℝ, |τ₁| ≤ T₁ → |τ₂| ≤ T₁ →
      ‖f_prod τ₁ τ₂ - f_cont τ₁ τ₂‖ ≤ C_bw_box * δ_box2 := by
    intro τ₁ τ₂ hτ₁ hτ₂
    have hbw_le : ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ ≤ C_bw_box := by
      rw [norm_mul]
      have hb1 : ‖A₁.bromwichWeight 1 τ₁‖ ≤ Real.exp A₁.cutoff := by
        have h := A₁.norm_bromwichWeight_le_inv_pow500 (σ := 1) le_rfl τ₁
        rw [mul_one] at h
        exact h.trans ((div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one
          (one_le_one_add_sq_pow 500 τ₁)).trans_eq (div_one _))
      have hb2 : ‖A₂.bromwichWeight 1 τ₂‖ ≤ Real.exp A₂.cutoff := by
        have h := A₂.norm_bromwichWeight_le_inv_pow500 (σ := 1) le_rfl τ₂
        rw [mul_one] at h
        exact h.trans ((div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one
          (one_le_one_add_sq_pow 500 τ₂)).trans_eq (div_one _))
      exact mul_le_mul hb1 hb2 (norm_nonneg _) (Real.exp_nonneg _)
    have hprod_sub :
        ‖(∏ i : Fin n, (siteInsertionPrimeLaplace W N logR (cfg i)
            (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))) -
          (∏ i : Fin n, siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i))‖ ≤
        δ_box2 := by
      have hP_le : ∀ i : Fin n, i ∈ Finset.univ →
          ‖siteInsertionPrimeLaplace W N logR (cfg i)
            (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ)‖ ≤ M_site := by
        intro i _
        have hbd := norm_siteInsertionPrimeLaplace_div_uW_le hW1 hω hw₀16 hW_wheel hlogR2 N
          huW_base (cfg i) (A₁.le_freq_re 1 τ₁ i) (A₂.le_freq_re 1 τ₂ i)
        have hfreq := (one_add_norm_freq_le A₁ τ₁ i).1
        have hpow : (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192 ≤
            (atomRateScale A₁) ^ 192 * poly192 T₁ := by
          calc (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192
              ≤ (atomRateScale A₁ * (1 + |τ₁|)) ^ 192 :=
                pow_le_pow_left₀ (by positivity) hfreq 192
            _ ≤ (atomRateScale A₁ * (1 + T₁)) ^ 192 :=
                pow_le_pow_left₀
                  (mul_nonneg (le_trans (by norm_num) (two_le_atomRateScale A₁)) (by positivity))
                  (mul_le_mul_of_nonneg_left (by linarith)
                    (le_trans (by norm_num) (two_le_atomRateScale A₁))) 192
            _ = (atomRateScale A₁) ^ 192 * poly192 T₁ := by unfold poly192; exact mul_pow _ _ 192
        have hsum_ge : sitePrimePolyConst (cfg i) ≤
            8 + ∑ j : Fin n, sitePrimePolyConst (cfg j) := by
          have h1 : sitePrimePolyConst (cfg i) ≤ ∑ j : Fin n, sitePrimePolyConst (cfg j) :=
            Finset.single_le_sum
              (fun j _ => le_trans (by norm_num) (eight_le_sitePrimePolyConst (cfg j)))
              (Finset.mem_univ i)
          linarith
        have hle1 : sitePrimePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192 ≤
            sitePrimeLaplaceConst cfg A₁ * poly192 T₁ := by
          calc sitePrimePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 192
              ≤ (8 + ∑ j : Fin n, sitePrimePolyConst (cfg j)) *
                  ((atomRateScale A₁) ^ 192 * poly192 T₁) :=
                mul_le_mul hsum_ge hpow (by positivity) (by
                  have := eight_le_sitePrimePolyConst (cfg i); linarith)
            _ = sitePrimeLaplaceConst cfg A₁ * poly192 T₁ := by
                unfold sitePrimeLaplaceConst; ring
        exact (hbd.trans hle1).trans (le_max_left _ _)
      have hL_le : ∀ i : Fin n, i ∈ Finset.univ →
          ‖siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i)‖ ≤ M_site := by
        intro i _
        have hbd := norm_siteInsertionLaplace_le (cfg i)
          (A₁.le_freq_re 1 τ₁ i) (A₂.le_freq_re 1 τ₂ i)
        have hf1 := (one_add_norm_freq_le A₁ τ₁ i).1
        have hf2 := (one_add_norm_freq_le A₂ τ₂ i).1
        have hpow1 : (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3 ≤ (atomRateScale A₁) ^ 3 * (1 + T₁) ^ 3 := by
          calc (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3
              ≤ (atomRateScale A₁ * (1 + |τ₁|)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) hf1 3
            _ ≤ (atomRateScale A₁ * (1 + T₁)) ^ 3 :=
                pow_le_pow_left₀
                  (mul_nonneg (le_trans (by norm_num) (two_le_atomRateScale A₁)) (by positivity))
                  (mul_le_mul_of_nonneg_left (by linarith)
                    (le_trans (by norm_num) (two_le_atomRateScale A₁))) 3
            _ = (atomRateScale A₁) ^ 3 * (1 + T₁) ^ 3 := mul_pow _ _ 3
        have hf2' : 1 + ‖A₂.freq 1 τ₂ i‖ ≤ atomRateScale A₂ * (1 + T₁) :=
          hf2.trans (mul_le_mul_of_nonneg_left (by linarith)
            (le_trans (by norm_num) (two_le_atomRateScale A₂)))
        have hsum_ge : siteLaplacePolyConst (cfg i) ≤
            1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j) := by
          have h1 : siteLaplacePolyConst (cfg i) ≤ ∑ j : Fin n, siteLaplacePolyConst (cfg j) :=
            Finset.single_le_sum (fun j _ => siteLaplacePolyConst_nonneg (cfg j))
              (Finset.mem_univ i)
          linarith
        have hm1 : siteLaplacePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3 ≤
            (1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j)) *
              ((atomRateScale A₁) ^ 3 * (1 + T₁) ^ 3) :=
          mul_le_mul hsum_ge hpow1 (by positivity) (by
            have := siteLaplacePolyConst_nonneg (cfg i); linarith)
        have hle2 : siteLaplacePolyConst (cfg i) * (1 + ‖A₁.freq 1 τ₁ i‖) ^ 3 *
              (1 + ‖A₂.freq 1 τ₂ i‖) ≤
            siteContLaplaceConst cfg A₁ A₂ * ((1 + T₁) ^ 3 * (1 + T₁)) := by
          calc _ ≤ ((1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j)) *
                  ((atomRateScale A₁) ^ 3 * (1 + T₁) ^ 3)) *
                  (atomRateScale A₂ * (1 + T₁)) :=
                mul_le_mul hm1 hf2' (by positivity) (by
                  have hsc1 : 0 ≤ (atomRateScale A₁) ^ 3 :=
                    pow_nonneg (le_trans (by norm_num) (two_le_atomRateScale A₁)) 3
                  have hsu : 0 ≤ 1 + ∑ j : Fin n, siteLaplacePolyConst (cfg j) := by
                    have := siteLaplacePolyConst_nonneg (cfg i); linarith
                  positivity)
            _ = siteContLaplaceConst cfg A₁ A₂ * ((1 + T₁) ^ 3 * (1 + T₁)) := by
                unfold siteContLaplaceConst; ring
        exact (hbd.trans hle2).trans (le_max_right _ _)
      have hdiff_i : ∀ i : Fin n, i ∈ Finset.univ →
          ‖siteInsertionPrimeLaplace W N logR (cfg i)
              (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ) -
            siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i)‖ ≤ ε₁ := by
        intro i _
        have hw_i : w_site i ≤ w₀ := by
          have h1 : w_site i ≤ ∑ j : Fin n, w_site j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          have h2 : w₀_dec + ∑ j : Fin n, w_site j ≤ w₀ := le_trans (le_max_right _ _) hw₀
          omega
        have hR_i : R_site i ≤ logR := by
          have h1 : R_site i ≤ ∑ j : Fin n, R_site j :=
            Finset.single_le_sum (fun j _ => le_trans (by norm_num) (hR_site j))
              (Finset.mem_univ i)
          have : 2 + ∑ j : Fin n, R_site j ≤ logR := hlogR
          linarith
        have hNJ_i : Real.exp ((J_site i : ℝ) * logR) ≤ (N : ℝ) := by
          have hJ_le : J_site i ≤ J_min := by
            have h1 : J_site i ≤ ∑ j : Fin n, J_site j :=
              Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            dsimp [J_min]; omega
          have hJ_cast : (J_site i : ℝ) * logR ≤ (J_min : ℝ) * logR :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_le) hlogR_pos.le
          exact (Real.exp_le_exp.mpr hJ_cast).trans hNJ
        have hu_i : u_site i ≤ u_W := by
          have h1 : u_site i ≤ ∑ j : Fin n, u_site j :=
            Finset.single_le_sum (fun j _ => le_trans (by linarith) (hu_site j))
              (Finset.mem_univ i)
          have : (totientLogErrConst ω_max 0 + 1) + ∑ j : Fin n, u_site j ≤ u_W := huW
          linarith
        have hsn : ‖A₁.freq 1 τ₁ i‖ ≤ B_freq := by
          have h1 := (one_add_norm_freq_le A₁ τ₁ i).2
          have h2 := two_le_atomRateScale A₂
          dsimp [B_freq]; linarith
        have htn : ‖A₂.freq 1 τ₂ i‖ ≤ B_freq := by
          have h1 := (one_add_norm_freq_le A₂ τ₂ i).2
          have h2 := two_le_atomRateScale A₁
          dsimp [B_freq]; linarith
        exact h_site_approx i hW1 hω hw_i hW_wheel hR_i hNJ_i hu_i
          (A₁.le_freq_re 1 τ₁ i) (A₂.le_freq_re 1 τ₂ i) hsn htn
      have htel := norm_finset_prod_sub_le (Finset.univ : Finset (Fin n))
        (fun i => siteInsertionPrimeLaplace W N logR (cfg i)
          (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))
        (fun i => siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i))
        hMsite_ge1 hε₁_pos.le hP_le hL_le hdiff_i
      simp only [Finset.card_univ, Fintype.card_fin] at htel
      refine htel.trans ?_
      have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hm_pow : M_site ^ n ≤ M_site ^ (n + 1) :=
        pow_le_pow_right₀ hMsite_ge1 (Nat.le_succ n)
      have hprod_le : (n : ℝ) * M_site ^ n ≤ ((n : ℝ) + 1) * M_site ^ (n + 1) :=
        mul_le_mul hn_le hm_pow (pow_nonneg (le_trans zero_le_one hMsite_ge1) n) (by positivity)
      calc (n : ℝ) * M_site ^ n * ε₁
          ≤ (((n : ℝ) + 1) * M_site ^ (n + 1)) * ε₁ :=
            mul_le_mul_of_nonneg_right hprod_le hε₁_pos.le
        _ = δ_box2 := by
            have hne : ((n : ℝ) + 1) * M_site ^ (n + 1) ≠ 0 :=
              (mul_pos (by positivity) (pow_pos (lt_of_lt_of_le zero_lt_one hMsite_ge1) (n + 1))).ne'
            exact mul_div_cancel₀ δ_box2 hne
    have hfg_sub : f_prod τ₁ τ₂ - f_cont τ₁ τ₂ =
        (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
          ((∏ i : Fin n, (siteInsertionPrimeLaplace W N logR (cfg i)
              (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) / (u_W : ℂ))) -
            (∏ i : Fin n, siteInsertionLaplace (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i))) := by
      dsimp [f_prod, f_cont]; ring
    rw [hfg_sub, norm_mul]
    exact mul_le_mul hbw_le hprod_sub (norm_nonneg _) hCbw_pos.le
  have htail2_pt : ∀ τ₁ τ₂ : ℝ,
      ‖f_prod τ₁ τ₂ - f_cont τ₁ τ₂‖ ≤ M_tail2 / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    calc ‖f_prod τ₁ τ₂ - f_cont τ₁ τ₂‖ ≤ ‖f_prod τ₁ τ₂‖ + ‖f_cont τ₁ τ₂‖ := norm_sub_le _ _
      _ ≤ M_fprod / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) +
            M_fcont / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) :=
          add_le_add (hf_prod_bd τ₁ τ₂) (hf_cont_bd τ₁ τ₂)
      _ = M_tail2 / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
          dsimp [M_tail2]; rw [← add_div]
  rcases norm_double_integral_sub_of_measurable_le f_prod f_cont
    hf_prod_cont.measurable hB2.measurable
    hMfprod_pos.le hMfcont_pos.le hMtail2_pos.le hT1_ge1
    (mul_nonneg hCbw_pos.le hδ_box2_pos.le)
    hf_prod_bd hf_cont_bd hbox2 htail2_pt with ⟨hf_cont_fubini, hint2⟩
  have hstep2 :
      ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_prod τ₁ τ₂) -
        (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))‖ ≤
        ε / 2 := by
    rw [← hB2.integral_eq, hf_cont_fubini, ← mul_sub, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hint2 (by positivity : (0 : ℝ) ≤ (1 / (2 * Real.pi)) ^ 2)
    have hsimp := quarter_pi_sq_cancel ((C_bw_box * δ_box2) * (1 + T₁ ^ 2) ^ 2)
      (M_tail2 / (1 + T₁ ^ 2))
    have hbox_q : (1 / 4) * ((C_bw_box * δ_box2) * (1 + T₁ ^ 2) ^ 2) = (ε / 2) / 4 :=
      box_quarter_cancel hCbw_pos.ne' (by positivity) (ε / 2)
    rw [hsimp, hbox_q] at hm
    exact hm.trans ((add_le_add le_rfl htail2_small).trans (by linarith [hε]))
  -- Combine Step 1 and Step 2 via triangle inequality
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_joint τ₁ τ₂)
    (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_prod τ₁ τ₂)
    (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))
  exact htri.trans ((add_le_add hstep1 hstep2).trans_eq (add_halves ε))

end TruthMines.UnconditionalPrimeGaps
