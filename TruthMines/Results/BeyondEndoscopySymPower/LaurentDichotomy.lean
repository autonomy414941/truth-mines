/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Meromorphic Laurent-Order Extraction and Mellin–Barnes Pole-Cancellation Engine

Statement-independent complex-analytic and Mellin–Barnes rescaling lemmas establishing:
1. Upgrade of real right-ray (`s_B = 1 + ε`, `ε → 0⁺`) pole asymptotics of a meromorphic
   function at `s_B = 1` to full complex punctured-neighborhood (`𝓝[≠] 1`) limits, exact
   `meromorphicOrderAt`, and removable-singularity `AnalyticAt` after point update at `1`.
2. Exact reality, positivity, and quadratic/quartic lower bounds for the symmetric-power
   zeta-pole denominator polynomial
   $P_k(t) = \prod_{j = 0}^k \bigl(1 - i (k - 2j) t\bigr)$, together with strict positivity of
   $I_{0, k} = \frac{1}{2\pi} \int_{\mathbb{R}} P_k(t)^{-1} \, dt > 0$ ($k \ge 1$) and strict
   negativity of $I_k = -\frac{1}{2\pi} \int_{\mathbb{R}} t^2 P_k(t)^{-1} \, dt < 0$ ($k \ge 3$).
3. Uniform local pole-residue and vertical logarithmic bounds for `riemannZeta` on
   `Re(s) ≥ 1`, and general Mellin–Barnes rescaling theorems on `Re(w) = 0` for:
   - leading order-$k$ poles ($k \ge 1$),
   - complete order-$1$ pole cancellation ($k = 1$),
   - exact order-$1$ negative residual pole ($k = 2$) under pointwise strict negativity of
     the even kernel on $i\mathbb{R} \setminus \{0\}$, and
   - exact order-$(k - 2)$ negative residual pole ($k \ge 3$) under strict positivity of
     $c_2 = \frac{1}{2} K_{\mathrm{even}}''(0) > 0$.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Filter MeasureTheory Set Complex
open scoped BigOperators Topology ComplexConjugate Real

noncomputable section

/-! ## 1. Upgrading Real Right-Ray Limits (`1 + ε`, `ε → 0⁺`) of Meromorphic Functions at `1` -/

/-- The real right-hand ray `ε ↦ 1 + (ε : ℂ)` maps `𝓝[>] (0 : ℝ)` into `𝓝[≠] (1 : ℂ)`. -/
lemma tendsto_one_add_ofReal_nhdsNE :
    Tendsto (fun ε : ℝ => (1 : ℂ) + (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun ε : ℝ => (1 : ℂ) + (ε : ℂ)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : (0 : ℝ) < ε := hε
    simp only [mem_compl_singleton_iff]
    intro hEq
    have h0 : (ε : ℂ) = 0 := add_left_cancel (hEq.trans (add_zero (1 : ℂ)).symm)
    exact hε_pos.ne' (Complex.ofReal_eq_zero.mp h0)

/-- Updating a function at a single point `z₀` preserves `MeromorphicAt` everywhere. -/
lemma meromorphicAt_update_point (F : ℂ → ℂ) (z₀ v z : ℂ) (hF : MeromorphicAt F z) :
    MeromorphicAt (Function.update F z₀ v) z := by
  by_cases hz : z = z₀
  · subst hz
    refine (MeromorphicAt.meromorphicAt_congr ?_).mpr hF
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact Function.update_of_ne hw v F
  · refine (MeromorphicAt.meromorphicAt_congr ?_).mpr hF
    have hopen : ({z₀}ᶜ : Set ℂ) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hopen] with w hw
    exact Function.update_of_ne hw v F

/-- Updating a function at a single point `z₀` preserves `MeromorphicOn` on any domain `U`. -/
lemma meromorphicOn_update_point {F : ℂ → ℂ} {U : Set ℂ} (z₀ v : ℂ) (hF : MeromorphicOn F U) :
    MeromorphicOn (Function.update F z₀ v) U :=
  fun z hz => meromorphicAt_update_point F z₀ v z (hF z hz)

/-- Updating a function at `1` does not change its `meromorphicOrderAt` at `1`. -/
lemma meromorphicOrderAt_update_one (F : ℂ → ℂ) (v : ℂ) :
    meromorphicOrderAt (Function.update F 1 v) 1 = meromorphicOrderAt F 1 := by
  refine meromorphicOrderAt_congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact Function.update_of_ne hw v F

/-- Updating a function at `1` leaves it unchanged on `{s : ℂ | 1 < s.re}`. -/
lemma update_one_apply_of_one_lt_re (F : ℂ → ℂ) (v s : ℂ) (hs : 1 < s.re) :
    Function.update F 1 v s = F s := by
  refine Function.update_of_ne ?_ v F
  intro hEq
  rw [hEq, one_re] at hs
  exact lt_irrefl 1 hs

/-- If `F` is meromorphic at `1` and `(ε : ℂ)^m * F(1 + ε) → c ≠ 0` along real `ε → 0⁺`,
then `F` has exact meromorphic order `-m` at `1` and `(s_B - 1)^m * F(s_B) → c` on the full
complex punctured neighborhood `𝓝[≠] (1 : ℂ)`. -/
theorem meromorphicOrderAt_and_tendsto_of_real_right_limit
    {F : ℂ → ℂ} {m : ℕ} {c : ℂ} (hF : MeromorphicAt F 1) (hc : c ≠ 0)
    (hlim : Tendsto (fun ε : ℝ => ((ε : ℂ) ^ m) * F (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 c)) :
    meromorphicOrderAt F 1 = -(m : ℤ) ∧
      Tendsto (fun s_B : ℂ => (s_B - 1) ^ m * F s_B) (𝓝[≠] 1) (𝓝 c) := by
  let G : ℂ → ℂ := fun z => (z - 1) ^ m * F z
  have hpow : MeromorphicAt (fun z : ℂ => (z - 1) ^ m) 1 := by fun_prop
  have hG : MeromorphicAt G 1 := hpow.mul hF
  have hG_ray : Tendsto (fun ε : ℝ => G (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 c) := by
    simpa [G] using hlim
  have hG_ne_top : meromorphicOrderAt G 1 ≠ ⊤ := by
    intro htop
    have hzero_nhds : G =ᶠ[𝓝[≠] 1] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hzero_ray : (fun ε : ℝ => G (1 + (ε : ℂ))) =ᶠ[𝓝[>] 0] 0 :=
      tendsto_one_add_ofReal_nhdsNE.eventually hzero_nhds
    have hc0 : Tendsto (fun ε : ℝ => G (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' hzero_ray.symm
    exact hc (tendsto_nhds_unique hG_ray hc0)
  set n : ℤ := (meromorphicOrderAt G 1).untop₀
  have hn_eq : meromorphicOrderAt G 1 = (n : WithTop ℤ) := by
    simpa [n] using (WithTop.coe_untop₀_of_ne_top hG_ne_top).symm
  have htrail_ne : meromorphicTrailingCoeffAt G 1 ≠ 0 :=
    hG.meromorphicTrailingCoeffAt_ne_zero hG_ne_top
  have htrail_lim :
      Tendsto (fun z : ℂ => (z - 1) ^ (-n) * G z) (𝓝[≠] 1)
        (𝓝 (meromorphicTrailingCoeffAt G 1)) := by
    have h0 := hG.tendsto_nhds_meromorphicTrailingCoeffAt
    refine h0.congr (fun z => ?_)
    simp [n, smul_eq_mul]
  have htrail_ray :
      Tendsto (fun ε : ℝ => ((ε : ℂ) ^ (-n)) * G (1 + (ε : ℂ))) (𝓝[>] 0)
        (𝓝 (meromorphicTrailingCoeffAt G 1)) := by
    refine (htrail_lim.comp tendsto_one_add_ofReal_nhdsNE).congr (fun ε => ?_)
    simp [Function.comp]
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_trichotomy n 0 with hlt | hEq | hgt
    · lift (-n) to ℕ using (by omega) with k hk
      have hk_pos : 0 < k := by omega
      have hpow0 : Tendsto (fun ε : ℝ => (ε : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ => (ε : ℂ) ^ k) := by fun_prop
        simpa [zero_pow hk_pos.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul0 :
          Tendsto (fun ε : ℝ => ((ε : ℂ) ^ (k : ℤ)) * G (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 (0 * c)) := by
        simpa [zpow_natCast] using hpow0.mul hG_ray
      rw [zero_mul] at hmul0
      exact htrail_ne (tendsto_nhds_unique htrail_ray hmul0)
    · exact hne hEq
    · lift n to ℕ using (by omega) with k hk
      have hk_pos : 0 < k := by omega
      have hpow0 : Tendsto (fun ε : ℝ => (ε : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ => (ε : ℂ) ^ k) := by fun_prop
        simpa [zero_pow hk_pos.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul0 :
          Tendsto (fun ε : ℝ => ((ε : ℂ) ^ k) * (((ε : ℂ) ^ (-(k : ℤ))) * G (1 + (ε : ℂ))))
            (𝓝[>] 0) (𝓝 (0 * meromorphicTrailingCoeffAt G 1)) :=
        hpow0.mul htrail_ray
      have hmul_eq :
          (fun ε : ℝ => ((ε : ℂ) ^ k) * (((ε : ℂ) ^ (-(k : ℤ))) * G (1 + (ε : ℂ)))) =ᶠ[𝓝[>] 0]
            (fun ε : ℝ => G (1 + (ε : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : (0 : ℝ) < ε := hε
        have hε0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hε_pos)
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hε0, add_neg_cancel, zpow_zero, one_mul]
      rw [zero_mul] at hmul0
      exact hc (tendsto_nhds_unique hG_ray (hmul0.congr' hmul_eq))
  have htrail_eq_c : meromorphicTrailingCoeffAt G 1 = c := by
    have h1 : Tendsto (fun ε : ℝ => G (1 + (ε : ℂ))) (𝓝[>] 0)
        (𝓝 (meromorphicTrailingCoeffAt G 1)) := by
      simpa [hn0] using htrail_ray
    exact tendsto_nhds_unique h1 hG_ray
  have hG_tendsto : Tendsto G (𝓝[≠] 1) (𝓝 c) := by
    simpa [hn0, htrail_eq_c] using htrail_lim
  have hF_ne_top : meromorphicOrderAt F 1 ≠ ⊤ := by
    intro hFtop
    have hGtop : meromorphicOrderAt G 1 = ⊤ := by
      rw [show G = (fun z : ℂ => (z - 1) ^ m) * F from rfl,
        meromorphicOrderAt_mul hpow hF, hFtop, WithTop.add_top]
    exact hG_ne_top hGtop
  lift meromorphicOrderAt F 1 to ℤ using hF_ne_top with r hr
  have hpow_ord : meromorphicOrderAt (fun z : ℂ => (z - 1) ^ m) 1 = ((m : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (((· - (1 : ℂ)) ^ m)) 1 = ((m : ℤ) : WithTop ℤ)
    rw [meromorphicOrderAt_pow_id_sub_const]
    rfl
  have hordG : meromorphicOrderAt G 1 = (((m : ℤ) + r : ℤ) : WithTop ℤ) := by
    rw [show G = (fun z : ℂ => (z - 1) ^ m) * F from rfl,
      meromorphicOrderAt_mul hpow hF, hpow_ord, ← hr, ← WithTop.coe_add]
  have hmr : (m : ℤ) + r = 0 := by
    rw [hn_eq, hn0] at hordG
    exact WithTop.coe_inj.mp hordG.symm
  have hr_eq : r = -(m : ℤ) := by omega
  refine ⟨?_, hG_tendsto⟩
  rw [hr_eq]
  rfl

/-- If `F` is meromorphic at `1` and `F(1 + ε) → c` along real `ε → 0⁺`, then `F` has no pole
at `1` and `F(s_B) → c` on the full complex punctured neighborhood `𝓝[≠] (1 : ℂ)`; in particular,
if `F 1 = c`, then `F` is analytic at `1`. -/
theorem analyticAt_of_meromorphicAt_and_real_right_limit
    {F : ℂ → ℂ} {c : ℂ} (hF : MeromorphicAt F 1)
    (hlim : Tendsto (fun ε : ℝ => F (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 c))
    (hval : F 1 = c) :
    AnalyticAt ℂ F 1 := by
  by_cases htop : meromorphicOrderAt F 1 = ⊤
  · have hzero : F =ᶠ[𝓝[≠] 1] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hzero_ray : (fun ε : ℝ => F (1 + (ε : ℂ))) =ᶠ[𝓝[>] 0] 0 :=
      tendsto_one_add_ofReal_nhdsNE.eventually hzero
    have hc0 : c = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ray.symm)
    refine hF.analyticAt ?_
    rw [continuousAt_iff_punctured_nhds, hval, hc0]
    exact tendsto_const_nhds.congr' hzero.symm
  · set n : ℤ := (meromorphicOrderAt F 1).untop₀
    have hn_eq : meromorphicOrderAt F 1 = (n : WithTop ℤ) := by
      simpa [n] using (WithTop.coe_untop₀_of_ne_top htop).symm
    have htrail_ne : meromorphicTrailingCoeffAt F 1 ≠ 0 :=
      hF.meromorphicTrailingCoeffAt_ne_zero htop
    have htrail_lim :
        Tendsto (fun z : ℂ => (z - 1) ^ (-n) * F z) (𝓝[≠] 1)
          (𝓝 (meromorphicTrailingCoeffAt F 1)) := by
      have h0 := hF.tendsto_nhds_meromorphicTrailingCoeffAt
      refine h0.congr (fun z => ?_)
      simp [n, smul_eq_mul]
    have htrail_ray :
        Tendsto (fun ε : ℝ => ((ε : ℂ) ^ (-n)) * F (1 + (ε : ℂ))) (𝓝[>] 0)
          (𝓝 (meromorphicTrailingCoeffAt F 1)) := by
      refine (htrail_lim.comp tendsto_one_add_ofReal_nhdsNE).congr (fun ε => ?_)
      simp [Function.comp]
    have hn_nonneg : 0 ≤ n := by
      by_contra hneg
      have hlt : n < 0 := lt_of_not_ge hneg
      lift (-n) to ℕ using (by omega) with k hk
      have hk_pos : 0 < k := by omega
      have hpow0 : Tendsto (fun ε : ℝ => (ε : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ => (ε : ℂ) ^ k) := by fun_prop
        simpa [zero_pow hk_pos.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul0 :
          Tendsto (fun ε : ℝ => ((ε : ℂ) ^ (k : ℤ)) * F (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 (0 * c)) := by
        simpa [zpow_natCast] using hpow0.mul hlim
      rw [zero_mul] at hmul0
      exact htrail_ne (tendsto_nhds_unique htrail_ray hmul0)
    lift n to ℕ using hn_nonneg with k hk
    have hpow_lim :
        Tendsto (fun z : ℂ => (z - 1) ^ k) (𝓝[≠] 1) (𝓝 ((0 : ℂ) ^ k)) := by
      have hcont : Continuous (fun z : ℂ => (z - 1) ^ k) := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hF_punct :
        Tendsto F (𝓝[≠] 1) (𝓝 (((0 : ℂ) ^ k) * meromorphicTrailingCoeffAt F 1)) := by
      have hmul := hpow_lim.mul htrail_lim
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz0, add_neg_cancel, zpow_zero, one_mul]
    have hF_ray :
        Tendsto (fun ε : ℝ => F (1 + (ε : ℂ))) (𝓝[>] 0)
          (𝓝 (((0 : ℂ) ^ k) * meromorphicTrailingCoeffAt F 1)) :=
      hF_punct.comp tendsto_one_add_ofReal_nhdsNE
    have hc_eq : ((0 : ℂ) ^ k) * meromorphicTrailingCoeffAt F 1 = c :=
      tendsto_nhds_unique hF_ray hlim
    refine hF.analyticAt ?_
    rw [continuousAt_iff_punctured_nhds, hval, ← hc_eq]
    exact hF_punct

/-! ## 2. Symmetric-Power Zeta-Pole Denominator Polynomials and Leading/Subleading Integrals -/

/-- The degree-$k$ (or $(k+1)$) rescaled zeta-pole denominator product
$P_k(t) = \prod_{j = 0}^k \bigl(1 - i (k - 2j) t\bigr)$ on $t \in \mathbb{R}$. -/
def zetaPoleDenom (k : ℕ) (t : ℝ) : ℂ :=
  ∏ j : Fin (k + 1), (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))

/-- Squared modulus product $\prod_{j = 0}^k \bigl(1 + ((k - 2j) t)^2\bigr)$ of `zetaPoleDenom`. -/
def zetaPoleDenomSq (k : ℕ) (t : ℝ) : ℝ :=
  ∏ j : Fin (k + 1), (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2)

/-- The leading order-$k$ Mellin–Barnes pole integral
$I_{0, k} = \frac{1}{2\pi} \int_{-\infty}^\infty \frac{dt}{\operatorname{Re} P_k(t)}$. -/
def leadingPoleIntegral (k : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ, ((zetaPoleDenom k t).re)⁻¹

/-- The subleading order-$(k - 2)$ Mellin–Barnes pole integral
$I_k = -\frac{1}{2\pi} \int_{-\infty}^\infty \frac{t^2 \, dt}{\operatorname{Re} P_k(t)}$ for $k \ge 3$. -/
def subleadingPoleIntegral (k : ℕ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ t : ℝ, t ^ 2 / (zetaPoleDenom k t).re

private lemma shift_rev_eq_neg (k : ℕ) (j : Fin (k + 1)) :
    ((k : ℝ) - 2 * ((Fin.rev j).val : ℝ)) = -((k : ℝ) - 2 * (j.val : ℝ)) := by
  have hrev : (Fin.rev j).val = k - j.val := by
    rw [Fin.val_rev]
    omega
  have hle : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  rw [hrev, Nat.cast_sub hle]
  ring

lemma conj_zetaPoleDenom (k : ℕ) (t : ℝ) :
    conj (zetaPoleDenom k t) = zetaPoleDenom k t := by
  unfold zetaPoleDenom
  rw [map_prod]
  refine (Equiv.prod_comp Fin.revPerm
    (fun j : Fin (k + 1) =>
      conj (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ)))).symm.trans ?_
  refine Finset.prod_congr rfl (fun j _ => ?_)
  change conj (1 - Complex.I * ((((k : ℝ) - 2 * ((Fin.rev j).val : ℝ)) * t : ℝ) : ℂ)) = _
  rw [map_sub, map_one, map_mul, conj_I, conj_ofReal, shift_rev_eq_neg]
  push_cast
  ring

lemma zetaPoleDenom_eq_ofReal_re (k : ℕ) (t : ℝ) :
    zetaPoleDenom k t = ((zetaPoleDenom k t).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (conj_zetaPoleDenom k t)).symm

lemma zetaPoleDenom_im (k : ℕ) (t : ℝ) :
    (zetaPoleDenom k t).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_zetaPoleDenom k t)

lemma zetaPoleDenom_re_sq (k : ℕ) (t : ℝ) :
    ((zetaPoleDenom k t).re) ^ 2 = zetaPoleDenomSq k t := by
  have h1 : ((((zetaPoleDenom k t).re) ^ 2 : ℝ) : ℂ) = (zetaPoleDenomSq k t : ℂ) := by
    rw [ofReal_pow, sq, ← zetaPoleDenom_eq_ofReal_re]
    nth_rw 2 [← conj_zetaPoleDenom k t]
    unfold zetaPoleDenom zetaPoleDenomSq
    rw [map_prod, ← Finset.prod_mul_distrib, ofReal_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [map_sub, map_one, map_mul, conj_I, conj_ofReal]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  exact Complex.ofReal_inj.mp h1

private lemma real_one_le_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 1 ≤ f i) : 1 ≤ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma real_prod_le_of_subset {ι : Type*} [DecidableEq ι] {S T : Finset ι}
    (hST : S ⊆ T) (f : ι → ℝ) (hf : ∀ i ∈ T, 1 ≤ f i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ T, f i := by
  rw [← Finset.prod_sdiff hST]
  have h1 : 1 ≤ ∏ i ∈ T \ S, f i :=
    real_one_le_prod (T \ S) f (fun i hi => hf i (Finset.sdiff_subset hi))
  have h2 : 0 ≤ ∏ i ∈ S, f i :=
    le_trans zero_le_one (real_one_le_prod S f (fun i hi => hf i (hST hi)))
  nlinarith

private lemma real_prod_le_prod {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

lemma one_le_zetaPoleDenomSq (k : ℕ) (t : ℝ) :
    1 ≤ zetaPoleDenomSq k t := by
  unfold zetaPoleDenomSq
  exact real_one_le_prod Finset.univ _ (fun j _ => by
    nlinarith [sq_nonneg (((k : ℝ) - 2 * (j.val : ℝ)) * t)])

lemma continuous_zetaPoleDenom_re (k : ℕ) :
    Continuous (fun t : ℝ => (zetaPoleDenom k t).re) := by
  have hcont : Continuous (zetaPoleDenom k) := by
    unfold zetaPoleDenom
    fun_prop
  exact Complex.continuous_re.comp hcont

lemma zetaPoleDenom_zero (k : ℕ) : zetaPoleDenom k 0 = 1 := by
  unfold zetaPoleDenom
  simp

lemma one_le_zetaPoleDenom_re (k : ℕ) (t : ℝ) :
    1 ≤ (zetaPoleDenom k t).re := by
  have hsq : 1 ≤ ((zetaPoleDenom k t).re) ^ 2 := by
    rw [zetaPoleDenom_re_sq]
    exact one_le_zetaPoleDenomSq k t
  have hpos : 0 ≤ (zetaPoleDenom k t).re := by
    by_contra hneg
    have hlt : (zetaPoleDenom k t).re < 0 := lt_of_not_ge hneg
    have hzero_mem : (0 : ℝ) ∈ (fun s : ℝ => (zetaPoleDenom k s).re) '' Set.univ := by
      have hivt := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
        (continuous_zetaPoleDenom_re k).continuousOn
      apply hivt
      simp only [zetaPoleDenom_zero, one_re, mem_Icc]
      exact ⟨le_of_lt hlt, by norm_num⟩
    rcases hzero_mem with ⟨s, -, hs0⟩
    have hssq : 1 ≤ ((zetaPoleDenom k s).re) ^ 2 := by
      rw [zetaPoleDenom_re_sq]
      exact one_le_zetaPoleDenomSq k s
    dsimp at hs0
    rw [hs0] at hssq
    norm_num at hssq
  nlinarith

lemma zetaPoleDenom_re_pos (k : ℕ) (t : ℝ) :
    0 < (zetaPoleDenom k t).re :=
  lt_of_lt_of_le zero_lt_one (one_le_zetaPoleDenom_re k t)

lemma zetaPoleDenom_re_eq_sqrt (k : ℕ) (t : ℝ) :
    (zetaPoleDenom k t).re = Real.sqrt (zetaPoleDenomSq k t) := by
  rw [← zetaPoleDenom_re_sq, Real.sqrt_sq (le_of_lt (zetaPoleDenom_re_pos k t))]

lemma quadratic_le_zetaPoleDenom_re {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    1 + ((k : ℝ) * t) ^ 2 ≤ (zetaPoleDenom k t).re := by
  have hnonneg : 0 ≤ 1 + ((k : ℝ) * t) ^ 2 := by positivity
  rw [← Real.sqrt_sq hnonneg, zetaPoleDenom_re_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨k, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  let S : Finset (Fin (k + 1)) := {i0, i1}
  have hprodS :
      ∏ j ∈ S, (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2) =
        (1 + ((k : ℝ) * t) ^ 2) ^ 2 := by
    dsimp [S]
    rw [Finset.prod_pair hne]
    dsimp [i0, i1]
    ring
  rw [← hprodS]
  unfold zetaPoleDenomSq
  exact real_prod_le_of_subset (Finset.subset_univ S) _ (fun j _ => by
    nlinarith [sq_nonneg (((k : ℝ) - 2 * (j.val : ℝ)) * t)])

lemma quartic_le_zetaPoleDenom_re {k : ℕ} (hk : 3 ≤ k) (t : ℝ) :
    (1 + ((k : ℝ) * t) ^ 2) * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2) ≤
      (zetaPoleDenom k t).re := by
  have hnonneg : 0 ≤ (1 + ((k : ℝ) * t) ^ 2) * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2) := by
    positivity
  rw [← Real.sqrt_sq hnonneg, zetaPoleDenom_re_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i2 : Fin (k + 1) := ⟨k - 1, by omega⟩
  let i3 : Fin (k + 1) := ⟨k, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h03 : i0 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
  have h23 : i2 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
  let S : Finset (Fin (k + 1)) := {i0, i1, i2, i3}
  have hprodS :
      ∏ j ∈ S, (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2) =
        ((1 + ((k : ℝ) * t) ^ 2) * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2)) ^ 2 := by
    dsimp [S]
    rw [Finset.prod_insert (by simp [h01, h02, h03]),
      Finset.prod_insert (by simp [h12, h13]),
      Finset.prod_pair h23]
    dsimp [i0, i1, i2, i3]
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      have hle : 2 ≤ k := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) hle
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hle : 1 ≤ k := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) hle
    rw [hk2, hk1]
    ring
  rw [← hprodS]
  unfold zetaPoleDenomSq
  exact real_prod_le_of_subset (Finset.subset_univ S) _ (fun j _ => by
    nlinarith [sq_nonneg (((k : ℝ) - 2 * (j.val : ℝ)) * t)])

lemma integrable_inv_zetaPoleDenom_re {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun t : ℝ => ((zetaPoleDenom k t).re)⁻¹) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (integrable_inv_one_add_mul_sq hk0).mono' ?_ ?_
  · exact ((continuous_zetaPoleDenom_re k).inv₀ (fun t => (zetaPoleDenom_re_pos k t).ne')).aestronglyMeasurable
  · refine Eventually.of_forall (fun t => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zetaPoleDenom_re_pos k t).le)]
    exact inv_anti₀ (by positivity) (quadratic_le_zetaPoleDenom_re hk t)

lemma integrable_sq_div_zetaPoleDenom_re {k : ℕ} (hk : 3 ≤ k) :
    Integrable (fun t : ℝ => t ^ 2 / (zetaPoleDenom k t).re) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) ^ 2 := by
    have : 0 < k - 2 := by omega
    positivity
  refine ((integrable_inv_one_add_mul_sq hk0).const_mul ((((k - 2 : ℕ) : ℝ) ^ 2)⁻¹)).mono' ?_ ?_
  · exact ((continuous_pow 2).div (continuous_zetaPoleDenom_re k)
      (fun t => (zetaPoleDenom_re_pos k t).ne')).aestronglyMeasurable
  · refine Eventually.of_forall (fun t => ?_)
    have hpos : 0 ≤ t ^ 2 / (zetaPoleDenom k t).re :=
      div_nonneg (sq_nonneg t) (zetaPoleDenom_re_pos k t).le
    rw [Real.norm_of_nonneg hpos]
    have hq := quartic_le_zetaPoleDenom_re hk t
    have h1 : (((k - 2 : ℕ) : ℝ) ^ 2) * t ^ 2 ≤ 1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2 := by
      nlinarith
    have h2 : t ^ 2 ≤ (((k - 2 : ℕ) : ℝ) ^ 2)⁻¹ * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2) := by
      rw [le_inv_mul_iff₀ hk2_pos]
      linarith [show (((k - 2 : ℕ) : ℝ) * t) ^ 2 = ((k - 2 : ℕ) : ℝ) ^ 2 * t ^ 2 by ring]
    calc
      t ^ 2 / (zetaPoleDenom k t).re
          ≤ t ^ 2 / ((1 + ((k : ℝ) * t) ^ 2) * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hq
      _ ≤ ((((k - 2 : ℕ) : ℝ) ^ 2)⁻¹ * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2)) /
            ((1 + ((k : ℝ) * t) ^ 2) * (1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2)) :=
        div_le_div_of_nonneg_right h2 (by positivity)
      _ = (((k - 2 : ℕ) : ℝ) ^ 2)⁻¹ * (1 + ((k : ℝ) * t) ^ 2)⁻¹ := by
        have hne : 1 + (((k - 2 : ℕ) : ℝ) * t) ^ 2 ≠ 0 := by positivity
        field_simp [hne]

theorem leadingPoleIntegral_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < leadingPoleIntegral k := by
  unfold leadingPoleIntegral
  refine mul_pos (by positivity) ?_
  have hint := integrable_inv_zetaPoleDenom_re hk
  have hnonneg : 0 ≤ᵐ[volume] (fun t : ℝ => ((zetaPoleDenom k t).re)⁻¹) :=
    Eventually.of_forall (fun t => inv_nonneg.mpr (zetaPoleDenom_re_pos k t).le)
  have hub_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (zetaPoleDenom k t).re ≤ (1 + (k : ℝ) ^ 2) ^ (k + 1) := by
    intro t ht
    have hsq : zetaPoleDenomSq k t ≤ ((1 + (k : ℝ) ^ 2) ^ (k + 1)) ^ 2 := by
      unfold zetaPoleDenomSq
      calc
        ∏ j : Fin (k + 1), (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2)
            ≤ ∏ _j : Fin (k + 1), (1 + (k : ℝ) ^ 2) := by
          refine real_prod_le_prod Finset.univ _ _ (fun j _ => by positivity) (fun j _ => ?_)
          have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
          have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have habs : |(k : ℝ) - 2 * (j.val : ℝ)| ≤ (k : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have hmul : (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2 ≤ (k : ℝ) ^ 2 := by
            rw [mul_pow, ← sq_abs ((k : ℝ) - 2 * (j.val : ℝ))]
            have hsqk : |(k : ℝ) - 2 * (j.val : ℝ)| ^ 2 ≤ (k : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith [sq_nonneg t]
          linarith
        _ = (1 + (k : ℝ) ^ 2) ^ (k + 1) := by simp
        _ ≤ ((1 + (k : ℝ) ^ 2) ^ (k + 1)) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (1 + (k : ℝ) ^ 2) ^ (k + 1) :=
            one_le_pow₀ (by linarith [sq_nonneg (k : ℝ)])
          nlinarith
    rw [zetaPoleDenom_re_eq_sqrt]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
  let c₀ : ℝ := ((1 + (k : ℝ) ^ 2) ^ (k + 1))⁻¹
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hle_set :
      ∫ _t in Set.Icc (0 : ℝ) 1, c₀ ≤
        ∫ t in Set.Icc (0 : ℝ) 1, ((zetaPoleDenom k t).re)⁻¹ := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc (fun t ht => ?_)
    exact inv_anti₀ (zetaPoleDenom_re_pos k t) (hub_on t ht)
  have hconst_int : ∫ _t in Set.Icc (0 : ℝ) 1, c₀ = c₀ := by
    simp
  have hset_le_univ :
      ∫ t in Set.Icc (0 : ℝ) 1, ((zetaPoleDenom k t).re)⁻¹ ≤
        ∫ t : ℝ, ((zetaPoleDenom k t).re)⁻¹ :=
    setIntegral_le_integral hint hnonneg
  linarith

theorem subleadingPoleIntegral_neg {k : ℕ} (hk : 3 ≤ k) :
    subleadingPoleIntegral k < 0 := by
  unfold subleadingPoleIntegral
  suffices hpos : 0 < ∫ t : ℝ, t ^ 2 / (zetaPoleDenom k t).re by
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    nlinarith
  have hint := integrable_sq_div_zetaPoleDenom_re hk
  have hnonneg : 0 ≤ᵐ[volume] (fun t : ℝ => t ^ 2 / (zetaPoleDenom k t).re) :=
    Eventually.of_forall (fun t => div_nonneg (sq_nonneg t) (zetaPoleDenom_re_pos k t).le)
  have hub_on : ∀ t ∈ Set.Icc (1 : ℝ) 2,
      (zetaPoleDenom k t).re ≤ (1 + 4 * (k : ℝ) ^ 2) ^ (k + 1) := by
    intro t ht
    have hsq : zetaPoleDenomSq k t ≤ ((1 + 4 * (k : ℝ) ^ 2) ^ (k + 1)) ^ 2 := by
      unfold zetaPoleDenomSq
      calc
        ∏ j : Fin (k + 1), (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2)
            ≤ ∏ _j : Fin (k + 1), (1 + 4 * (k : ℝ) ^ 2) := by
          refine real_prod_le_prod Finset.univ _ _ (fun j _ => by positivity) (fun j _ => ?_)
          have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
          have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have habs : |(k : ℝ) - 2 * (j.val : ℝ)| ≤ (k : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
          have hmul : (((k : ℝ) - 2 * (j.val : ℝ)) * t) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
            rw [mul_pow, ← sq_abs ((k : ℝ) - 2 * (j.val : ℝ))]
            have hsqk : |(k : ℝ) - 2 * (j.val : ℝ)| ^ 2 ≤ (k : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith [sq_nonneg t]
          linarith
        _ = (1 + 4 * (k : ℝ) ^ 2) ^ (k + 1) := by simp
        _ ≤ ((1 + 4 * (k : ℝ) ^ 2) ^ (k + 1)) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (1 + 4 * (k : ℝ) ^ 2) ^ (k + 1) :=
            one_le_pow₀ (by linarith [sq_nonneg (k : ℝ)])
          nlinarith
    rw [zetaPoleDenom_re_eq_sqrt]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
  let c₀ : ℝ := ((1 + 4 * (k : ℝ) ^ 2) ^ (k + 1))⁻¹
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hle_set :
      ∫ _t in Set.Icc (1 : ℝ) 2, c₀ ≤
        ∫ t in Set.Icc (1 : ℝ) 2, t ^ 2 / (zetaPoleDenom k t).re := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc (fun t ht => ?_)
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
    calc
      c₀ = 1 / ((1 + 4 * (k : ℝ) ^ 2) ^ (k + 1)) := by dsimp [c₀]; ring
      _ ≤ 1 / (zetaPoleDenom k t).re :=
        one_div_le_one_div_of_le (zetaPoleDenom_re_pos k t) (hub_on t ht)
      _ ≤ t ^ 2 / (zetaPoleDenom k t).re :=
        div_le_div_of_nonneg_right ht2 (zetaPoleDenom_re_pos k t).le
  have hconst_int : ∫ _t in Set.Icc (1 : ℝ) 2, c₀ = c₀ := by
    simp
    ring
  have hset_le_univ :
      ∫ t in Set.Icc (1 : ℝ) 2, t ^ 2 / (zetaPoleDenom k t).re ≤
        ∫ t : ℝ, t ^ 2 / (zetaPoleDenom k t).re :=
    setIntegral_le_integral hint hnonneg
  linarith

end

end TruthMines.Results.BeyondEndoscopySymPower
