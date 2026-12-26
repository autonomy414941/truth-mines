/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TruthMines.Results.BeyondEndoscopySymPower.ZetaVerticalBounds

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

/-! ## 3. Vertical Mellin–Barnes Rescaling and Pole-Cancellation Limit Theorems -/

/-- The $(k + 1)$-fold symmetric-power Riemann zeta product along the vertical line through `s_B`,
parametrized by real height `t` (`w = i t`):
$\Phi_k(s_B, i t) = \prod_{j = 0}^k \zeta\bigl(s_B - i (k - 2j) t\bigr)$. -/
def symZetaVerticalProd (k : ℕ) (s_B : ℂ) (t : ℝ) : ℂ :=
  ∏ j : Fin (k + 1),
    riemannZeta (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))

lemma symZetaVerticalProd_neg (k : ℕ) (s_B : ℂ) (t : ℝ) :
    symZetaVerticalProd k s_B (-t) = symZetaVerticalProd k s_B t := by
  unfold symZetaVerticalProd
  refine (Equiv.prod_comp Fin.revPerm
    (fun j : Fin (k + 1) =>
      riemannZeta (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * (-t) : ℝ) : ℂ)))).symm.trans ?_
  refine Finset.prod_congr rfl (fun j _ => ?_)
  change riemannZeta (s_B - Complex.I * ((((k : ℝ) - 2 * ((Fin.rev j).val : ℝ)) * (-t) : ℝ) : ℂ)) = _
  rw [shift_rev_eq_neg]
  congr 2
  push_cast
  ring

/-- Because `symZetaVerticalProd k s_B` is even in `t`, integrating against any kernel `K` on `ℝ`
equals integrating against its even part `t ↦ (K t + K (-t)) / 2`. -/
lemma integral_even_part_symZetaVerticalProd (k : ℕ) (s_B : ℂ) (K : ℝ → ℂ)
    (hint : Integrable (fun t : ℝ => K t * symZetaVerticalProd k s_B t)) :
    ∫ t : ℝ, K t * symZetaVerticalProd k s_B t =
      ∫ t : ℝ, ((K t + K (-t)) / 2) * symZetaVerticalProd k s_B t := by
  have hneg_eq :
      ∫ t : ℝ, K (-t) * symZetaVerticalProd k s_B t =
        ∫ t : ℝ, K t * symZetaVerticalProd k s_B t := by
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => K t * symZetaVerticalProd k s_B t) (-1 : ℝ)
    have hsimp :
        (∫ x : ℝ, K ((-1 : ℝ) * x) * symZetaVerticalProd k s_B ((-1 : ℝ) * x)) =
          ∫ t : ℝ, K (-t) * symZetaVerticalProd k s_B t := by
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      dsimp only
      have hm : (-1 : ℝ) * t = -t := by ring
      rw [hm, symZetaVerticalProd_neg]
    rw [hsimp] at hcomp
    simpa using hcomp
  have hint_neg : Integrable (fun t : ℝ => K (-t) * symZetaVerticalProd k s_B t) := by
    have h1 : Integrable (fun t : ℝ => K ((-1 : ℝ) • t) * symZetaVerticalProd k s_B ((-1 : ℝ) • t)) :=
      (integrable_comp_smul_iff volume
        (fun t : ℝ => K t * symZetaVerticalProd k s_B t) (by norm_num : (-1 : ℝ) ≠ 0)).mpr hint
    refine h1.congr (Eventually.of_forall (fun t => ?_))
    dsimp only
    have hm : (-1 : ℝ) • t = -t := by simp
    rw [hm, symZetaVerticalProd_neg]
  have hrew :
      (fun t : ℝ => ((K t + K (-t)) / 2) * symZetaVerticalProd k s_B t) =
        fun t : ℝ =>
          ((1 : ℂ) / 2) * (K t * symZetaVerticalProd k s_B t) +
            ((1 : ℂ) / 2) * (K (-t) * symZetaVerticalProd k s_B t) := by
    funext t; ring
  rw [hrew, integral_add (hint.const_mul _) (hint_neg.const_mul _),
    integral_const_mul, integral_const_mul, hneg_eq]
  ring

/-- Any logarithmic power `(1 + log(1 + c |u|))^m / (1 + u^2)` (`c ≥ 0`) is integrable on `ℝ`. -/
lemma integrable_log_pow_div_one_add_sq (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    Integrable (fun u : ℝ => (1 + Real.log (1 + c * |u|)) ^ m / (1 + u ^ 2)) := by
  let C₀ : ℝ := 2 * (m : ℝ) + 3
  let B : ℝ := 2 * (C₀ ^ m) * ((1 + c) ^ ((1 : ℝ) / 2))
  have hbase : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(3 : ℝ) / 2)) volume := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < (3 : ℝ) / 2 := by simp; norm_num
    simpa [neg_div] using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3 : ℝ) / 2) hdim)
  refine (hbase.const_mul B).mono' ?_ ?_
  · have hcont : Continuous (fun u : ℝ => (1 + Real.log (1 + c * |u|)) ^ m / (1 + u ^ 2)) := by
      refine Continuous.div ?_ (by fun_prop) (fun u => by positivity)
      refine Continuous.pow (continuous_const.add ?_) m
      refine (by fun_prop : Continuous (fun u : ℝ => 1 + c * |u|)).log (fun u => ?_)
      have hcu : 0 ≤ c * |u| := mul_nonneg hc (abs_nonneg u)
      linarith
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall (fun u => ?_)
    let x : ℝ := 1 + c * |u|
    have hx_ge1 : 1 ≤ x := by
      have : 0 ≤ c * |u| := mul_nonneg hc (abs_nonneg u)
      dsimp [x]; linarith
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
    have hval_nonneg : 0 ≤ (1 + Real.log x) ^ m / (1 + u ^ 2) :=
      div_nonneg (pow_nonneg (by linarith) m) (by positivity)
    change ‖(1 + Real.log x) ^ m / (1 + u ^ 2)‖ ≤ B * ((1 + ‖u‖) ^ (-(3 : ℝ) / 2))
    rw [Real.norm_of_nonneg hval_nonneg, Real.norm_eq_abs]
    let p : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hlog_le : 1 + Real.log x ≤ C₀ * (x ^ p) := by
      have hexp := Real.add_one_le_exp (p * Real.log x)
      have hrpow_eq : Real.exp (p * Real.log x) = x ^ p := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      rw [hrpow_eq] at hexp
      have h1_le_xp : 1 ≤ x ^ p := Real.one_le_rpow hx_ge1 hp_pos.le
      have hmul : Real.log x ≤ (2 * ((m : ℝ) + 1)) * (x ^ p) := by
        have hpos_den : 0 < 2 * ((m : ℝ) + 1) := by positivity
        have hxp : p * Real.log x ≤ x ^ p := by linarith
        have hmul2 := mul_le_mul_of_nonneg_left hxp hpos_den.le
        have hcancel : (2 * ((m : ℝ) + 1)) * (p * Real.log x) = Real.log x := by
          dsimp [p]; field_simp [hpos_den.ne']
        rwa [hcancel] at hmul2
      dsimp [C₀]
      nlinarith
    have hpow_le : (1 + Real.log x) ^ m ≤ (C₀ ^ m) * (x ^ ((1 : ℝ) / 2)) := by
      calc
        (1 + Real.log x) ^ m ≤ (C₀ * (x ^ p)) ^ m :=
          pow_le_pow_left₀ (by linarith) hlog_le m
        _ = (C₀ ^ m) * ((x ^ p) ^ m) := mul_pow _ _ _
        _ = (C₀ ^ m) * (x ^ (p * (m : ℝ))) := by
          rw [← Real.rpow_natCast (x ^ p) m, ← Real.rpow_mul hx_pos.le]
        _ ≤ (C₀ ^ m) * (x ^ ((1 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 ?_) (by dsimp [C₀]; positivity)
          dsimp [p]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
    have hx_le : x ≤ (1 + c) * (1 + |u|) := by
      dsimp [x]
      nlinarith [abs_nonneg u]
    have hx_half : x ^ ((1 : ℝ) / 2) ≤ ((1 + c) ^ ((1 : ℝ) / 2)) * ((1 + |u|) ^ ((1 : ℝ) / 2)) := by
      calc
        x ^ ((1 : ℝ) / 2) ≤ ((1 + c) * (1 + |u|)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hx_pos.le hx_le (by norm_num)
        _ = ((1 + c) ^ ((1 : ℝ) / 2)) * ((1 + |u|) ^ ((1 : ℝ) / 2)) :=
          Real.mul_rpow (by linarith) (by positivity)
    have hden : (1 + |u|) ^ (2 : ℕ) ≤ 2 * (1 + u ^ 2) := by
      have hsq : (|u| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith
    have hinv_le : (1 + u ^ 2)⁻¹ ≤ 2 * ((1 + |u|) ^ (-(2 : ℝ))) := by
      have h1u_pos : 0 < 1 + |u| := by positivity
      have hr2 : (1 + |u|) ^ (-(2 : ℝ)) = (((1 + |u|) ^ (2 : ℕ))⁻¹) := by
        rw [Real.rpow_neg h1u_pos.le]
        norm_num
      rw [hr2]
      have hdiv : ((1 + u ^ 2)⁻¹) ≤ 2 / ((1 + |u|) ^ (2 : ℕ)) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      simpa [div_eq_mul_inv] using hdiv
    calc
      (1 + Real.log x) ^ m / (1 + u ^ 2)
          = ((1 + Real.log x) ^ m) * ((1 + u ^ 2)⁻¹) := div_eq_mul_inv _ _
      _ ≤ ((C₀ ^ m) * (((1 + c) ^ ((1 : ℝ) / 2)) * ((1 + |u|) ^ ((1 : ℝ) / 2)))) *
            (2 * ((1 + |u|) ^ (-(2 : ℝ)))) := by
        refine mul_le_mul (hpow_le.trans (mul_le_mul_of_nonneg_left hx_half (by dsimp [C₀]; positivity)))
          hinv_le (by positivity) (by dsimp [C₀]; positivity)
      _ = B * (((1 + |u|) ^ ((1 : ℝ) / 2)) * ((1 + |u|) ^ (-(2 : ℝ)))) := by
        dsimp [B]; ring
      _ = B * ((1 + |u|) ^ (-(3 : ℝ) / 2)) := by
        congr 1
        rw [← Real.rpow_add (by positivity)]
        norm_num

/-- For any fixed `s_B` with `1 < s_B.re`, `riemannZeta (s_B - i y)` is uniformly bounded on `y ∈ ℝ`
by `(s_B.re - 1)⁻¹ + 1 / 2 + 1 / 6 * ((s_B.re + 1)^2)`? Even simpler: by the Dirichlet series
`∑' n, (n + 1)^(-s_B.re) = riemannZeta (s_B.re)`! -/
lemma norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (1 / (s.re - 1)) + 1 := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re))) :=
    (Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-s.re))) :=
    (summable_nat_add_iff 1).mpr h1
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hc : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_neg hpos.le]
  have hsumm_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm_bounded h2 hterm
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hpartial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ (-s.re)) ≤ 1 + (1 / (s.re - 1)) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_zero]
      have hpos0 : 0 < s.re - 1 := by linarith
      have : 0 ≤ 1 / (s.re - 1) := by positivity
      linarith
    | succ M ih =>
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow]
        have hpos0 : 0 < s.re - 1 := by linarith
        have : 0 ≤ 1 / (s.re - 1) := by positivity
        linarith
      · have htele : ∀ m : ℕ, 1 ≤ m →
            (((m + 1 : ℕ) : ℝ) ^ (-s.re)) ≤
              (((m : ℝ) ^ (1 - s.re)) - (((m + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hsub_pos : 0 < s.re - 1 := by linarith
          have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
              HasDerivAt (fun t : ℝ => -(t ^ (1 - s.re)) / (s.re - 1)) (x ^ (-s.re)) x := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
            have hd := ((Real.hasDerivAt_rpow_const (p := 1 - s.re) (Or.inl hx_pos.ne')).neg).div_const (s.re - 1)
            refine hd.congr_deriv ?_
            have hexp : 1 - s.re - 1 = -s.re := by ring
            rw [hexp]
            field_simp [hsub_pos.ne']
            ring
          have hint : IntervalIntegrable (fun x : ℝ => x ^ (-s.re)) volume (m : ℝ) ((m : ℝ) + 1) := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
            refine (continuousOn_of_forall_continuousAt (fun x hx => ?_)).integrableOn_Icc
            exact Real.continuousAt_rpow_const x (-s.re) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          have hrhs : (-( ((m : ℝ) + 1) ^ (1 - s.re)) / (s.re - 1)) - (-( (m : ℝ) ^ (1 - s.re)) / (s.re - 1)) =
              (((m : ℝ) ^ (1 - s.re)) - (((m + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
            rw [hcast]; ring
          rw [← hrhs, ← hftc]
          have hconst : (((m + 1 : ℕ) : ℝ) ^ (-s.re)) =
              ∫ _x : ℝ in (m : ℝ)..((m : ℝ) + 1), (((m + 1 : ℕ) : ℝ) ^ (-s.re)) := by simp
          rw [hconst]
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint (fun x hx => ?_)
          rw [hcast]
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm_pos hx.1) hx.2 (by linarith)
        have hsum_tele : ∀ K : ℕ,
            ∑ n ∈ Finset.range (K + 1), (((n + 1 : ℕ) : ℝ) ^ (-s.re)) ≤
              1 + (1 - (((K + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
          intro K
          induction K with
          | zero => simp
          | succ K ihK =>
            rw [Finset.sum_range_succ]
            have ht := htele (K + 1) (by omega)
            have hcombine :
                (1 - (((K + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) +
                  ((((K + 1 : ℕ) : ℝ) ^ (1 - s.re)) - (((K + 1 + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) =
                (1 - (((K + 1 + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by ring
            linarith
        have hst := hsum_tele M
        have hnonneg : 0 ≤ (((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) :=
          div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
        have hdiv_eq : (1 - (((M + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) =
            1 / (s.re - 1) - (((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) := by ring
        linarith
  calc
    ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsumm_c.norm
    _ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := Summable.tsum_le_tsum hterm hsumm_c.norm h2
    _ ≤ 1 / (s.re - 1) + 1 := by
      have hlim := le_of_tendsto h2.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)
      linarith

/-- For any continuous kernel `K : ℝ → ℂ` with `‖K t‖ ≤ C / (1 + t^2)` and any `s_B` with
`1 < s_B.re`, `t ↦ K t * symZetaVerticalProd k s_B t` is integrable on `ℝ`. -/
lemma integrable_verticalMellin (k : ℕ) {s_B : ℂ} (hs : 1 < s_B.re) {K : ℝ → ℂ}
    (hK_cont : Continuous K) {C : ℝ} (hC : 0 ≤ C)
    (hK_bnd : ∀ t : ℝ, ‖K t‖ ≤ C / (1 + t ^ 2)) :
    Integrable (fun t : ℝ => K t * symZetaVerticalProd k s_B t) := by
  let Bz : ℝ := 1 / (s_B.re - 1) + 1
  have hBz : 0 ≤ Bz := by
    have : 0 < s_B.re - 1 := by linarith
    dsimp [Bz]; positivity
  have h0 : (1 : ℝ) ≠ 0 := one_ne_zero
  refine ((integrable_inv_one_add_mul_sq h0).const_mul (C * (Bz ^ (k + 1)))).mono' ?_ ?_
  · refine (hK_cont.mul ?_).aestronglyMeasurable
    unfold symZetaVerticalProd
    refine continuous_finsetProd Finset.univ (fun j _ => ?_)
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    have hne : s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ) ≠ 1 := by
      intro hEq
      have hre := congrArg Complex.re hEq
      simp at hre
      linarith
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun t : ℝ => s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))
      (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop : Continuous (fun t : ℝ =>
        s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))).continuousAt
  · refine Eventually.of_forall (fun t => ?_)
    rw [norm_mul, show symZetaVerticalProd k s_B t =
        ∏ j : Fin (k + 1), riemannZeta (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ)) from rfl,
      norm_prod]
    have hprod_le :
        ∏ j : Fin (k + 1), ‖riemannZeta (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))‖ ≤
          ∏ _j : Fin (k + 1), Bz := by
      refine real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      have hre : (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ)).re = s_B.re := by
        simp
      have hs' : 1 < (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ)).re := by
        rw [hre]; exact hs
      simpa [Bz, hre] using norm_riemannZeta_le_of_one_lt_re hs'
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    calc
      ‖K t‖ * ∏ j : Fin (k + 1),
          ‖riemannZeta (s_B - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))‖
          ≤ (C / (1 + t ^ 2)) * (Bz ^ (k + 1)) :=
        mul_le_mul (hK_bnd t) hprod_le (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
          (div_nonneg hC (by positivity))
      _ = (C * (Bz ^ (k + 1))) * ((1 + (1 * t) ^ 2)⁻¹) := by
        rw [one_mul, div_eq_mul_inv]; ring

/-- Uniform pointwise bounds on a single rescaled zeta factor `ε * ζ(1 + ε - i m ε u)` for
`ε ∈ (0, 1/2]` and `|m| ≤ K` (`1 ≤ K`). -/
private lemma exists_rescaled_zeta_factor_bounds (K : ℝ) (hK : 1 ≤ K) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {ε m u : ℝ}, 0 < ε → ε ≤ (1 : ℝ) / 2 → |m| ≤ K →
        (‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) - Complex.I * ((m * ε * u : ℝ) : ℂ))‖ ≤
          C₁ * (1 + Real.log (1 + K * |u|))) ∧
        (|m * ε * u| ≤ 1 →
          ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) - Complex.I * ((m * ε * u : ℝ) : ℂ))‖ ≤
            C₁ / Real.sqrt (1 + (m * u) ^ 2)) ∧
        (1 ≤ |m| → 1 ≤ K * |ε * u| →
          ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) - Complex.I * ((m * ε * u : ℝ) : ℂ))‖ ≤
            (C₁ * K) * ε * (1 + Real.log (1 + K * |u|))) := by
  obtain ⟨M₂, _, hM₂_ge1, _, hM₂⟩ := exists_zetaMulSubOne_ball_bounds 2 (by norm_num)
  let C₁ : ℝ := max M₂ 6
  have hC₁_ge1 : 1 ≤ C₁ := le_trans hM₂_ge1 (le_max_left _ _)
  have hC₁_geM : M₂ ≤ C₁ := le_max_left _ _
  have hC₁_ge6 : 6 ≤ C₁ := le_max_right _ _
  refine ⟨C₁, hC₁_ge1, ?_⟩
  intro ε m u hε0 hε_half hmK
  let s : ℂ := 1 + (ε : ℂ) - Complex.I * ((m * ε * u : ℝ) : ℂ)
  have hs_ne : s ≠ 1 := by
    intro hEq
    have hre := congrArg Complex.re hEq
    simp [s] at hre
    linarith
  have hlog_ge1 : 1 ≤ 1 + Real.log (1 + K * |u|) := by
    have : 0 ≤ K * |u| := mul_nonneg (by linarith) (abs_nonneg u)
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + K * |u|)]
  have hnear : |m * ε * u| ≤ 1 →
      ‖(ε : ℂ) * riemannZeta s‖ ≤ C₁ / Real.sqrt (1 + (m * u) ^ 2) := by
    intro hsmall
    let z : ℂ := (ε : ℂ) * (1 - Complex.I * ((m * u : ℝ) : ℂ))
    have hs_eq : s = 1 + z := by
      dsimp [s, z]; push_cast; ring
    have hz_norm : ‖z‖ ≤ 2 := by
      have hz_eq : z = (ε : ℂ) - Complex.I * ((m * ε * u : ℝ) : ℂ) := by
        dsimp [z]; push_cast; ring
      rw [hz_eq]
      calc
        ‖(ε : ℂ) - Complex.I * ((m * ε * u : ℝ) : ℂ)‖
            ≤ ‖(ε : ℂ)‖ + ‖Complex.I * ((m * ε * u : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ε + |m * ε * u| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hε0.le, Real.norm_eq_abs]
        _ ≤ 2 := by linarith
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hs_ne
      rw [hs_eq, h0, add_zero]
    have hmul_eq : (ε : ℂ) * riemannZeta s =
        zetaMulSubOne (1 + z) / (1 - Complex.I * ((m * u : ℝ) : ℂ)) := by
      rw [hs_eq, riemannZeta_eq_zetaMulSubOne_div (by rw [← hs_eq]; exact hs_ne)]
      have hsub : 1 + z - 1 = (ε : ℂ) * (1 - Complex.I * ((m * u : ℝ) : ℂ)) := by
        dsimp [z]; ring
      rw [hsub]
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
      have hden_ne : (1 - Complex.I * ((m * u : ℝ) : ℂ)) ≠ 0 := by
        intro hd
        apply hz_ne
        dsimp [z]; rw [hd, mul_zero]
      field_simp [hε_ne, hden_ne]
    have hden_norm : ‖(1 : ℂ) - Complex.I * ((m * u : ℝ) : ℂ)‖ = Real.sqrt (1 + (m * u) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    rw [hmul_eq, norm_div, hden_norm]
    exact div_le_div_of_nonneg_right ((hM₂ z hz_norm).1.trans hC₁_geM) (Real.sqrt_nonneg _)
  have hfar : (1 : ℝ) / 2 ≤ |m * ε * u| →
      ‖(ε : ℂ) * riemannZeta s‖ ≤ C₁ * ε * (1 + Real.log (1 + K * |u|)) := by
    intro hbig
    have hs_alt : s = 1 + (ε : ℂ) + Complex.I * ((-(m * ε * u) : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    have hbig' : (1 : ℝ) / 2 ≤ |-(m * ε * u)| := by simpa only [abs_neg] using hbig
    have hz_log := norm_riemannZeta_one_add_le_log hε0.le (by linarith) hbig'
    rw [← hs_alt] at hz_log
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hlog_mono : Real.log (1 + |-(m * ε * u)|) ≤ Real.log (1 + K * |u|) := by
      refine Real.log_le_log (by positivity) ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hε0]
      have h1 : |m| * ε ≤ K * 1 := mul_le_mul hmK (by linarith) hε0.le (by linarith)
      nlinarith [abs_nonneg u]
    calc
      ε * ‖riemannZeta s‖ ≤ ε * (6 * (1 + Real.log (1 + |-(m * ε * u)|))) :=
        mul_le_mul_of_nonneg_left hz_log hε0.le
      _ ≤ ε * (C₁ * (1 + Real.log (1 + K * |u|))) := by
        refine mul_le_mul_of_nonneg_left ?_ hε0.le
        have hlog1_nonneg : 0 ≤ 1 + Real.log (1 + |-(m * ε * u)|) := by
          linarith [Real.log_nonneg (by linarith [abs_nonneg (-(m * ε * u))] : 1 ≤ 1 + |-(m * ε * u)|)]
        exact mul_le_mul hC₁_ge6 (by linarith) hlog1_nonneg (by linarith)
      _ = C₁ * ε * (1 + Real.log (1 + K * |u|)) := by ring
  refine ⟨?_, hnear, ?_⟩
  · by_cases hcase : |m * ε * u| ≤ 1
    · have h1 := hnear hcase
      have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + (m * u) ^ 2) :=
        Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (m * u)])
      calc
        ‖(ε : ℂ) * riemannZeta s‖ ≤ C₁ / Real.sqrt (1 + (m * u) ^ 2) := h1
        _ ≤ C₁ / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hsqrt_ge1
        _ = C₁ * 1 := by ring
        _ ≤ C₁ * (1 + Real.log (1 + K * |u|)) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by linarith)
    · have hbig : (1 : ℝ) / 2 ≤ |m * ε * u| := by linarith
      calc
        ‖(ε : ℂ) * riemannZeta s‖ ≤ C₁ * ε * (1 + Real.log (1 + K * |u|)) := hfar hbig
        _ ≤ C₁ * 1 * (1 + Real.log (1 + K * |u|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = C₁ * (1 + Real.log (1 + K * |u|)) := by ring
  · intro hm1 hKεu
    by_cases hcase : (1 : ℝ) / 2 ≤ |m * ε * u|
    · calc
        ‖(ε : ℂ) * riemannZeta s‖ ≤ C₁ * ε * (1 + Real.log (1 + K * |u|)) := hfar hcase
        _ ≤ (C₁ * K) * ε * (1 + Real.log (1 + K * |u|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          refine mul_le_mul_of_nonneg_right ?_ hε0.le
          nlinarith
    · have hsmall : |m * ε * u| ≤ 1 := by linarith
      have h1 := hnear hsmall
      have hu_pos : 0 < |u| := by
        by_contra h0
        have hu0 : u = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg u))
        rw [hu0, mul_zero, abs_zero, mul_zero] at hKεu
        linarith
      have hsqrt_ge : |u| ≤ Real.sqrt (1 + (m * u) ^ 2) := by
        have hsq : u ^ 2 ≤ 1 + (m * u) ^ 2 := by
          have hm2 : 1 ≤ m ^ 2 := by
            have := sq_le_sq.mpr (by simpa using hm1 : |1| ≤ |m|)
            simpa using this
          have hmu2 : (m * u) ^ 2 = m ^ 2 * u ^ 2 := by ring
          rw [hmu2]
          nlinarith [sq_nonneg u]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      have hinv_u : 1 / |u| ≤ K * ε := by
        rw [div_le_iff₀ hu_pos]
        simpa [abs_mul, abs_of_pos hε0, mul_assoc] using hKεu
      calc
        ‖(ε : ℂ) * riemannZeta s‖ ≤ C₁ / Real.sqrt (1 + (m * u) ^ 2) := h1
        _ ≤ C₁ / |u| := div_le_div_of_nonneg_left (by linarith) hu_pos hsqrt_ge
        _ = C₁ * (1 / |u|) := by ring
        _ ≤ C₁ * (K * ε) := mul_le_mul_of_nonneg_left hinv_u (by linarith)
        _ = (C₁ * K) * ε * 1 := by ring
        _ ≤ (C₁ * K) * ε * (1 + Real.log (1 + K * |u|)) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)

/-- Pointwise limit as `ε → 0⁺` of the rescaled $(k + 1)$-fold symmetric-power zeta product
`ε^(k + 1) * symZetaVerticalProd k (1 + ε) (ε * u) → ((zetaPoleDenom k u).re)⁻¹`. -/
private lemma tendsto_rescaled_symZetaVerticalProd (k : ℕ) (u : ℝ) :
    Tendsto
      (fun ε : ℝ => ((ε : ℂ) ^ (k + 1)) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))
      (𝓝[>] 0) (𝓝 ((((zetaPoleDenom k u).re)⁻¹ : ℝ) : ℂ)) := by
  have hrew :
      (fun ε : ℝ => ((ε : ℂ) ^ (k + 1)) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ =>
          ∏ j : Fin (k + 1),
            (zetaMulSubOne (1 + (ε : ℂ) * (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ))) /
              (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    unfold symZetaVerticalProd
    have hpow : ((ε : ℂ) ^ (k + 1)) = ∏ _j : Fin (k + 1), (ε : ℂ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    let a : ℝ := ((k : ℝ) - 2 * (j.val : ℝ)) * u
    let s : ℂ := 1 + (ε : ℂ) - Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * (ε * u)) : ℝ) : ℂ)
    have hs_ne : s ≠ 1 := by
      intro hEq
      have hre := congrArg Complex.re hEq
      simp [s] at hre
      linarith
    have hs_eq : s = 1 + (ε : ℂ) * (1 - Complex.I * (a : ℂ)) := by
      dsimp [s, a]; push_cast; ring
    change (ε : ℂ) * riemannZeta s =
      zetaMulSubOne (1 + (ε : ℂ) * (1 - Complex.I * (a : ℂ))) / (1 - Complex.I * (a : ℂ))
    rw [riemannZeta_eq_zetaMulSubOne_div hs_ne, hs_eq]
    have hden_ne : (1 : ℂ) - Complex.I * (a : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hsub : 1 + (ε : ℂ) * (1 - Complex.I * (a : ℂ)) - 1 =
        (ε : ℂ) * (1 - Complex.I * (a : ℂ)) := by ring
    rw [hsub]
    field_simp [hε_ne, hden_ne]
  have hprod_lim :
      Tendsto
        (fun ε : ℝ =>
          ∏ j : Fin (k + 1),
            (zetaMulSubOne (1 + (ε : ℂ) * (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ))) /
              (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ))))
        (𝓝[>] 0)
        (𝓝 (∏ j : Fin (k + 1),
          ((1 : ℂ) / (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ))))) := by
    refine tendsto_finsetProd Finset.univ (fun j _ => ?_)
    have hcont : Continuous (fun ε : ℝ =>
        zetaMulSubOne (1 + (ε : ℂ) * (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ)))) :=
      continuous_zetaMulSubOne.comp (by fun_prop)
    have hnum : Tendsto (fun ε : ℝ =>
        zetaMulSubOne (1 + (ε : ℂ) * (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ))))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [zetaMulSubOne_one] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hnum.div_const _
  have htarget :
      (∏ j : Fin (k + 1),
        ((1 : ℂ) / (1 - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * u : ℝ) : ℂ)))) =
        ((((zetaPoleDenom k u).re)⁻¹ : ℝ) : ℂ) := by
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
    change (zetaPoleDenom k u)⁻¹ = _
    nth_rw 1 [zetaPoleDenom_eq_ofReal_re]
    rw [Complex.ofReal_inv]
  rw [htarget] at hprod_lim
  exact hprod_lim.congr' hrew.symm

/-- **General leading order-$k$ Mellin–Barnes rescaling theorem** ($k \ge 1$):
for any continuous kernel `K : ℝ → ℂ` with `‖K t‖ ≤ C / (1 + t^2)`, as `ε → 0⁺`,
`ε^k * ((1 / 2π) ∫ K(t) Φ_k(1 + ε, i t) dt) → K(0) * I_{0, k}`. -/
theorem tendsto_verticalMellin_leading {k : ℕ} (hk : 1 ≤ k) {K : ℝ → ℂ}
    (hK_cont : Continuous K) {C : ℝ} (hC : 0 < C)
    (hK_bnd : ∀ t : ℝ, ‖K t‖ ≤ C / (1 + t ^ 2)) :
    Tendsto
      (fun ε : ℝ =>
        ((ε : ℂ) ^ k) *
          ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, K t * symZetaVerticalProd k (1 + (ε : ℂ)) t))
      (𝓝[>] 0)
      (𝓝 (K 0 * (leadingPoleIntegral k : ℂ))) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C₁, hC₁_ge1, hfac⟩ := exists_rescaled_zeta_factor_bounds (k : ℝ) hk_real
  let C_K : ℝ := C₁ * (k : ℝ)
  let B_near : ℝ := C * (C₁ ^ (k + 1))
  let B_far : ℝ := C * (((k : ℝ) ^ 2) + 1) * (C_K ^ 2) * (C₁ ^ (k - 1))
  let bound : ℝ → ℝ := fun u =>
    B_near * (((zetaPoleDenom k u).re)⁻¹) +
      B_far * ((1 + Real.log (1 + (k : ℝ) * |u|)) ^ (k + 1) / (1 + u ^ 2))
  let F : ℝ → ℝ → ℂ := fun ε u =>
    K (ε * u) * (((ε : ℂ) ^ (k + 1)) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))
  have hrew_int :
      (fun ε : ℝ =>
        ((ε : ℂ) ^ k) *
          ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, K t * symZetaVerticalProd k (1 + (ε : ℂ)) t)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ => (1 / (2 * (Real.pi : ℂ))) * ∫ u : ℝ, F ε u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => K t * symZetaVerticalProd k (1 + (ε : ℂ)) t) ε
    have habs : |ε⁻¹| = ε⁻¹ := abs_of_pos (inv_pos.mpr hε0)
    rw [habs, Complex.real_smul, Complex.ofReal_inv] at hcomp
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    have hint_eq :
        ∫ t : ℝ, K t * symZetaVerticalProd k (1 + (ε : ℂ)) t =
          (ε : ℂ) * ∫ u : ℝ, K (ε * u) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hε_ne, one_mul]
    rw [hint_eq, ← integral_const_mul]
    have hpull :
        ((ε : ℂ) ^ k) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ, (ε : ℂ) * (K (ε * u) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))) =
        (1 / (2 * (Real.pi : ℂ))) *
          (((ε : ℂ) ^ k) *
            ∫ u : ℝ, (ε : ℂ) * (K (ε * u) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))) := by
      ring
    rw [hpull, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
    dsimp [F]
    rw [pow_succ]
    ring
  have hbound_int : Integrable bound :=
    ((integrable_inv_zetaPoleDenom_re hk).const_mul B_near).add
      ((integrable_log_pow_div_one_add_sq (k : ℝ) (by positivity) (k + 1)).const_mul B_far)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    refine Continuous.aestronglyMeasurable ?_
    refine (hK_cont.comp (by fun_prop)).mul (continuous_const.mul ?_)
    unfold symZetaVerticalProd
    refine continuous_finsetProd Finset.univ (fun j _ => ?_)
    refine continuous_iff_continuousAt.mpr (fun u => ?_)
    have hne : (1 : ℂ) + (ε : ℂ) - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * (ε * u) : ℝ) : ℂ) ≠ 1 := by
      intro hEq
      have hre := congrArg Complex.re hEq
      simp at hre
      linarith
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (1 : ℂ) + (ε : ℂ) - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * (ε * u) : ℝ) : ℂ))
      (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop : Continuous _).continuousAt
  have hF_dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume, ‖F ε u‖ ≤ bound u := by
    have hnhds : Set.Ioc (0 : ℝ) ((1 : ℝ) / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [hnhds] with ε hε
    refine Eventually.of_forall (fun u => ?_)
    rcases hε with ⟨hε0, hε_half⟩
    dsimp [F, bound]
    rw [norm_mul]
    have hpow_prod :
        ((ε : ℂ) ^ (k + 1)) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u) =
          ∏ j : Fin (k + 1),
            ((ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
              Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))) := by
      unfold symZetaVerticalProd
      have hp : ((ε : ℂ) ^ (k + 1)) = ∏ _j : Fin (k + 1), (ε : ℂ) := by simp
      rw [hp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      congr 3
      push_cast
      ring
    rw [hpow_prod, norm_prod]
    have hm_le : ∀ j : Fin (k + 1), |(k : ℝ) - 2 * (j.val : ℝ)| ≤ (k : ℝ) := by
      intro j
      have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hk_abs_nonneg : 0 ≤ (k : ℝ) * |u| := by positivity
    have hnonneg_far : 0 ≤ B_far * ((1 + Real.log (1 + (k : ℝ) * |u|)) ^ (k + 1) / (1 + u ^ 2)) := by
      have : 0 ≤ B_far := by dsimp [B_far, C_K]; positivity
      have hlog0 : 0 ≤ Real.log (1 + (k : ℝ) * |u|) :=
        Real.log_nonneg (by linarith)
      exact mul_nonneg this (div_nonneg (pow_nonneg (by linarith) _) (by positivity))
    have hnonneg_near : 0 ≤ B_near * (((zetaPoleDenom k u).re)⁻¹) := by
      have : 0 ≤ B_near := by dsimp [B_near]; positivity
      exact mul_nonneg this (inv_nonneg.mpr (zetaPoleDenom_re_pos k u).le)
    by_cases hreg : (k : ℝ) * |ε * u| ≤ 1
    · have hK_le : ‖K (ε * u)‖ ≤ C := by
        calc
          ‖K (ε * u)‖ ≤ C / (1 + (ε * u) ^ 2) := hK_bnd (ε * u)
          _ ≤ C / 1 := div_le_div_of_nonneg_left hC.le zero_lt_one (by nlinarith [sq_nonneg (ε * u)])
          _ = C := div_one C
      have hprod_near :
          ∏ j : Fin (k + 1),
            ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
              Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
            (C₁ ^ (k + 1)) * (((zetaPoleDenom k u).re)⁻¹) := by
        calc
          ∏ j : Fin (k + 1),
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖
              ≤ ∏ j : Fin (k + 1),
                  (C₁ / Real.sqrt (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * u) ^ 2)) := by
            refine real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
            refine (hfac hε0 hε_half (hm_le j)).2.1 ?_
            have h1 : |((k : ℝ) - 2 * (j.val : ℝ)) * ε * u| =
                |(k : ℝ) - 2 * (j.val : ℝ)| * |ε * u| := by
              rw [mul_assoc, abs_mul]
            rw [h1]
            exact (mul_le_mul_of_nonneg_right (hm_le j) (abs_nonneg _)).trans hreg
          _ = (C₁ ^ (k + 1)) * (((zetaPoleDenom k u).re)⁻¹) := by
            simp only [div_eq_mul_inv]
            rw [Finset.prod_mul_distrib]
            have hc1 : (∏ _j : Fin (k + 1), C₁) = C₁ ^ (k + 1) := by simp
            rw [hc1]
            congr 1
            rw [Finset.prod_inv_distrib, zetaPoleDenom_re_eq_sqrt]
            congr 1
            unfold zetaPoleDenomSq
            symm
            exact Real.sqrt_prod Finset.univ (fun j _ => by positivity)
      have htot := mul_le_mul hK_le hprod_near
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hC.le
      dsimp [B_near] at htot ⊢
      linarith
    · have hreg_gt : 1 < (k : ℝ) * |ε * u| := lt_of_not_ge hreg
      have hu_ge : 1 / (k : ℝ) < |u| := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : |ε * u| ≤ |u| := by
          rw [abs_mul, abs_of_pos hε0]
          nlinarith [abs_nonneg u]
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      have h1u2_le : 1 + u ^ 2 ≤ (((k : ℝ) ^ 2) + 1) * (u ^ 2) := by
        have hku : 1 ≤ ((k : ℝ) ^ 2) * (u ^ 2) := by
          have hk_abs : 1 ≤ (k : ℝ) * |u| := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hu_ge
            linarith
          have hsq := pow_le_pow_left₀ zero_le_one hk_abs 2
          simpa [mul_pow, sq_abs] using hsq
        nlinarith [sq_nonneg u]
      have hK_far : ‖K (ε * u)‖ ≤ (C * (((k : ℝ) ^ 2) + 1)) / ((ε ^ 2) * (1 + u ^ 2)) := by
        have hu2_pos : 0 < u ^ 2 := by
          have : 0 < |u| := lt_trans (by positivity) hu_ge
          nlinarith [sq_abs u]
        have hεu2_pos : 0 < (ε * u) ^ 2 := by
          rw [mul_pow]; exact mul_pos (sq_pos_of_pos hε0) hu2_pos
        calc
          ‖K (ε * u)‖ ≤ C / (1 + (ε * u) ^ 2) := hK_bnd (ε * u)
          _ ≤ C / ((ε * u) ^ 2) :=
            div_le_div_of_nonneg_left hC.le hεu2_pos (by linarith)
          _ = (C * (u ^ 2)⁻¹) / (ε ^ 2) := by
            rw [mul_pow]; field_simp [hε0.ne', hu2_pos.ne']
          _ ≤ (C * ((((k : ℝ) ^ 2) + 1) / (1 + u ^ 2))) / (ε ^ 2) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
            rw [inv_le_iff_one_le_mul₀ hu2_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
          _ = (C * (((k : ℝ) ^ 2) + 1)) / ((ε ^ 2) * (1 + u ^ 2)) := by
            field_simp [hε0.ne']
      let i0 : Fin (k + 1) := ⟨0, by omega⟩
      let ik : Fin (k + 1) := ⟨k, by omega⟩
      have hne0k : i0 ≠ ik := by
        intro h; have hv := congrArg Fin.val h; dsimp [i0, ik] at hv; omega
      let S : Finset (Fin (k + 1)) := {i0, ik}
      let L : ℝ := 1 + Real.log (1 + (k : ℝ) * |u|)
      have hL_pos : 0 < L := by
        have : 0 ≤ Real.log (1 + (k : ℝ) * |u|) := Real.log_nonneg (by linarith)
        dsimp [L]; linarith
      have hprod_split :
          ∏ j : Fin (k + 1),
            ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
              Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
            (C_K ^ 2) * (C₁ ^ (k - 1)) * (ε ^ 2) * (L ^ (k + 1)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        have hS_card : S.card = 2 := Finset.card_pair hne0k
        have hcompl_card : (Finset.univ \ S).card = k - 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, hS_card, Finset.card_univ, Fintype.card_fin]
          omega
        have hcompl_le :
            ∏ j ∈ Finset.univ \ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
              (C₁ * L) ^ (k - 1) := by
          calc
            ∏ j ∈ Finset.univ \ S,
                ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                  Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖
                ≤ ∏ _j ∈ Finset.univ \ S, (C₁ * L) :=
              real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _)
                (fun j _ => (hfac hε0 hε_half (hm_le j)).1)
            _ = (C₁ * L) ^ (k - 1) := by simp [hcompl_card]
        have hS_le :
            ∏ j ∈ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
              (C_K * ε * L) ^ 2 := by
          calc
            ∏ j ∈ S,
                ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                  Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖
                ≤ ∏ _j ∈ S, (C_K * ε * L) := by
              refine real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j hj => ?_)
              have hmj : 1 ≤ |(k : ℝ) - 2 * (j.val : ℝ)| := by
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl
                · dsimp [i0]; simp [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)), hk_real]
                · dsimp [ik]
                  have : (k : ℝ) - 2 * (k : ℝ) = -(k : ℝ) := by ring
                  rw [this, abs_neg, abs_of_pos (by positivity)]
                  exact hk_real
              exact (hfac hε0 hε_half (hm_le j)).2.2 hmj hreg_gt.le
            _ = (C_K * ε * L) ^ 2 := by simp [hS_card]
        calc
          (∏ j ∈ Finset.univ \ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖) *
            (∏ j ∈ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖)
              ≤ ((C₁ * L) ^ (k - 1)) * ((C_K * ε * L) ^ 2) :=
            mul_le_mul hcompl_le hS_le
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
          _ = (C_K ^ 2) * (C₁ ^ (k - 1)) * (ε ^ 2) * (L ^ ((k - 1) + 2)) := by
            rw [mul_pow, mul_pow, mul_pow, pow_add]; ring
          _ = (C_K ^ 2) * (C₁ ^ (k - 1)) * (ε ^ 2) * (L ^ (k + 1)) := by
            have hk_add : (k - 1) + 2 = k + 1 := by omega
            rw [hk_add]
      have htot := mul_le_mul hK_far hprod_split
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      have hrhs_eq :
          ((C * (((k : ℝ) ^ 2) + 1)) / ((ε ^ 2) * (1 + u ^ 2))) *
            ((C_K ^ 2) * (C₁ ^ (k - 1)) * (ε ^ 2) * (L ^ (k + 1))) =
            B_far * (L ^ (k + 1) / (1 + u ^ 2)) := by
        dsimp [B_far]
        field_simp [hε0.ne']
      rw [hrhs_eq] at htot
      dsimp [L] at htot
      linarith
  have hF_lim : ∀ᵐ u ∂volume,
      Tendsto (fun ε : ℝ => F ε u) (𝓝[>] 0)
        (𝓝 (K 0 * ((((zetaPoleDenom k u).re)⁻¹ : ℝ) : ℂ))) := by
    refine Eventually.of_forall (fun u => ?_)
    dsimp [F]
    have hK0 : Tendsto (fun ε : ℝ => K (ε * u)) (𝓝[>] 0) (𝓝 (K 0)) := by
      have hc : Continuous (fun ε : ℝ => K (ε * u)) := hK_cont.comp (by fun_prop)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hK0.mul (tendsto_rescaled_symZetaVerticalProd k u)
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    hF_meas hF_dom hbound_int hF_lim
  have htarget :
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ u : ℝ, K 0 * ((((zetaPoleDenom k u).re)⁻¹ : ℝ) : ℂ)) =
        K 0 * (leadingPoleIntegral k : ℂ) := by
    rw [integral_const_mul]
    have hiof : (∫ u : ℝ, ((((zetaPoleDenom k u).re)⁻¹ : ℝ) : ℂ)) =
        (((∫ u : ℝ, ((zetaPoleDenom k u).re)⁻¹ : ℝ)) : ℂ) :=
      integral_ofReal (f := fun u : ℝ => ((zetaPoleDenom k u).re)⁻¹)
    rw [hiof]
    unfold leadingPoleIntegral
    push_cast
    ring
  exact ((hint_lim.const_mul (1 / (2 * (Real.pi : ℂ)))).congr' hrew_int.symm) |> fun h => by
    rwa [htarget] at h

/-- **Residual simple-pole theorem at $k = 2$**:
if `K_even : ℝ → ℝ` is continuous, strictly negative on `ℝ \ {0}`, `O(t^2)` near `0`, and
`O((1 + t^2)⁻¹)` at infinity, then as `ε → 0⁺`,
`ε * ((1 / 2π) ∫ K_even(t) Φ_2(1 + ε, i t) dt) → R < 0`. -/
theorem tendsto_verticalMellin_subleading_two {K_even : ℝ → ℝ}
    (hK_cont : Continuous K_even)
    (hK_neg : ∀ t : ℝ, t ≠ 0 → K_even t < 0)
    {C : ℝ} (hC : 0 < C)
    (hK_near : ∀ t : ℝ, |K_even t| ≤ C * t ^ 2)
    (hK_far : ∀ t : ℝ, |K_even t| ≤ C / (1 + t ^ 2)) :
    ∃ R : ℝ, R < 0 ∧
      Tendsto
        (fun ε : ℝ =>
          (ε : ℂ) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ, (K_even t : ℂ) * symZetaVerticalProd 2 (1 + (ε : ℂ)) t))
        (𝓝[>] 0)
        (𝓝 (R : ℂ)) := by
  obtain ⟨M₂, _, hM₂_ge1, _, hM₂⟩ := exists_zetaMulSubOne_ball_bounds 2 (by norm_num)
  let bound : ℝ → ℝ := fun t =>
    C * (M₂ ^ 2) * ((1 + t ^ 2)⁻¹) +
      (36 * C) * ((1 + Real.log (1 + 2 * |t|)) ^ 2 / (1 + t ^ 2))
  have hbound_int : Integrable bound :=
    (((integrable_inv_one_add_mul_sq one_ne_zero).congr
      (Eventually.of_forall (fun t => by simp))).const_mul (C * (M₂ ^ 2))).add
      ((integrable_log_pow_div_one_add_sq 2 (by norm_num) 2).const_mul (36 * C))
  let G : ℝ → ℝ → ℂ := fun ε t =>
    (K_even t : ℂ) *
      (riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ)) *
        riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)))
  let G₀_real : ℝ → ℝ := fun t =>
    if t = 0 then 0
    else K_even t * (‖riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ))‖ ^ 2)
  have hrew :
      (fun ε : ℝ =>
        (ε : ℂ) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, (K_even t : ℂ) * symZetaVerticalProd 2 (1 + (ε : ℂ)) t)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ =>
          ((ε : ℂ) * riemannZeta (1 + (ε : ℂ))) *
            ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, G ε t) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hprod_eq : ∀ t : ℝ,
        (K_even t : ℂ) * symZetaVerticalProd 2 (1 + (ε : ℂ)) t =
          riemannZeta (1 + (ε : ℂ)) * G ε t := by
      intro t
      unfold symZetaVerticalProd
      rw [Fin.prod_univ_three]
      dsimp [G]
      simp only [Nat.cast_zero, Nat.cast_one]
      have h0 : ((2 : ℝ) - 2 * 0) * t = 2 * t := by ring
      have h1 : ((2 : ℝ) - 2 * 1) * t = 0 := by ring
      have h2 : ((2 : ℝ) - 2 * 2) * t = -(2 * t) := by ring
      rw [h0, h1, h2]
      push_cast
      simp only [mul_zero, sub_zero, mul_neg, sub_neg_eq_add]
      ring
    simp_rw [hprod_eq, integral_const_mul]
    ring
  have hG_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_ofReal.comp hK_cont).mul (Continuous.mul ?_ ?_)
    · refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hne : (1 : ℂ) + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ) ≠ 1 := by
        intro hEq; have hre := congrArg Complex.re hEq; simp at hre; linarith
      exact ContinuousAt.comp (g := riemannZeta)
        (f := fun t : ℝ => (1 : ℂ) + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))
        (differentiableAt_riemannZeta hne).continuousAt
        (by fun_prop : Continuous _).continuousAt
    · refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hne : (1 : ℂ) + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) ≠ 1 := by
        intro hEq; have hre := congrArg Complex.re hEq; simp at hre; linarith
      exact ContinuousAt.comp (g := riemannZeta)
        (f := fun t : ℝ => (1 : ℂ) + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))
        (differentiableAt_riemannZeta hne).continuousAt
        (by fun_prop : Continuous _).continuousAt
  have hG_dom_pt : ∀ {ε : ℝ}, 0 < ε → ε ≤ (1 : ℝ) / 2 → ∀ t : ℝ, ‖G ε t‖ ≤ bound t := by
    intro ε hε0 hε_half t
    dsimp [G, bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg1 : 0 ≤ C * (M₂ ^ 2) * ((1 + t ^ 2)⁻¹) := by positivity
    have hnonneg2 : 0 ≤ (36 * C) * ((1 + Real.log (1 + 2 * |t|)) ^ 2 / (1 + t ^ 2)) := by
      have : 0 ≤ Real.log (1 + 2 * |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      positivity
    by_cases ht0 : t = 0
    · subst ht0
      have hk0 : |K_even 0| ≤ 0 := by simpa using hK_near 0
      have hk0' : |K_even 0| = 0 := le_antisymm hk0 (abs_nonneg _)
      rw [hk0', zero_mul]
      linarith
    · by_cases hsmall : |t| ≤ (1 : ℝ) / 2
      · have hz_minus : ‖riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))‖ ≤ M₂ / (2 * |t|) := by
          let z : ℂ := (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ)
          have hne : 1 + z ≠ 1 := by
            intro hEq; have hre := congrArg Complex.re hEq; simp [z] at hre; linarith
          have hznorm : ‖z‖ ≤ 2 := by
            calc
              ‖z‖ ≤ ‖(ε : ℂ)‖ + ‖Complex.I * ((2 * t : ℝ) : ℂ)‖ := norm_sub_le _ _
              _ = ε + 2 * |t| := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hε0.le, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
              _ ≤ 2 := by linarith
          have hden : 2 * |t| ≤ ‖z‖ := by
            have him : |z.im| = 2 * |t| := by simp [z, abs_mul]
            rw [← him]; exact Complex.abs_im_le_norm z
          have harg_eq : (1 : ℂ) + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ) = 1 + z := by
            dsimp [z]; ring
          rw [harg_eq, riemannZeta_eq_zetaMulSubOne_div hne, add_sub_cancel_left, norm_div]
          exact div_le_div₀ (by positivity) (hM₂ z hznorm).1
            (mul_pos two_pos (abs_pos.mpr ht0)) hden
        have hz_plus : ‖riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖ ≤ M₂ / (2 * |t|) := by
          let z : ℂ := (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
          have hne : 1 + z ≠ 1 := by
            intro hEq; have hre := congrArg Complex.re hEq; simp [z] at hre; linarith
          have hznorm : ‖z‖ ≤ 2 := by
            calc
              ‖z‖ ≤ ‖(ε : ℂ)‖ + ‖Complex.I * ((2 * t : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = ε + 2 * |t| := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hε0.le, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
              _ ≤ 2 := by linarith
          have hden : 2 * |t| ≤ ‖z‖ := by
            have him : |z.im| = 2 * |t| := by simp [z, abs_mul]
            rw [← him]; exact Complex.abs_im_le_norm z
          have harg_eq : (1 : ℂ) + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) = 1 + z := by
            dsimp [z]; ring
          rw [harg_eq, riemannZeta_eq_zetaMulSubOne_div hne, add_sub_cancel_left, norm_div]
          exact div_le_div₀ (by positivity) (hM₂ z hznorm).1
            (mul_pos two_pos (abs_pos.mpr ht0)) hden
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have h1t2 : 1 + t ^ 2 ≤ 2 := by
          have : t ^ 2 ≤ (1 : ℝ) / 4 := by
            have := pow_le_pow_left₀ (abs_nonneg t) hsmall 2
            rw [sq_abs] at this; linarith
          linarith
        have hinv_ge : (1 : ℝ) / 4 ≤ (1 + t ^ 2)⁻¹ := by
          calc
            (1 : ℝ) / 4 ≤ (1 : ℝ) / 2 := by norm_num
            _ ≤ 1 / (1 + t ^ 2) := one_div_le_one_div_of_le (by positivity) h1t2
            _ = (1 + t ^ 2)⁻¹ := one_div _
        have hprod :
            |K_even t| * (‖riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))‖ *
              ‖riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖) ≤
              C * (M₂ ^ 2) * ((1 : ℝ) / 4) := by
          calc
            |K_even t| * (‖riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))‖ *
                ‖riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖)
                ≤ (C * t ^ 2) * ((M₂ / (2 * |t|)) * (M₂ / (2 * |t|))) :=
              mul_le_mul (hK_near t)
                (mul_le_mul hz_minus hz_plus (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)
            _ = C * (M₂ ^ 2) * ((t ^ 2) / (4 * (|t| ^ 2))) := by ring
            _ = C * (M₂ ^ 2) * ((1 : ℝ) / 4) := by
              rw [sq_abs]; field_simp [ht2_pos.ne']
        have hle1 : C * (M₂ ^ 2) * ((1 : ℝ) / 4) ≤ C * (M₂ ^ 2) * ((1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        linarith
      · have hbig : (1 : ℝ) / 2 ≤ |2 * t| := by
          rw [abs_mul]; norm_num at hsmall ⊢; linarith
        have hz_plus := norm_riemannZeta_one_add_le_log hε0.le (by linarith) hbig
        have hz_minus :
            ‖riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))‖ ≤
              6 * (1 + Real.log (1 + 2 * |t|)) := by
          have hs_alt : (1 : ℂ) + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ) =
              1 + (ε : ℂ) + Complex.I * ((-(2 * t) : ℝ) : ℂ) := by push_cast; ring
          rw [hs_alt]
          have hbig' : (1 : ℝ) / 2 ≤ |-(2 * t)| := by simpa only [abs_neg] using hbig
          have h0 := norm_riemannZeta_one_add_le_log hε0.le (by linarith) hbig'
          simpa only [abs_neg, abs_mul, Nat.abs_ofNat] using h0
        have hz_plus' :
            ‖riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖ ≤
              6 * (1 + Real.log (1 + 2 * |t|)) := by
          simpa only [abs_mul, Nat.abs_ofNat] using hz_plus
        have hprod :
            |K_even t| * (‖riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))‖ *
              ‖riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖) ≤
              (36 * C) * ((1 + Real.log (1 + 2 * |t|)) ^ 2 / (1 + t ^ 2)) := by
          calc
            |K_even t| * (‖riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))‖ *
                ‖riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖)
                ≤ (C / (1 + t ^ 2)) * ((6 * (1 + Real.log (1 + 2 * |t|))) * (6 * (1 + Real.log (1 + 2 * |t|)))) :=
              mul_le_mul (hK_far t)
                (mul_le_mul hz_minus hz_plus' (norm_nonneg _)
                  (by have : 0 ≤ Real.log (1 + 2 * |t|) := Real.log_nonneg (by linarith [abs_nonneg t]); positivity))
                (by positivity) (by positivity)
            _ = (36 * C) * ((1 + Real.log (1 + 2 * |t|)) ^ 2 / (1 + t ^ 2)) := by ring
        linarith
  have hG_dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume, ‖G ε t‖ ≤ bound t := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact Eventually.of_forall (hG_dom_pt hε.1 hε.2)
  have hconj_zeta : ∀ t : ℝ, t ≠ 0 →
      riemannZeta (1 - Complex.I * ((2 * t : ℝ) : ℂ)) *
        riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ)) =
        ((‖riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    intro t _
    have harg : (1 : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ) =
        conj ((1 : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) := by
      rw [map_add, map_one, map_mul, conj_I, conj_ofReal]
      ring
    rw [harg, riemannZeta_conj, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hG_lim_pt : ∀ t : ℝ,
      Tendsto (fun ε : ℝ => G ε t) (𝓝[>] 0) (𝓝 ((G₀_real t : ℝ) : ℂ)) := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      have hk0 : K_even 0 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hK_near 0) (abs_nonneg _))
      dsimp [G, G₀_real]
      simp [hk0]
    · dsimp [G, G₀_real]
      simp only [ht0, ↓reduceIte]
      have hne_minus : (1 : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ) ≠ 1 := by
        intro hEq; have him := congrArg Complex.im hEq; simp at him; exact ht0 him
      have hne_plus : (1 : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) ≠ 1 := by
        intro hEq; have him := congrArg Complex.im hEq; simp at him; exact ht0 him
      have hc_minus : Tendsto (fun ε : ℝ => riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (riemannZeta (1 - Complex.I * ((2 * t : ℝ) : ℂ)))) := by
        have h1 : ContinuousAt (fun ε : ℝ => riemannZeta (1 + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))) 0 := by
          refine ContinuousAt.comp (g := riemannZeta)
            (f := fun ε : ℝ => (1 : ℂ) + (ε : ℂ) - Complex.I * ((2 * t : ℝ) : ℂ))
            (differentiableAt_riemannZeta (by simpa using hne_minus)).continuousAt ?_
          exact (by fun_prop : Continuous _).continuousAt
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      have hc_plus : Tendsto (fun ε : ℝ => riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ)))) := by
        have h1 : ContinuousAt (fun ε : ℝ => riemannZeta (1 + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))) 0 := by
          refine ContinuousAt.comp (g := riemannZeta)
            (f := fun ε : ℝ => (1 : ℂ) + (ε : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))
            (differentiableAt_riemannZeta (by simpa using hne_plus)).continuousAt ?_
          exact (by fun_prop : Continuous _).continuousAt
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_prod := (hc_minus.mul hc_plus).const_mul (K_even t : ℂ)
      rw [hconj_zeta t ht0, ← Complex.ofReal_mul] at hlim_prod
      exact hlim_prod
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    hG_meas hG_dom hbound_int (Eventually.of_forall hG_lim_pt)
  have hG₀_int : Integrable G₀_real := by
    refine hbound_int.mono' ?_ ?_
    · have hk0 : K_even 0 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hK_near 0) (abs_nonneg _))
      have heq : G₀_real = fun t : ℝ =>
          K_even t * (‖riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ))‖ ^ 2) := by
        funext t; dsimp [G₀_real]; split_ifs with ht0
        · subst ht0; simp [hk0]
        · rfl
      rw [heq]
      refine (hK_cont.aestronglyMeasurable).mul ?_
      have hcontOn : ContinuousOn (fun t : ℝ => riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ))) ({0}ᶜ) := by
        intro t ht
        have hne : (1 : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) ≠ 1 := by
          intro hEq; have him := congrArg Complex.im hEq; simp at him; exact ht him
        exact (ContinuousAt.comp (g := riemannZeta)
          (f := fun t : ℝ => (1 : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))
          (differentiableAt_riemannZeta hne).continuousAt
          (by fun_prop : Continuous _).continuousAt).continuousWithinAt
      exact (((continuous_pow 2).measurable.comp (continuous_norm.measurable.comp
        (measurable_of_continuousOn_compl_singleton 0 hcontOn)))).aestronglyMeasurable
    · refine Eventually.of_forall (fun t => ?_)
      have hlim_norm := (continuous_norm.tendsto ((G₀_real t : ℝ) : ℂ)).comp (hG_lim_pt t)
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖G ε t‖ ≤ bound t := by
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact hG_dom_pt hε.1 hε.2 t
      simpa [Complex.norm_real] using le_of_tendsto hlim_norm hev
  let R : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, G₀_real t
  have hR_neg : R < 0 := by
    dsimp [R]
    suffices hneg_int : ∫ t : ℝ, (-G₀_real t) > 0 by
      rw [integral_neg] at hneg_int
      have hpi : 0 < 1 / (2 * Real.pi) := by positivity
      nlinarith
    have hnonneg : 0 ≤ᵐ[volume] (fun t : ℝ => -G₀_real t) := by
      refine Eventually.of_forall (fun t => ?_)
      dsimp [G₀_real]
      split_ifs with ht0
      · simp
      · have hk := hK_neg t ht0
        have hz2 : 0 ≤ ‖riemannZeta (1 + Complex.I * ((2 * t : ℝ) : ℂ))‖ ^ 2 := sq_nonneg _
        nlinarith
    have hcont_Icc : ContinuousOn (fun t : ℝ => -G₀_real t) (Set.Icc (1 : ℝ) 2) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have heq_nhds : (fun s : ℝ => -G₀_real s) =ᶠ[𝓝 t]
          fun s : ℝ => -K_even s * (‖riemannZeta (1 + Complex.I * ((2 * s : ℝ) : ℂ))‖ ^ 2) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds ht0] with s hs
        have hs0 : s ≠ 0 := hs
        dsimp [G₀_real]
        simp only [hs0, ↓reduceIte, neg_mul]
      refine (ContinuousAt.congr ?_ heq_nhds.symm).continuousWithinAt
      have hne : (1 : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) ≠ 1 := by
        intro hEq; have him := congrArg Complex.im hEq; simp at him; exact ht0 him
      have hz_cont : ContinuousAt (fun s : ℝ => riemannZeta (1 + Complex.I * ((2 * s : ℝ) : ℂ))) t :=
        ContinuousAt.comp (g := riemannZeta)
          (f := fun s : ℝ => (1 : ℂ) + Complex.I * ((2 * s : ℝ) : ℂ))
          (differentiableAt_riemannZeta hne).continuousAt
          (by fun_prop : Continuous _).continuousAt
      exact (hK_cont.neg.continuousAt).mul
        ((continuous_pow 2).continuousAt.comp (continuous_norm.continuousAt.comp hz_cont))
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont_Icc
    have ht₀_ne : t₀ ≠ 0 := by linarith [ht₀_mem.1]
    have hc₀_pos : 0 < -G₀_real t₀ := by
      dsimp [G₀_real]
      simp only [ht₀_ne, ↓reduceIte]
      have hk := hK_neg t₀ ht₀_ne
      have hzne : riemannZeta (1 + Complex.I * ((2 * t₀ : ℝ) : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp)
      have hz_pos : 0 < ‖riemannZeta (1 + Complex.I * ((2 * t₀ : ℝ) : ℂ))‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hzne)
      nlinarith
    have hle_set :
        ∫ _t in Set.Icc (1 : ℝ) 2, (-G₀_real t₀) ≤
          ∫ t in Set.Icc (1 : ℝ) 2, (-G₀_real t) :=
      setIntegral_mono_on (integrableOn_const (by simp)) hG₀_int.neg.integrableOn
        measurableSet_Icc (fun t ht => ht₀_min ht)
    have hconst : ∫ _t in Set.Icc (1 : ℝ) 2, (-G₀_real t₀) = -G₀_real t₀ := by
      simp; ring
    have hset_le : ∫ t in Set.Icc (1 : ℝ) 2, (-G₀_real t) ≤ ∫ t : ℝ, (-G₀_real t) :=
      setIntegral_le_integral hG₀_int.neg hnonneg
    linarith
  have hres1 : Tendsto (fun ε : ℝ => (ε : ℂ) * riemannZeta (1 + (ε : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have h := riemannZeta_residue_one.comp tendsto_one_add_ofReal_nhdsNE
    refine h.congr (fun ε => ?_)
    simp [Function.comp]
  have htot := hres1.mul (hint_lim.const_mul (1 / (2 * (Real.pi : ℂ))))
  have hR_eq : (1 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ((G₀_real t : ℝ) : ℂ)) = (R : ℂ) := by
    rw [one_mul]
    have hiof : (∫ t : ℝ, ((G₀_real t : ℝ) : ℂ)) = (((∫ t : ℝ, G₀_real t : ℝ)) : ℂ) :=
      integral_ofReal (f := G₀_real)
    rw [hiof]
    dsimp [R]
    push_cast
    ring
  rw [hR_eq] at htot
  exact ⟨R, hR_neg, htot.congr' hrew.symm⟩

/-- **General subleading order-$(k - 2)$ Mellin–Barnes rescaling theorem** ($k \ge 3$):
if `K_even : ℝ → ℝ` is continuous with `K_even(t) / t^2 → -c₂` (`c₂ > 0`) as `t → 0` and
`|K_even(t)| ≤ C * t^2 / (1 + t^4)` on `ℝ`, then as `ε → 0⁺`,
`ε^(k - 2) * ((1 / 2π) ∫ K_even(t) Φ_k(1 + ε, i t) dt) → c₂ * I_k < 0`. -/
theorem tendsto_verticalMellin_subleading_ge_three {k : ℕ} (hk : 3 ≤ k)
    {K_even : ℝ → ℝ} (hK_cont : Continuous K_even)
    {c₂ : ℝ} (hK_curv : Tendsto (fun t : ℝ => K_even t / (t ^ 2)) (𝓝[≠] 0) (𝓝 (-c₂)))
    {C : ℝ} (hC : 0 < C)
    (hK_bnd : ∀ t : ℝ, |K_even t| ≤ C * (t ^ 2) / (1 + t ^ 4)) :
    Tendsto
      (fun ε : ℝ =>
        ((ε : ℂ) ^ (k - 2)) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, (K_even t : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) t))
      (𝓝[>] 0)
      (𝓝 (((c₂ * subleadingPoleIntegral k : ℝ)) : ℂ)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  obtain ⟨C₁, hC₁_ge1, hfac⟩ := exists_rescaled_zeta_factor_bounds (k : ℝ) hk_real
  let C_K : ℝ := C₁ * (k : ℝ)
  let B_near : ℝ := C * (C₁ ^ (k + 1))
  let B_far : ℝ := C * (((k : ℝ) ^ 2) + 1) * (C_K ^ 4) * (C₁ ^ (k - 3))
  let bound : ℝ → ℝ := fun u =>
    B_near * (u ^ 2 / (zetaPoleDenom k u).re) +
      B_far * ((1 + Real.log (1 + (k : ℝ) * |u|)) ^ (k + 1) / (1 + u ^ 2))
  let F : ℝ → ℝ → ℂ := fun ε u =>
    (((K_even (ε * u) / (ε ^ 2) : ℝ)) : ℂ) *
      (((ε : ℂ) ^ (k + 1)) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))
  have hrew_int :
      (fun ε : ℝ =>
        ((ε : ℂ) ^ (k - 2)) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, (K_even t : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) t)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ => (1 / (2 * (Real.pi : ℂ))) * ∫ u : ℝ, F ε u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => (K_even t : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) t) ε
    have habs : |ε⁻¹| = ε⁻¹ := abs_of_pos (inv_pos.mpr hε0)
    rw [habs, Complex.real_smul, Complex.ofReal_inv] at hcomp
    have hint_eq :
        ∫ t : ℝ, (K_even t : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) t =
          (ε : ℂ) * ∫ u : ℝ, (K_even (ε * u) : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hε_ne, one_mul]
    rw [hint_eq, ← integral_const_mul]
    have hpull :
        ((ε : ℂ) ^ (k - 2)) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ, (ε : ℂ) * ((K_even (ε * u) : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))) =
        (1 / (2 * (Real.pi : ℂ))) *
          (((ε : ℂ) ^ (k - 2)) *
            ∫ u : ℝ, (ε : ℂ) * ((K_even (ε * u) : ℂ) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u))) := by
      ring
    rw [hpull, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
    dsimp [F]
    push_cast
    have hexp : (k + 1) = (k - 2) + 3 := by omega
    rw [hexp, pow_add]
    field_simp [hε_ne]
  have hbound_int : Integrable bound :=
    ((integrable_sq_div_zetaPoleDenom_re hk).const_mul B_near).add
      ((integrable_log_pow_div_one_add_sq (k : ℝ) (by positivity) (k + 1)).const_mul B_far)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_ofReal.comp ((hK_cont.comp (by fun_prop)).div_const _)).mul
      (continuous_const.mul ?_)
    unfold symZetaVerticalProd
    refine continuous_finsetProd Finset.univ (fun j _ => ?_)
    refine continuous_iff_continuousAt.mpr (fun u => ?_)
    have hne : (1 : ℂ) + (ε : ℂ) - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * (ε * u) : ℝ) : ℂ) ≠ 1 := by
      intro hEq; have hre := congrArg Complex.re hEq; simp at hre; linarith
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (1 : ℂ) + (ε : ℂ) - Complex.I * ((((k : ℝ) - 2 * (j.val : ℝ)) * (ε * u) : ℝ) : ℂ))
      (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop : Continuous _).continuousAt
  have hF_dom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume, ‖F ε u‖ ≤ bound u := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rcases hε with ⟨hε0, hε_half⟩
    refine Eventually.of_forall (fun u => ?_)
    dsimp [F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hε0)]
    have hpow_prod :
        ((ε : ℂ) ^ (k + 1)) * symZetaVerticalProd k (1 + (ε : ℂ)) (ε * u) =
          ∏ j : Fin (k + 1),
            ((ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
              Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))) := by
      unfold symZetaVerticalProd
      have hp : ((ε : ℂ) ^ (k + 1)) = ∏ _j : Fin (k + 1), (ε : ℂ) := by simp
      rw [hp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      congr 3; push_cast; ring
    rw [hpow_prod, norm_prod]
    have hm_le : ∀ j : Fin (k + 1), |(k : ℝ) - 2 * (j.val : ℝ)| ≤ (k : ℝ) := by
      intro j
      have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hk_abs_nonneg : 0 ≤ (k : ℝ) * |u| := by positivity
    have hnonneg_near : 0 ≤ B_near * (u ^ 2 / (zetaPoleDenom k u).re) := by
      have : 0 ≤ B_near := by dsimp [B_near]; positivity
      exact mul_nonneg this (div_nonneg (sq_nonneg u) (zetaPoleDenom_re_pos k u).le)
    have hnonneg_far : 0 ≤ B_far * ((1 + Real.log (1 + (k : ℝ) * |u|)) ^ (k + 1) / (1 + u ^ 2)) := by
      have : 0 ≤ B_far := by dsimp [B_far, C_K]; positivity
      have hlog0 : 0 ≤ Real.log (1 + (k : ℝ) * |u|) := Real.log_nonneg (by linarith)
      exact mul_nonneg this (div_nonneg (pow_nonneg (by linarith) _) (by positivity))
    by_cases hreg : (k : ℝ) * |ε * u| ≤ 1
    · have hK_le : |K_even (ε * u)| / (ε ^ 2) ≤ C * (u ^ 2) := by
        have h1_le_4 : 1 ≤ 1 + (ε * u) ^ 4 := by
          have : 0 ≤ (ε * u) ^ 4 := by positivity
          linarith
        calc
          |K_even (ε * u)| / (ε ^ 2) ≤ (C * ((ε * u) ^ 2) / (1 + (ε * u) ^ 4)) / (ε ^ 2) :=
            div_le_div_of_nonneg_right (hK_bnd (ε * u)) (by positivity)
          _ ≤ (C * ((ε * u) ^ 2) / 1) / (ε ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) zero_lt_one h1_le_4
          _ = C * (u ^ 2) := by rw [div_one, mul_pow]; field_simp [hε0.ne']
      have hprod_near :
          ∏ j : Fin (k + 1),
            ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
              Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
            (C₁ ^ (k + 1)) * (((zetaPoleDenom k u).re)⁻¹) := by
        calc
          ∏ j : Fin (k + 1),
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖
              ≤ ∏ j : Fin (k + 1),
                  (C₁ / Real.sqrt (1 + (((k : ℝ) - 2 * (j.val : ℝ)) * u) ^ 2)) := by
            refine real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
            refine (hfac hε0 hε_half (hm_le j)).2.1 ?_
            have h1 : |((k : ℝ) - 2 * (j.val : ℝ)) * ε * u| =
                |(k : ℝ) - 2 * (j.val : ℝ)| * |ε * u| := by rw [mul_assoc, abs_mul]
            rw [h1]
            exact (mul_le_mul_of_nonneg_right (hm_le j) (abs_nonneg _)).trans hreg
          _ = (C₁ ^ (k + 1)) * (((zetaPoleDenom k u).re)⁻¹) := by
            simp only [div_eq_mul_inv]
            rw [Finset.prod_mul_distrib]
            have hc1 : (∏ _j : Fin (k + 1), C₁) = C₁ ^ (k + 1) := by simp
            rw [hc1]; congr 1
            rw [Finset.prod_inv_distrib, zetaPoleDenom_re_eq_sqrt]; congr 1
            unfold zetaPoleDenomSq; symm
            exact Real.sqrt_prod Finset.univ (fun j _ => by positivity)
      have htot := mul_le_mul hK_le hprod_near
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      have hrew_near : (C * (u ^ 2)) * ((C₁ ^ (k + 1)) * (((zetaPoleDenom k u).re)⁻¹)) =
          B_near * (u ^ 2 / (zetaPoleDenom k u).re) := by
        dsimp [B_near]; rw [div_eq_mul_inv]; ring
      rw [hrew_near] at htot
      linarith
    · have hreg_gt : 1 < (k : ℝ) * |ε * u| := lt_of_not_ge hreg
      have hu_ge : 1 / (k : ℝ) < |u| := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : |ε * u| ≤ |u| := by
          rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg u]
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      have hu2_pos : 0 < u ^ 2 := by
        have : 0 < |u| := lt_trans (by positivity) hu_ge
        nlinarith [sq_abs u]
      have h1u2_le : 1 + u ^ 2 ≤ (((k : ℝ) ^ 2) + 1) * (u ^ 2) := by
        have hk_abs : 1 ≤ (k : ℝ) * |u| := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hu_ge; linarith
        have hsq := pow_le_pow_left₀ zero_le_one hk_abs 2
        have hku : 1 ≤ ((k : ℝ) ^ 2) * (u ^ 2) := by simpa [mul_pow, sq_abs] using hsq
        nlinarith [sq_nonneg u]
      have hK_far : |K_even (ε * u)| / (ε ^ 2) ≤
          (C * (((k : ℝ) ^ 2) + 1)) / ((ε ^ 4) * (1 + u ^ 2)) := by
        have hεu4_pos : 0 < (ε * u) ^ 4 := by
          have hεu_ne : ε * u ≠ 0 := mul_ne_zero hε0.ne' (by intro h0; rw [h0] at hu2_pos; norm_num at hu2_pos)
          exact Even.pow_pos (by decide) hεu_ne
        calc
          |K_even (ε * u)| / (ε ^ 2) ≤ (C * ((ε * u) ^ 2) / (1 + (ε * u) ^ 4)) / (ε ^ 2) :=
            div_le_div_of_nonneg_right (hK_bnd (ε * u)) (by positivity)
          _ ≤ (C * ((ε * u) ^ 2) / ((ε * u) ^ 4)) / (ε ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hεu4_pos (by linarith)
          _ = (C * ((u ^ 2)⁻¹)) / (ε ^ 4) := by
            rw [mul_pow, mul_pow]
            field_simp [hε0.ne', hu2_pos.ne']
          _ ≤ (C * ((((k : ℝ) ^ 2) + 1) / (1 + u ^ 2))) / (ε ^ 4) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
            rw [inv_le_iff_one_le_mul₀ hu2_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
          _ = (C * (((k : ℝ) ^ 2) + 1)) / ((ε ^ 4) * (1 + u ^ 2)) := by
            field_simp [hε0.ne']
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
      have hS_card : S.card = 4 := by
        dsimp [S]
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
      let L : ℝ := 1 + Real.log (1 + (k : ℝ) * |u|)
      have hL_pos : 0 < L := by
        have : 0 ≤ Real.log (1 + (k : ℝ) * |u|) := Real.log_nonneg (by linarith)
        dsimp [L]; linarith
      have hprod_split :
          ∏ j : Fin (k + 1),
            ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
              Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
            (C_K ^ 4) * (C₁ ^ (k - 3)) * (ε ^ 4) * (L ^ (k + 1)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        have hcompl_card : (Finset.univ \ S).card = k - 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, hS_card, Finset.card_univ, Fintype.card_fin]
          omega
        have hcompl_le :
            ∏ j ∈ Finset.univ \ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
              (C₁ * L) ^ (k - 3) := by
          calc
            ∏ j ∈ Finset.univ \ S,
                ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                  Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖
                ≤ ∏ _j ∈ Finset.univ \ S, (C₁ * L) :=
              real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _)
                (fun j _ => (hfac hε0 hε_half (hm_le j)).1)
            _ = (C₁ * L) ^ (k - 3) := by simp [hcompl_card]
        have hS_le :
            ∏ j ∈ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖ ≤
              (C_K * ε * L) ^ 4 := by
          calc
            ∏ j ∈ S,
                ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                  Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖
                ≤ ∏ _j ∈ S, (C_K * ε * L) := by
              refine real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j hj => ?_)
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              have hmj : 1 ≤ |(k : ℝ) - 2 * (j.val : ℝ)| := by
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl | rfl | rfl
                · dsimp [i0]; simp only [Nat.cast_zero, mul_zero, sub_zero]
                  rw [abs_of_nonneg (by linarith)]; linarith
                · dsimp [i1]; push_cast; rw [abs_of_nonneg (by linarith)]; linarith
                · dsimp [i2]
                  have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                    exact_mod_cast Nat.cast_sub (R := ℝ) hk1
                  rw [hk1']
                  have : (k : ℝ) - 2 * ((k : ℝ) - 1) = -((k : ℝ) - 2) := by ring
                  rw [this, abs_neg, abs_of_nonneg (by linarith)]; linarith
                · dsimp [i3]
                  have : (k : ℝ) - 2 * (k : ℝ) = -(k : ℝ) := by ring
                  rw [this, abs_neg, abs_of_nonneg (by linarith)]; linarith
              exact (hfac hε0 hε_half (hm_le j)).2.2 hmj hreg_gt.le
            _ = (C_K * ε * L) ^ 4 := by simp [hS_card]
        calc
          (∏ j ∈ Finset.univ \ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖) *
            (∏ j ∈ S,
              ‖(ε : ℂ) * riemannZeta (1 + (ε : ℂ) -
                Complex.I * (((((k : ℝ) - 2 * (j.val : ℝ)) * ε * u) : ℝ) : ℂ))‖)
              ≤ ((C₁ * L) ^ (k - 3)) * ((C_K * ε * L) ^ 4) :=
            mul_le_mul hcompl_le hS_le
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
          _ = (C_K ^ 4) * (C₁ ^ (k - 3)) * (ε ^ 4) * (L ^ ((k - 3) + 4)) := by
            rw [mul_pow, mul_pow, mul_pow, pow_add]; ring
          _ = (C_K ^ 4) * (C₁ ^ (k - 3)) * (ε ^ 4) * (L ^ (k + 1)) := by
            have hk_add : (k - 3) + 4 = k + 1 := by omega
            rw [hk_add]
      have htot := mul_le_mul hK_far hprod_split
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      have hrhs_eq :
          ((C * (((k : ℝ) ^ 2) + 1)) / ((ε ^ 4) * (1 + u ^ 2))) *
            ((C_K ^ 4) * (C₁ ^ (k - 3)) * (ε ^ 4) * (L ^ (k + 1))) =
            B_far * (L ^ (k + 1) / (1 + u ^ 2)) := by
        dsimp [B_far]
        field_simp [hε0.ne']
      rw [hrhs_eq] at htot
      dsimp [L] at htot
      linarith
  have hF_lim : ∀ᵐ u ∂volume,
      Tendsto (fun ε : ℝ => F ε u) (𝓝[>] 0)
        (𝓝 (((-c₂ * (u ^ 2 / (zetaPoleDenom k u).re) : ℝ)) : ℂ)) := by
    refine Eventually.of_forall (fun u => ?_)
    dsimp [F]
    by_cases hu0 : u = 0
    · subst hu0
      have hk0 : K_even 0 = 0 := by
        have := hK_bnd 0
        have h0 : |K_even 0| ≤ 0 := by simpa using this
        exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      simp [hk0]
    · have hmap_ne : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun ε : ℝ => ε * u) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : (0 : ℝ) < ε := hε
          exact mul_ne_zero hε0.ne' hu0
      have hK_u : Tendsto (fun ε : ℝ => K_even (ε * u) / (ε ^ 2)) (𝓝[>] 0) (𝓝 (-c₂ * (u ^ 2))) := by
        have hcomp := (hK_curv.comp hmap_ne).mul_const (u ^ 2)
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : (0 : ℝ) < ε := hε
        dsimp [Function.comp]
        rw [mul_pow]
        field_simp [hε0.ne', hu0]
      have hK_c : Tendsto (fun ε : ℝ => (((K_even (ε * u) / (ε ^ 2) : ℝ)) : ℂ)) (𝓝[>] 0)
          (𝓝 (((-c₂ * (u ^ 2) : ℝ)) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (-c₂ * (u ^ 2))).comp hK_u
      have htot := hK_c.mul (tendsto_rescaled_symZetaVerticalProd k u)
      have hlim_eq : (((-c₂ * (u ^ 2) : ℝ)) : ℂ) * ((((zetaPoleDenom k u).re)⁻¹ : ℝ) : ℂ) =
          (((-c₂ * (u ^ 2 / (zetaPoleDenom k u).re) : ℝ)) : ℂ) := by
        push_cast
        rw [div_eq_mul_inv]
        ring
      rwa [hlim_eq] at htot
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    hF_meas hF_dom hbound_int hF_lim
  have htarget :
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ u : ℝ, (((-c₂ * (u ^ 2 / (zetaPoleDenom k u).re) : ℝ)) : ℂ)) =
        (((c₂ * subleadingPoleIntegral k : ℝ)) : ℂ) := by
    have hpull :
        (fun u : ℝ => (((-c₂ * (u ^ 2 / (zetaPoleDenom k u).re) : ℝ)) : ℂ)) =
          fun u : ℝ => ((-c₂ : ℝ) : ℂ) * (((u ^ 2 / (zetaPoleDenom k u).re : ℝ)) : ℂ) := by
      funext u; push_cast; ring
    rw [hpull, integral_const_mul]
    have hiof : (∫ u : ℝ, (((u ^ 2 / (zetaPoleDenom k u).re : ℝ)) : ℂ)) =
        (((∫ u : ℝ, (u ^ 2 / (zetaPoleDenom k u).re) : ℝ)) : ℂ) :=
      integral_ofReal (f := fun u : ℝ => u ^ 2 / (zetaPoleDenom k u).re)
    rw [hiof]
    unfold subleadingPoleIntegral
    push_cast
    ring
  exact ((hint_lim.const_mul (1 / (2 * (Real.pi : ℂ)))).congr' hrew_int.symm) |> fun h => by
    rwa [htarget] at h

end

end TruthMines.Results.BeyondEndoscopySymPower
