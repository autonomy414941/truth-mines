module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Results.DegreeTwoIndexTwoManin.Torsor

/-!
# Archimedean & Non-Archimedean Local Tamagawa Densities and Positivity of `c(S_d)`

This module establishes the local and global analytic properties of the Batyrev–Tschinkel leading
constant `batyrevTschinkelConstant d = (1 / 3) · ω_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} (1 - p⁻¹) ω_p(S_d)`
for every non-square integer `d : ℤ`:

1. **Archimedean integrability, positivity, and `3D`-cone volume** (`integrable_omegaInftyIntegrand`,
   `omegaInfty_pos`, `volume_realConePos_eq`):
   Dominates the chart density `max(|u₁| max(1, |u₁|, |u₂|)², (1 - d u₂²)²)^{-3/4}` globally on
   `ℝ × ℝ` by a single separable product majorant `F₁(u₁) · F₂(u₂)` (handling both imaginary
   quadratic `d < 0` and the real quadratic cusps `1 - d u₂² = 0` for `d > 0`), proves
   `0 < omegaInfty d`, and evaluates the `3D` homogeneous height-cone volume
   `volume { (x₀, x₁, x₂) ∈ ℝ_{>0} × ℝ² | max(x₀ |x₁| max(x₀, |x₁|, |x₂|)², (x₀² - d x₂²)²) ≤ Λ }`
   to `Λ^{3/4} · (1 / 3) · ω_∞(S_d)` for all `Λ ≥ 0`.
2. **Non-archimedean shell evaluation and uniform positivity** (`one_sub_inv_mul_omegaAdic_eq_tsum`,
   `seven_eighths_le_eulerFactor`):
   Evaluates `(1 - p⁻¹) ω_p(S_d)` as the convergent `p`-adic valuation-shell series
   `∑' e : ℕ, ((p ^ e : ℕ) : ℝ)^{3/4} · padicShellDensity d p e` and proves
   `(1 - p⁻¹) ω_p(S_d) ≥ 1 - p⁻³ ≥ 7 / 8 > 0` uniformly for **every** prime `p` (including `p = 2`
   and all ramified primes `p ∣ d`).
3. **Absolute Euler-product convergence and `0 < c(S_d)`** (`abs_eulerFactor_sub_one_le`,
   `tendsto_eulerProductAdic_and_pos`, `batyrevTschinkelConstant_pos_of_not_isSquare`):
   Proves `|(1 - p⁻¹) ω_p(S_d) - 1| ≤ 16 · p^{-5/4}` for all unramified odd primes `p > 2 |d| + 2`,
   deduces absolute convergence and strict positivity of `eulerProductAdic d`, and concludes
   `0 < batyrevTschinkelConstant d`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical

noncomputable section

namespace TruthMines.Results.DegreeTwoIndexTwoManin

/-! ### Part 1: Archimedean Density `ω_∞(S_d)` and `3D` Homogeneous Height-Cone Volume -/

/-- Two-variable chart height denominator
`M_d(u₁, u₂) = max(|u₁| max(1, |u₁|, |u₂|)², (1 - d u₂²)²)` on `ℝ × ℝ`. -/
def archMax2D (d : ℤ) (u : ℝ × ℝ) : ℝ :=
  max (|u.1| * (max (1 : ℝ) (max |u.1| |u.2|)) ^ 2)
    ((1 - (d : ℝ) * u.2 ^ 2) ^ 2)

/-- Archimedean Batyrev–Tschinkel integrand `(archMax2D d u)^{-3/4}` on `ℝ × ℝ`. -/
def omegaInftyIntegrand (d : ℤ) (u : ℝ × ℝ) : ℝ :=
  (archMax2D d u) ^ (-(3 : ℝ) / 4)

lemma omegaInfty_eq_integral (d : ℤ) :
    omegaInfty d = ∫ u : ℝ × ℝ, omegaInftyIntegrand d u := rfl

lemma one_le_abs_intCast_of_ne_zero {d : ℤ} (hd : d ≠ 0) : (1 : ℝ) ≤ |(d : ℝ)| := by
  have h1 : 1 ≤ d ∨ d ≤ -1 := by omega
  rcases h1 with hpos | hneg
  · have hcast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpos
    rwa [abs_of_pos (lt_of_lt_of_le zero_lt_one hcast)]
  · have hcast : (d : ℝ) ≤ -1 := by exact_mod_cast hneg
    rw [abs_of_neg (by linarith)]
    linarith

lemma rpow_neg_anti_of_pos {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 0 ≤ q) :
    b ^ (-q) ≤ a ^ (-q) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha q) (Real.rpow_le_rpow ha.le hab hq)

lemma max_rpow_neg_le_mul {A B α β : ℝ} (hAp : 0 < A) (hBp : 0 < B)
    (hα : 0 < α) (hβ : 0 < β) :
    (max A B) ^ (-(α + β)) ≤ A ^ (-α) * B ^ (-β) := by
  have hMp : 0 < max A B := lt_of_lt_of_le hAp (le_max_left A B)
  rw [show -(α + β) = (-α) + (-β) by ring, Real.rpow_add hMp]
  exact mul_le_mul
    (rpow_neg_anti_of_pos hAp (le_max_left A B) hα.le)
    (rpow_neg_anti_of_pos hBp (le_max_right A B) hβ.le)
    (Real.rpow_nonneg hMp.le _)
    (Real.rpow_nonneg hAp.le _)

lemma integrable_abs_sub_rpow_Icc {p : ℝ} (hp : -1 < p) (a M : ℝ) (hM : 0 < M) :
    Integrable ((Icc (-M) M).indicator fun x : ℝ => |x - a| ^ p) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  have hsub : Icc (-M) M ⊆ Ioo (a - (M + |a| + 1)) (a + (M + |a| + 1)) := by
    intro x hx
    rw [mem_Icc] at hx; rw [mem_Ioo]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]; constructor <;> linarith
    · rw [abs_of_neg ha]; constructor <;> linarith
  refine IntegrableOn.mono_set ?_ hsub
  set L : ℝ := M + |a| + 1
  have hL : 0 < L := by positivity
  have hpos : IntegrableOn (fun t : ℝ => t ^ p) (Ioo 0 L) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr hp
  have hneg : IntegrableOn (fun t : ℝ => (-t) ^ p) (Ioo (-L) 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ => t ^ p) measurableEmbedding_neg (s := Ioo 0 L)
    have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) L = Ioo (-L) 0 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> (intro h; constructor <;> linarith)
    rw [hpre] at hcomp
    exact hcomp.mpr hpos
  have hae_union : (Ioo (-L) 0 ∪ Ioo 0 L : Set ℝ) =ᵐ[volume] Ioo (-L) L := by
    have hcompl : (Ioo (-L) L \ (Ioo (-L) 0 ∪ Ioo 0 L) : Set ℝ) = {0} := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hnot⟩
        by_contra hne
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact hnot (Or.inl ⟨ht1, hlt⟩)
        · exact hne rfl
        · exact hnot (Or.inr ⟨hgt, ht2⟩)
      · rintro rfl
        refine ⟨⟨by linarith, hL⟩, ?_⟩
        rintro (h | h)
        · exact lt_irrefl 0 h.2
        · exact lt_irrefl 0 h.1
    change ∀ᵐ t ∂volume, (t ∈ Ioo (-L) 0 ∪ Ioo 0 L) = (t ∈ Ioo (-L) L)
    rw [ae_iff]
    have hsub0 : {t : ℝ | ¬ ((t ∈ Ioo (-L) 0 ∪ Ioo 0 L) = (t ∈ Ioo (-L) L))} ⊆ {0} := by
      intro t ht; rw [← hcompl]
      have ht' : ¬ ((t ∈ Ioo (-L) 0 ∪ Ioo 0 L) ↔ (t ∈ Ioo (-L) L)) := by
        change ¬ ((t ∈ Ioo (-L) 0 ∪ Ioo 0 L) = (t ∈ Ioo (-L) L)) at ht
        rwa [eq_iff_iff] at ht
      by_cases h1 : t ∈ Ioo (-L) 0 ∪ Ioo 0 L
      · exfalso
        have h2 : t ∈ Ioo (-L) L := by
          rcases h1 with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩ <;> exact ⟨by linarith, by linarith⟩
        exact ht' ⟨fun _ => h2, fun _ => h1⟩
      · have h2 : t ∈ Ioo (-L) L := by tauto
        exact ⟨h2, h1⟩
    exact measure_mono_null hsub0 (measure_singleton 0)
  have habs_center : IntegrableOn (fun t : ℝ => |t| ^ p) (Ioo (-L) L) := by
    rw [← integrableOn_congr_set_ae hae_union, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine hneg.congr_fun (fun t ht => ?_) measurableSet_Ioo
      rw [abs_of_neg ht.2]
    · refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioo
      rw [abs_of_pos ht.1]
  have hshift :=
    (measurePreserving_add_right (volume : Measure ℝ) (-a)).integrableOn_comp_preimage
      (f := fun t : ℝ => |t| ^ p) (measurableEmbedding_addRight (-a)) (s := Ioo (-L) L)
  have hpre_shift : (fun x : ℝ => x + -a) ⁻¹' Ioo (-L) L = Ioo (a - L) (a + L) := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> (intro h; constructor <;> linarith)
  rw [hpre_shift] at hshift
  simpa only [Function.comp_def, ← sub_eq_add_neg] using hshift.mpr habs_center

lemma integrable_abs_rpow_compl_Icc {p c : ℝ} (hp : p < -1) (hc : 0 < c) :
    Integrable ((Icc (-c) c)ᶜ.indicator fun x : ℝ => |x| ^ p) := by
  rw [integrable_indicator_iff measurableSet_Icc.compl]
  have heq_set : (Icc (-c) c)ᶜ = Iio (-c) ∪ Ioi c := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hx : x < -c
      · exact Or.inl hx
      · right
        have : -c ≤ x := not_lt.mp hx
        by_contra hle
        exact h ⟨this, not_lt.mp hle⟩
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  rw [heq_set, integrableOn_union]
  have hpos : IntegrableOn (fun x : ℝ => x ^ p) (Ioi c) := integrableOn_Ioi_rpow_of_lt hp hc
  refine ⟨?_, ?_⟩
  · have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun x : ℝ => x ^ p) measurableEmbedding_neg (s := Ioi c)
    have hpre : Neg.neg ⁻¹' Ioi c = Iio (-c) := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> (intro h; linarith)
    rw [hpre] at hcomp
    refine (hcomp.mpr hpos).congr_fun (fun x hx => ?_) measurableSet_Iio
    dsimp only [Function.comp_apply]
    rw [abs_of_neg (lt_trans hx (neg_lt_zero.mpr hc))]
  · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos (lt_trans hc hx)]

lemma one_sub_mul_sq_rpow_neg_half_le {d : ℤ} (hd : d ≠ 0) (v : ℝ) :
    |1 - (d : ℝ) * v ^ 2| ^ (-(1 : ℝ) / 2) ≤
      1 + |v - (Real.sqrt (max 0 (d : ℝ)))⁻¹| ^ (-(1 : ℝ) / 2) +
        |v - (-(Real.sqrt (max 0 (d : ℝ)))⁻¹)| ^ (-(1 : ℝ) / 2) := by
  set s : ℝ := Real.sqrt (max 0 (d : ℝ))
  set r : ℝ := s⁻¹
  have hnn1 : 0 ≤ |v - r| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hnn2 : 0 ≤ |v - (-r)| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hv0 : 1 - (d : ℝ) * v ^ 2 = 0
  · rw [hv0, abs_zero, Real.zero_rpow (by norm_num)]
    linarith
  · have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := one_le_abs_intCast_of_ne_zero hd
    rcases lt_trichotomy (d : ℝ) 0 with hd_neg | hd_zero | hd_pos
    · have hge1 : 1 ≤ |1 - (d : ℝ) * v ^ 2| := by
        have : 1 ≤ 1 - (d : ℝ) * v ^ 2 := by nlinarith [sq_nonneg v]
        exact le_trans this (le_abs_self _)
      have hle1 : |1 - (d : ℝ) * v ^ 2| ^ (-(1 : ℝ) / 2) ≤ 1 := by
        calc |1 - (d : ℝ) * v ^ 2| ^ (-(1 : ℝ) / 2)
            ≤ |1 - (d : ℝ) * v ^ 2| ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      linarith
    · exact (Int.cast_ne_zero.mpr hd hd_zero).elim
    · have hs_sq : s ^ 2 = (d : ℝ) := by
        dsimp [s]; rw [max_eq_right hd_pos.le, Real.sq_sqrt hd_pos.le]
      have hs_ge1 : 1 ≤ s := by
        rw [abs_of_pos hd_pos] at hd_ge1
        dsimp [s]; rw [max_eq_right hd_pos.le]
        exact Real.one_le_sqrt.mpr hd_ge1
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
      have hsr : s * r = 1 := mul_inv_cancel₀ hs_pos.ne'
      have habs_pos : 0 < |1 - (d : ℝ) * v ^ 2| := abs_pos.mpr hv0
      rcases le_or_gt 0 v with hv_sgn | hv_sgn
      · have hfac : |1 - (d : ℝ) * v ^ 2| = (s * |v - r|) * (1 + s * v) := by
          have h1 : 1 - (d : ℝ) * v ^ 2 = -(s * (v - r)) * (1 + s * v) := by
            rw [← hs_sq]
            calc 1 - s ^ 2 * v ^ 2 = (1 - s * v) * (1 + s * v) := by ring
              _ = (s * r - s * v) * (1 + s * v) := by rw [hsr]
              _ = -(s * (v - r)) * (1 + s * v) := by ring
          have hplus_pos : 0 < 1 + s * v := by nlinarith
          rw [h1, abs_mul, abs_neg, abs_mul, abs_of_pos hs_pos, abs_of_pos hplus_pos]
        have hvr_pos : 0 < |v - r| := by
          by_contra h
          have h0 : |v - r| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
          rw [hfac, h0, mul_zero, zero_mul] at habs_pos
          exact lt_irrefl 0 habs_pos
        have hge : |v - r| ≤ |1 - (d : ℝ) * v ^ 2| := by
          rw [hfac]
          have h1 : |v - r| ≤ s * |v - r| := le_mul_of_one_le_left hvr_pos.le hs_ge1
          have h2 : 1 ≤ 1 + s * v := by nlinarith
          exact le_trans h1 (le_mul_of_one_le_right (by positivity) h2)
        have hle := rpow_neg_anti_of_pos hvr_pos hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]
        linarith
      · have hfac : |1 - (d : ℝ) * v ^ 2| = (1 - s * v) * (s * |v - (-r)|) := by
          have h1 : 1 - (d : ℝ) * v ^ 2 = (1 - s * v) * (s * (v - (-r))) := by
            rw [← hs_sq]
            calc 1 - s ^ 2 * v ^ 2 = (1 - s * v) * (1 + s * v) := by ring
              _ = (1 - s * v) * (s * r + s * v) := by rw [hsr]
              _ = (1 - s * v) * (s * (v - (-r))) := by ring
          have hminus_pos : 0 < 1 - s * v := by nlinarith
          rw [h1, abs_mul, abs_of_pos hminus_pos, abs_mul, abs_of_pos hs_pos]
        have hvr_pos : 0 < |v - (-r)| := by
          by_contra h
          have h0 : |v - (-r)| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
          rw [hfac, h0, mul_zero, mul_zero] at habs_pos
          exact lt_irrefl 0 habs_pos
        have hge : |v - (-r)| ≤ |1 - (d : ℝ) * v ^ 2| := by
          rw [hfac]
          have h1 : |v - (-r)| ≤ s * |v - (-r)| := le_mul_of_one_le_left hvr_pos.le hs_ge1
          have h2 : 1 ≤ 1 - s * v := by nlinarith
          exact le_trans h1 (le_mul_of_one_le_left (by positivity) h2)
        have hle := rpow_neg_anti_of_pos hvr_pos hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]
        linarith

lemma measurable_archMax2D (d : ℤ) : Measurable (archMax2D d) := by
  have hu1 : Measurable fun u : ℝ × ℝ => |u.1| := continuous_abs.measurable.comp measurable_fst
  have hu2 : Measurable fun u : ℝ × ℝ => |u.2| := continuous_abs.measurable.comp measurable_snd
  have hm3 : Measurable fun u : ℝ × ℝ => max (1 : ℝ) (max |u.1| |u.2|) :=
    measurable_const.max (hu1.max hu2)
  have hA : Measurable fun u : ℝ × ℝ => |u.1| * (max (1 : ℝ) (max |u.1| |u.2|)) ^ 2 :=
    hu1.mul (hm3.pow_const 2)
  have hB : Measurable fun u : ℝ × ℝ => (1 - (d : ℝ) * u.2 ^ 2) ^ 2 :=
    (measurable_const.sub (measurable_const.mul (measurable_snd.pow_const 2))).pow_const 2
  exact hA.max hB

private lemma measurable_omegaInftyIntegrand (d : ℤ) : Measurable (omegaInftyIntegrand d) :=
  (measurable_archMax2D d).pow_const (-(3 : ℝ) / 4)

/-- The archimedean Batyrev–Tschinkel integrand is Lebesgue-integrable on `ℝ × ℝ` for all `d ≠ 0`. -/
theorem integrable_omegaInftyIntegrand {d : ℤ} (hd : d ≠ 0) :
    Integrable (omegaInftyIntegrand d) := by
  have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := one_le_abs_intCast_of_ne_zero hd
  set r : ℝ := (Real.sqrt (max 0 (d : ℝ)))⁻¹
  let F₁ : ℝ → ℝ := fun x =>
    (Icc (-1 : ℝ) 1).indicator (fun t => 1 + |t| ^ (-(1 : ℝ) / 2)) x +
      (Icc (-1 : ℝ) 1)ᶜ.indicator (fun t => |t| ^ (-(5 : ℝ) / 4)) x
  set C₂ : ℝ := 4
  let F₂ : ℝ → ℝ := fun y =>
    (Icc (-2 : ℝ) 2).indicator
        (fun v => 1 + |v - r| ^ (-(1 : ℝ) / 2) + |v - (-r)| ^ (-(1 : ℝ) / 2)) y +
      (Icc (-2 : ℝ) 2)ᶜ.indicator (fun v => C₂ * |v| ^ (-(4 : ℝ) / 3)) y
  have hF1 : Integrable F₁ := by
    have h1a : Integrable ((Icc (-1 : ℝ) 1).indicator fun _ : ℝ => (1 : ℝ)) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h1b : Integrable ((Icc (-1 : ℝ) 1).indicator fun t : ℝ => |t| ^ (-(1 : ℝ) / 2)) := by
      simpa [sub_zero] using
        integrable_abs_sub_rpow_Icc (p := -(1 : ℝ) / 2) (by norm_num) 0 1 zero_lt_one
    have h1_in : Integrable ((Icc (-1 : ℝ) 1).indicator fun t : ℝ => 1 + |t| ^ (-(1 : ℝ) / 2)) := by
      refine (h1a.add h1b).congr (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
    have h1_out := integrable_abs_rpow_compl_Icc (p := -(5 : ℝ) / 4) (c := 1) (by norm_num) zero_lt_one
    exact h1_in.add h1_out
  have hF2 : Integrable F₂ := by
    have h2a : Integrable ((Icc (-2 : ℝ) 2).indicator fun _ : ℝ => (1 : ℝ)) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h2b := integrable_abs_sub_rpow_Icc (p := -(1 : ℝ) / 2) (by norm_num) r 2 (by norm_num)
    have h2c := integrable_abs_sub_rpow_Icc (p := -(1 : ℝ) / 2) (by norm_num) (-r) 2 (by norm_num)
    have h2_in : Integrable ((Icc (-2 : ℝ) 2).indicator
        fun v => 1 + |v - r| ^ (-(1 : ℝ) / 2) + |v - (-r)| ^ (-(1 : ℝ) / 2)) := by
      refine ((h2a.add h2b).add h2c).congr (ae_of_all _ fun v => ?_)
      by_cases hv : v ∈ Icc (-2 : ℝ) 2 <;> simp [hv, add_assoc]
    have h2_out := (integrable_abs_rpow_compl_Icc (p := -(4 : ℝ) / 3) (c := 2)
      (by norm_num) (by norm_num)).const_mul C₂
    have h2_out' : Integrable ((Icc (-2 : ℝ) 2)ᶜ.indicator fun v => C₂ * |v| ^ (-(4 : ℝ) / 3)) := by
      refine h2_out.congr (ae_of_all _ fun v => ?_)
      by_cases hv : v ∈ (Icc (-2 : ℝ) 2)ᶜ <;> simp [hv]
    exact h2_in.add h2_out'
  have hprod : Integrable (fun u : ℝ × ℝ => F₁ u.1 * F₂ u.2) := hF1.smul_prod hF2
  have hae_good : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 ∧ 1 - (d : ℝ) * u.2 ^ 2 ≠ 0 := by
    rw [ae_iff]
    have hsub : {u : ℝ × ℝ | ¬ (u.1 ≠ 0 ∧ 1 - (d : ℝ) * u.2 ^ 2 ≠ 0)} ⊆
        (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ∪
          ((univ : Set ℝ) ×ˢ ({r, -r} : Set ℝ)) := by
      rintro ⟨u1, u2⟩ hbad
      by_cases hu1 : u1 = 0
      · exact Or.inl ⟨mem_singleton_iff.mpr hu1, trivial⟩
      · right
        refine ⟨trivial, ?_⟩
        have hu2 : 1 - (d : ℝ) * u2 ^ 2 = 0 := by
          change ¬ (u1 ≠ 0 ∧ 1 - (d : ℝ) * u2 ^ 2 ≠ 0) at hbad
          tauto
        have hdu2 : (d : ℝ) * u2 ^ 2 = 1 := by linarith
        have hd_pos : 0 < (d : ℝ) := by
          by_contra hnp
          have : (d : ℝ) * u2 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) (sq_nonneg u2)
          linarith
        have hr_sq : r ^ 2 = 1 / (d : ℝ) := by
          dsimp [r]
          rw [inv_pow, max_eq_right hd_pos.le, Real.sq_sqrt hd_pos.le, one_div]
        have hu2_sq : u2 ^ 2 = r ^ 2 := by
          rw [hr_sq, eq_div_iff hd_pos.ne']
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2_sq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
    have hnull1 : (volume : Measure (ℝ × ℝ)) (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hnull2 : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ ({r, -r} : Set ℝ)) = 0 := by
      have hpair : (volume : Measure ℝ) ({r, -r} : Set ℝ) = 0 :=
        measure_union_null (measure_singleton r) (measure_singleton (-r))
      rw [Measure.volume_eq_prod, Measure.prod_prod, hpair, mul_zero]
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  refine hprod.mono' (measurable_omegaInftyIntegrand d).aestronglyMeasurable ?_
  filter_upwards [hae_good] with ⟨x, y⟩ ⟨hx_ne, hy_ne⟩
  dsimp only at hx_ne hy_ne
  have hnn : 0 ≤ omegaInftyIntegrand d (x, y) :=
    Real.rpow_nonneg (le_max_of_le_right (sq_nonneg _)) _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  set A : ℝ := |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2
  set B : ℝ := (1 - (d : ℝ) * y ^ 2) ^ 2
  have hM_ge1 : (1 : ℝ) ≤ max (1 : ℝ) (max |x| |y|) := le_max_left _ _
  have hAp : 0 < A := by
    dsimp [A]
    exact mul_pos (abs_pos.mpr hx_ne) (pow_pos (lt_of_lt_of_le zero_lt_one hM_ge1) 2)
  have hBp : 0 < B := sq_pos_of_ne_zero hy_ne
  have hA_ge_x : |x| ≤ A := by
    dsimp [A]
    have : (1 : ℝ) ≤ (max (1 : ℝ) (max |x| |y|)) ^ 2 := by nlinarith
    exact le_mul_of_one_le_right (abs_nonneg x) this
  have hB_quarter : B ^ (-(1 / 4 : ℝ)) = |1 - (d : ℝ) * y ^ 2| ^ (-(1 : ℝ) / 2) := by
    dsimp [B]
    rw [← sq_abs, ← Real.rpow_natCast |1 - (d : ℝ) * y ^ 2| 2,
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hfar_y : y ∉ Icc (-2 : ℝ) 2 → (9 / 16 : ℝ) * y ^ 4 ≤ B := by
    intro hy_out
    have hy2 : 2 < |y| := by
      by_contra hle
      have hle' : |y| ≤ 2 := not_lt.mp hle
      rw [abs_le] at hle'
      exact hy_out hle'
    have hy_sq : 4 ≤ y ^ 2 := by
      have : (2 : ℝ) ^ 2 < |y| ^ 2 := pow_lt_pow_left₀ hy2 (by norm_num) (by norm_num)
      rw [sq_abs] at this
      linarith
    have hdy_ge : y ^ 2 ≤ |(d : ℝ) * y ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact le_mul_of_one_le_left (sq_nonneg y) hd_ge1
    have hsub_ge : (3 / 4 : ℝ) * y ^ 2 ≤ |1 - (d : ℝ) * y ^ 2| := by
      have htri : |(d : ℝ) * y ^ 2| - 1 ≤ |1 - (d : ℝ) * y ^ 2| := by
        rw [abs_sub_comm]
        have hsub_abs := abs_sub_abs_le_abs_sub ((d : ℝ) * y ^ 2) 1
        rw [abs_one] at hsub_abs
        exact hsub_abs
      linarith
    dsimp [B]
    rw [← sq_abs]
    have hlhs_nn : 0 ≤ (3 / 4 : ℝ) * y ^ 2 := by positivity
    calc (9 / 16 : ℝ) * y ^ 4 = ((3 / 4 : ℝ) * y ^ 2) ^ 2 := by ring
      _ ≤ |1 - (d : ℝ) * y ^ 2| ^ 2 := pow_le_pow_left₀ hlhs_nn hsub_ge 2
  have hC2_ge1 : (9 / 16 : ℝ) ^ (-(3 : ℝ) / 4) ≤ C₂ := by
    dsimp [C₂]
    have hbase : (1 / 4 : ℝ) ≤ 9 / 16 := by norm_num
    have h1 := rpow_neg_anti_of_pos (by norm_num : (0 : ℝ) < 1 / 4) hbase
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 := by
      have : (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
      have hinv : (1 / 4 : ℝ) ^ (-1 : ℝ) = 4 := by norm_num
      linarith
    rw [show -(3 : ℝ) / 4 = -(3 / 4 : ℝ) by ring]
    linarith
  have hC2_ge2 : (9 / 16 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ C₂ := by
    have hle : (9 / 16 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (9 / 16 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
    rw [show -(3 : ℝ) / 4 = -(3 / 4 : ℝ) by ring] at hC2_ge1
    linarith
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · have hx_not : x ∉ (Icc (-1 : ℝ) 1)ᶜ := fun h => h hx
    have hF1_eq : F₁ x = 1 + |x| ^ (-(1 : ℝ) / 2) := by simp [F₁, hx, hx_not]
    rw [hF1_eq]
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · have hy_not : y ∉ (Icc (-2 : ℝ) 2)ᶜ := fun h => h hy
      have hF2_eq : F₂ y = 1 + |y - r| ^ (-(1 : ℝ) / 2) + |y - (-r)| ^ (-(1 : ℝ) / 2) := by
        simp [F₂, hy, hy_not]
      rw [hF2_eq]
      have hsplit := max_rpow_neg_le_mul hAp hBp
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
      rw [show -((1 / 2 : ℝ) + 1 / 4) = -(3 : ℝ) / 4 by ring, hB_quarter] at hsplit
      have hAx : A ^ (-(1 / 2 : ℝ)) ≤ 1 + |x| ^ (-(1 : ℝ) / 2) := by
        have hxp : 0 < |x| := abs_pos.mpr hx_ne
        have hle := rpow_neg_anti_of_pos hxp hA_ge_x (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring] at hle
        linarith
      have hBy := one_sub_mul_sq_rpow_neg_half_le hd y
      exact le_trans hsplit (mul_le_mul hAx hBy
        (Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
    · have hy_c : y ∈ (Icc (-2 : ℝ) 2)ᶜ := hy
      have hF2_eq : F₂ y = C₂ * |y| ^ (-(4 : ℝ) / 3) := by simp [F₂, hy, hy_c]
      rw [hF2_eq]
      have hy_ge2 : (1 : ℝ) ≤ |y| := by
        have hy2 : 2 < |y| := by
          by_contra hle
          exact hy (abs_le.mp (not_lt.mp hle))
        linarith
      have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy_ge2
      have hB_ge := le_trans (hfar_y hy) (le_max_right A B)
      have hy4_eq : y ^ 4 = |y| ^ 4 := by
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |y| ^ 4 := by ring
      have hlow_pos : 0 < (9 / 16 : ℝ) * y ^ 4 := by
        rw [hy4_eq]
        exact mul_pos (by norm_num) (pow_pos hy_pos 4)
      have h1 := rpow_neg_anti_of_pos hlow_pos hB_ge (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [show -(3 / 4 : ℝ) = -(3 : ℝ) / 4 by ring] at h1
      have hmul_rpow : ((9 / 16 : ℝ) * y ^ 4) ^ (-(3 : ℝ) / 4) =
          (9 / 16 : ℝ) ^ (-(3 : ℝ) / 4) * |y| ^ (-3 : ℝ) := by
        have hy4_rpow : y ^ 4 = |y| ^ (4 : ℝ) := by
          rw [hy4_eq, ← Real.rpow_natCast |y| 4]
          norm_num
        rw [hy4_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg y) _),
          ← Real.rpow_mul (abs_nonneg y)]
        norm_num
      have hy_pow_le : |y| ^ (-3 : ℝ) ≤ |y| ^ (-(4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hy_ge2 (by norm_num)
      have hF1_ge1 : 1 ≤ 1 + |x| ^ (-(1 : ℝ) / 2) :=
        le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) _)
      calc omegaInftyIntegrand d (x, y)
          ≤ ((9 / 16 : ℝ) * y ^ 4) ^ (-(3 : ℝ) / 4) := h1
        _ = (9 / 16 : ℝ) ^ (-(3 : ℝ) / 4) * |y| ^ (-3 : ℝ) := hmul_rpow
        _ ≤ C₂ * |y| ^ (-(4 : ℝ) / 3) :=
            mul_le_mul hC2_ge1 hy_pow_le (Real.rpow_nonneg (abs_nonneg y) _) (by norm_num)
        _ = 1 * (C₂ * |y| ^ (-(4 : ℝ) / 3)) := (one_mul _).symm
        _ ≤ (1 + |x| ^ (-(1 : ℝ) / 2)) * (C₂ * |y| ^ (-(4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hF1_ge1 (by positivity)
  · have hx_c : x ∈ (Icc (-1 : ℝ) 1)ᶜ := hx
    have hF1_eq : F₁ x = |x| ^ (-(5 : ℝ) / 4) := by simp [F₁, hx, hx_c]
    rw [hF1_eq]
    have hx_gt1 : 1 < |x| := by
      by_contra hle
      exact hx (abs_le.mp (not_lt.mp hle))
    have hA_ge_x3 : |x| ^ 3 ≤ A := by
      dsimp [A]
      have hx_le_M : |x| ≤ max (1 : ℝ) (max |x| |y|) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
        _ ≤ |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le_M 2) (abs_nonneg x)
    have hx3_pos : 0 < |x| ^ 3 := pow_pos (lt_trans zero_lt_one hx_gt1) 3
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · have hy_not : y ∉ (Icc (-2 : ℝ) 2)ᶜ := fun h => h hy
      have hF2_eq : F₂ y = 1 + |y - r| ^ (-(1 : ℝ) / 2) + |y - (-r)| ^ (-(1 : ℝ) / 2) := by
        simp [F₂, hy, hy_not]
      rw [hF2_eq]
      have hF2_ge1 : 1 ≤ 1 + |y - r| ^ (-(1 : ℝ) / 2) + |y - (-r)| ^ (-(1 : ℝ) / 2) := by
        have h1 : 0 ≤ |y - r| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
        have h2 : 0 ≤ |y - (-r)| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
        linarith
      have h1 := rpow_neg_anti_of_pos hx3_pos (le_trans hA_ge_x3 (le_max_left A B))
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [show -(3 / 4 : ℝ) = -(3 : ℝ) / 4 by ring] at h1
      have hx_rpow : (|x| ^ 3) ^ (-(3 : ℝ) / 4) = |x| ^ (-(9 : ℝ) / 4) := by
        rw [← Real.rpow_natCast |x| 3, ← Real.rpow_mul (abs_nonneg x)]
        norm_num
      have hx_pow_le : |x| ^ (-(9 : ℝ) / 4) ≤ |x| ^ (-(5 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num)
      calc omegaInftyIntegrand d (x, y)
          ≤ (|x| ^ 3) ^ (-(3 : ℝ) / 4) := h1
        _ = |x| ^ (-(9 : ℝ) / 4) := hx_rpow
        _ ≤ |x| ^ (-(5 : ℝ) / 4) := hx_pow_le
        _ = |x| ^ (-(5 : ℝ) / 4) * 1 := (mul_one _).symm
        _ ≤ |x| ^ (-(5 : ℝ) / 4) *
              (1 + |y - r| ^ (-(1 : ℝ) / 2) + |y - (-r)| ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hF2_ge1 (Real.rpow_nonneg (abs_nonneg x) _)
    · have hy_c : y ∈ (Icc (-2 : ℝ) 2)ᶜ := hy
      have hF2_eq : F₂ y = C₂ * |y| ^ (-(4 : ℝ) / 3) := by simp [F₂, hy, hy_c]
      rw [hF2_eq]
      have hy_pos : 0 < |y| := by
        have hy2 : 2 < |y| := by
          by_contra hle
          exact hy (abs_le.mp (not_lt.mp hle))
        linarith
      have hsplit := max_rpow_neg_le_mul hAp hBp
        (by norm_num : (0 : ℝ) < 5 / 12) (by norm_num : (0 : ℝ) < 1 / 3)
      rw [show -((5 / 12 : ℝ) + 1 / 3) = -(3 : ℝ) / 4 by ring] at hsplit
      have hAx : A ^ (-(5 / 12 : ℝ)) ≤ |x| ^ (-(5 : ℝ) / 4) := by
        have hle := rpow_neg_anti_of_pos hx3_pos hA_ge_x3 (by norm_num : (0 : ℝ) ≤ 5 / 12)
        have hrew : (|x| ^ 3) ^ (-(5 / 12 : ℝ)) = |x| ^ (-(5 : ℝ) / 4) := by
          rw [← Real.rpow_natCast |x| 3, ← Real.rpow_mul (abs_nonneg x)]
          norm_num
        rwa [hrew] at hle
      have hy4_eq : y ^ 4 = |y| ^ 4 := by
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |y| ^ 4 := by ring
      have hlow_pos : 0 < (9 / 16 : ℝ) * y ^ 4 := by
        rw [hy4_eq]
        exact mul_pos (by norm_num) (pow_pos hy_pos 4)
      have hBy : B ^ (-(1 / 3 : ℝ)) ≤ C₂ * |y| ^ (-(4 : ℝ) / 3) := by
        have hle := rpow_neg_anti_of_pos hlow_pos (hfar_y hy) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hy4_rpow : y ^ 4 = |y| ^ (4 : ℝ) := by
          rw [hy4_eq, ← Real.rpow_natCast |y| 4]
          norm_num
        have hrew : ((9 / 16 : ℝ) * y ^ 4) ^ (-(1 / 3 : ℝ)) =
            (9 / 16 : ℝ) ^ (-(1 / 3 : ℝ)) * |y| ^ (-(4 : ℝ) / 3) := by
          rw [hy4_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg y) _),
            ← Real.rpow_mul (abs_nonneg y)]
          norm_num
        rw [hrew] at hle
        exact le_trans hle (mul_le_mul_of_nonneg_right hC2_ge2
          (Real.rpow_nonneg (abs_nonneg y) _))
      calc omegaInftyIntegrand d (x, y)
          ≤ A ^ (-(5 / 12 : ℝ)) * B ^ (-(1 / 3 : ℝ)) := hsplit
        _ ≤ |x| ^ (-(5 : ℝ) / 4) * (C₂ * |y| ^ (-(4 : ℝ) / 3)) :=
            mul_le_mul hAx hBy (Real.rpow_nonneg hBp.le _) (Real.rpow_nonneg (abs_nonneg x) _)

/-- Strict positivity of the archimedean density: `0 < omegaInfty d` for all `d ≠ 0`. -/
theorem omegaInfty_pos {d : ℤ} (hd : d ≠ 0) : 0 < omegaInfty d := by
  rw [omegaInfty_eq_integral]
  set box : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  set M_d : ℝ := max 8 ((1 + |(d : ℝ)|) ^ 2)
  have hM_pos : 0 < M_d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_left _ _)
  have hint := integrable_omegaInftyIntegrand hd
  have hnn : ∀ u : ℝ × ℝ, 0 ≤ omegaInftyIntegrand d u :=
    fun _ => Real.rpow_nonneg (le_max_of_le_right (sq_nonneg _)) _
  have hbox_le : ∀ u ∈ box, M_d ^ (-(3 : ℝ) / 4) ≤ omegaInftyIntegrand d u := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy0, hy1⟩⟩
    dsimp only at hx1 hx2 hy0 hy1
    have hx_abs : |x| = x := abs_of_pos (lt_of_lt_of_le zero_lt_one hx1)
    have hy_abs : |y| = y := abs_of_nonneg hy0
    have hmax_le : max (1 : ℝ) (max |x| |y|) ≤ 2 := by
      rw [hx_abs, hy_abs]
      exact max_le (by norm_num) (max_le hx2 (le_trans hy1 (by norm_num)))
    have hx1_abs : 1 ≤ |x| := by rwa [hx_abs]
    have hx2_abs : |x| ≤ 2 := by rwa [hx_abs]
    have hA_ge1 : 1 ≤ |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (max (1 : ℝ) (max |x| |y|)) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ max (1 : ℝ) (max |x| |y|) := le_max_left _ _
        nlinarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2 :=
            mul_le_mul hx1_abs h1 zero_le_one (by linarith)
    have hA_le8 : |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2 ≤ 8 := by
      have hsq : (max (1 : ℝ) (max |x| |y|)) ^ 2 ≤ 4 := by
        have hnn_m : 0 ≤ max (1 : ℝ) (max |x| |y|) := le_trans zero_le_one (le_max_left _ _)
        nlinarith
      calc |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2
          ≤ 2 * 4 := mul_le_mul hx2_abs hsq (sq_nonneg _) (by norm_num)
        _ = 8 := by norm_num
    have hB_le : (1 - (d : ℝ) * y ^ 2) ^ 2 ≤ (1 + |(d : ℝ)|) ^ 2 := by
      rw [← sq_abs]
      have habs : |1 - (d : ℝ) * y ^ 2| ≤ 1 + |(d : ℝ)| := by
        have h1 : |1 - (d : ℝ) * y ^ 2| ≤ |1| + |(d : ℝ) * y ^ 2| := abs_sub _ _
        rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg y)] at h1
        have hy2_le1 : y ^ 2 ≤ 1 := by nlinarith
        have hdy : |(d : ℝ)| * y ^ 2 ≤ |(d : ℝ)| :=
          mul_le_of_le_one_right (abs_nonneg _) hy2_le1
        linarith
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have harch_ge1 : 1 ≤ archMax2D d (x, y) := le_trans hA_ge1 (le_max_left _ _)
    have harch_le : archMax2D d (x, y) ≤ M_d :=
      max_le (le_trans hA_le8 (le_max_left _ _)) (le_trans hB_le (le_max_right _ _))
    have h1 := rpow_neg_anti_of_pos (lt_of_lt_of_le zero_lt_one harch_ge1) harch_le
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    simpa [omegaInftyIntegrand, show -(3 / 4 : ℝ) = -(3 : ℝ) / 4 by ring] using h1
  have hvol_box : (volume box).toReal = 1 := by
    dsimp [box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hint_box : IntegrableOn (omegaInftyIntegrand d) box := hint.integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => M_d ^ (-(3 : ℝ) / 4)) box := by
    refine integrableOn_const (hs := ?_)
    dsimp [box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hset_le : M_d ^ (-(3 : ℝ) / 4) ≤ ∫ u in box, omegaInftyIntegrand d u := by
    calc M_d ^ (-(3 : ℝ) / 4)
        = (volume box).toReal * M_d ^ (-(3 : ℝ) / 4) := by rw [hvol_box, one_mul]
      _ = ∫ _ in box, M_d ^ (-(3 : ℝ) / 4) := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
      _ ≤ ∫ u in box, omegaInftyIntegrand d u :=
          setIntegral_mono_on hconst_int hint_box hbox_meas hbox_le
  have hbox_le_all : ∫ u in box, omegaInftyIntegrand d u ≤ ∫ u, omegaInftyIntegrand d u := by
    calc ∫ u in box, omegaInftyIntegrand d u
        ≤ ∫ u in (univ : Set (ℝ × ℝ)), omegaInftyIntegrand d u :=
          setIntegral_mono_set hint.integrableOn (ae_of_all _ hnn)
            (Eventually.of_forall fun _ _ => trivial)
      _ = ∫ u, omegaInftyIntegrand d u := setIntegral_univ
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hM_pos _) (le_trans hset_le hbox_le_all)

/-- Homogeneous `3D` real height cone
`{ (x₀, x₁, x₂) ∈ ℝ_{>0} × ℝ² | max(x₀ |x₁| max(x₀, |x₁|, |x₂|)², (x₀² - d x₂²)²) ≤ Λ }`. -/
def realConePos (d : ℤ) (Λ : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  { x | 0 < x.1 ∧
      max (x.1 * |x.2.1| * (max x.1 (max |x.2.1| |x.2.2|)) ^ 2)
        ((x.1 ^ 2 - (d : ℝ) * x.2.2 ^ 2) ^ 2) ≤ Λ }

lemma measurableSet_realConePos (d : ℤ) (Λ : ℝ) : MeasurableSet (realConePos d Λ) := by
  have hx0 : Measurable fun x : ℝ × (ℝ × ℝ) => x.1 := measurable_fst
  have hx1 : Measurable fun x : ℝ × (ℝ × ℝ) => |x.2.1| :=
    continuous_abs.measurable.comp (measurable_fst.comp measurable_snd)
  have hx2 : Measurable fun x : ℝ × (ℝ × ℝ) => x.2.2 := measurable_snd.comp measurable_snd
  have hx2_abs : Measurable fun x : ℝ × (ℝ × ℝ) => |x.2.2| := continuous_abs.measurable.comp hx2
  have hm1 : MeasurableSet { x : ℝ × (ℝ × ℝ) | 0 < x.1 } := measurableSet_Ioi.preimage hx0
  have hA : Measurable fun x : ℝ × (ℝ × ℝ) =>
      x.1 * |x.2.1| * (max x.1 (max |x.2.1| |x.2.2|)) ^ 2 :=
    (hx0.mul hx1).mul ((hx0.max (hx1.max hx2_abs)).pow_const 2)
  have hB : Measurable fun x : ℝ × (ℝ × ℝ) => (x.1 ^ 2 - (d : ℝ) * x.2.2 ^ 2) ^ 2 :=
    ((hx0.pow_const 2).sub (measurable_const.mul (hx2.pow_const 2))).pow_const 2
  exact hm1.inter (measurableSet_Iic.preimage (hA.max hB))

private lemma lintegral_scale_1d {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℝ, g x = ENNReal.ofReal c * ∫⁻ u : ℝ, g (c * u) := by
  have hmap := Real.map_volume_mul_left hc.ne'
  have hl : ∫⁻ x : ℝ, g x ∂(Measure.map (fun u => c * u) volume) =
      ∫⁻ u : ℝ, g (c * u) :=
    lintegral_map hg (measurable_const_mul c)
  rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_inv, abs_of_pos hc] at hl
  rw [← hl, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_scale_2d {c : ℝ} (hc : 0 < c) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : ℝ × ℝ, g q = ENNReal.ofReal (c ^ 2) * ∫⁻ p : ℝ × ℝ, g (c * p.1, c * p.2) := by
  change ∫⁻ q : ℝ × ℝ, g q ∂(volume.prod volume) =
    ENNReal.ofReal (c ^ 2) * ∫⁻ p : ℝ × ℝ, g (c * p.1, c * p.2) ∂(volume.prod volume)
  rw [lintegral_prod _ hg.aemeasurable]
  have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, g (x, y) = ENNReal.ofReal c * ∫⁻ v : ℝ, g (x, c * v) :=
    fun x => lintegral_scale_1d hc (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hm_v : Measurable fun x : ℝ => ∫⁻ v : ℝ, g (x, c * v) :=
    Measurable.lintegral_prod_right'
      (hg.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  rw [lintegral_const_mul (ENNReal.ofReal c) hm_v, lintegral_scale_1d hc hm_v,
    ← mul_assoc, ← ENNReal.ofReal_mul hc.le, ← sq]
  congr 1
  have hcomp_m : Measurable fun p : ℝ × ℝ => g (c * p.1, c * p.2) :=
    hg.comp ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))
  rw [lintegral_prod _ hcomp_m.aemeasurable]

lemma volume_eq_lintegral_proj {S : Set (ℝ × (ℝ × ℝ))} (hS : MeasurableSet S)
    (hpos : ∀ z ∈ S, 0 < z.1) :
    (volume : Measure (ℝ × (ℝ × ℝ))) S =
      ∫⁻ p : ℝ × ℝ, ∫⁻ x0 : ℝ,
        if 0 < x0 ∧ (x0, (x0 * p.1, x0 * p.2)) ∈ S then ENNReal.ofReal (x0 ^ 2) else 0 := by
  rw [← lintegral_indicator_one hS]
  change ∫⁻ z : ℝ × (ℝ × ℝ), S.indicator 1 z ∂(volume.prod (volume : Measure (ℝ × ℝ))) = _
  rw [lintegral_prod _ (measurable_one.indicator hS).aemeasurable]
  let F_unc : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    if 0 < q.1 ∧ (q.1, (q.1 * q.2.1, q.1 * q.2.2)) ∈ S then ENNReal.ofReal (q.1 ^ 2) else 0
  have hF_meas : Measurable F_unc := by
    have hcond1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | 0 < q.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have hmap : Measurable fun q : ℝ × (ℝ × ℝ) => (q.1, (q.1 * q.2.1, q.1 * q.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd)))
    have hcond2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | (q.1, (q.1 * q.2.1, q.1 * q.2.2)) ∈ S} :=
      hS.preimage hmap
    exact Measurable.ite (hcond1.inter hcond2)
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)) measurable_const
  have hslice : ∀ x0 : ℝ,
      ∫⁻ q : ℝ × ℝ, S.indicator 1 (x0, q) = ∫⁻ p : ℝ × ℝ, F_unc (x0, p) := by
    intro x0
    by_cases hx0 : 0 < x0
    · have hm_slice : Measurable fun q : ℝ × ℝ => S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (x0, q) :=
        (measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id)
      have hm_scaled : Measurable fun p : ℝ × ℝ =>
          S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (x0, (x0 * p.1, x0 * p.2)) :=
        hm_slice.comp (((measurable_const_mul x0).comp measurable_fst).prodMk
          ((measurable_const_mul x0).comp measurable_snd))
      rw [lintegral_scale_2d hx0 hm_slice, ← lintegral_const_mul (ENNReal.ofReal (x0 ^ 2)) hm_scaled]
      congr 1; ext p
      dsimp [F_unc]
      by_cases hp : (x0, (x0 * p.1, x0 * p.2)) ∈ S <;> simp [hx0, hp]
    · have hzero_l : ∀ q : ℝ × ℝ, S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (x0, q) = 0 := by
        intro q
        by_cases hq : (x0, q) ∈ S
        · exact (hx0 (hpos (x0, q) hq)).elim
        · simp [hq]
      have hzero_r : ∀ p : ℝ × ℝ, F_unc (x0, p) = 0 := by
        intro p; dsimp [F_unc]; simp [hx0]
      simp_rw [hzero_l, hzero_r]
  simp_rw [hslice]
  have hprod1 := lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    F_unc hF_meas.aemeasurable
  have hprod2 := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    F_unc hF_meas.aemeasurable
  calc (∫⁻ x : ℝ, ∫⁻ p : ℝ × ℝ, F_unc (x, p) ∂volume ∂volume)
      = ∫⁻ q : ℝ × (ℝ × ℝ), F_unc q ∂(volume.prod volume) := hprod1.symm
    _ = ∫⁻ p : ℝ × ℝ, ∫⁻ x0 : ℝ, F_unc (x0, p) ∂volume ∂volume := hprod2
    _ = _ := rfl

lemma lintegral_x0_sq_Ioc {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x0 : ℝ, if 0 < x0 ∧ x0 ≤ R then ENNReal.ofReal (x0 ^ 2) else 0) =
      ENNReal.ofReal (R ^ 3 / 3) := by
  have hind : (fun x0 : ℝ => if 0 < x0 ∧ x0 ≤ R then ENNReal.ofReal (x0 ^ 2) else 0) =
      (Ioc 0 R).indicator fun x0 => ENNReal.ofReal (x0 ^ 2) := by
    ext x0; by_cases h : 0 < x0 ∧ x0 ≤ R <;> simp [Set.indicator, mem_Ioc, h]
  rw [hind, lintegral_indicator measurableSet_Ioc]
  have hint_on : IntegrableOn (fun x0 : ℝ => x0 ^ 2) (Ioc 0 R) :=
    (continuous_pow 2).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun x0 => sq_nonneg x0),
    ← intervalIntegral.integral_of_le hR, integral_pow]
  norm_num

lemma real_mul_max_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) :
    a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ha)]

/-- **Exact `3D` Height-Cone Volume Identity**:
For every `d ≠ 0` and every `Λ ≥ 0`,
`volume (realConePos d Λ) = ENNReal.ofReal (Λ ^ (3 / 4) * alphaBT * omegaInfty d)`. -/
theorem volume_realConePos_eq {d : ℤ} (hd : d ≠ 0) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    volume (realConePos d Λ) =
      ENNReal.ofReal (Λ ^ ((3 : ℝ) / 4) * alphaBT * omegaInfty d) := by
  rcases eq_or_lt_of_le hΛ with rfl | hΛ_pos
  · have hempty : ∀ᵐ x : ℝ × (ℝ × ℝ) ∂volume, x ∉ realConePos d 0 := by
      have hnull : (volume : Measure (ℝ × (ℝ × ℝ)))
          ((univ : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ (univ : Set ℝ))) = 0 := by
        change (volume.prod (volume.prod volume)) _ = 0
        rw [Measure.prod_prod, Measure.prod_prod, Real.volume_singleton]
        simp
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hnull
      simp only [not_not] at hx
      rcases hx with ⟨hx0, hmax0⟩
      have hA0 : x.1 * |x.2.1| * (max x.1 (max |x.2.1| |x.2.2|)) ^ 2 ≤ 0 :=
        le_trans (le_max_left _ _) hmax0
      have hm_pos : 0 < (max x.1 (max |x.2.1| |x.2.2|)) ^ 2 :=
        pow_pos (lt_of_lt_of_le hx0 (le_max_left _ _)) 2
      have hx10 : x.2.1 = 0 := by
        by_contra hne
        have : 0 < x.1 * |x.2.1| * (max x.1 (max |x.2.1| |x.2.2|)) ^ 2 :=
          mul_pos (mul_pos hx0 (abs_pos.mpr hne)) hm_pos
        linarith
      exact ⟨trivial, mem_singleton_iff.mpr hx10, trivial⟩
    have hvol0 : volume (realConePos d 0) = 0 := by
      rw [ae_iff] at hempty
      have hset : {a | ¬ a ∉ realConePos d 0} = realConePos d 0 := by ext a; simp
      rwa [hset] at hempty
    rw [hvol0, Real.zero_rpow (by norm_num), zero_mul, zero_mul, ENNReal.ofReal_zero]
  · rw [volume_eq_lintegral_proj (measurableSet_realConePos d Λ) (fun z hz => hz.1)]
    have hae_u1 : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 := by
      rw [ae_iff]
      have hsub : {u : ℝ × ℝ | ¬ u.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
        ext ⟨u1, u2⟩; simp
      rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hl_congr :
        (∫⁻ u : ℝ × ℝ, ∫⁻ x0 : ℝ,
          if 0 < x0 ∧ (x0, (x0 * u.1, x0 * u.2)) ∈ realConePos d Λ
          then ENNReal.ofReal (x0 ^ 2) else 0) =
        ∫⁻ u : ℝ × ℝ, ENNReal.ofReal
          ((Λ ^ ((3 : ℝ) / 4) * alphaBT) * omegaInftyIntegrand d u) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_u1] with ⟨u1, u2⟩ hu1_ne
      set M : ℝ := archMax2D d (u1, u2)
      have hM_pos : 0 < M := by
        have hm1 : 1 ≤ max (1 : ℝ) (max |u1| |u2|) := le_max_left _ _
        have hA_pos : 0 < |u1| * (max (1 : ℝ) (max |u1| |u2|)) ^ 2 :=
          mul_pos (abs_pos.mpr hu1_ne) (by nlinarith)
        exact lt_of_lt_of_le hA_pos (le_max_left _ _)
      set R : ℝ := (Λ / M) ^ ((1 : ℝ) / 4)
      have hΛM_pos : 0 < Λ / M := div_pos hΛ_pos hM_pos
      have hR_pos : 0 < R := Real.rpow_pos_of_pos hΛM_pos _
      have hR4 : R ^ 4 = Λ / M := by
        dsimp [R]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hΛM_pos.le]
        norm_num
      have hscale : ∀ x0 : ℝ, 0 < x0 →
          max (x0 * |x0 * u1| * (max x0 (max |x0 * u1| |x0 * u2|)) ^ 2)
            ((x0 ^ 2 - (d : ℝ) * (x0 * u2) ^ 2) ^ 2) = x0 ^ 4 * M := by
        intro x0 hx0
        have habs1 : |x0 * u1| = x0 * |u1| := by rw [abs_mul, abs_of_pos hx0]
        have habs2 : |x0 * u2| = x0 * |u2| := by rw [abs_mul, abs_of_pos hx0]
        have hmax_in : max x0 (max |x0 * u1| |x0 * u2|) = x0 * max (1 : ℝ) (max |u1| |u2|) := by
          rw [habs1, habs2, ← real_mul_max_of_nonneg hx0.le,
            real_mul_max_of_nonneg hx0.le (b := 1), mul_one]
        have hA : x0 * |x0 * u1| * (max x0 (max |x0 * u1| |x0 * u2|)) ^ 2 =
            x0 ^ 4 * (|u1| * (max (1 : ℝ) (max |u1| |u2|)) ^ 2) := by
          rw [hmax_in, habs1]; ring
        have hB : (x0 ^ 2 - (d : ℝ) * (x0 * u2) ^ 2) ^ 2 =
            x0 ^ 4 * ((1 - (d : ℝ) * u2 ^ 2) ^ 2) := by ring
        rw [hA, hB, ← real_mul_max_of_nonneg (pow_nonneg hx0.le 4)]
        rfl
      have hcond : ∀ x0 : ℝ,
          (0 < x0 ∧ (x0, (x0 * u1, x0 * u2)) ∈ realConePos d Λ) ↔ (0 < x0 ∧ x0 ≤ R) := by
        intro x0
        constructor
        · rintro ⟨hx0, _, hle⟩
          rw [hscale x0 hx0] at hle
          refine ⟨hx0, ?_⟩
          have hx4 : x0 ^ 4 ≤ R ^ 4 := by
            rw [hR4, le_div_iff₀ hM_pos]
            exact hle
          by_contra hgt
          have : R ^ 4 < x0 ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge hgt) hR_pos.le (by norm_num)
          linarith
        · rintro ⟨hx0, hle⟩
          refine ⟨hx0, hx0, ?_⟩
          rw [hscale x0 hx0]
          have hx4 : x0 ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hx0.le hle 4
          rw [hR4, le_div_iff₀ hM_pos] at hx4
          exact hx4
      simp_rw [hcond]
      rw [lintegral_x0_sq_Ioc hR_pos.le]
      congr 1
      have hR3 : R ^ 3 = Λ ^ ((3 : ℝ) / 4) * M ^ (-(3 : ℝ) / 4) := by
        dsimp [R]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hΛM_pos.le,
          show ((1 : ℝ) / 4) * (3 : ℕ) = (3 : ℝ) / 4 by norm_num,
          Real.div_rpow hΛ_pos.le hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le,
          show -((3 : ℝ) / 4) = -(3 : ℝ) / 4 by ring]
      rw [hR3]
      unfold alphaBT omegaInftyIntegrand
      dsimp [M]
      ring
    rw [hl_congr]
    have hint_scaled : Integrable
        (fun u : ℝ × ℝ => (Λ ^ ((3 : ℝ) / 4) * alphaBT) * omegaInftyIntegrand d u) :=
      (integrable_omegaInftyIntegrand hd).const_mul _
    have hnn_scaled : ∀ u : ℝ × ℝ,
        0 ≤ (Λ ^ ((3 : ℝ) / 4) * alphaBT) * omegaInftyIntegrand d u := by
      intro u
      have h1 : 0 ≤ Λ ^ ((3 : ℝ) / 4) * alphaBT := by unfold alphaBT; positivity
      exact mul_nonneg h1 (Real.rpow_nonneg (le_max_of_le_right (sq_nonneg _)) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled (ae_of_all _ hnn_scaled),
      integral_const_mul, ← omegaInfty_eq_integral, mul_assoc]

/-! ### Part 2: Non-Archimedean Shell Densities, Uniform Positivity, and Global Euler Product -/

/-- `UnimodularMod3 m x` holds for `m ≥ 1` iff `gcd(m, x₀.val, x₁.val, x₂.val) = 1`. -/
theorem unimodularMod3_iff_gcd_eq_one {m : ℕ} [NeZero m]
    (x : ZMod m × ZMod m × ZMod m) :
    UnimodularMod3 m x ↔
      Nat.gcd m (Nat.gcd x.1.val (Nat.gcd x.2.1.val x.2.2.val)) = 1 := by
  constructor
  · rintro ⟨a, ha⟩
    set g : ℕ := Nat.gcd x.1.val (Nat.gcd x.2.1.val x.2.2.val)
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m))
    rcases eq_or_lt_of_le hm_pos with hm1 | hm2
    · rw [← hm1, Nat.gcd_one_left]
    · set S : ℕ := a.1.val * x.1.val + a.2.1.val * x.2.1.val + a.2.2.val * x.2.2.val
      have hcast : ((S : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        dsimp [S]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        exact ha
      have hmod : S % m = 1 := by
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm2] at hval
        exact hval
      have hdiv : m * (S / m) + 1 = S := by
        have := Nat.div_add_mod S m
        rwa [hmod] at this
      set gm : ℕ := Nat.gcd m g
      have hgm : gm ∣ m := Nat.gcd_dvd_left _ _
      have hg123 : gm ∣ g := Nat.gcd_dvd_right _ _
      have hg0 : gm ∣ x.1.val := hg123.trans (Nat.gcd_dvd_left _ _)
      have hg23 : gm ∣ Nat.gcd x.2.1.val x.2.2.val := hg123.trans (Nat.gcd_dvd_right _ _)
      have hg1 : gm ∣ x.2.1.val := hg23.trans (Nat.gcd_dvd_left _ _)
      have hg2 : gm ∣ x.2.2.val := hg23.trans (Nat.gcd_dvd_right _ _)
      have hgS : gm ∣ S :=
        Nat.dvd_add (Nat.dvd_add (dvd_mul_of_dvd_right hg0 _) (dvd_mul_of_dvd_right hg1 _))
          (dvd_mul_of_dvd_right hg2 _)
      rw [← hdiv] at hgS
      have hg_one : gm ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgm _)).mp hgS
      exact Nat.eq_one_of_dvd_one hg_one
  · intro hgcd
    set g₂₃ : ℕ := Nat.gcd x.2.1.val x.2.2.val
    set g₁₂₃ : ℕ := Nat.gcd x.1.val g₂₃
    have h0 := Nat.gcd_eq_gcd_ab m g₁₂₃
    have h1 := Nat.gcd_eq_gcd_ab x.1.val g₂₃
    have h2 := Nat.gcd_eq_gcd_ab x.2.1.val x.2.2.val
    rw [hgcd, Nat.cast_one] at h0
    set u₀ : ℤ := Nat.gcdA m g₁₂₃
    set v₀ : ℤ := Nat.gcdB m g₁₂₃
    set u₁ : ℤ := Nat.gcdA x.1.val g₂₃
    set v₁ : ℤ := Nat.gcdB x.1.val g₂₃
    set u₂ : ℤ := Nat.gcdA x.2.1.val x.2.2.val
    set v₂ : ℤ := Nat.gcdB x.2.1.val x.2.2.val
    have hlin : (1 : ℤ) = (m : ℤ) * u₀ +
        (v₀ * u₁) * (x.1.val : ℤ) +
        (v₀ * v₁ * u₂) * (x.2.1.val : ℤ) +
        (v₀ * v₁ * v₂) * (x.2.2.val : ℤ) := by
      calc (1 : ℤ) = (m : ℤ) * u₀ + (g₁₂₃ : ℤ) * v₀ := h0
        _ = (m : ℤ) * u₀ + ((x.1.val : ℤ) * u₁ + (g₂₃ : ℤ) * v₁) * v₀ := by
              rw [show (g₁₂₃ : ℤ) = (x.1.val : ℤ) * u₁ + (g₂₃ : ℤ) * v₁ from h1]
        _ = (m : ℤ) * u₀ + ((x.1.val : ℤ) * u₁ +
              ((x.2.1.val : ℤ) * u₂ + (x.2.2.val : ℤ) * v₂) * v₁) * v₀ := by
              rw [show (g₂₃ : ℤ) = (x.2.1.val : ℤ) * u₂ + (x.2.2.val : ℤ) * v₂ from h2]
        _ = _ := by ring
    refine ⟨(((v₀ * u₁ : ℤ) : ZMod m), ((v₀ * v₁ * u₂ : ℤ) : ZMod m),
        ((v₀ * v₁ * v₂ : ℤ) : ZMod m)), ?_⟩
    have hz := congrArg (fun t : ℤ => (t : ZMod m)) hlin
    push_cast at hz
    have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
    rw [hm0, zero_mul, zero_add,
      ZMod.natCast_zmod_val x.1, ZMod.natCast_zmod_val x.2.1, ZMod.natCast_zmod_val x.2.2] at hz
    dsimp only
    push_cast
    exact hz.symm

/-- Number of elements of `ZMod m` whose canonical representative in `[0, m)` is divisible by `q`
(for `q ∣ m`, `m > 0`) equals `m / q`. -/
lemma card_zmod_dvd_eq {m q : ℕ} [NeZero m] (hm : 0 < m) (hq : q ∣ m) :
    ((Finset.univ : Finset (ZMod m)).filter fun z => q ∣ z.val).card = m / q := by
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq hm
  have hmul : q * (m / q) = m := Nat.mul_div_cancel' hq
  symm
  rw [← Finset.card_range (m / q)]
  refine Finset.card_bij (fun j _ => ((q * j : ℕ) : ZMod m)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : q * j < m := by
      calc q * j < q * (m / q) := Nat.mul_lt_mul_of_pos_left hj hq_pos
        _ = m := hmul
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right q j
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hlt₁ : q * j₁ < m := by
      calc q * j₁ < q * (m / q) := Nat.mul_lt_mul_of_pos_left hj₁ hq_pos
        _ = m := hmul
    have hlt₂ : q * j₂ < m := by
      calc q * j₂ < q * (m / q) := Nat.mul_lt_mul_of_pos_left hj₂ hq_pos
        _ = m := hmul
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Nat.eq_of_mul_eq_mul_left hq_pos hval
  · intro z hz
    rw [Finset.mem_filter] at hz
    rcases hz.2 with ⟨j, hj_eq⟩
    have hlt : q * j < q * (m / q) := by
      rw [hmul, ← hj_eq]
      exact ZMod.val_lt z
    have hj_lt : j < m / q := lt_of_mul_lt_mul_left hlt hq_pos.le
    refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [← hj_eq, ZMod.natCast_zmod_val]

lemma mem_unimodularTriples_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) :
    x ∈ unimodularTriples (p ^ k) ↔
      ¬ (p ∣ x.1.val ∧ p ∣ x.2.1.val ∧ p ∣ x.2.2.val) := by
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have : NeZero (p ^ k) := ⟨hpk_ne⟩
  unfold unimodularTriples
  split_ifs with h0
  · exact (hpk_ne h0).elim
  · rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, unimodularMod3_iff_gcd_eq_one]
    change Nat.Coprime (p ^ k) (Nat.gcd x.1.val (Nat.gcd x.2.1.val x.2.2.val)) ↔ _
    rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero (by omega : k ≠ 0)),
      hp.coprime_iff_not_dvd, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]

/-- Exact cardinality of `unimodularTriples (p ^ k)` for prime `p` and `k ≥ 1`. -/
theorem card_unimodularTriples_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((unimodularTriples (p ^ k)).card : ℝ) / (((p ^ k : ℕ) : ℝ) ^ 3) =
      1 - 1 / (p : ℝ) ^ 3 := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  set S : Finset (ZMod (p ^ k)) :=
    (Finset.univ : Finset (ZMod (p ^ k))).filter fun z => p ∣ z.val
  have hpdvd : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
  have hcard_S : S.card = p ^ (k - 1) := by
    rw [card_zmod_dvd_eq hpk_pos hpdvd]
    have hmul : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    exact Nat.div_eq_of_eq_mul_right hp.pos hmul.symm
  set bad : Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) := S ×ˢ (S ×ˢ S)
  have hcompl : unimodularTriples (p ^ k) = Finset.univ \ bad := by
    ext x
    rw [mem_unimodularTriples_prime_pow hp hk, Finset.mem_sdiff]
    simp [bad, S]
  have hsub_le : bad.card ≤ (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).card :=
    Finset.card_le_univ bad
  have huniv_card :
      (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).card = (p ^ k) ^ 3 := by
    simp [ZMod.card, pow_three]
  have hbad_card : bad.card = (p ^ (k - 1)) ^ 3 := by
    simp [bad, Finset.card_product, hcard_S, pow_three]
  have hcard_eq : (unimodularTriples (p ^ k)).card = (p ^ k) ^ 3 - (p ^ (k - 1)) ^ 3 := by
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, huniv_card, hbad_card]
  rw [hcard_eq]
  rw [huniv_card, hbad_card] at hsub_le
  rw [Nat.cast_sub hsub_le]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk_eq : ((p ^ k : ℕ) : ℝ) = (p : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hk]
  push_cast
  rw [show (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hk]]
  have hpk1_ne : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp_ne
  field_simp [hp_ne, hpk1_ne]

/-- Residue classes modulo `p^{e+1}` in the `e`-th `p`-adic valuation shell
`gcd(p^{e+1}, x₀ x₁, (x₀² - d x₂²)²) = p^e`. -/
def padicShellPts (d : ℤ) (p e : ℕ) :
    Finset (ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) :=
  (unimodularTriples (p ^ (e + 1))).filter fun x =>
    localAnticanonicalGcd d (p ^ (e + 1)) x = p ^ e

/-- `p`-adic Haar measure `ρ_p(e; d)` of the `e`-th valuation shell inside `ℤ_p³ \ p ℤ_p³`. -/
def padicShellDensity (d : ℤ) (p e : ℕ) : ℝ :=
  ((padicShellPts d p e).card : ℝ) / (((p ^ (e + 1) : ℕ) : ℝ) ^ 3)

lemma padicShellDensity_nonneg (d : ℤ) (p e : ℕ) : 0 ≤ padicShellDensity d p e := by
  unfold padicShellDensity
  positivity

/-- Number of pairs `(x₀, x₁) ∈ (ZMod (p^k))²` with `x₀ * x₁ = 0` is at most `(k + 1) * p^k`. -/
private lemma card_mul_eq_zero_zmod_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) [NeZero (p ^ k)] :
    ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
        fun y => y.1 * y.2 = 0).card ≤ (k + 1) * p ^ k := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  let bucket : ℕ → Finset (ZMod (p ^ k) × ZMod (p ^ k)) := fun a =>
    (((Finset.univ : Finset (ZMod (p ^ k))).filter fun z => p ^ a ∣ z.val) ×ˢ
      ((Finset.univ : Finset (ZMod (p ^ k))).filter fun z => p ^ (k - a) ∣ z.val))
  have hsub : ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
      fun y => y.1 * y.2 = 0) ⊆ (Finset.range (k + 1)).biUnion bucket := by
    intro ⟨y₀, y₁⟩ hy
    rw [Finset.mem_filter] at hy
    have hprod_dvd : p ^ k ∣ y₀.val * y₁.val := by
      have hval0 : (y₀ * y₁).val = 0 := by rw [hy.2]; exact ZMod.val_zero
      rw [ZMod.val_mul] at hval0
      exact Nat.dvd_of_mod_eq_zero hval0
    set g : ℕ := Nat.gcd (p ^ k) y₀.val
    have hg_dvd : g ∣ p ^ k := Nat.gcd_dvd_left _ _
    obtain ⟨a, ha_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    rw [Finset.mem_biUnion]
    refine ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le), ?_⟩
    dsimp [bucket]
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [← hg_eq]; exact Nat.gcd_dvd_right _ _
    · by_cases hak : a = k
      · subst hak; simp
      · have ha_lt : a < k := lt_of_le_of_ne ha_le hak
        have hy0_div : p ^ a ∣ y₀.val := by rw [← hg_eq]; exact Nat.gcd_dvd_right _ _
        rcases hy0_div with ⟨q₀, hq₀⟩
        have hnot_p : ¬ (p ∣ q₀) := by
          intro hpq
          rcases hpq with ⟨q₀', rfl⟩
          have hdvd_succ : p ^ (a + 1) ∣ g := by
            refine Nat.dvd_gcd (pow_dvd_pow p (Nat.succ_le_of_lt ha_lt)) ?_
            rw [hq₀, pow_succ]
            exact ⟨q₀', by ring⟩
          rw [hg_eq] at hdvd_succ
          have := Nat.le_of_dvd (pow_pos hp.pos a) hdvd_succ
          have hlt : p ^ a < p ^ (a + 1) :=
            Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
          omega
        have hcop : Nat.Coprime (p ^ (k - a)) q₀ :=
          ((hp.coprime_iff_not_dvd.mpr hnot_p).pow_left (k - a))
        have hpk_split : p ^ a * p ^ (k - a) = p ^ k := by
          rw [← pow_add, Nat.add_sub_of_le ha_le]
        have hmul_dvd : p ^ a * p ^ (k - a) ∣ p ^ a * (q₀ * y₁.val) := by
          rw [hpk_split]
          have : y₀.val * y₁.val = p ^ a * (q₀ * y₁.val) := by rw [hq₀]; ring
          rwa [← this]
        have hrem_dvd : p ^ (k - a) ∣ q₀ * y₁.val :=
          (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp hmul_dvd
        exact hcop.dvd_of_dvd_mul_left hrem_dvd
  have hcard_bucket : ∀ a ∈ Finset.range (k + 1), (bucket a).card = p ^ k := by
    intro a ha
    have ha_le : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    dsimp [bucket]
    rw [Finset.card_product,
      card_zmod_dvd_eq hpk_pos (pow_dvd_pow p ha_le),
      card_zmod_dvd_eq hpk_pos (pow_dvd_pow p (Nat.sub_le k a))]
    have hsplit : p ^ a * p ^ (k - a) = p ^ k := by
      rw [← pow_add, Nat.add_sub_of_le ha_le]
    have hd1 : p ^ k / p ^ a = p ^ (k - a) :=
      Nat.div_eq_of_eq_mul_right (pow_pos hp.pos a) hsplit.symm
    have hd2 : p ^ k / p ^ (k - a) = p ^ a :=
      Nat.div_eq_of_eq_mul_right (pow_pos hp.pos (k - a)) (by rw [mul_comm]; exact hsplit.symm)
    rw [hd1, hd2, mul_comm]
    exact hsplit
  calc ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
          fun y => y.1 * y.2 = 0).card
      ≤ ((Finset.range (k + 1)).biUnion bucket).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ Finset.range (k + 1), (bucket a).card := Finset.card_biUnion_le
    _ = ∑ _a ∈ Finset.range (k + 1), p ^ k := Finset.sum_congr rfl hcard_bucket
    _ = (k + 1) * p ^ k := by simp

/-- At level `k`, the number of triples `x ∈ (ZMod (p^k))³` with `p^k ∣ localAnticanonicalGcd d (p^k) x`
is at most `(k + 1) * (p ^ k) ^ 2`. -/
lemma card_top_gcd_zmod_prime_pow (d : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((unimodularTriples (p ^ k)).filter
        fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).card ≤ (k + 1) * (p ^ k) ^ 2 := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  set pairs : Finset (ZMod (p ^ k) × ZMod (p ^ k)) :=
    (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter fun y => y.1 * y.2 = 0
  let emb : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) →
      (ZMod (p ^ k) × ZMod (p ^ k)) × ZMod (p ^ k) :=
    fun x => ((x.1, x.2.1), x.2.2)
  have hinj : Function.Injective emb := by
    rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
    dsimp [emb] at h
    rcases Prod.mk.inj h with ⟨h01, h2⟩
    rcases Prod.mk.inj h01 with ⟨h0, h1⟩
    subst h0 h1 h2; rfl
  have himg_sub : (((unimodularTriples (p ^ k)).filter
      fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).image emb) ⊆
        pairs ×ˢ (Finset.univ : Finset (ZMod (p ^ k))) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set v01 : ℕ := (x.1 * x.2.1).val
    have hgdvd : localAnticanonicalGcd d (p ^ k) x ∣ v01 :=
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    rw [hx.2] at hgdvd
    have hlt : v01 < p ^ k := ZMod.val_lt _
    have hval0 : v01 = 0 := by
      by_contra hne
      exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hgdvd) hlt
    have := ZMod.natCast_zmod_val (x.1 * x.2.1)
    change ((v01 : ℕ) : ZMod (p ^ k)) = x.1 * x.2.1 at this
    rw [hval0, Nat.cast_zero] at this
    exact this.symm
  calc ((unimodularTriples (p ^ k)).filter
          fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).card
      = (((unimodularTriples (p ^ k)).filter
          fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).image emb).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (pairs ×ˢ (Finset.univ : Finset (ZMod (p ^ k)))).card :=
        Finset.card_le_card himg_sub
    _ = pairs.card * p ^ k := by simp [Finset.card_product, ZMod.card]
    _ ≤ ((k + 1) * p ^ k) * p ^ k := Nat.mul_le_mul_right _ (card_mul_eq_zero_zmod_prime_pow hp k)
    _ = (k + 1) * (p ^ k) ^ 2 := by ring

/-- Coordinatewise reduction `(ZMod m)³ → (ZMod q)³` for `q ∣ m`. -/
private def projZMod3 {q m : ℕ} (h : q ∣ m)
    (x : ZMod m × ZMod m × ZMod m) : ZMod q × ZMod q × ZMod q :=
  (ZMod.castHom h (ZMod q) x.1,
    ZMod.castHom h (ZMod q) x.2.1,
    ZMod.castHom h (ZMod q) x.2.2)

lemma val_castHom_eq_mod {q m : ℕ} [NeZero q] [NeZero m] (h : q ∣ m) (z : ZMod m) :
    (ZMod.castHom h (ZMod q) z).val = z.val % q := by
  have h1 : ZMod.castHom h (ZMod q) z = ((z.val : ℕ) : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast (ZMod.castHom h (ZMod q)) z.val
  rw [h1, ZMod.val_natCast]

lemma card_fiber_castHom {q m : ℕ} [NeZero q] [NeZero m] (hq : 0 < q) (h : q ∣ m)
    (y : ZMod q) :
    ((Finset.univ : Finset (ZMod m)).filter
      fun z => ZMod.castHom h (ZMod q) z = y).card = m / q := by
  have hmul : q * (m / q) = m := Nat.mul_div_cancel' h
  symm
  rw [← Finset.card_range (m / q)]
  refine Finset.card_bij (fun t _ => ((y.val + q * t : ℕ) : ZMod m)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : y.val + q * t < m := by
      calc y.val + q * t < q + q * t := Nat.add_lt_add_right (ZMod.val_lt y) _
        _ = q * (t + 1) := by ring
        _ ≤ q * (m / q) := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht)
        _ = m := hmul
    apply ZMod.val_injective
    rw [val_castHom_eq_mod h, ZMod.val_natCast_of_lt hlt,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt y)]
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_range] at ht₁ ht₂
    have hlt₁ : y.val + q * t₁ < m := by
      calc y.val + q * t₁ < q + q * t₁ := Nat.add_lt_add_right (ZMod.val_lt y) _
        _ = q * (t₁ + 1) := by ring
        _ ≤ q * (m / q) := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht₁)
        _ = m := hmul
    have hlt₂ : y.val + q * t₂ < m := by
      calc y.val + q * t₂ < q + q * t₂ := Nat.add_lt_add_right (ZMod.val_lt y) _
        _ = q * (t₂ + 1) := by ring
        _ ≤ q * (m / q) := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht₂)
        _ = m := hmul
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hval)
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hmod : z.val % q = y.val := by
      rw [← val_castHom_eq_mod h z, hz.2]
    set t : ℕ := z.val / q
    have hdecomp : y.val + q * t = z.val := by
      rw [← hmod, add_comm]
      exact Nat.div_add_mod z.val q
    have ht_lt : t < m / q := by
      have hqt : q * t < q * (m / q) := by
        calc q * t ≤ y.val + q * t := Nat.le_add_left _ _
          _ = z.val := hdecomp
          _ < m := ZMod.val_lt z
          _ = q * (m / q) := hmul.symm
      exact lt_of_mul_lt_mul_left hqt hq.le
    refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
    rw [hdecomp, ZMod.natCast_zmod_val]

private lemma localAnticanonicalGcd_projZMod3 (d : ℤ) {q m : ℕ} [NeZero q] [NeZero m]
    (h : q ∣ m) (x : ZMod m × ZMod m × ZMod m) :
    localAnticanonicalGcd d q (projZMod3 h x) =
      Nat.gcd q (localAnticanonicalGcd d m x) := by
  let φ : ZMod m →+* ZMod q := ZMod.castHom h (ZMod q)
  have h1 : (projZMod3 h x).1 * (projZMod3 h x).2.1 = φ (x.1 * x.2.1) :=
    (map_mul φ x.1 x.2.1).symm
  have h2 : ((projZMod3 h x).1 ^ 2 - (d : ZMod q) * (projZMod3 h x).2.2 ^ 2) ^ 2 =
      φ ((x.1 ^ 2 - (d : ZMod m) * x.2.2 ^ 2) ^ 2) := by
    change (φ x.1 ^ 2 - (d : ZMod q) * φ x.2.2 ^ 2) ^ 2 =
      φ ((x.1 ^ 2 - (d : ZMod m) * x.2.2 ^ 2) ^ 2)
    rw [map_pow, map_sub, map_pow, map_mul, map_intCast, map_pow]
  unfold localAnticanonicalGcd
  rw [h1, h2, val_castHom_eq_mod h, val_castHom_eq_mod h]
  have hmod_gcd : ∀ a : ℕ, Nat.gcd q (a % q) = Nat.gcd q a := by
    intro a
    calc Nat.gcd q (a % q) = Nat.gcd (a % q) q := Nat.gcd_comm _ _
      _ = Nat.gcd q a := (Nat.gcd_rec q a).symm
  have hdist : ∀ a b : ℕ, Nat.gcd q (Nat.gcd a b) = Nat.gcd (Nat.gcd q a) (Nat.gcd q b) := by
    intro a b
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  rw [hdist, hmod_gcd, hmod_gcd, ← hdist]
  have hqm : Nat.gcd q m = q := Nat.gcd_eq_left h
  conv_rhs => rw [← Nat.gcd_assoc, hqm]

/-- For `e < k`, the `e`-th slice of `unimodularTriples (p^k)` has density equal to
`padicShellDensity d p e`. -/
lemma card_levelSlice_div_eq_padicShellDensity (d : ℤ) {p k e : ℕ}
    (hp : p.Prime) (he : e < k) :
    (((unimodularTriples (p ^ k)).filter
        fun x => localAnticanonicalGcd d (p ^ k) x = p ^ e).card : ℝ) /
      (((p ^ k : ℕ) : ℝ) ^ 3) = padicShellDensity d p e := by
  have hk1 : 1 ≤ k := by omega
  have he1_le : e + 1 ≤ k := Nat.succ_le_of_lt he
  set q : ℕ := p ^ (e + 1)
  set m : ℕ := p ^ k
  have hq_pos : 0 < q := pow_pos hp.pos (e + 1)
  have hm_pos : 0 < m := pow_pos hp.pos k
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hqm : q ∣ m := pow_dvd_pow p he1_le
  have hmem_iff : ∀ x : ZMod m × ZMod m × ZMod m,
      x ∈ (unimodularTriples m).filter (fun x => localAnticanonicalGcd d m x = p ^ e) ↔
        projZMod3 hqm x ∈ padicShellPts d p e := by
    intro x
    rw [Finset.mem_filter, padicShellPts, Finset.mem_filter]
    have huni : x ∈ unimodularTriples m ↔ projZMod3 hqm x ∈ unimodularTriples q := by
      dsimp only [m, q]
      rw [mem_unimodularTriples_prime_pow hp hk1,
        mem_unimodularTriples_prime_pow hp (Nat.succ_pos e)]
      have hpdvd_q : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero e)
      have hp_mod : ∀ z : ZMod m, p ∣ (ZMod.castHom hqm (ZMod q) z).val ↔ p ∣ z.val := by
        intro z
        rw [val_castHom_eq_mod hqm]
        exact Nat.dvd_mod_iff hpdvd_q
      change ¬ (p ∣ x.1.val ∧ p ∣ x.2.1.val ∧ p ∣ x.2.2.val) ↔
        ¬ (p ∣ (ZMod.castHom hqm (ZMod q) x.1).val ∧
          p ∣ (ZMod.castHom hqm (ZMod q) x.2.1).val ∧
          p ∣ (ZMod.castHom hqm (ZMod q) x.2.2).val)
      rw [hp_mod, hp_mod, hp_mod]
    rw [huni]
    refine and_congr_right fun _ => ?_
    rw [localAnticanonicalGcd_projZMod3 d hqm x]
    constructor
    · intro hxeq
      rw [hxeq]
      exact Nat.gcd_eq_right (pow_dvd_pow p (Nat.le_succ e))
    · intro hgcd_eq
      have hdvd_m : localAnticanonicalGcd d m x ∣ p ^ k := Nat.gcd_dvd_left _ _
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_m
      rw [hj_eq] at hgcd_eq ⊢
      rcases lt_or_ge j (e + 1) with hj_lt | hj_ge
      · have hje : j ≤ e := Nat.lt_succ_iff.mp hj_lt
        have : Nat.gcd q (p ^ j) = p ^ j :=
          Nat.gcd_eq_right (pow_dvd_pow p (le_trans hje (Nat.le_succ e)))
        rw [this] at hgcd_eq
        exact hgcd_eq
      · exfalso
        have : Nat.gcd q (p ^ j) = q := Nat.gcd_eq_left (pow_dvd_pow p hj_ge)
        rw [this] at hgcd_eq
        have hlt : p ^ e < q := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
        omega
  have hpart : (unimodularTriples m).filter (fun x => localAnticanonicalGcd d m x = p ^ e) =
      (padicShellPts d p e).biUnion fun y =>
        (Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
          fun x => projZMod3 hqm x = y := by
    ext x
    rw [hmem_iff x, Finset.mem_biUnion]
    constructor
    · intro hx
      exact ⟨projZMod3 hqm x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · rintro ⟨y, hy, hx⟩
      rw [Finset.mem_filter] at hx
      rwa [hx.2]
  have hdisj : (padicShellPts d p e : Set (ZMod q × ZMod q × ZMod q)).PairwiseDisjoint
      (fun y => (Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
        fun x => projZMod3 hqm x = y) := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hfiber_card : ∀ y : ZMod q × ZMod q × ZMod q,
      ((Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
        fun x => projZMod3 hqm x = y).card = (m / q) ^ 3 := by
    rintro ⟨y₀, y₁, y₂⟩
    let F₀ := (Finset.univ : Finset (ZMod m)).filter fun z => ZMod.castHom hqm (ZMod q) z = y₀
    let F₁ := (Finset.univ : Finset (ZMod m)).filter fun z => ZMod.castHom hqm (ZMod q) z = y₁
    let F₂ := (Finset.univ : Finset (ZMod m)).filter fun z => ZMod.castHom hqm (ZMod q) z = y₂
    have heq : ((Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
        fun x => projZMod3 hqm x = (y₀, y₁, y₂)) = F₀ ×ˢ (F₁ ×ˢ F₂) := by
      ext ⟨x₀, x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, F₀, F₁, F₂]
      change (ZMod.castHom hqm (ZMod q) x₀, ZMod.castHom hqm (ZMod q) x₁,
        ZMod.castHom hqm (ZMod q) x₂) = (y₀, y₁, y₂) ↔ _
      simp only [Prod.mk.injEq]
    rw [heq, Finset.card_product, Finset.card_product,
      card_fiber_castHom hq_pos hqm y₀,
      card_fiber_castHom hq_pos hqm y₁,
      card_fiber_castHom hq_pos hqm y₂, pow_three]
  have hcard_eq : ((unimodularTriples m).filter
      fun x => localAnticanonicalGcd d m x = p ^ e).card =
        (padicShellPts d p e).card * (m / q) ^ 3 := by
    rw [hpart, Finset.card_biUnion hdisj]
    simp_rw [hfiber_card]
    simp
  rw [hcard_eq]
  have hmul_mq : q * (m / q) = m := Nat.mul_div_cancel' hqm
  have hmq_pos : 0 < m / q := by
    by_contra h0
    have : m / q = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hmul_mq
    omega
  have hmq_ne : ((m / q : ℕ) : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr hmq_pos.ne')
  have hm_cast : ((m : ℕ) : ℝ) ^ 3 = ((q : ℕ) : ℝ) ^ 3 * ((m / q : ℕ) : ℝ) ^ 3 := by
    have : ((m : ℕ) : ℝ) = ((q : ℕ) : ℝ) * ((m / q : ℕ) : ℝ) := by exact_mod_cast hmul_mq.symm
    rw [this, mul_pow]
  unfold padicShellDensity
  change (((padicShellPts d p e).card * (m / q) ^ 3 : ℕ) : ℝ) / (((m : ℕ) : ℝ) ^ 3) =
    ((padicShellPts d p e).card : ℝ) / (((q : ℕ) : ℝ) ^ 3)
  rw [hm_cast]
  push_cast
  exact mul_div_mul_right _ _ hmq_ne

lemma bernoulli_one_add_mul_le {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hnn : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- Uniform decay bound `padicShellDensity d p e ≤ (e + 1) p^{-e}` valid for all `d`, all primes
`p`, and all `e : ℕ`. -/
lemma padicShellDensity_le_uniform (d : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    padicShellDensity d p e ≤ ((e : ℝ) + 1) / ((p : ℝ) ^ e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · unfold padicShellDensity
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
    have hle : (padicShellPts d p 0).card ≤
        (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1))).card :=
      Finset.card_le_univ _
    have huniv : (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1))).card = p ^ 3 := by
      simp [ZMod.card, pow_three]
    rw [huniv] at hle
    have hcast : ((padicShellPts d p 0).card : ℝ) ≤ ((p : ℝ) ^ 3) := by exact_mod_cast hle
    have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hp.pos) 3
    simp only [Nat.cast_zero, zero_add, pow_zero, div_one, pow_one]
    exact (div_le_one hp3_pos).mpr hcast
  · set q : ℕ := p ^ (e + 1)
    set r : ℕ := p ^ e
    have hq_pos : 0 < q := pow_pos hp.pos (e + 1)
    have hr_pos : 0 < r := pow_pos hp.pos e
    have : NeZero q := ⟨hq_pos.ne'⟩
    have : NeZero r := ⟨hr_pos.ne'⟩
    have hrq : r ∣ q := pow_dvd_pow p (Nat.le_succ e)
    let topR := (unimodularTriples r).filter fun y => localAnticanonicalGcd d r y = r
    have hproj_sub : padicShellPts d p e ⊆
        topR.biUnion fun y =>
          (Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
            fun x => projZMod3 hrq x = y := by
      intro x hx
      rw [padicShellPts, Finset.mem_filter] at hx
      rw [Finset.mem_biUnion]
      refine ⟨projZMod3 hrq x, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · dsimp only [r]
        rw [mem_unimodularTriples_prime_pow hp (Nat.succ_le_of_lt he_pos)]
        have hx_uni := (mem_unimodularTriples_prime_pow hp (Nat.succ_pos e) x).mp hx.1
        have hpdvd_r : p ∣ r := dvd_pow_self p he_pos.ne'
        have hp_mod : ∀ z : ZMod q, p ∣ (ZMod.castHom hrq (ZMod r) z).val ↔ p ∣ z.val := by
          intro z; rw [val_castHom_eq_mod hrq]; exact Nat.dvd_mod_iff hpdvd_r
        change ¬ (p ∣ (ZMod.castHom hrq (ZMod r) x.1).val ∧
          p ∣ (ZMod.castHom hrq (ZMod r) x.2.1).val ∧
          p ∣ (ZMod.castHom hrq (ZMod r) x.2.2).val)
        rwa [hp_mod, hp_mod, hp_mod]
      · rw [localAnticanonicalGcd_projZMod3 d hrq x, hx.2]
        exact Nat.gcd_self r
    have hfiber_le : ∀ y ∈ topR,
        ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
          fun x => projZMod3 hrq x = y).card = p ^ 3 := by
      rintro ⟨y₀, y₁, y₂⟩ _
      let F₀ := (Finset.univ : Finset (ZMod q)).filter fun z => ZMod.castHom hrq (ZMod r) z = y₀
      let F₁ := (Finset.univ : Finset (ZMod q)).filter fun z => ZMod.castHom hrq (ZMod r) z = y₁
      let F₂ := (Finset.univ : Finset (ZMod q)).filter fun z => ZMod.castHom hrq (ZMod r) z = y₂
      have heq : ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
          fun x => projZMod3 hrq x = (y₀, y₁, y₂)) = F₀ ×ˢ (F₁ ×ˢ F₂) := by
        ext ⟨x₀, x₁, x₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, F₀, F₁, F₂]
        change (ZMod.castHom hrq (ZMod r) x₀, ZMod.castHom hrq (ZMod r) x₁,
          ZMod.castHom hrq (ZMod r) x₂) = (y₀, y₁, y₂) ↔ _
        simp only [Prod.mk.injEq]
      have hqr_div : q / r = p :=
        Nat.div_eq_of_eq_mul_right hr_pos (by dsimp [q, r]; rw [pow_succ])
      rw [heq, Finset.card_product, Finset.card_product,
        card_fiber_castHom hr_pos hrq y₀,
        card_fiber_castHom hr_pos hrq y₁,
        card_fiber_castHom hr_pos hrq y₂, hqr_div, pow_three]
    have hcard_le : (padicShellPts d p e).card ≤ ((e + 1) * r ^ 2) * p ^ 3 := by
      calc (padicShellPts d p e).card
          ≤ (topR.biUnion fun y =>
              (Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
                fun x => projZMod3 hrq x = y).card := Finset.card_le_card hproj_sub
        _ ≤ ∑ y ∈ topR, ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
              fun x => projZMod3 hrq x = y).card := Finset.card_biUnion_le
        _ = ∑ _y ∈ topR, p ^ 3 := Finset.sum_congr rfl hfiber_le
        _ = topR.card * p ^ 3 := by simp
        _ ≤ ((e + 1) * r ^ 2) * p ^ 3 :=
            Nat.mul_le_mul_right _ (card_top_gcd_zmod_prime_pow d hp e)
    unfold padicShellDensity
    have hq3_pos : (0 : ℝ) < ((q : ℕ) : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hq_pos) 3
    have hr_ne : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    calc ((padicShellPts d p e).card : ℝ) / (((q : ℕ) : ℝ) ^ 3)
        ≤ ((((e + 1) * r ^ 2) * p ^ 3 : ℕ) : ℝ) / (((q : ℕ) : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hq3_pos.le
      _ = ((e : ℝ) + 1) / ((p : ℝ) ^ e) := by
          dsimp [q, r]
          push_cast
          rw [pow_succ]
          field_simp [hr_ne, hp_ne]
          ring

/-- The weighted `p`-adic shell series `∑_e (p^e)^{3/4} ρ_p(e; d)` is summable for every `d` and
every prime `p`. -/
theorem summable_padicShell_weighted (d : ℤ) {p : ℕ} (hp : p.Prime) :
    Summable fun e : ℕ => ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  set s : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 8)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hp_pos _
  have hs_lt1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)
  set δ : ℝ := (p : ℝ) ^ ((1 : ℝ) / 8) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hp_gt1 (by norm_num))
  set C : ℝ := 1 + δ⁻¹
  have hgeom : Summable fun e : ℕ => C * s ^ e :=
    (summable_geometric_of_lt_one hs_pos.le hs_lt1).mul_left C
  refine Summable.of_nonneg_of_le
    (fun e => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (padicShellDensity_nonneg d p e))
    (fun e => ?_) hgeom
  have h1 := padicShellDensity_le_uniform d hp e
  have hpe_rpow : ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / ((p : ℝ) ^ e) = (s ^ 2) ^ e := by
    push_cast
    rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
    dsimp [s]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast _ e, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hbern : (e : ℝ) + 1 ≤ C * (1 + δ) ^ e := by
    have hb := bernoulli_one_add_mul_le hδ_pos.le e
    have hmul : ((e : ℝ) + 1) * δ ≤ (1 + δ) * (1 + δ) ^ e := by
      have : (e : ℝ) * δ + δ ≤ (1 + (e : ℝ) * δ) + δ * (1 + δ) ^ e := by
        have h1_le : 1 ≤ (1 + δ) ^ e := one_le_pow₀ (by linarith : 1 ≤ 1 + δ)
        nlinarith
      nlinarith
    have hdiv : (e : ℝ) + 1 ≤ ((1 + δ) / δ) * (1 + δ) ^ e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      linarith
    have hC_eq : (1 + δ) / δ = C := by
      dsimp [C]; field_simp [hδ_pos.ne']; ring
    rwa [hC_eq] at hdiv
  have hs_inv : (1 + δ) * s = 1 := by
    dsimp [δ, s]
    rw [add_sub_cancel, ← Real.rpow_add hp_pos]
    norm_num
  calc ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e
      ≤ ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (((e : ℝ) + 1) / ((p : ℝ) ^ e)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ((e : ℝ) + 1) * (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / ((p : ℝ) ^ e)) := by ring
    _ = ((e : ℝ) + 1) * (s ^ 2) ^ e := by rw [hpe_rpow]
    _ ≤ (C * (1 + δ) ^ e) * (s ^ 2) ^ e :=
        mul_le_mul_of_nonneg_right hbern (by positivity)
    _ = C * (((1 + δ) * s) ^ e * s ^ e) := by ring
    _ = C * s ^ e := by rw [hs_inv, one_pow, one_mul]

/-- The level-`k` Riemann sum defining `(1 - p⁻¹) ω_p(S_d)` converges as `k → ∞` to the valuation
shell series `∑' e : ℕ, ((p ^ e : ℕ) : ℝ)^{3/4} · padicShellDensity d p e`. -/
theorem tendsto_eulerFactor_seq (d : ℤ) {p : ℕ} (hp : p.Prime) :
    Tendsto
      (fun k : ℕ =>
        (∑ x ∈ unimodularTriples (p ^ k),
            (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4)) /
          (((p ^ k : ℕ) : ℝ) ^ 3))
      atTop
      (𝓝 (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e)) := by
  have hsum := (summable_padicShell_weighted d hp).hasSum.tendsto_sum_nat
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  set s : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 8)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hp_pos _
  have hs_lt1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)
  set δ : ℝ := (p : ℝ) ^ ((1 : ℝ) / 8) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hp_gt1 (by norm_num))
  set C : ℝ := 1 + δ⁻¹
  have hrem_zero : Tendsto (fun k : ℕ => C * s ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hs_pos.le hs_lt1).const_mul C
  have hdecomp : ∀ k : ℕ, 1 ≤ k →
      (∑ x ∈ unimodularTriples (p ^ k),
          (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4)) /
        (((p ^ k : ℕ) : ℝ) ^ 3) =
      (∑ e ∈ Finset.range k, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e) +
        (((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
          ((((unimodularTriples (p ^ k)).filter
              fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).card : ℝ) /
            (((p ^ k : ℕ) : ℝ) ^ 3))) := by
    intro k hk
    let slice : ℕ → Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k)) := fun e =>
      (unimodularTriples (p ^ k)).filter fun x => localAnticanonicalGcd d (p ^ k) x = p ^ e
    have hpart : unimodularTriples (p ^ k) = (Finset.range (k + 1)).biUnion slice := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · intro hx
        have hdvd : localAnticanonicalGcd d (p ^ k) x ∣ p ^ k := Nat.gcd_dvd_left _ _
        obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        exact ⟨e, Finset.mem_range.mpr (Nat.lt_succ_of_le he_le),
          Finset.mem_filter.mpr ⟨hx, he_eq⟩⟩
      · rintro ⟨e, _, hx⟩
        exact (Finset.mem_filter.mp hx).1
    have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint slice := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      rw [Finset.mem_filter] at hx₁ hx₂
      have hpow_eq : p ^ e₁ = p ^ e₂ := hx₁.2.symm.trans hx₂.2
      exact hne (Nat.pow_right_injective hp.two_le hpow_eq)
    have hsum_eq :
        ∑ x ∈ unimodularTriples (p ^ k),
            (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4) =
          ∑ x ∈ (Finset.range (k + 1)).biUnion slice,
            (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← hpart]
    rw [hsum_eq, Finset.sum_biUnion hdisj]
    have hslice_sum : ∀ e ∈ Finset.range (k + 1),
        (∑ x ∈ slice e, (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4)) =
          ((slice e).card : ℝ) * ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      intro e _
      have hcongr : ∀ x ∈ slice e,
          (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4) =
            ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hslice_sum, Finset.sum_range_succ, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun e he => ?_
      have he_lt : e < k := Finset.mem_range.mp he
      have h1 := card_levelSlice_div_eq_padicShellDensity d hp he_lt
      dsimp [slice]
      rw [← h1]
      ring
    · dsimp [slice]
      ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp hsum (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp hrem_zero (ε / 2) (half_pos hε)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with k hk1 hk2 hk_ge1
  rw [Real.dist_eq] at hk1 hk2 ⊢
  rw [sub_zero, abs_of_pos (mul_pos (by dsimp [C]; positivity) (pow_pos hs_pos k))] at hk2
  rw [hdecomp k hk_ge1]
  set rem : ℝ := ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
    ((((unimodularTriples (p ^ k)).filter
        fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).card : ℝ) /
      (((p ^ k : ℕ) : ℝ) ^ 3))
  have hrem_nn : 0 ≤ rem := by dsimp [rem]; positivity
  have hrem_le : rem ≤ C * s ^ k := by
    have hcard := card_top_gcd_zmod_prime_pow d hp k
    have hpk3_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ 3 :=
      pow_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) 3
    have hdiv_le : ((((unimodularTriples (p ^ k)).filter
        fun x => localAnticanonicalGcd d (p ^ k) x = p ^ k).card : ℝ) /
          (((p ^ k : ℕ) : ℝ) ^ 3)) ≤ ((k : ℝ) + 1) / ((p : ℝ) ^ k) := by
      have hp_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_pos.ne'
      calc _ ≤ (((k + 1) * (p ^ k) ^ 2 : ℕ) : ℝ) / (((p ^ k : ℕ) : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpk3_pos.le
        _ = ((k : ℝ) + 1) / ((p : ℝ) ^ k) := by push_cast; field_simp [hp_ne]
    have hpk_rpow : ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / ((p : ℝ) ^ k) = (s ^ 2) ^ k := by
      push_cast
      rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      dsimp [s]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_natCast _ k, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    have hbern : (k : ℝ) + 1 ≤ C * (1 + δ) ^ k := by
      have hb := bernoulli_one_add_mul_le hδ_pos.le k
      have hmul : ((k : ℝ) + 1) * δ ≤ (1 + δ) * (1 + δ) ^ k := by
        have h1_le : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith : 1 ≤ 1 + δ)
        nlinarith
      have hdiv : (k : ℝ) + 1 ≤ ((1 + δ) / δ) * (1 + δ) ^ k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
      have hC_eq : (1 + δ) / δ = C := by dsimp [C]; field_simp [hδ_pos.ne']; ring
      rwa [hC_eq] at hdiv
    have hs_inv : (1 + δ) * s = 1 := by
      dsimp [δ, s]; rw [add_sub_cancel, ← Real.rpow_add hp_pos]; norm_num
    calc rem ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (((k : ℝ) + 1) / ((p : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ((k : ℝ) + 1) * (((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / ((p : ℝ) ^ k)) := by ring
      _ = ((k : ℝ) + 1) * (s ^ 2) ^ k := by rw [hpk_rpow]
      _ ≤ (C * (1 + δ) ^ k) * (s ^ 2) ^ k := mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = C * (((1 + δ) * s) ^ k * s ^ k) := by ring
      _ = C * s ^ k := by rw [hs_inv, one_pow, one_mul]
  have htri := abs_add_le
    ((∑ e ∈ Finset.range k, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e) -
      (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e)) rem
  rw [abs_of_nonneg hrem_nn] at htri
  have hrew : ((∑ e ∈ Finset.range k, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e) + rem) -
      (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e) =
    ((∑ e ∈ Finset.range k, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e) -
      (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e)) + rem := by ring
  rw [hrew]
  linarith

/-- Exact valuation-shell series identity for `(1 - p⁻¹) ω_p(S_d)` at every prime `p`. -/
theorem one_sub_inv_mul_omegaAdic_eq_tsum (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹) * omegaAdic d p =
      ∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hfac_ne : (1 - (p : ℝ)⁻¹) ≠ 0 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2
    linarith
  have ht := (tendsto_eulerFactor_seq d hp).const_mul (1 - (p : ℝ)⁻¹)⁻¹
  unfold omegaAdic
  rw [ht.limUnder_eq, mul_inv_cancel_left₀ hfac_ne]

/-- Uniform strict positivity `(1 - p⁻¹) ω_p(S_d) ≥ 1 - p⁻³ ≥ 7 / 8` for **every** prime `p`
(including `p = 2` and all ramified primes `p ∣ d`). -/
theorem one_sub_inv_pow_three_le_eulerFactor (d : ℤ) {p : ℕ} (hp : p.Prime) :
    1 - 1 / (p : ℝ) ^ 3 ≤ (1 - (p : ℝ)⁻¹) * omegaAdic d p := by
  have ht := tendsto_eulerFactor_seq d hp
  rw [one_sub_inv_mul_omegaAdic_eq_tsum d hp]
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [← card_unimodularTriples_prime_pow hp hk]
  have hpk3_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ 3 :=
    pow_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) 3
  refine div_le_div_of_nonneg_right ?_ hpk3_pos.le
  have h1_le : ∀ x ∈ unimodularTriples (p ^ k),
      (1 : ℝ) ≤ (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4) := by
    intro x _
    have hg_pos : 1 ≤ localAnticanonicalGcd d (p ^ k) x :=
      Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos k)
    exact Real.one_le_rpow (by exact_mod_cast hg_pos) (by norm_num)
  calc ((unimodularTriples (p ^ k)).card : ℝ)
      = ∑ _x ∈ unimodularTriples (p ^ k), (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ unimodularTriples (p ^ k),
          (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4) :=
        Finset.sum_le_sum h1_le

theorem seven_eighths_le_eulerFactor (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (7 / 8 : ℝ) ≤ (1 - (p : ℝ)⁻¹) * omegaAdic d p := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp3_ge8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp_ge2 3
  have hinv_le : 1 / (p : ℝ) ^ 3 ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) hp3_ge8
  linarith [one_sub_inv_pow_three_le_eulerFactor d hp]

private lemma int_dvd_of_prime_dvd_sq {p : ℕ} (hp : p.Prime) {a : ℤ}
    (h : (p : ℤ) ∣ a ^ 2) : (p : ℤ) ∣ a := by
  have hnat : p ∣ a.natAbs ^ 2 := by
    have := Int.natCast_dvd.mp h
    simpa [Int.natAbs_pow] using this
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hnat)

private lemma int_dvd_or_dvd_of_prime {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have := Int.natCast_dvd.mp h
    simpa [Int.natAbs_mul] using this
  rcases hp.dvd_mul.mp hnat with ha | hb
  · exact Or.inl (Int.natCast_dvd.mpr ha)
  · exact Or.inr (Int.natCast_dvd.mpr hb)

/-- For every odd prime `p > 2 |d| + 2` (`d ≠ 0`) and `e ≥ 1`,
`padicShellDensity d p e ≤ 3 / p^{e + 1}`. -/
lemma padicShellDensity_le_unramified {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hplarge : 2 * d.natAbs + 2 < p) {e : ℕ} (he : 1 ≤ e) :
    padicShellDensity d p e ≤ 3 / ((p : ℝ) ^ (e + 1)) := by
  set q : ℕ := p ^ (e + 1)
  have hq_pos : 0 < q := pow_pos hp.pos (e + 1)
  have hp_pos : 0 < p := hp.pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero e)
  have hpe_q : p ^ e ∣ q := pow_dvd_pow p (Nat.le_succ e)
  have hp_not_dvd_d : ¬ ((p : ℤ) ∣ d) := by
    intro hdvd
    have hnat : p ∣ d.natAbs := Int.natCast_dvd.mp hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat
    omega
  let Aset : Finset (ZMod q × ZMod q × ZMod q) :=
    ((Finset.univ : Finset (ZMod q)).filter fun z => p ^ e ∣ z.val) ×ˢ
      ((Finset.univ : Finset (ZMod q)) ×ˢ
        ((Finset.univ : Finset (ZMod q)).filter fun z => p ∣ z.val))
  let Bset : Finset (ZMod q × ZMod q × ZMod q) :=
    (padicShellPts d p e).filter fun x => ¬ (p ∣ x.1.val)
  have hsub_union : padicShellPts d p e ⊆ Aset ∪ Bset := by
    intro x hx
    by_cases hpx0 : p ∣ x.1.val
    · apply Finset.mem_union_left
      rw [padicShellPts, Finset.mem_filter] at hx
      have hx_uni := (mem_unimodularTriples_prime_pow hp (Nat.succ_pos e) x).mp hx.1
      set v01 : ℕ := (x.1 * x.2.1).val
      set vnorm : ℕ := ((x.1 ^ 2 - (d : ZMod q) * x.2.2 ^ 2) ^ 2).val
      have hd01 : p ^ e ∣ v01 := by
        have hg : localAnticanonicalGcd d q x ∣ v01 :=
          (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
        rwa [hx.2] at hg
      have hdnorm : p ^ e ∣ vnorm := by
        have hg : localAnticanonicalGcd d q x ∣ vnorm :=
          (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
        rwa [hx.2] at hg
      have hp_vnorm : p ∣ vnorm := (dvd_pow_self p (by omega : e ≠ 0)).trans hdnorm
      have hp_int_norm : (p : ℤ) ∣ ((x.1.val : ℤ) ^ 2 - d * (x.2.2.val : ℤ) ^ 2) ^ 2 := by
        have hcast_eq : ((((x.1.val : ℤ) ^ 2 - d * (x.2.2.val : ℤ) ^ 2) ^ 2 : ℤ) : ZMod q) =
            (x.1 ^ 2 - (d : ZMod q) * x.2.2 ^ 2) ^ 2 := by
          push_cast
          simp
        have hmod_hom := congrArg (ZMod.castHom hpq (ZMod p)) hcast_eq
        have hval_p : (ZMod.castHom hpq (ZMod p)
            ((x.1 ^ 2 - (d : ZMod q) * x.2.2 ^ 2) ^ 2)).val = 0 := by
          rw [val_castHom_eq_mod hpq]
          exact Nat.mod_eq_zero_of_dvd hp_vnorm
        have hzero_p : ((((x.1.val : ℤ) ^ 2 - d * (x.2.2.val : ℤ) ^ 2) ^ 2 : ℤ) : ZMod p) = 0 := by
          have hm : ZMod.castHom hpq (ZMod p)
              ((((x.1.val : ℤ) ^ 2 - d * (x.2.2.val : ℤ) ^ 2) ^ 2 : ℤ) : ZMod q) =
            ((((x.1.val : ℤ) ^ 2 - d * (x.2.2.val : ℤ) ^ 2) ^ 2 : ℤ) : ZMod p) :=
              map_intCast (ZMod.castHom hpq (ZMod p)) _
          rw [← hm, hmod_hom]
          apply ZMod.val_injective
          simpa using hval_p
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero_p
      have hp_int_sub : (p : ℤ) ∣ (x.1.val : ℤ) ^ 2 - d * (x.2.2.val : ℤ) ^ 2 :=
        int_dvd_of_prime_dvd_sq hp hp_int_norm
      have hp_x0_sq : (p : ℤ) ∣ (x.1.val : ℤ) ^ 2 :=
        dvd_pow (Int.natCast_dvd_natCast.mpr hpx0) (by norm_num)
      have hp_dx2 : (p : ℤ) ∣ d * (x.2.2.val : ℤ) ^ 2 := by
        have := dvd_sub hp_x0_sq hp_int_sub
        simpa using this
      have hp_x2_sq : (p : ℤ) ∣ (x.2.2.val : ℤ) ^ 2 :=
        (int_dvd_or_dvd_of_prime hp hp_dx2).resolve_left hp_not_dvd_d
      have hpx2 : p ∣ x.2.2.val :=
        Int.natCast_dvd_natCast.mp (int_dvd_of_prime_dvd_sq hp hp_x2_sq)
      have hnot_px1 : ¬ (p ∣ x.2.1.val) := fun hpx1 => hx_uni ⟨hpx0, hpx1, hpx2⟩
      have hmul_dvd : p ^ e ∣ x.1.val * x.2.1.val := by
        have hmod_mul : (x.1.val * x.2.1.val) % q = v01 := (ZMod.val_mul x.1 x.2.1).symm
        have hdiv := Nat.div_add_mod (x.1.val * x.2.1.val) q
        rw [hmod_mul] at hdiv
        rw [← hdiv]
        exact Nat.dvd_add (dvd_mul_of_dvd_left hpe_q _) hd01
      have hcop_x1 : Nat.Coprime (p ^ e) x.2.1.val :=
        (hp.coprime_iff_not_dvd.mpr hnot_px1).pow_left e
      have hpe_x0 : p ^ e ∣ x.1.val := hcop_x1.dvd_of_dvd_mul_right hmul_dvd
      dsimp [Aset]
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hpe_x0⟩, Finset.mem_univ _, ⟨Finset.mem_univ _, hpx2⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hpx0⟩)
  have hcard_A : Aset.card = p ^ (2 * e + 2) := by
    dsimp [Aset]
    rw [Finset.card_product, Finset.card_product,
      card_zmod_dvd_eq hq_pos hpe_q, card_zmod_dvd_eq hq_pos hpq]
    simp only [Finset.card_univ, ZMod.card]
    have hd1 : q / p ^ e = p :=
      Nat.div_eq_of_eq_mul_right (pow_pos hp_pos e) (by dsimp [q]; rw [pow_succ])
    have hd2 : q / p = p ^ e :=
      Nat.div_eq_of_eq_mul_right hp_pos (by dsimp [q]; rw [pow_succ'])
    rw [hd1, hd2]
    dsimp [q]
    calc p * (p ^ (e + 1) * p ^ e) = p ^ 1 * p ^ (e + 1) * p ^ e := by ring
      _ = p ^ (1 + (e + 1) + e) := by rw [← pow_add, ← pow_add]
      _ = p ^ (2 * e + 2) := by congr 1; omega
  have hcard_B : Bset.card ≤ 2 * p ^ (2 * e + 2) := by
    let S1 : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).filter fun z => p ^ e ∣ z.val
    have hcard_S1 : S1.card = p := by
      rw [card_zmod_dvd_eq hq_pos hpe_q]
      exact Nat.div_eq_of_eq_mul_right (pow_pos hp_pos e) (by dsimp [q]; rw [pow_succ])
    let rootsModP : ZMod q → Finset (ZMod p) := fun x₀ =>
      (Finset.univ : Finset (ZMod p)).filter fun y =>
        (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 - d * (y.val : ℤ) ^ 2
    have hroots_le2 : ∀ x₀ : ZMod q, (rootsModP x₀).card ≤ 2 := by
      intro x₀
      by_cases hempty : (rootsModP x₀) = ∅
      · rw [hempty]; simp
      · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hsub2 : rootsModP x₀ ⊆ ({y₀, -y₀} : Finset (ZMod p)) := by
          intro y hy
          rw [Finset.mem_filter] at hy₀ hy
          have hdiff : (p : ℤ) ∣ d * ((y.val : ℤ) - (y₀.val : ℤ)) * ((y.val : ℤ) + (y₀.val : ℤ)) := by
            have hsub := dvd_sub hy₀.2 hy.2
            have heq : ((x₀.val : ℤ) ^ 2 - d * (y₀.val : ℤ) ^ 2) -
                ((x₀.val : ℤ) ^ 2 - d * (y.val : ℤ) ^ 2) =
                d * ((y.val : ℤ) - (y₀.val : ℤ)) * ((y.val : ℤ) + (y₀.val : ℤ)) := by ring
            rwa [heq] at hsub
          have hprod : (p : ℤ) ∣ ((y.val : ℤ) - (y₀.val : ℤ)) * ((y.val : ℤ) + (y₀.val : ℤ)) := by
            have h1 : (p : ℤ) ∣ d * (((y.val : ℤ) - (y₀.val : ℤ)) * ((y.val : ℤ) + (y₀.val : ℤ))) := by
              simpa [mul_assoc] using hdiff
            exact (int_dvd_or_dvd_of_prime hp h1).resolve_left hp_not_dvd_d
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases int_dvd_or_dvd_of_prime hp hprod with hminus | hplus
          · left
            have hz : (((y.val : ℤ) - (y₀.val : ℤ) : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hminus
            push_cast at hz
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
            exact sub_eq_zero.mp hz
          · right
            have hz : (((y.val : ℤ) + (y₀.val : ℤ) : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hplus
            push_cast at hz
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
            exact add_eq_zero_iff_eq_neg.mp hz
        exact le_trans (Finset.card_le_card hsub2) (Finset.card_insert_le _ _)
    let X2set : ZMod q → Finset (ZMod q) := fun x₀ =>
      (rootsModP x₀).biUnion fun y =>
        (Finset.univ : Finset (ZMod q)).filter fun z => ZMod.castHom hpq (ZMod p) z = y
    have hcard_X2 : ∀ x₀ : ZMod q, (X2set x₀).card ≤ 2 * p ^ e := by
      intro x₀
      have hqp : q / p = p ^ e :=
        Nat.div_eq_of_eq_mul_right hp_pos (by dsimp [q]; rw [pow_succ'])
      calc (X2set x₀).card
          ≤ ∑ y ∈ rootsModP x₀,
              ((Finset.univ : Finset (ZMod q)).filter
                fun z => ZMod.castHom hpq (ZMod p) z = y).card := Finset.card_biUnion_le
        _ = ∑ _y ∈ rootsModP x₀, p ^ e := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [card_fiber_castHom hp_pos hpq y, hqp]
        _ = (rootsModP x₀).card * p ^ e := by simp
        _ ≤ 2 * p ^ e := Nat.mul_le_mul_right _ (hroots_le2 x₀)
    have hB_sub : Bset ⊆ (Finset.univ : Finset (ZMod q)).biUnion fun x₀ =>
        ({x₀} : Finset (ZMod q)) ×ˢ (S1 ×ˢ X2set x₀) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hx_shell, hnot_px0⟩
      rw [padicShellPts, Finset.mem_filter] at hx_shell
      set v01 : ℕ := (x.1 * x.2.1).val
      set vnorm : ℕ := ((x.1 ^ 2 - (d : ZMod q) * x.2.2 ^ 2) ^ 2).val
      have hd01 : p ^ e ∣ v01 := by
        have hg : localAnticanonicalGcd d q x ∣ v01 :=
          (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
        rwa [hx_shell.2] at hg
      have hdnorm : p ^ e ∣ vnorm := by
        have hg : localAnticanonicalGcd d q x ∣ vnorm :=
          (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
        rwa [hx_shell.2] at hg
      have hmul_dvd : p ^ e ∣ x.1.val * x.2.1.val := by
        have hmod_mul : (x.1.val * x.2.1.val) % q = v01 := (ZMod.val_mul x.1 x.2.1).symm
        have hdiv := Nat.div_add_mod (x.1.val * x.2.1.val) q
        rw [hmod_mul] at hdiv
        rw [← hdiv]
        exact Nat.dvd_add (dvd_mul_of_dvd_left hpe_q _) hd01
      have hpe_x1 : p ^ e ∣ x.2.1.val :=
        ((hp.coprime_iff_not_dvd.mpr hnot_px0).pow_left e).dvd_of_dvd_mul_left hmul_dvd
      have hp_vnorm : p ∣ vnorm := (dvd_pow_self p (by omega : e ≠ 0)).trans hdnorm
      set y₂ : ZMod p := ZMod.castHom hpq (ZMod p) x.2.2
      have hp_int_norm : (p : ℤ) ∣ ((x.1.val : ℤ) ^ 2 - d * (y₂.val : ℤ) ^ 2) ^ 2 := by
        have hcast_eq : ((((x.1.val : ℤ) ^ 2 - d * (y₂.val : ℤ) ^ 2) ^ 2 : ℤ) : ZMod p) =
            ZMod.castHom hpq (ZMod p) ((x.1 ^ 2 - (d : ZMod q) * x.2.2 ^ 2) ^ 2) := by
          have hy2_cast : ((y₂.val : ℕ) : ZMod p) = ZMod.castHom hpq (ZMod p) x.2.2 :=
            ZMod.natCast_zmod_val y₂
          have hx0_cast : ((x.1.val : ℕ) : ZMod p) = ZMod.castHom hpq (ZMod p) x.1 := by
            conv_rhs => rw [← ZMod.natCast_zmod_val x.1]
            exact (map_natCast (ZMod.castHom hpq (ZMod p)) x.1.val).symm
          push_cast
          rw [hx0_cast, hy2_cast, map_pow, map_sub, map_pow, map_mul, map_intCast, map_pow]
        have hval_p : (ZMod.castHom hpq (ZMod p)
            ((x.1 ^ 2 - (d : ZMod q) * x.2.2 ^ 2) ^ 2)).val = 0 := by
          rw [val_castHom_eq_mod hpq]
          exact Nat.mod_eq_zero_of_dvd hp_vnorm
        have hzero_p : ((((x.1.val : ℤ) ^ 2 - d * (y₂.val : ℤ) ^ 2) ^ 2 : ℤ) : ZMod p) = 0 := by
          rw [hcast_eq]
          apply ZMod.val_injective
          simpa using hval_p
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero_p
      have hp_int_sub : (p : ℤ) ∣ (x.1.val : ℤ) ^ 2 - d * (y₂.val : ℤ) ^ 2 :=
        int_dvd_of_prime_dvd_sq hp hp_int_norm
      rw [Finset.mem_biUnion]
      refine ⟨x.1, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_product, Finset.mem_product]
      refine ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe_x1⟩, ?_⟩
      dsimp [X2set]
      rw [Finset.mem_biUnion]
      exact ⟨y₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_int_sub⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc Bset.card
        ≤ ((Finset.univ : Finset (ZMod q)).biUnion fun x₀ =>
            ({x₀} : Finset (ZMod q)) ×ˢ (S1 ×ˢ X2set x₀)).card := Finset.card_le_card hB_sub
      _ ≤ ∑ x₀ ∈ (Finset.univ : Finset (ZMod q)),
            (({x₀} : Finset (ZMod q)) ×ˢ (S1 ×ˢ X2set x₀)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x₀ ∈ (Finset.univ : Finset (ZMod q)), p * (2 * p ^ e) := by
            refine Finset.sum_le_sum fun x₀ _ => ?_
            rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul, hcard_S1]
            exact Nat.mul_le_mul_left p (hcard_X2 x₀)
      _ = q * (p * (2 * p ^ e)) := by simp [ZMod.card]
      _ = 2 * p ^ (2 * e + 2) := by
            dsimp [q]
            calc p ^ (e + 1) * (p * (2 * p ^ e)) = 2 * (p ^ (e + 1) * p ^ 1 * p ^ e) := by ring
              _ = 2 * p ^ ((e + 1) + 1 + e) := by rw [← pow_add, ← pow_add]
              _ = 2 * p ^ (2 * e + 2) := by congr 2; omega
  have hcard_tot : (padicShellPts d p e).card ≤ 3 * p ^ (2 * e + 2) := by
    calc (padicShellPts d p e).card
        ≤ (Aset ∪ Bset).card := Finset.card_le_card hsub_union
      _ ≤ Aset.card + Bset.card := Finset.card_union_le _ _
      _ ≤ p ^ (2 * e + 2) + 2 * p ^ (2 * e + 2) := by rw [hcard_A]; exact Nat.add_le_add_left hcard_B _
      _ = 3 * p ^ (2 * e + 2) := by ring
  unfold padicShellDensity
  have hq3_pos : (0 : ℝ) < ((q : ℕ) : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hq_pos) 3
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc ((padicShellPts d p e).card : ℝ) / (((q : ℕ) : ℝ) ^ 3)
      ≤ ((3 * p ^ (2 * e + 2) : ℕ) : ℝ) / (((q : ℕ) : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_tot) hq3_pos.le
    _ = 3 / ((p : ℝ) ^ (e + 1)) := by
        dsimp [q]
        push_cast
        have h3e : ((p : ℝ) ^ (e + 1)) ^ 3 = (p : ℝ) ^ (e + 1) * (p : ℝ) ^ (2 * e + 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        rw [h3e]
        have hpow_ne : (p : ℝ) ^ (2 * e + 2) ≠ 0 := pow_ne_zero _ hp_ne
        exact mul_div_mul_right 3 ((p : ℝ) ^ (e + 1)) hpow_ne

/-- For every odd prime `p > 2 |d| + 2` (`d ≠ 0`),
`|(1 - p⁻¹) ω_p(S_d) - 1| ≤ 16 · p^{-5/4}`. -/
theorem abs_eulerFactor_sub_one_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hplarge : 2 * d.natAbs + 2 < p) :
    |(1 - (p : ℝ)⁻¹) * omegaAdic d p - 1| ≤ 16 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hlow := one_sub_inv_pow_three_le_eulerFactor d hp
  have hsum_w := summable_padicShell_weighted d hp
  rw [one_sub_inv_mul_omegaAdic_eq_tsum d hp] at hlow ⊢
  have hsplit_tsum :
      (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p e) =
        padicShellDensity d p 0 +
          ∑' k : ℕ, ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p (k + 1) := by
    have := hsum_w.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_one, Real.one_rpow, one_mul] at this
    exact this.symm
  have hshell0_le : padicShellDensity d p 0 ≤ 1 := by
    have := padicShellDensity_le_uniform d hp 0
    simpa using this
  set r : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_le : r ≤ 4 / 5 := by
    have hr4 : r ^ 4 = (p : ℝ)⁻¹ := by
      dsimp [r]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]
      norm_num
      exact Real.rpow_neg_one (p : ℝ)
    have hinv_le : (p : ℝ)⁻¹ ≤ (4 / 5 : ℝ) ^ 4 := by
      have : (p : ℝ)⁻¹ ≤ (1 : ℝ) / 3 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge3
      have hnum : (1 : ℝ) / 3 ≤ (4 / 5 : ℝ) ^ 4 := by norm_num
      linarith
    rw [← hr4] at hinv_le
    by_contra hgt
    have : (4 / 5 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge hgt) (by norm_num) (by norm_num)
    linarith
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have htail_le :
      (∑' k : ℕ, ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p (k + 1)) ≤
        15 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by
    have hterm_le : ∀ k : ℕ,
        ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p (k + 1) ≤
          (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * r ^ k := by
      intro k
      have hk := padicShellDensity_le_unramified hd hp hplarge (Nat.succ_pos k)
      have hexp : ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (3 / ((p : ℝ) ^ (k + 2))) =
          (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * r ^ k := by
        have h1 : ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
            (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4)) := by
          push_cast
          rw [← Real.rpow_natCast (p : ℝ) (k + 1), ← Real.rpow_mul hp_pos.le]
          push_cast; rfl
        have h2 : ((p : ℝ) ^ (k + 2))⁻¹ = (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (p : ℝ) (k + 2), ← Real.rpow_neg hp_pos.le]
        have h3 : r ^ k = (p : ℝ) ^ ((-(1 : ℝ) / 4) * (k : ℝ)) := by
          dsimp [r]
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hp_pos.le]
        rw [h1, show (3 : ℝ) / ((p : ℝ) ^ (k + 2)) = 3 * ((p : ℝ) ^ (k + 2))⁻¹ from div_eq_mul_inv _ _, h2, h3]
        calc (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4)) * (3 * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ)))
            = 3 * ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4)) *
                (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) := by ring
          _ = 3 * (p : ℝ) ^ (-(5 : ℝ) / 4 + (-(1 : ℝ) / 4) * (k : ℝ)) := by
                rw [← Real.rpow_add hp_pos]
                congr 2
                push_cast; ring
          _ = (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * (p : ℝ) ^ ((-(1 : ℝ) / 4) * (k : ℝ)) := by
                rw [Real.rpow_add hp_pos]; ring
      calc ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p (k + 1)
          ≤ ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (3 / ((p : ℝ) ^ (k + 2))) :=
            mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * r ^ k := hexp
    have hgeom : Summable fun k : ℕ => (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * r ^ k :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    have hsum_shift : Summable fun k : ℕ =>
        ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p (k + 1) :=
      (summable_nat_add_iff 1).mpr hsum_w
    calc (∑' k : ℕ, ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * padicShellDensity d p (k + 1))
        ≤ ∑' k : ℕ, (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * r ^ k :=
          Summable.tsum_le_tsum hterm_le hsum_shift hgeom
      _ = (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
      _ ≤ (3 * (p : ℝ) ^ (-(5 : ℝ) / 4)) * 5 := by
          have h1r : (1 / 5 : ℝ) ≤ 1 - r := by linarith
          have hinv5 : (1 - r)⁻¹ ≤ 5 := by
            calc (1 - r)⁻¹ ≤ (1 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1r
              _ = 5 := by norm_num
          exact mul_le_mul_of_nonneg_left hinv5 (by positivity)
      _ = 15 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by ring
  have hp3_le : 1 / (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [one_div, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_neg hp_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le (by norm_num)
  rw [abs_le]
  constructor
  · linarith
  · rw [hsplit_tsum]
    linarith [Real.rpow_nonneg hp_pos.le (-(5 : ℝ) / 4)]

private lemma abs_log_le_of_seven_eighths_le {x : ℝ} (hx : (7 / 8 : ℝ) ≤ x) :
    |Real.log x| ≤ (8 / 7 : ℝ) * |x - 1| := by
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt 1 x with hge1 | hlt1
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hge1
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (sub_nonneg.mpr hge1)]
    have h1 := Real.log_le_sub_one_of_pos hx_pos
    linarith
  · have hlog_neg : Real.log x < 0 := Real.log_neg hx_pos hlt1
    rw [abs_of_neg hlog_neg, abs_of_neg (sub_neg.mpr hlt1)]
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
    rw [h2] at h1
    have h3 : (1 - x) / x ≤ (8 / 7 : ℝ) * (1 - x) := by
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      calc x⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx
        _ = 8 / 7 := by norm_num
    linarith

/-- The partial products `∏_{p ≤ N, p prime} (1 - p⁻¹) ω_p(S_d)` converge to `eulerProductAdic d`
as `N → ∞`, and `0 < eulerProductAdic d`. -/
theorem tendsto_eulerProductAdic_and_pos {d : ℤ} (hd : d ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) * omegaAdic d p)
      atTop (𝓝 (eulerProductAdic d)) ∧
    0 < eulerProductAdic d := by
  let g : ℕ → ℝ := fun n =>
    if n.Prime then Real.log ((1 - (n : ℝ)⁻¹) * omegaAdic d n) else 0
  have hg_summable : Summable g := by
    set M : ℕ := 2 * d.natAbs + 3
    have hpseries : Summable fun n : ℕ => ((128 / 7 : ℝ)) * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left (128 / 7 : ℝ)
    rw [← summable_nat_add_iff M] at hpseries ⊢
    refine Summable.of_norm_bounded hpseries fun k => ?_
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases hp : (k + M).Prime
    · simp only [hp, ↓reduceIte]
      have hge78 := seven_eighths_le_eulerFactor d hp
      have hlarge : 2 * d.natAbs + 2 < k + M := by dsimp [M]; omega
      have habs := abs_eulerFactor_sub_one_le hd hp hlarge
      have hlog := abs_log_le_of_seven_eighths_le hge78
      have hpos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := Nat.cast_pos.mpr hp.pos
      have hrpow : ((k + M : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) =
          (((k + M : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
        rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg hpos.le]
      rw [hrpow] at habs
      linarith
    · simp only [hp, ↓reduceIte, abs_zero]
      positivity
  have hsum_tendsto := hg_summable.hasSum.tendsto_sum_nat
  have hexp_tendsto :
      Tendsto (fun N : ℕ => Real.exp (∑ n ∈ Finset.range (N + 1), g n))
        atTop (𝓝 (Real.exp (∑' n : ℕ, g n))) :=
    (Real.continuous_exp.tendsto _).comp (hsum_tendsto.comp (tendsto_add_atTop_nat 1))
  have hprod_eq : ∀ N : ℕ,
      Real.exp (∑ n ∈ Finset.range (N + 1), g n) =
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) * omegaAdic d p := by
    intro N
    have hsum_filter : (∑ n ∈ Finset.range (N + 1), g n) =
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          Real.log ((1 - (p : ℝ)⁻¹) * omegaAdic d p) := by
      dsimp [g]
      rw [← Finset.sum_filter]
    rw [hsum_filter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpos : 0 < (1 - (p : ℝ)⁻¹) * omegaAdic d p :=
      lt_of_lt_of_le (by norm_num) (seven_eighths_le_eulerFactor d hp_prime)
    exact Real.exp_log hpos
  simp_rw [hprod_eq] at hexp_tendsto
  have hlim_eq : eulerProductAdic d = Real.exp (∑' n : ℕ, g n) := by
    unfold eulerProductAdic
    exact hexp_tendsto.limUnder_eq
  rw [← hlim_eq] at hexp_tendsto
  exact ⟨hexp_tendsto, by rw [hlim_eq]; exact Real.exp_pos _⟩

/-- **Unconditional strict positivity of `batyrevTschinkelConstant d`** for every non-square `d`. -/
theorem batyrevTschinkelConstant_pos_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) :
    0 < batyrevTschinkelConstant d := by
  have hd_ne : d ≠ 0 := ne_zero_of_not_isSquare hd
  have h1 : 0 < alphaBT := by unfold alphaBT; norm_num
  have h2 : 0 < omegaInfty d := omegaInfty_pos hd_ne
  have h3 : 0 < eulerProductAdic d := (tendsto_eulerProductAdic_and_pos hd_ne).2
  unfold batyrevTschinkelConstant
  exact mul_pos (mul_pos h1 h2) h3

end TruthMines.Results.DegreeTwoIndexTwoManin
