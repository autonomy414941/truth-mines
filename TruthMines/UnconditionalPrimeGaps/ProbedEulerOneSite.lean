import TruthMines.UnconditionalPrimeGaps.ProbedEulerDecoupling

/-!
# 1-Site Finite-Prime Laplace Operator and Uniform Bounded-Frequency Convergence

Proves the unified `(k + 1)`-over-`k` rational Euler-product factorization for `.none`, `.one P`,
and `.two P1 P2` site insertions and establishes uniform bounded-frequency convergence of
`siteInsertionPrimeLaplace W N logR ins s t / u_W` to `siteInsertionLaplace ins s t` across all
wheel moduli `W` with `ω(W) ≤ ω_max`.
-/

set_option autoImplicit false

open scoped BigOperators Interval
open Complex MeasureTheory Set Filter Topology TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 4c: 1-Site Finite-Prime Laplace Operator and Uniform Bounded-Frequency Convergence -/

lemma norm_finset_prod_sub_le {ι : Type*} (S : Finset ι)
    (f g : ι → ℂ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ M) (hg : ∀ x ∈ S, ‖g x‖ ≤ M)
    (hfg : ∀ x ∈ S, ‖f x - g x‖ ≤ δ) :
    ‖(∏ x ∈ S, f x) - (∏ x ∈ S, g x)‖ ≤ (S.card : ℝ) * M ^ S.card * δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hM0 : 0 ≤ M := le_trans zero_le_one hM
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    have hprod_g : ‖∏ x ∈ s, g x‖ ≤ M ^ s.card := by
      rw [norm_finset_prod_complex]
      have hconst : (∏ _x ∈ s, M) = M ^ s.card := by simp
      rw [← hconst]
      exact prod_le_prod_finset s (fun _ _ => norm_nonneg _)
        (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    have halg : f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) =
        (f a - g a) * (∏ x ∈ s, g x) + f a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by ring
    rw [halg]
    have hfa : ‖f a‖ ≤ M := hf a (Finset.mem_insert_self a s)
    have hfga : ‖f a - g a‖ ≤ δ := hfg a (Finset.mem_insert_self a s)
    have h1 : ‖(f a - g a) * (∏ x ∈ s, g x)‖ ≤ δ * M ^ s.card := by
      rw [norm_mul]
      exact mul_le_mul hfga hprod_g (norm_nonneg _) hδ
    have h2 : ‖f a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x))‖ ≤
        M * ((s.card : ℝ) * M ^ s.card * δ) := by
      rw [norm_mul]
      exact mul_le_mul hfa hih (norm_nonneg _) hM0
    have hpow_ge : M ^ s.card ≤ M ^ (s.card + 1) :=
      pow_le_pow_right₀ hM (Nat.le_succ _)
    calc ‖(f a - g a) * (∏ x ∈ s, g x) + f a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x))‖
        ≤ ‖(f a - g a) * (∏ x ∈ s, g x)‖ +
            ‖f a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x))‖ := norm_add_le _ _
      _ ≤ δ * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card * δ) := add_le_add h1 h2
      _ ≤ δ * M ^ (s.card + 1) + (s.card : ℝ) * M ^ (s.card + 1) * δ := by
          have h1' : δ * M ^ s.card ≤ δ * M ^ (s.card + 1) :=
            mul_le_mul_of_nonneg_left hpow_ge hδ
          have h2' : M * ((s.card : ℝ) * M ^ s.card * δ) =
              (s.card : ℝ) * M ^ (s.card + 1) * δ := by rw [pow_succ]; ring
          linarith
      _ = (((s.card + 1 : ℕ) : ℝ)) * M ^ (s.card + 1) * δ := by push_cast; ring

lemma norm_re_ge_lower {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : c ≤ z.re) :
    c ≤ ‖z‖ ∧ z ≠ 0 := by
  have hle : c ≤ ‖z‖ := le_trans hz ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  exact ⟨hle, fun h0 => by rw [h0, norm_zero] at hle; linarith⟩

lemma norm_stu_factor_le {s t u : ℂ}
    (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) (hu : 1 ≤ u.re) :
    ‖(s + t + u) / ((s + u) * (t + u))‖ ≤ 1 + ‖s‖ := by
  have hsu : 2 ≤ ‖s + u‖ ∧ s + u ≠ 0 :=
    norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)
  have htu : 2 ≤ ‖t + u‖ ∧ t + u ≠ 0 :=
    norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)
  have hid : (s + t + u) / ((s + u) * (t + u)) =
      1 / (s + u) + s / ((s + u) * (t + u)) := by
    field_simp [hsu.2, htu.2]; ring
  rw [hid]
  have h1 : ‖(1 : ℂ) / (s + u)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) hsu.1
  have h2 : ‖s / ((s + u) * (t + u))‖ ≤ ‖s‖ := by
    rw [norm_div, norm_mul]
    have hden : (1 : ℝ) ≤ ‖s + u‖ * ‖t + u‖ := by nlinarith [hsu.1, htu.1]
    calc ‖s‖ / (‖s + u‖ * ‖t + u‖) ≤ ‖s‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg s) zero_lt_one hden
      _ = ‖s‖ := div_one _
  calc ‖1 / (s + u) + s / ((s + u) * (t + u))‖
      ≤ ‖(1 : ℂ) / (s + u)‖ + ‖s / ((s + u) * (t + u))‖ := norm_add_le _ _
    _ ≤ 1 / 2 + ‖s‖ := add_le_add h1 h2
    _ ≤ 1 + ‖s‖ := by linarith

lemma norm_probe2_rational_le {s t u v : ℂ}
    (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) (hu : 1 ≤ u.re) (hv : 1 ≤ v.re) :
    ‖((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
        (1 + s * t / ((u + v) * ((u + v) + (s + t)))))‖ ≤
      (1 + ‖s‖) ^ 3 * (1 + ‖t‖) := by
  have h1 := norm_stu_factor_le hs ht hu
  have h2 := norm_stu_factor_le hs ht hv
  have hst : 2 ≤ ‖s + t‖ ∧ s + t ≠ 0 :=
    norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)
  have huv : 2 ≤ ‖u + v‖ ∧ u + v ≠ 0 :=
    norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)
  have hall : 4 ≤ ‖(u + v) + (s + t)‖ ∧ (u + v) + (s + t) ≠ 0 :=
    norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)
  have h4 : ‖1 + s * t / ((u + v) * ((u + v) + (s + t)))‖ ≤ (1 + ‖s‖) * (1 + ‖t‖) := by
    have hdiv : ‖s * t / ((u + v) * ((u + v) + (s + t)))‖ ≤ ‖s‖ * ‖t‖ := by
      rw [norm_div, norm_mul, norm_mul]
      have hden : (1 : ℝ) ≤ ‖u + v‖ * ‖(u + v) + (s + t)‖ := by nlinarith [huv.1, hall.1]
      calc (‖s‖ * ‖t‖) / (‖u + v‖ * ‖(u + v) + (s + t)‖)
          ≤ (‖s‖ * ‖t‖) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg s) (norm_nonneg t)) zero_lt_one hden
        _ = ‖s‖ * ‖t‖ := div_one _
    have htri := norm_add_le (1 : ℂ) (s * t / ((u + v) * ((u + v) + (s + t))))
    rw [norm_one] at htri
    nlinarith [norm_nonneg s, norm_nonneg t]
  rw [norm_mul, norm_div, norm_mul]
  have hquot : (‖(s + t + u) / ((s + u) * (t + u))‖ * ‖(s + t + v) / ((s + v) * (t + v))‖) /
      ‖s + t‖ ≤ (1 + ‖s‖) ^ 2 := by
    have hnum : ‖(s + t + u) / ((s + u) * (t + u))‖ * ‖(s + t + v) / ((s + v) * (t + v))‖ ≤
        (1 + ‖s‖) ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hden1 : (1 : ℝ) ≤ ‖s + t‖ := by linarith [hst.1]
    calc (‖(s + t + u) / ((s + u) * (t + u))‖ * ‖(s + t + v) / ((s + v) * (t + v))‖) / ‖s + t‖
        ≤ (1 + ‖s‖) ^ 2 / ‖s + t‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ (1 + ‖s‖) ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
      _ = (1 + ‖s‖) ^ 2 := div_one _
  calc ((‖(s + t + u) / ((s + u) * (t + u))‖ * ‖(s + t + v) / ((s + v) * (t + v))‖) / ‖s + t‖) *
        ‖1 + s * t / ((u + v) * ((u + v) + (s + t)))‖
      ≤ (1 + ‖s‖) ^ 2 * ((1 + ‖s‖) * (1 + ‖t‖)) :=
        mul_le_mul hquot h4 (norm_nonneg _) (by positivity)
    _ = (1 + ‖s‖) ^ 3 * (1 + ‖t‖) := by ring

/-- Nonnegative polynomial bound constant for `siteInsertionLaplace ins s t` on `Re ≥ 1`. -/
noncomputable def siteLaplacePolyConst : SiteInsertion → ℝ
  | .none => 1
  | .one P =>
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖P.bandLaplace ((1 : ℂ) + (ξ : ℂ) * I)‖
  | .two P1 P2 =>
      ((1 / (2 * Real.pi)) * ∫ ξ₁ : ℝ, ‖P1.bandLaplace ((1 : ℂ) + (ξ₁ : ℂ) * I)‖) *
      ((1 / (2 * Real.pi)) * ∫ ξ₂ : ℝ, ‖P2.bandLaplace ((1 : ℂ) + (ξ₂ : ℂ) * I)‖)

lemma siteLaplacePolyConst_nonneg (ins : SiteInsertion) : 0 ≤ siteLaplacePolyConst ins := by
  cases ins with
  | none => norm_num [siteLaplacePolyConst]
  | one P =>
    dsimp [siteLaplacePolyConst]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
  | two P1 P2 =>
    dsimp [siteLaplacePolyConst]
    exact mul_nonneg
      (mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)))
      (mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)))

lemma norm_siteInsertionLaplace_le (ins : SiteInsertion) {s t : ℂ}
    (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) :
    ‖siteInsertionLaplace ins s t‖ ≤
      siteLaplacePolyConst ins * (1 + ‖s‖) ^ 3 * (1 + ‖t‖) := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
  have ht_pos : 0 < t.re := lt_of_lt_of_le zero_lt_one ht
  cases ins with
  | none =>
    dsimp [siteInsertionLaplace, siteLaplacePolyConst]
    have hst : 2 ≤ ‖s + t‖ := (norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)).1
    rw [norm_div, norm_one]
    have h1 : (1 : ℝ) / ‖s + t‖ ≤ 1 := by
      calc (1 : ℝ) / ‖s + t‖ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hst
        _ ≤ 1 := by norm_num
    have hge1 : (1 : ℝ) ≤ 1 * (1 + ‖s‖) ^ 3 * (1 + ‖t‖) := by
      have hs1 : (1 : ℝ) ≤ (1 + ‖s‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg s])
      have ht1 : (1 : ℝ) ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
      nlinarith
    exact le_trans h1 hge1
  | one P =>
    dsimp [siteInsertionLaplace, siteLaplacePolyConst]
    rw [laplace2D_probe1Density P le_rfl hs_pos ht_pos, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ τ : ℝ,
        ‖P.bandLaplace (((1 : ℝ) : ℂ) + (τ : ℂ) * I) *
          ((s + t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) /
            ((s + t) * (s + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) *
              (t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I))))‖ ≤
          ((1 + ‖s‖) ^ 3 * (1 + ‖t‖)) *
            ‖P.bandLaplace (((1 : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
      intro τ
      set u : ℂ := ((1 : ℝ) : ℂ) + (τ : ℂ) * I
      have hu : 1 ≤ u.re := by simp [u]
      have hst : 2 ≤ ‖s + t‖ ∧ s + t ≠ 0 :=
        norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)
      have hfac : (s + t + u) / ((s + t) * (s + u) * (t + u)) =
          (1 / (s + t)) * ((s + t + u) / ((s + u) * (t + u))) := by field_simp
      rw [norm_mul, hfac, norm_mul, norm_div, norm_one]
      have h1 : (1 : ℝ) / ‖s + t‖ ≤ 1 := by
        calc (1 : ℝ) / ‖s + t‖ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hst.1
          _ ≤ 1 := by norm_num
      have h2 := norm_stu_factor_le hs ht hu
      have h3 : (1 / ‖s + t‖) * ‖(s + t + u) / ((s + u) * (t + u))‖ ≤
          (1 + ‖s‖) ^ 3 * (1 + ‖t‖) := by
        have hm : (1 / ‖s + t‖) * ‖(s + t + u) / ((s + u) * (t + u))‖ ≤ 1 * (1 + ‖s‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        have hs_pow : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 3 := by
          have hge1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
          nlinarith [sq_nonneg (1 + ‖s‖)]
        have ht_ge1 : (1 : ℝ) ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
        nlinarith [norm_nonneg s]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have hdom_int : Integrable (fun τ : ℝ =>
        ((1 + ‖s‖) ^ 3 * (1 + ‖t‖)) * ‖P.bandLaplace (((1 : ℝ) : ℂ) + (τ : ℂ) * I)‖) :=
      (P.integrable_norm_bandLaplace (σ := 1) le_rfl).const_mul _
    have hker_cont : Continuous (fun τ : ℝ =>
        P.bandLaplace (((1 : ℝ) : ℂ) + (τ : ℂ) * I) *
          ((s + t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) /
            ((s + t) * (s + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) *
              (t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I))))) := by
      unfold SmoothTruncProbe.bandLaplace
      refine Continuous.mul
        ((by fun_prop : Continuous fun τ : ℝ => (((1 : ℝ) : ℂ) + (τ : ℂ) * I)).mul
          (continuous_laplaceWeight_vertical P zero_lt_one)) ?_
      refine Continuous.div (by fun_prop) (by fun_prop) (fun τ => ?_)
      have hst_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith : 2 ≤ (s + t).re)).2
      have hsu_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
        (by simp [add_re]; linarith : 2 ≤ (s + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)).re)).2
      have htu_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
        (by simp [add_re]; linarith : 2 ≤ (t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)).re)).2
      exact mul_ne_zero (mul_ne_zero hst_ne hsu_ne) htu_ne
    have hker_int := hdom_int.mono' hker_cont.aestronglyMeasurable (Eventually.of_forall hpt)
    have hle := (norm_integral_le_integral_norm _).trans (integral_mono hker_int.norm hdom_int hpt)
    rw [integral_const_mul] at hle
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    have h1_eq : ((1 : ℝ) : ℂ) = (1 : ℂ) := by simp
    simp_rw [h1_eq] at hm ⊢
    linarith [show (1 / (2 * Real.pi)) * (((1 + ‖s‖) ^ 3 * (1 + ‖t‖)) *
        ∫ τ : ℝ, ‖P.bandLaplace ((1 : ℂ) + (τ : ℂ) * I)‖) =
      ((1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖P.bandLaplace ((1 : ℂ) + (τ : ℂ) * I)‖) *
        (1 + ‖s‖) ^ 3 * (1 + ‖t‖) by ring]
  | two P1 P2 =>
    dsimp [siteInsertionLaplace, siteLaplacePolyConst]
    rw [laplace2D_probe2Density P1 P2 le_rfl hs_pos ht_pos, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    let dom2 : ℝ × ℝ → ℝ := fun p =>
      ((1 + ‖s‖) ^ 3 * (1 + ‖t‖)) *
        (‖P1.bandLaplace (((1 : ℝ) : ℂ) + (p.1 : ℂ) * I)‖ *
          ‖P2.bandLaplace (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
    have hdom2_int : Integrable dom2 (volume.prod volume) :=
      ((P1.integrable_norm_bandLaplace (σ := 1) le_rfl).mul_prod
        (P2.integrable_norm_bandLaplace (σ := 1) le_rfl)).const_mul _
    have hpt2 : ∀ p : ℝ × ℝ,
        ‖let u : ℂ := ((1 : ℝ) : ℂ) + (p.1 : ℂ) * I
          let v : ℂ := ((1 : ℝ) : ℂ) + (p.2 : ℂ) * I
          probe2BromwichWeight P1 P2 1 p *
            ((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
              (1 + s * t / ((u + v) * ((u + v) + (s + t)))))‖ ≤ dom2 p := by
      intro p
      dsimp only [dom2, probe2BromwichWeight]
      rw [norm_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_probe2_rational_le hs ht (by simp) (by simp))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hker2_cont : Continuous (fun p : ℝ × ℝ =>
        let u : ℂ := ((1 : ℝ) : ℂ) + (p.1 : ℂ) * I
        let v : ℂ := ((1 : ℝ) : ℂ) + (p.2 : ℂ) * I
        probe2BromwichWeight P1 P2 1 p *
          ((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
            (1 + s * t / ((u + v) * ((u + v) + (s + t)))))) := by
      dsimp only [probe2BromwichWeight, SmoothTruncProbe.bandLaplace]
      have hu_c : Continuous (fun p : ℝ × ℝ => (((1 : ℝ) : ℂ) + (p.1 : ℂ) * I)) := by fun_prop
      have hv_c : Continuous (fun p : ℝ × ℝ => (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) := by fun_prop
      have hw1_c : Continuous (fun p : ℝ × ℝ =>
          (((1 : ℝ) : ℂ) + (p.1 : ℂ) * I) * P1.laplaceWeight (((1 : ℝ) : ℂ) + (p.1 : ℂ) * I)) :=
        hu_c.mul ((continuous_laplaceWeight_vertical P1 zero_lt_one).comp continuous_fst)
      have hw2_c : Continuous (fun p : ℝ × ℝ =>
          (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) * P2.laplaceWeight (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
        hv_c.mul ((continuous_laplaceWeight_vertical P2 zero_lt_one).comp continuous_snd)
      refine (hw1_c.mul hw2_c).mul (Continuous.mul ?_ ?_)
      · refine Continuous.div (Continuous.mul ?_ ?_) continuous_const (fun _ =>
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
        · refine Continuous.div (by fun_prop) (by fun_prop) (fun p => mul_ne_zero
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
        · refine Continuous.div (by fun_prop) (by fun_prop) (fun p => mul_ne_zero
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
      · refine continuous_const.add (Continuous.div continuous_const (by fun_prop) (fun p =>
          mul_ne_zero
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 4) (by simp [add_re]; linarith)).2))
    have hker2_int := hdom2_int.mono' hker2_cont.aestronglyMeasurable (Eventually.of_forall hpt2)
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono hker2_int.norm hdom2_int hpt2)
    have hdom2_val : (∫ p : ℝ × ℝ, dom2 p ∂(volume.prod volume)) =
        ((1 + ‖s‖) ^ 3 * (1 + ‖t‖)) *
          ((∫ ξ₁ : ℝ, ‖P1.bandLaplace ((1 : ℂ) + (ξ₁ : ℂ) * I)‖) *
            (∫ ξ₂ : ℝ, ‖P2.bandLaplace ((1 : ℂ) + (ξ₂ : ℂ) * I)‖)) := by
      dsimp only [dom2]
      rw [integral_const_mul,
        MeasureTheory.integral_prod_mul
          (fun ξ₁ : ℝ => ‖P1.bandLaplace (((1 : ℝ) : ℂ) + (ξ₁ : ℂ) * I)‖)
          (fun ξ₂ : ℝ => ‖P2.bandLaplace (((1 : ℝ) : ℂ) + (ξ₂ : ℂ) * I)‖)]
      simp
    rw [hdom2_val] at hle
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (1 / (2 * Real.pi)) ^ 2)
    linarith [show (1 / (2 * Real.pi)) ^ 2 * (((1 + ‖s‖) ^ 3 * (1 + ‖t‖)) *
        ((∫ ξ₁ : ℝ, ‖P1.bandLaplace ((1 : ℂ) + (ξ₁ : ℂ) * I)‖) *
          (∫ ξ₂ : ℝ, ‖P2.bandLaplace ((1 : ℂ) + (ξ₂ : ℂ) * I)‖))) =
      (((1 / (2 * Real.pi)) * ∫ ξ₁ : ℝ, ‖P1.bandLaplace ((1 : ℂ) + (ξ₁ : ℂ) * I)‖) *
        ((1 / (2 * Real.pi)) * ∫ ξ₂ : ℝ, ‖P2.bandLaplace ((1 : ℂ) + (ξ₂ : ℂ) * I)‖)) *
        (1 + ‖s‖) ^ 3 * (1 + ‖t‖) by ring]

/-- 1-site finite-prime Laplace operator `siteFreqApply ins (oneSitePrimeProd W N logR ins s t)`. -/
noncomputable def siteInsertionPrimeLaplace (W N : ℕ) (logR : ℝ)
    (ins : SiteInsertion) (s t : ℂ) : ℂ :=
  siteFreqApply ins (fun u v => oneSitePrimeProd W N logR ins s t u v)

/-- Polynomial bound constant for `siteInsertionPrimeLaplace / u_W` on `Re ≥ 1`. -/
noncomputable def sitePrimePolyConst (ins : SiteInsertion) : ℝ :=
  max 8 (8 * Real.exp 1100 * (5 : ℝ) ^ 192 * siteFreqL1Weight ins)

lemma eight_le_sitePrimePolyConst (ins : SiteInsertion) : 8 ≤ sitePrimePolyConst ins :=
  le_max_left 8 _

lemma continuous_oneSitePrimeProd_param {α : Type*} [TopologicalSpace α]
    (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR) (ins : SiteInsertion)
    {fs ft fu fv : α → ℂ}
    (hfs : Continuous fs) (hft : Continuous ft) (hfu : Continuous fu) (hfv : Continuous fv) :
    Continuous (fun a : α => oneSitePrimeProd W N logR ins (fs a) (ft a) (fu a) (fv a)) := by
  unfold oneSitePrimeProd
  refine continuous_finsetProd _ (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
  have hX : Continuous (fun a : α => (p : ℂ) ^ (-fs a / (logR : ℂ))) := by
    have hrw : (fun a : α => (p : ℂ) ^ (-fs a / (logR : ℂ))) =
        (fun a : α => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * fs a)) := by
      ext a; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR (fs a)).symm
    rw [hrw]; exact Complex.continuous_exp.comp (continuous_const.mul hfs)
  have hY : Continuous (fun a : α => (p : ℂ) ^ (-ft a / (logR : ℂ))) := by
    have hrw : (fun a : α => (p : ℂ) ^ (-ft a / (logR : ℂ))) =
        (fun a : α => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * ft a)) := by
      ext a; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR (ft a)).symm
    rw [hrw]; exact Complex.continuous_exp.comp (continuous_const.mul hft)
  unfold oneSitePrimeFactor
  refine (continuous_const.add ((hX.mul hY).div_const _)).add ?_
  refine (((continuous_const.sub hX).mul (continuous_const.sub hY)).mul ?_).div_const _
  exact (continuous_siteProbePrimeWeight_uv hlogR ins hp1).comp (hfu.prodMk hfv)

lemma norm_siteInsertionPrimeLaplace_none_div_uW_le {W ω_max : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max)
    {logR : ℝ} (hlogR : 1 ≤ logR) (N : ℕ)
    (huW : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    {s t : ℂ} (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    ‖siteInsertionPrimeLaplace W N logR .none s t / (u_W : ℂ)‖ ≤ 8 := by
  intro u_W
  have hC_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have huW_pos : 0 < u_W := by dsimp [u_W]; linarith
  dsimp [siteInsertionPrimeLaplace, siteFreqApply]
  rw [oneSitePrimeProd_none_eq W N (by linarith) s t 1 1, norm_div, Complex.norm_real,
    Real.norm_of_nonneg huW_pos.le, div_le_iff₀ huW_pos]
  exact norm_totientEulerProd_le hW1 hω hlogR N (by linarith) (by simp [add_re]; linarith)

lemma norm_siteInsertionPrimeLaplace_div_uW_le {W ω_max w₀ : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (hw₀ : 16 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 2 ≤ logR) (N : ℕ)
    (huW : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    (ins : SiteInsertion) {s t : ℂ} (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    ‖siteInsertionPrimeLaplace W N logR ins s t / (u_W : ℂ)‖ ≤
      sitePrimePolyConst ins * (1 + ‖s‖) ^ 192 := by
  intro u_W
  have hC_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have huW_pos : 0 < u_W := by dsimp [u_W]; linarith
  have hcont : Continuous (fun q : Unit × ℝ × ℝ =>
      oneSitePrimeProd W N logR ins s t (vertLine q.2.1) (vertLine q.2.2)) :=
    continuous_oneSitePrimeProd_param W N (by linarith) ins
      continuous_const continuous_const
      (continuous_vertLine.comp (continuous_fst.comp continuous_snd))
      (continuous_vertLine.comp (continuous_snd.comp continuous_snd))
  let M_s : ℝ := (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * u_W * (1 + ‖s‖) ^ 192
  have hMs_nn : 0 ≤ M_s := by dsimp [M_s]; positivity
  have hbd : ∀ (_ : Unit) (ξ₁ ξ₂ : ℝ),
      ‖oneSitePrimeProd W N logR ins s t (vertLine ξ₁) (vertLine ξ₂)‖ ≤ M_s :=
    fun _ ξ₁ ξ₂ => norm_oneSitePrimeProd_le hW1 hω hw₀ hW_wheel hlogR N (by linarith) ins
      hs ht (by simp) (by simp)
  have hnorm := (continuous_and_norm_siteFreqApply_line (α := Unit) ins hMs_nn
    (F := fun _ u v => oneSitePrimeProd W N logR ins s t u v) hcont hbd).2 ()
  dsimp [siteInsertionPrimeLaplace]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le, div_le_iff₀ huW_pos]
  calc ‖siteFreqApply ins (fun u v => oneSitePrimeProd W N logR ins s t u v)‖
      ≤ M_s * siteFreqL1Weight ins := hnorm
    _ = ((8 * Real.exp 1100 * (5 : ℝ) ^ 192 * siteFreqL1Weight ins) * (1 + ‖s‖) ^ 192) * u_W := by
        dsimp [M_s]; ring
    _ ≤ (sitePrimePolyConst ins * (1 + ‖s‖) ^ 192) * u_W :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 8 _) (by positivity)) huW_pos.le

/-- General prime-by-prime comparison between `oneSitePrimeProd` and a `(k + 1)`-over-`k`
ratio of `totientEulerProd` factors whose `1 / (p - 1)` coefficients cancel the probe term. -/
lemma oneSitePrimeProd_approx_totientRatio {k W N w₀ : ℕ}
    (hw₀ : 4000 * (k + 2) ^ 2 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 0 < logR) (ins : SiteInsertion)
    {s t u v : ℂ} (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) (hu : 1 ≤ u.re) (hv : 1 ≤ v.re)
    (num_w : Fin (k + 1) → ℂ) (den_w : Fin k → ℂ)
    (hnum_re : ∀ r : Fin (k + 1), 1 ≤ (num_w r).re)
    (hden_re : ∀ r : Fin k, 1 ≤ (den_w r).re)
    (h_cancel : ∀ p ∈ primeUniverse W N,
      ((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ))) +
        (1 - ((p : ℂ) ^ (-s / (logR : ℂ)))) * (1 - ((p : ℂ) ^ (-t / (logR : ℂ)))) *
          siteProbePrimeWeight logR ins p u v +
        (∑ r : Fin k, (p : ℂ) ^ (-den_w r / (logR : ℂ))) =
        ∑ r : Fin (k + 1), (p : ℂ) ^ (-num_w r / (logR : ℂ))) :
    (∏ r : Fin k, totientEulerProd W N logR (den_w r)) ≠ 0 ∧
      ‖oneSitePrimeProd W N logR ins s t u v -
          (∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
            (∏ r : Fin k, totientEulerProd W N logR (den_w r))‖ ≤
        ((4000 * ((k : ℝ) + 2) ^ 2) / (w₀ : ℝ)) *
          ‖(∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
            (∏ r : Fin k, totientEulerProd W N logR (den_w r))‖ := by
  classical
  have hw₀_ge1 : 1 ≤ w₀ := by
    have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (by omega)
    nlinarith
  let zp : ℕ → ℂ → ℂ := fun p w =>
    1 + ((p : ℂ) ^ (-w / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))
  let Qp : ℕ → ℂ := fun p =>
    (∏ r : Fin (k + 1), zp p (num_w r)) / (∏ r : Fin k, zp p (den_w r))
  let η : ℕ → ℂ := fun p => oneSitePrimeFactor logR ins p s t u v / Qp p - 1
  let r_p : ℕ → ℝ := fun p => (2000 * ((k : ℝ) + 2) ^ 2) / (p : ℝ) ^ 2
  have hprime : ∀ p ∈ primeUniverse W N,
      (∏ r : Fin (k + 1), zp p (num_w r)) ≠ 0 ∧
        (∏ r : Fin k, zp p (den_w r)) ≠ 0 ∧
        Qp p ≠ 0 ∧
        ‖η p‖ ≤ r_p p := by
    intro p hp
    have hp_gt : w₀ < p := gt_wheel_of_mem_primeUniverse hW_wheel hp
    have hp_ge : 4000 * (k + 2) ^ 2 < p := lt_of_le_of_lt hw₀ hp_gt
    have hp1 : 1 ≤ p := by
      have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (by omega)
      omega
    have hp5 : 5 ≤ p := by
      have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (by omega)
      omega
    let pm1 : ℝ := ((p - 1 : ℕ) : ℝ)
    have hpm1_pos : 0 < pm1 := by dsimp [pm1]; exact_mod_cast (by omega : 0 < p - 1)
    have hpm1_ge : (p : ℝ) / 2 ≤ pm1 := by
      dsimp [pm1]
      have hcast : (((p - 1 : ℕ) : ℝ)) + 1 = (p : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp1
      have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    have hdn_num : ∀ r : Fin (k + 1), ‖((p : ℂ) ^ (-num_w r / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))‖ ≤
        1 / pm1 := by
      intro r
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hnum_re r))) hpm1_pos.le
    have hdn_den : ∀ r : Fin k, ‖((p : ℂ) ^ (-den_w r / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))‖ ≤
        1 / pm1 := by
      intro r
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hden_re r))) hpm1_pos.le
    have hsum_num_q : (∑ _r : Fin (k + 1), (1 / pm1)) ≤ 1 / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_le_iff₀ hpm1_pos]
      have hp_cast : (4000 : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge.le
      have hk1 : (((k + 1 : ℕ) : ℝ)) ≤ ((k : ℝ) + 2) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hsum_den_q : (∑ _r : Fin k, (1 / pm1)) ≤ 1 / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_le_iff₀ hpm1_pos]
      have hp_cast : (4000 : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge.le
      have hk0 : (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    set N_p : ℂ := ∏ r : Fin (k + 1), zp p (num_w r)
    set D_p : ℂ := ∏ r : Fin k, zp p (den_w r)
    have hNp_ge : (1 / 2 : ℝ) ≤ ‖N_p‖ :=
      norm_prod_one_add_ge_half Finset.univ
        (fun r => ((p : ℂ) ^ (-num_w r / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ)))
        (fun _ => 1 / pm1) (fun r _ => hdn_num r) (fun _ _ => by positivity) hsum_num_q
    have hDp_ge : (1 / 2 : ℝ) ≤ ‖D_p‖ :=
      norm_prod_one_add_ge_half Finset.univ
        (fun r => ((p : ℂ) ^ (-den_w r / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ)))
        (fun _ => 1 / pm1) (fun r _ => hdn_den r) (fun _ _ => by positivity) hsum_den_q
    have hDp_le2 : ‖D_p‖ ≤ 2 := by
      have hsub := norm_prod_one_add_sub_one_le Finset.univ
        (fun r => ((p : ℂ) ^ (-den_w r / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ)))
        (fun _ => 1 / pm1) (fun r _ => hdn_den r) (fun _ _ => by positivity) (by linarith)
      have htri := norm_add_le (1 : ℂ) (D_p - 1)
      rw [norm_one] at htri
      have : ‖D_p‖ ≤ 1 + ‖D_p - 1‖ := by simpa using htri
      linarith
    have hNp_ne : N_p ≠ 0 := fun h0 => by rw [h0, norm_zero] at hNp_ge; norm_num at hNp_ge
    have hDp_ne : D_p ≠ 0 := fun h0 => by rw [h0, norm_zero] at hDp_ge; norm_num at hDp_ge
    have hQp_ne : Qp p ≠ 0 := div_ne_zero hNp_ne hDp_ne
    refine ⟨hNp_ne, hDp_ne, hQp_ne, ?_⟩
    -- Compare `L_p * D_p` with `N_p` using linear expansions modulo `1 / pm1^2`.
    let X : ℂ := (p : ℂ) ^ (-s / (logR : ℂ))
    let Y : ℂ := (p : ℂ) ^ (-t / (logR : ℂ))
    let Wp : ℂ := siteProbePrimeWeight logR ins p u v
    let α_p : ℂ := X * Y + (1 - X) * (1 - Y) * Wp
    let β_p : ℂ := ∑ r : Fin k, (p : ℂ) ^ (-den_w r / (logR : ℂ))
    let γ_p : ℂ := ∑ r : Fin (k + 1), (p : ℂ) ^ (-num_w r / (logR : ℂ))
    have hαβ : α_p + β_p = γ_p := h_cancel p hp
    let pm1C : ℂ := ((p - 1 : ℕ) : ℂ)
    have hpm1C_ne : pm1C ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let ε_p : ℂ := ((1 - X) * (1 - Y) * Wp) * (1 / (p : ℂ) - 1 / pm1C)
    have hLp_eq : oneSitePrimeFactor logR ins p s t u v = 1 + α_p / pm1C + ε_p := by
      unfold oneSitePrimeFactor
      dsimp only [X, Y, Wp, α_p, ε_p, pm1C]
      ring
    have hX1 : ‖X‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one hs)
    have hY1 : ‖Y‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one ht)
    have hWp3 : ‖Wp‖ ≤ 3 := by
      have hZu : ‖(p : ℂ) ^ (-u / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one hu)
      have hZv : ‖(p : ℂ) ^ (-v / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one hv)
      cases ins with
      | none => dsimp [Wp, siteProbePrimeWeight]; simp
      | one _ => dsimp [Wp, siteProbePrimeWeight]; rw [norm_neg]; linarith
      | two _ _ =>
        dsimp [Wp, siteProbePrimeWeight]
        let Zu : ℂ := (p : ℂ) ^ (-u / (logR : ℂ))
        let Zv : ℂ := (p : ℂ) ^ (-v / (logR : ℂ))
        have ht1 := (norm_add_le (-Zu - Zv) (Zu * Zv)).trans
          (add_le_add (norm_sub_le (-Zu) Zv) (norm_mul Zu Zv).le)
        rw [norm_neg] at ht1
        nlinarith [norm_nonneg Zu, norm_nonneg Zv]
    have h12W : ‖(1 - X) * (1 - Y) * Wp‖ ≤ 12 := by
      rw [norm_mul, norm_mul]
      have h1 : ‖1 - X‖ ≤ 2 := by
        have := norm_sub_le (1 : ℂ) X; rw [norm_one] at this; linarith
      have h2 : ‖1 - Y‖ ≤ 2 := by
        have := norm_sub_le (1 : ℂ) Y; rw [norm_one] at this; linarith
      have h12 : ‖1 - X‖ * ‖1 - Y‖ ≤ 4 := by nlinarith [norm_nonneg (1 - X), norm_nonneg (1 - Y)]
      nlinarith [norm_nonneg Wp]
    have hα_le : ‖α_p‖ ≤ 13 := by
      dsimp [α_p]
      have hXY : ‖X * Y‖ ≤ 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg X, norm_nonneg Y]
      linarith [norm_add_le (X * Y) ((1 - X) * (1 - Y) * Wp)]
    have hβ_le : ‖β_p‖ ≤ (k : ℝ) := by
      dsimp [β_p]
      refine (norm_sum_le _ _).trans ?_
      have hEach : ∀ r ∈ (Finset.univ : Finset (Fin k)),
          ‖(p : ℂ) ^ (-den_w r / (logR : ℂ))‖ ≤ 1 :=
        fun r _ => norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hden_re r))
      simpa using Finset.sum_le_sum hEach
    have hε_le : ‖ε_p‖ ≤ 12 / pm1 ^ 2 := by
      dsimp [ε_p]
      rw [norm_mul]
      have hdiff : 1 / (p : ℂ) - 1 / pm1C = -(1 / ((p : ℂ) * pm1C)) := by
        have hpm1_eq : pm1C = (p : ℂ) - 1 := by
          dsimp [pm1C]
          have : ((p - 1 + 1 : ℕ) : ℂ) = (p : ℂ) := by exact_mod_cast Nat.sub_add_cancel hp1
          push_cast at this; linear_combination this
        field_simp [hpC_ne, hpm1C_ne]
        rw [hpm1_eq]; ring
      rw [hdiff, norm_neg, norm_div, norm_one]; dsimp only [pm1C]; rw [norm_mul (p : ℂ) _, Complex.norm_natCast, Complex.norm_natCast]
      have hp_ge_pm1 : pm1 ≤ (p : ℝ) := by
        dsimp [pm1]; exact_mod_cast (by omega : p - 1 ≤ p)
      have hden : pm1 ^ 2 ≤ (p : ℝ) * pm1 := by rw [sq]; exact mul_le_mul_of_nonneg_right hp_ge_pm1 hpm1_pos.le
      calc ‖(1 - X) * (1 - Y) * Wp‖ * (1 / ((p : ℝ) * pm1))
          ≤ 12 * (1 / pm1 ^ 2) :=
            mul_le_mul h12W (one_div_le_one_div_of_le (sq_pos_of_pos hpm1_pos) hden)
              (by positivity) (by norm_num)
        _ = 12 / pm1 ^ 2 := by ring
    have hNp_lin : ‖N_p - (1 + γ_p / pm1C)‖ ≤ 2 * ((((k + 1 : ℕ) : ℝ)) / pm1) ^ 2 := by
      have hq := norm_prod_one_add_sub_linear_le Finset.univ
        (fun r => ((p : ℂ) ^ (-num_w r / (logR : ℂ))) / pm1C)
        (fun _ => 1 / pm1) (fun r _ => hdn_num r) (fun _ _ => by positivity) (by linarith)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div, ← Finset.sum_div] at hq
      exact hq
    have hDp_lin : ‖D_p - (1 + β_p / pm1C)‖ ≤ 2 * ((k : ℝ) / pm1) ^ 2 := by
      have hq := norm_prod_one_add_sub_linear_le Finset.univ
        (fun r => ((p : ℂ) ^ (-den_w r / (logR : ℂ))) / pm1C)
        (fun _ => 1 / pm1) (fun r _ => hdn_den r) (fun _ _ => by positivity) (by linarith)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div, ← Finset.sum_div] at hq
      exact hq
    have hη_eq : η p = (oneSitePrimeFactor logR ins p s t u v * D_p - N_p) / N_p := by
      change (oneSitePrimeFactor logR ins p s t u v / (N_p / D_p)) - 1 =
        (oneSitePrimeFactor logR ins p s t u v * D_p - N_p) / N_p
      rw [div_div_eq_mul_div]
      field_simp [hNp_ne]
    have halg_rem :
        oneSitePrimeFactor logR ins p s t u v * D_p - N_p =
          (1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C)) +
            ε_p * D_p +
            (α_p * β_p) / pm1C ^ 2 -
            (N_p - (1 + γ_p / pm1C)) := by
      rw [hLp_eq, ← hαβ]
      field_simp [hpm1C_ne]
      ring
    have h1α_le : ‖1 + α_p / pm1C‖ ≤ 5 := by
      have htri := norm_add_le (1 : ℂ) (α_p / pm1C)
      rw [norm_one, norm_div, Complex.norm_natCast] at htri
      have hpm1_ge4 : (4 : ℝ) ≤ pm1 := by dsimp [pm1]; exact_mod_cast (by omega : 4 ≤ p - 1)
      have hdiv : ‖α_p‖ / pm1 ≤ 13 / 4 :=
        (div_le_div_of_nonneg_right hα_le hpm1_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpm1_ge4)
      linarith
    have hnum_err : ‖oneSitePrimeFactor logR ins p s t u v * D_p - N_p‖ ≤
        (250 * ((k : ℝ) + 2) ^ 2) / pm1 ^ 2 := by
      rw [halg_rem]
      have ht1 : ‖(1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C))‖ ≤
          (10 * (k : ℝ) ^ 2) / pm1 ^ 2 := by
        rw [norm_mul]
        calc ‖1 + α_p / pm1C‖ * ‖D_p - (1 + β_p / pm1C)‖
            ≤ 5 * (2 * ((k : ℝ) / pm1) ^ 2) :=
              mul_le_mul h1α_le hDp_lin (norm_nonneg _) (by norm_num)
          _ = (10 * (k : ℝ) ^ 2) / pm1 ^ 2 := by ring
      have ht2 : ‖ε_p * D_p‖ ≤ 24 / pm1 ^ 2 := by
        rw [norm_mul]
        calc ‖ε_p‖ * ‖D_p‖ ≤ (12 / pm1 ^ 2) * 2 :=
              mul_le_mul hε_le hDp_le2 (norm_nonneg _) (by positivity)
          _ = 24 / pm1 ^ 2 := by ring
      have ht3 : ‖(α_p * β_p) / pm1C ^ 2‖ ≤ (13 * (k : ℝ)) / pm1 ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hα_le hβ_le (norm_nonneg _) (by norm_num)) (sq_nonneg pm1)
      have ht4 : ‖N_p - (1 + γ_p / pm1C)‖ ≤ (2 * ((k : ℝ) + 1) ^ 2) / pm1 ^ 2 := by
        refine hNp_lin.trans_eq ?_
        push_cast; ring
      have htri_all :
          ‖(1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C)) + ε_p * D_p +
              (α_p * β_p) / pm1C ^ 2 - (N_p - (1 + γ_p / pm1C))‖ ≤
            ‖(1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C))‖ + ‖ε_p * D_p‖ +
              ‖(α_p * β_p) / pm1C ^ 2‖ + ‖N_p - (1 + γ_p / pm1C)‖ := by
        have h_a := norm_sub_le
          ((1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C)) + ε_p * D_p + (α_p * β_p) / pm1C ^ 2)
          (N_p - (1 + γ_p / pm1C))
        have h_b := norm_add_le
          ((1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C)) + ε_p * D_p)
          ((α_p * β_p) / pm1C ^ 2)
        have h_c := norm_add_le
          ((1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C))) (ε_p * D_p)
        linarith
      calc ‖(1 + α_p / pm1C) * (D_p - (1 + β_p / pm1C)) + ε_p * D_p +
              (α_p * β_p) / pm1C ^ 2 - (N_p - (1 + γ_p / pm1C))‖
          ≤ (10 * (k : ℝ) ^ 2) / pm1 ^ 2 + 24 / pm1 ^ 2 +
              (13 * (k : ℝ)) / pm1 ^ 2 + (2 * ((k : ℝ) + 1) ^ 2) / pm1 ^ 2 := by
            linarith [htri_all, ht1, ht2, ht3, ht4]
        _ = (12 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 26) / pm1 ^ 2 := by ring
        _ ≤ (250 * ((k : ℝ) + 2) ^ 2) / pm1 ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg pm1)
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hη_eq, norm_div]
    have hpm1_sq : ((p : ℝ) / 2) ^ 2 ≤ pm1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpm1_ge 2
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    calc ‖oneSitePrimeFactor logR ins p s t u v * D_p - N_p‖ / ‖N_p‖
        ≤ ((250 * ((k : ℝ) + 2) ^ 2) / pm1 ^ 2) / (1 / 2) :=
          (div_le_div_of_nonneg_right hnum_err (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hNp_ge)
      _ ≤ ((250 * ((k : ℝ) + 2) ^ 2) / ((p : ℝ) / 2) ^ 2) / (1 / 2) := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpm1_sq
      _ = (2000 * ((k : ℝ) + 2) ^ 2) / (p : ℝ) ^ 2 := by ring
  have hQ_prod :
      (∏ p ∈ primeUniverse W N, Qp p) =
        (∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
          (∏ r : Fin k, totientEulerProd W N logR (den_w r)) := by
    dsimp [Qp]
    rw [Finset.prod_div_distrib, Finset.prod_comm,
      Finset.prod_comm (s := primeUniverse W N) (t := (Finset.univ : Finset (Fin k)))]
    rfl
  have hden_tot_ne : (∏ r : Fin k, totientEulerProd W N logR (den_w r)) ≠ 0 := by
    have hcomm : (∏ r : Fin k, totientEulerProd W N logR (den_w r)) =
        ∏ p ∈ primeUniverse W N, ∏ r : Fin k, zp p (den_w r) := by
      unfold totientEulerProd
      exact Finset.prod_comm
    rw [hcomm]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).2.1)
  refine ⟨hden_tot_ne, ?_⟩
  have hsum_rp_le : (∑ p ∈ primeUniverse W N, r_p p) ≤
      (2000 * ((k : ℝ) + 2) ^ 2) / (w₀ : ℝ) := by
    dsimp [r_p]
    have hrw : (∑ p ∈ primeUniverse W N, (2000 * ((k : ℝ) + 2) ^ 2) / (p : ℝ) ^ 2) =
        (2000 * ((k : ℝ) + 2) ^ 2) * ∑ p ∈ primeUniverse W N, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hrw]
    have hm := mul_le_mul_of_nonneg_left
      (sum_primeUniverse_inv_sq_le (N := N) hw₀_ge1 hW_wheel)
      (by positivity : 0 ≤ 2000 * ((k : ℝ) + 2) ^ 2)
    linarith [show (2000 * ((k : ℝ) + 2) ^ 2) * (1 / (w₀ : ℝ)) =
      (2000 * ((k : ℝ) + 2) ^ 2) / (w₀ : ℝ) by ring]
  have hsum_rp_half : (∑ p ∈ primeUniverse W N, r_p p) ≤ 1 / 2 := by
    refine hsum_rp_le.trans ?_
    have hw_cast : (4000 : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast hw₀_ge1
    rw [div_le_iff₀ hw_pos]
    linarith
  have hprod_eta := norm_prod_one_add_sub_one_le (primeUniverse W N) η r_p
    (fun p hp => (hprime p hp).2.2.2) (fun _ _ => by dsimp [r_p]; positivity) hsum_rp_half
  have hfac : oneSitePrimeProd W N logR ins s t u v =
      (∏ p ∈ primeUniverse W N, Qp p) * (∏ p ∈ primeUniverse W N, (1 + η p)) := by
    unfold oneSitePrimeProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hne := (hprime p hp).2.2.1
    dsimp [η]; field_simp [hne]; ring
  rw [hfac, hQ_prod]
  set Q_tot : ℂ := (∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
    (∏ r : Fin k, totientEulerProd W N logR (den_w r))
  have hsub : Q_tot * (∏ p ∈ primeUniverse W N, (1 + η p)) - Q_tot =
      Q_tot * ((∏ p ∈ primeUniverse W N, (1 + η p)) - 1) := by ring
  rw [hsub, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q_tot)
  calc ‖(∏ p ∈ primeUniverse W N, (1 + η p)) - 1‖
      ≤ 2 * ∑ p ∈ primeUniverse W N, r_p p := hprod_eta
    _ ≤ 2 * ((2000 * ((k : ℝ) + 2) ^ 2) / (w₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_rp_le (by norm_num)
    _ = (4000 * ((k : ℝ) + 2) ^ 2) / (w₀ : ℝ) := by ring

lemma exp_neg_nat_le_four_div_sq {J : ℕ} (hJ1 : 1 ≤ J) :
    Real.exp (-(J : ℝ)) ≤ 4 / (J : ℝ) ^ 2 := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hhalf : (J : ℝ) / 2 ≤ Real.exp ((J : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((J : ℝ) / 2)]
  have hsq : ((J : ℝ) / 2) ^ 2 ≤ Real.exp (J : ℝ) := by
    calc ((J : ℝ) / 2) ^ 2 ≤ (Real.exp ((J : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhalf 2
      _ = Real.exp ((J : ℝ) / 2) * Real.exp ((J : ℝ) / 2) := sq _
      _ = Real.exp (J : ℝ) := by rw [← Real.exp_add]; ring_nf
  rw [Real.exp_neg]
  have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((J : ℝ) / 2) ^ 2) hsq
  have hinv : (((J : ℝ) / 2) ^ 2)⁻¹ = 4 / (J : ℝ) ^ 2 := by field_simp; ring
  rw [one_div, one_div] at h1
  exact h1.trans_eq hinv

lemma two_mul_add_ten_mul_exp_neg_le {J : ℕ} (hJ1 : 1 ≤ J) :
    (2 * (J : ℝ) + 10) * Real.exp (-(J : ℝ)) ≤ 48 / (J : ℝ) := by
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := lt_of_lt_of_le zero_lt_one hJ_ge1
  calc (2 * (J : ℝ) + 10) * Real.exp (-(J : ℝ))
      ≤ (12 * (J : ℝ)) * (4 / (J : ℝ) ^ 2) :=
        mul_le_mul (by linarith) (exp_neg_nat_le_four_div_sq hJ1)
          (Real.exp_nonneg _) (by positivity)
    _ = 48 / (J : ℝ) := by field_simp [hJ_pos.ne']; ring

lemma cpow_add_neg_div_logR {p : ℕ} (hp1 : 1 ≤ p) {logR : ℝ} (hlogR : 0 < logR)
    (a b : ℂ) :
    (p : ℂ) ^ (-(a + b) / (logR : ℂ)) =
      ((p : ℂ) ^ (-a / (logR : ℂ))) * ((p : ℂ) ^ (-b / (logR : ℂ))) := by
  rw [← exp_neg_log_div_mul_eq_cpow hp1 hlogR (a + b),
    ← exp_neg_log_div_mul_eq_cpow hp1 hlogR a,
    ← exp_neg_log_div_mul_eq_cpow hp1 hlogR b, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma totientRatio_div_uW_approx {k W ω_max N J : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (hJ1 : 1 ≤ J)
    {logR M_w : ℝ} (hMw : 2 ≤ M_w) (hlogR : M_w ≤ logR)
    (hNJ : Real.exp ((J : ℝ) * logR) ≤ (N : ℝ))
    (huW : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    (num_w : Fin (k + 1) → ℂ) (den_w : Fin k → ℂ)
    (hnum : ∀ r : Fin (k + 1), 1 ≤ (num_w r).re ∧ ‖num_w r‖ ≤ M_w)
    (hden : ∀ r : Fin k, 1 ≤ (den_w r).re ∧ ‖den_w r‖ ≤ M_w)
    {δ_Z : ℝ}
    (hδ_def : ((2 * (J : ℝ) + 10) * Real.exp (-(J : ℝ)) +
        ((4 + 4 * (J : ℝ) * M_w) * (totientLogErrConst ω_max 0 + 2)) /
          (((W.totient : ℝ) / (W : ℝ)) * logR)) ≤ δ_Z)
    (hδ_small : δ_Z ≤ 1 / (2 * M_w)) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    ‖(((∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
        (∏ r : Fin k, totientEulerProd W N logR (den_w r))) / (u_W : ℂ)) -
      ((∏ r : Fin (k + 1), (1 / num_w r)) / (∏ r : Fin k, (1 / den_w r)))‖ ≤
      (2 * ((k : ℝ) + 1) * (16 * M_w) ^ (2 * k + 1)) * δ_Z ∧
    ‖(((∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
        (∏ r : Fin k, totientEulerProd W N logR (den_w r))) / (u_W : ℂ))‖ ≤
      (4 * M_w) ^ (k + 1) := by
  classical
  intro u_W
  have hlogR2 : 2 ≤ logR := le_trans hMw hlogR
  have hC_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have huW_ge1 : 1 ≤ u_W := by dsimp [u_W]; linarith
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have huWC_ne : (u_W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huW_pos.ne'
  have hMw_pos : 0 < M_w := by linarith
  have hδ_nn : 0 ≤ δ_Z := le_trans (by positivity) hδ_def
  let zZ : ℂ → ℂ := fun w => totientEulerProd W N logR w / (u_W : ℂ)
  have hzZ_bd : ∀ {w : ℂ}, 1 ≤ w.re → ‖zZ w‖ ≤ 8 := by
    intro w hw
    dsimp [zZ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le, div_le_iff₀ huW_pos]
    exact norm_totientEulerProd_le hW1 hω (by linarith) N (by linarith) hw
  have hz_inf_bd : ∀ {w : ℂ}, 1 ≤ w.re → ‖(1 : ℂ) / w‖ ≤ 8 := by
    intro w hw
    have hw1 : 1 ≤ ‖w‖ := (norm_re_ge_lower zero_lt_one hw).1
    rw [norm_div, norm_one]
    calc (1 : ℝ) / ‖w‖ ≤ 1 / 1 := one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hw1
      _ ≤ 8 := by norm_num
  have hz_err : ∀ {w : ℂ}, 1 ≤ w.re → ‖w‖ ≤ M_w → ‖zZ w - 1 / w‖ ≤ δ_Z := by
    intro w hw hwn
    have h1 := totientEulerProd_div_uW_approx hW1 hω hlogR2 hJ1 hNJ huW hw (hwn.trans hlogR)
    refine h1.trans (le_trans ?_ hδ_def)
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ huW_pos.le)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have hz_lo : ∀ {w : ℂ}, 1 ≤ w.re → ‖w‖ ≤ M_w →
      1 / (2 * M_w) ≤ ‖zZ w‖ ∧ 1 / (2 * M_w) ≤ ‖(1 : ℂ) / w‖ := by
    intro w hw hwn
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one (norm_re_ge_lower zero_lt_one hw).1
    have hinf_ge : 1 / M_w ≤ ‖(1 : ℂ) / w‖ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hw_pos hwn
    have hinf_ge2 : 1 / (2 * M_w) ≤ ‖(1 : ℂ) / w‖ :=
      le_trans (one_div_le_one_div_of_le hMw_pos (by linarith)) hinf_ge
    have herr := hz_err hw hwn
    have hhalf_eq : 1 / M_w - 1 / (2 * M_w) = 1 / (2 * M_w) := by field_simp [hMw_pos.ne']; ring
    have hzZ_ge : 1 / (2 * M_w) ≤ ‖zZ w‖ := by
      have h : ‖(1 : ℂ) / w‖ ≤ ‖zZ w‖ + ‖zZ w - 1 / w‖ := by
        have h' := norm_add_le (zZ w) (1 / w - zZ w)
        rw [add_sub_cancel, norm_sub_rev] at h'
        exact h'
      linarith
    exact ⟨hzZ_ge, hinf_ge2⟩
  set NZ : ℂ := ∏ r : Fin (k + 1), zZ (num_w r)
  set Ninf : ℂ := ∏ r : Fin (k + 1), (1 / num_w r)
  set DZ : ℂ := ∏ r : Fin k, zZ (den_w r)
  set Dinf : ℂ := ∏ r : Fin k, (1 / den_w r)
  have hNZ_sub : ‖NZ - Ninf‖ ≤ (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (k + 1) * δ_Z := by
    have h := norm_finset_prod_sub_le (Finset.univ : Finset (Fin (k + 1)))
      (fun r => zZ (num_w r)) (fun r => 1 / num_w r) (by norm_num) hδ_nn
      (fun r _ => hzZ_bd (hnum r).1) (fun r _ => hz_inf_bd (hnum r).1)
      (fun r _ => hz_err (hnum r).1 (hnum r).2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hDZ_sub : ‖DZ - Dinf‖ ≤ (k : ℝ) * (8 : ℝ) ^ k * δ_Z := by
    have h := norm_finset_prod_sub_le (Finset.univ : Finset (Fin k))
      (fun r => zZ (den_w r)) (fun r => 1 / den_w r) (by norm_num) hδ_nn
      (fun r _ => hzZ_bd (hden r).1) (fun r _ => hz_inf_bd (hden r).1)
      (fun r _ => hz_err (hden r).1 (hden r).2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hDZ_ge : (1 / (2 * M_w)) ^ k ≤ ‖DZ‖ := by
    rw [norm_finset_prod_complex]
    have hconst : (∏ _r : Fin k, (1 / (2 * M_w))) = (1 / (2 * M_w)) ^ k := by simp
    rw [← hconst]
    exact prod_le_prod_finset Finset.univ (fun _ _ => by positivity)
      (fun r _ => (hz_lo (hden r).1 (hden r).2).1)
  have hDinf_ge : (1 / (2 * M_w)) ^ k ≤ ‖Dinf‖ := by
    rw [norm_finset_prod_complex]
    have hconst : (∏ _r : Fin k, (1 / (2 * M_w))) = (1 / (2 * M_w)) ^ k := by simp
    rw [← hconst]
    exact prod_le_prod_finset Finset.univ (fun _ _ => by positivity)
      (fun r _ => (hz_lo (hden r).1 (hden r).2).2)
  have hDZ_pos : 0 < ‖DZ‖ := lt_of_lt_of_le (by positivity) hDZ_ge
  have hDinf_pos : 0 < ‖Dinf‖ := lt_of_lt_of_le (by positivity) hDinf_ge
  have hDZ_ne : DZ ≠ 0 := norm_ne_zero_iff.mp hDZ_pos.ne'
  have hDinf_ne : Dinf ≠ 0 := norm_ne_zero_iff.mp hDinf_pos.ne'
  have hNinf_le1 : ‖Ninf‖ ≤ 1 := by
    rw [norm_finset_prod_complex]
    have hconst : (∏ _r : Fin (k + 1), (1 : ℝ)) = 1 := by simp
    rw [← hconst]
    refine prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun r _ => ?_)
    have hw1 : 1 ≤ ‖num_w r‖ := (norm_re_ge_lower zero_lt_one (hnum r).1).1
    rw [norm_div, norm_one]
    exact (one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hw1).trans_eq (div_one 1)
  have hDinf_le8 : ‖Dinf‖ ≤ (8 : ℝ) ^ k := by
    rw [norm_finset_prod_complex]
    have hconst : (∏ _r : Fin k, (8 : ℝ)) = (8 : ℝ) ^ k := by simp
    rw [← hconst]
    exact prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _)
      (fun r _ => hz_inf_bd (hden r).1)
  have hquot_eq :
      (((∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
          (∏ r : Fin k, totientEulerProd W N logR (den_w r))) / (u_W : ℂ)) =
        NZ / DZ := by
    dsimp only [NZ, DZ, zZ]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (u_W : ℂ) ^ (k + 1) = (u_W : ℂ) ^ k * (u_W : ℂ) := pow_succ _ _
    have hpk_ne : (u_W : ℂ) ^ k ≠ 0 := pow_ne_zero k huWC_ne
    have hpk1_ne : (u_W : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) huWC_ne
    have hden_prod_ne : (∏ r : Fin k, totientEulerProd W N logR (den_w r)) ≠ 0 := by
      intro h0
      have : DZ = 0 := by
        dsimp [DZ, zZ]; rw [Finset.prod_div_distrib, h0, zero_div]
      exact hDZ_ne this
    field_simp [huWC_ne, hpk_ne, hpk1_ne, hden_prod_ne]
    rw [hpow]; ring
  rw [hquot_eq]
  have herr_bound :
      ‖NZ / DZ - Ninf / Dinf‖ ≤ (2 * ((k : ℝ) + 1) * (16 * M_w) ^ (2 * k + 1)) * δ_Z := by
    have hfrac : NZ / DZ - Ninf / Dinf =
        ((NZ - Ninf) * Dinf + Ninf * (Dinf - DZ)) / (DZ * Dinf) := by
      field_simp [hDZ_ne, hDinf_ne]; ring
    rw [hfrac, norm_div, norm_mul]
    have hnum_b : ‖(NZ - Ninf) * Dinf + Ninf * (Dinf - DZ)‖ ≤
        (2 * ((k : ℝ) + 1) * (8 : ℝ) ^ (2 * k + 1)) * δ_Z := by
      have ht1 : ‖(NZ - Ninf) * Dinf‖ ≤ (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z := by
        rw [norm_mul]
        calc ‖NZ - Ninf‖ * ‖Dinf‖
            ≤ ((((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (k + 1) * δ_Z) * (8 : ℝ) ^ k :=
              mul_le_mul hNZ_sub hDinf_le8 (norm_nonneg _) (by positivity)
          _ = (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z := by
              have h8p : (8 : ℝ) ^ (k + 1) * (8 : ℝ) ^ k = (8 : ℝ) ^ (2 * k + 1) := by
                rw [← pow_add]; congr 1; omega
              calc ((((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (k + 1) * δ_Z) * (8 : ℝ) ^ k
                  = (((k + 1 : ℕ) : ℝ)) * ((8 : ℝ) ^ (k + 1) * (8 : ℝ) ^ k) * δ_Z := by ring
                _ = (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z := by rw [h8p]
      have ht2 : ‖Ninf * (Dinf - DZ)‖ ≤ (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z := by
        rw [norm_mul, norm_sub_rev]
        have hpow_le : (8 : ℝ) ^ k ≤ (8 : ℝ) ^ (2 * k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hk_le : (k : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) := by push_cast; linarith
        calc ‖Ninf‖ * ‖DZ - Dinf‖
            ≤ 1 * ((k : ℝ) * (8 : ℝ) ^ k * δ_Z) :=
              mul_le_mul hNinf_le1 hDZ_sub (norm_nonneg _) zero_le_one
          _ ≤ (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z := by
              have hm1 := mul_le_mul hk_le hpow_le (by positivity) (by positivity)
              have hm2 := mul_le_mul_of_nonneg_right hm1 hδ_nn
              linarith
      calc ‖(NZ - Ninf) * Dinf + Ninf * (Dinf - DZ)‖
          ≤ ‖(NZ - Ninf) * Dinf‖ + ‖Ninf * (Dinf - DZ)‖ := norm_add_le _ _
        _ ≤ (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z +
              (((k + 1 : ℕ) : ℝ)) * (8 : ℝ) ^ (2 * k + 1) * δ_Z := add_le_add ht1 ht2
        _ = (2 * ((k : ℝ) + 1) * (8 : ℝ) ^ (2 * k + 1)) * δ_Z := by push_cast; ring
    have hden_b : (1 / (2 * M_w)) ^ (2 * k) ≤ ‖DZ‖ * ‖Dinf‖ := by
      have : (1 / (2 * M_w)) ^ (2 * k) = (1 / (2 * M_w)) ^ k * (1 / (2 * M_w)) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      exact mul_le_mul hDZ_ge hDinf_ge (by positivity) hDZ_pos.le
    calc ‖(NZ - Ninf) * Dinf + Ninf * (Dinf - DZ)‖ / (‖DZ‖ * ‖Dinf‖)
        ≤ ((2 * ((k : ℝ) + 1) * (8 : ℝ) ^ (2 * k + 1)) * δ_Z) / ((1 / (2 * M_w)) ^ (2 * k)) :=
          (div_le_div_of_nonneg_right hnum_b (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_b)
      _ = (2 * ((k : ℝ) + 1) * (8 : ℝ) ^ (2 * k + 1) * (2 * M_w) ^ (2 * k)) * δ_Z := by
          rw [one_div_pow]
          field_simp [(pow_pos (by positivity : 0 < 2 * M_w) (2 * k)).ne']
      _ ≤ (2 * ((k : ℝ) + 1) * (16 * M_w) ^ (2 * k + 1)) * δ_Z := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_nn
          rw [mul_assoc (2 * ((k : ℝ) + 1))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * ((k : ℝ) + 1))
          have h2M_le : (2 * M_w) ^ (2 * k) ≤ (2 * M_w) ^ (2 * k + 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
          calc (8 : ℝ) ^ (2 * k + 1) * (2 * M_w) ^ (2 * k)
              ≤ (8 : ℝ) ^ (2 * k + 1) * (2 * M_w) ^ (2 * k + 1) :=
                mul_le_mul_of_nonneg_left h2M_le (by positivity)
            _ = (16 * M_w) ^ (2 * k + 1) := by rw [← mul_pow]; ring_nf
  refine ⟨herr_bound, ?_⟩
  have hNZ_le2 : ‖NZ‖ ≤ (2 : ℝ) ^ (k + 1) := by
    rw [norm_finset_prod_complex]
    have hconst : (∏ _r : Fin (k + 1), (2 : ℝ)) = (2 : ℝ) ^ (k + 1) := by simp
    rw [← hconst]
    refine prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun r _ => ?_)
    have herr := hz_err (hnum r).1 (hnum r).2
    have hw1 : 1 ≤ ‖num_w r‖ := (norm_re_ge_lower zero_lt_one (hnum r).1).1
    have hinf1 : ‖(1 : ℂ) / num_w r‖ ≤ 1 := by
      rw [norm_div, norm_one]; exact (one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hw1).trans_eq (div_one 1)
    have htri : ‖zZ (num_w r)‖ ≤ ‖(1 : ℂ) / num_w r‖ + ‖zZ (num_w r) - 1 / num_w r‖ := by
      simpa using norm_add_le ((1 : ℂ) / num_w r) (zZ (num_w r) - 1 / num_w r)
    have hδ_one : δ_Z ≤ 1 := hδ_small.trans
      ((one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ 2 * M_w)).trans_eq (div_one 1))
    linarith
  rw [norm_div]
  calc ‖NZ‖ / ‖DZ‖
      ≤ (2 : ℝ) ^ (k + 1) / ((1 / (2 * M_w)) ^ k) :=
        (div_le_div_of_nonneg_right hNZ_le2 hDZ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hDZ_ge)
    _ = (2 : ℝ) ^ (k + 1) * (2 * M_w) ^ k := by
        rw [one_div_pow]
        field_simp [(pow_pos (by positivity : 0 < 2 * M_w) k).ne']
    _ ≤ (2 : ℝ) ^ (k + 1) * (2 * M_w) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) (by positivity)
    _ = (4 * M_w) ^ (k + 1) := by rw [← mul_pow]; ring_nf

/-- Combined existential threshold lemma for `oneSitePrimeProd / u_W` against its rational
limit `(∏ (1 / num_w r)) / (∏ (1 / den_w r))`, uniform across all wheel moduli `W`. -/
lemma oneSitePrimeProd_div_uW_limit_approx
    (k : ℕ) {M_w : ℝ} (hMw : 2 ≤ M_w) {δ_target : ℝ} (hδ : 0 < δ_target) :
    ∃ (w₀_min J_min : ℕ) (R_min : ℝ),
      16 ≤ w₀_min ∧ 1 ≤ J_min ∧ M_w ≤ R_min ∧
      ∀ (ω_max : ℕ),
        ∃ uW_min : ℝ,
          totientLogErrConst ω_max 0 + 1 ≤ uW_min ∧
          ∀ {W w₀ N : ℕ} {logR : ℝ},
        1 ≤ W → W.primeFactors.card ≤ ω_max →
        w₀_min ≤ w₀ → (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W) →
        R_min ≤ logR → Real.exp ((J_min : ℝ) * logR) ≤ (N : ℝ) →
        uW_min ≤ ((W.totient : ℝ) / (W : ℝ)) * logR →
        ∀ (ins : SiteInsertion) {s t u v : ℂ},
          1 ≤ s.re → 1 ≤ t.re → 1 ≤ u.re → 1 ≤ v.re →
          ∀ (num_w : Fin (k + 1) → ℂ) (den_w : Fin k → ℂ),
            (∀ r : Fin (k + 1), 1 ≤ (num_w r).re ∧ ‖num_w r‖ ≤ M_w) →
            (∀ r : Fin k, 1 ≤ (den_w r).re ∧ ‖den_w r‖ ≤ M_w) →
            (∀ p ∈ primeUniverse W N,
              ((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ))) +
                (1 - ((p : ℂ) ^ (-s / (logR : ℂ)))) * (1 - ((p : ℂ) ^ (-t / (logR : ℂ)))) *
                  siteProbePrimeWeight logR ins p u v +
                (∑ r : Fin k, (p : ℂ) ^ (-den_w r / (logR : ℂ))) =
                ∑ r : Fin (k + 1), (p : ℂ) ^ (-num_w r / (logR : ℂ))) →
            let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
            ‖oneSitePrimeProd W N logR ins s t u v / (u_W : ℂ) -
              ((∏ r : Fin (k + 1), (1 / num_w r)) / (∏ r : Fin k, (1 / den_w r)))‖ ≤
              δ_target := by
  have hMw_pos : 0 < M_w := by linarith
  let C_rat : ℝ := 2 * ((k : ℝ) + 1) * (16 * M_w) ^ (2 * k + 1)
  have hCrat_pos : 0 < C_rat := by dsimp [C_rat]; positivity
  let δ_Z : ℝ := min (1 / (2 * M_w)) ((δ_target / 2) / C_rat)
  have hδZ_pos : 0 < δ_Z := lt_min (by positivity) (by positivity)
  let C_w : ℝ := 4000 * ((k : ℝ) + 2) ^ 2 * (4 * M_w) ^ (k + 1)
  have hCw_pos : 0 < C_w := by dsimp [C_w]; positivity
  let w₀_min : ℕ := max (max 16 (4000 * (k + 2) ^ 2)) (⌈C_w / (δ_target / 2)⌉₊ + 1)
  let J_min : ℕ := ⌈48 / (δ_Z / 2)⌉₊ + 1
  have hJ_ge1 : 1 ≤ J_min := by dsimp [J_min]; omega
  refine ⟨w₀_min, J_min, M_w,
    le_trans (le_max_left 16 _) (le_max_left _ _), hJ_ge1, le_rfl, fun ω_max => ?_⟩
  have hCtot_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx (W := 1) (ω_max := ω_max) le_rfl (by simp) 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  let C_u : ℝ := (4 + 4 * (J_min : ℝ) * M_w) * (totientLogErrConst ω_max 0 + 2)
  have hCu_pos : 0 < C_u := by dsimp [C_u]; positivity
  let uW_min : ℝ := max (totientLogErrConst ω_max 0 + 1) (C_u / (δ_Z / 2))
  refine ⟨uW_min, le_max_left _ _, ?_⟩
  intro W w₀ N logR hW1 hω hw₀ hW_wheel hlogR hNJ huW ins s t u v hs ht hu hv
    num_w den_w hnum hden h_cancel u_W
  have hlogR_pos : 0 < logR := lt_of_lt_of_le hMw_pos hlogR
  have huW_ge1 : 1 ≤ u_W := by
    have := le_trans (le_max_left _ _) huW
    dsimp [u_W]; linarith
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have hw₀_4000 : 4000 * (k + 2) ^ 2 ≤ w₀ :=
    le_trans (le_trans (le_max_right 16 _) (le_max_left _ _)) hw₀
  have hJ_bound : (2 * (J_min : ℝ) + 10) * Real.exp (-(J_min : ℝ)) ≤ δ_Z / 2 := by
    refine (two_mul_add_ten_mul_exp_neg_le hJ_ge1).trans ?_
    have hJ_gt : 48 / (δ_Z / 2) ≤ (J_min : ℝ) := by
      dsimp [J_min]
      have := Nat.le_ceil (48 / (δ_Z / 2))
      push_cast; linarith
    have hJ_pos : (0 : ℝ) < (J_min : ℝ) := by exact_mod_cast hJ_ge1
    rw [div_le_iff₀ hJ_pos]
    have := (div_le_iff₀ (by positivity : 0 < δ_Z / 2)).mp hJ_gt
    linarith
  have huW_bound : C_u / u_W ≤ δ_Z / 2 := by
    have huW_gt : C_u / (δ_Z / 2) ≤ u_W := le_trans (le_max_right _ _) huW
    rw [div_le_iff₀ huW_pos]
    have := (div_le_iff₀ (by positivity : 0 < δ_Z / 2)).mp huW_gt
    linarith
  have hδ_def : (2 * (J_min : ℝ) + 10) * Real.exp (-(J_min : ℝ)) + C_u / u_W ≤ δ_Z := by
    linarith
  rcases totientRatio_div_uW_approx hW1 hω hJ_ge1 hMw hlogR hNJ
    (le_trans (le_max_left _ _) huW) num_w den_w hnum hden hδ_def (min_le_left _ _) with
    ⟨hrat_err, hrat_bd⟩
  have h1site := (oneSitePrimeProd_approx_totientRatio hw₀_4000 hW_wheel hlogR_pos ins
    hs ht hu hv num_w den_w (fun r => (hnum r).1) (fun r => (hden r).1) h_cancel).2
  set Q_tot : ℂ := (∏ r : Fin (k + 1), totientEulerProd W N logR (num_w r)) /
    (∏ r : Fin k, totientEulerProd W N logR (den_w r))
  set Q_inf : ℂ := (∏ r : Fin (k + 1), (1 / num_w r)) / (∏ r : Fin k, (1 / den_w r))
  have h1site_div :
      ‖oneSitePrimeProd W N logR ins s t u v / (u_W : ℂ) - Q_tot / (u_W : ℂ)‖ ≤
        δ_target / 2 := by
    have hsub : oneSitePrimeProd W N logR ins s t u v / (u_W : ℂ) - Q_tot / (u_W : ℂ) =
        (oneSitePrimeProd W N logR ins s t u v - Q_tot) / (u_W : ℂ) := by ring
    rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
    have hdiv1 := div_le_div_of_nonneg_right h1site huW_pos.le
    have hrw : ((4000 * ((k : ℝ) + 2) ^ 2 / (w₀ : ℝ)) * ‖Q_tot‖) / u_W =
        (4000 * ((k : ℝ) + 2) ^ 2 / (w₀ : ℝ)) * ‖Q_tot / (u_W : ℂ)‖ := by
      conv_rhs => rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
      ring
    rw [hrw] at hdiv1
    have hle_Cw : (4000 * ((k : ℝ) + 2) ^ 2 / (w₀ : ℝ)) * ‖Q_tot / (u_W : ℂ)‖ ≤
        C_w / (w₀ : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hrat_bd
        (by positivity : 0 ≤ 4000 * ((k : ℝ) + 2) ^ 2 / (w₀ : ℝ))
      linarith [show (4000 * ((k : ℝ) + 2) ^ 2 / (w₀ : ℝ)) * (4 * M_w) ^ (k + 1) =
        C_w / (w₀ : ℝ) by dsimp [C_w]; ring]
    have hw_gt : C_w / (δ_target / 2) ≤ (w₀ : ℝ) := by
      have hceil : ⌈C_w / (δ_target / 2)⌉₊ + 1 ≤ w₀ :=
        le_trans (le_max_right _ _) hw₀
      have h1 := Nat.le_ceil (C_w / (δ_target / 2))
      have h2 : (⌈C_w / (δ_target / 2)⌉₊ : ℝ) + 1 ≤ (w₀ : ℝ) := by exact_mod_cast hceil
      linarith
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := lt_of_lt_of_le (by positivity) hw_gt
    have hCw_div : C_w / (w₀ : ℝ) ≤ δ_target / 2 := by
      rw [div_le_iff₀ hw_pos]
      have := (div_le_iff₀ (by positivity : 0 < δ_target / 2)).mp hw_gt
      linarith
    exact (hdiv1.trans hle_Cw).trans hCw_div
  have hrat_half : ‖Q_tot / (u_W : ℂ) - Q_inf‖ ≤ δ_target / 2 := by
    refine hrat_err.trans ?_
    have hle : δ_Z ≤ (δ_target / 2) / C_rat := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left hle hCrat_pos.le
    have hid : C_rat * ((δ_target / 2) / C_rat) = δ_target / 2 := by
      field_simp [hCrat_pos.ne']
    dsimp [C_rat] at hm hid
    linarith
  have htri : ‖oneSitePrimeProd W N logR ins s t u v / (u_W : ℂ) - Q_inf‖ ≤
      ‖oneSitePrimeProd W N logR ins s t u v / (u_W : ℂ) - Q_tot / (u_W : ℂ)‖ +
        ‖Q_tot / (u_W : ℂ) - Q_inf‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub
      (oneSitePrimeProd W N logR ins s t u v / (u_W : ℂ)) (Q_tot / (u_W : ℂ)) Q_inf
  linarith

lemma tail_cutoff_bound {M_tail ε₁ : ℝ} (hM : 0 < M_tail) (hε : 0 < ε₁) :
    1 ≤ 1 + M_tail / ε₁ ∧
      M_tail / (1 + (1 + M_tail / ε₁) ^ 2) ≤ ε₁ := by
  have hq : 0 < M_tail / ε₁ := div_pos hM hε
  refine ⟨by linarith, ?_⟩
  set T : ℝ := 1 + M_tail / ε₁
  have hT_ge1 : 1 ≤ T := by dsimp [T]; linarith
  have hq_le : M_tail / ε₁ ≤ T := by dsimp [T]; linarith
  have hsq : T ≤ 1 + T ^ 2 := by nlinarith
  have hT_gt : M_tail / ε₁ ≤ 1 + T ^ 2 := le_trans hq_le hsq
  have hpos : 0 < 1 + T ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have := (div_le_iff₀ hε).mp hT_gt
  linarith

noncomputable def c1SiteBound (B_freq : ℝ) : ℝ :=
  (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * (1 + B_freq) ^ 192

lemma c1SiteBound_pos {B_freq : ℝ} (hB : 0 ≤ B_freq) : 0 < c1SiteBound B_freq := by
  unfold c1SiteBound; positivity

lemma oneSitePrimeProd_div_uW_le_c1SiteBound {W ω_max w₀ : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (hw₀ : 16 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR B_freq : ℝ} (hlogR2 : 2 ≤ logR) (_hB0 : 0 ≤ B_freq) (N : ℕ)
    (huW0 : totientLogErrConst ω_max 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    (huW_pos : 0 < ((W.totient : ℝ) / (W : ℝ)) * logR)
    (ins : SiteInsertion) {s t u v : ℂ}
    (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) (hu : 1 ≤ u.re) (hv : 1 ≤ v.re) (hsn : ‖s‖ ≤ B_freq) :
    ‖oneSitePrimeProd W N logR ins s t u v‖ / (((W.totient : ℝ) / (W : ℝ)) * logR) ≤
      c1SiteBound B_freq := by
  rw [div_le_iff₀ huW_pos]
  refine (norm_oneSitePrimeProd_le hW1 hω hw₀ hW_wheel hlogR2 N huW0 ins hs ht hu hv).trans ?_
  unfold c1SiteBound
  have hpow : (1 + ‖s‖) ^ 192 ≤ (1 + B_freq) ^ 192 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 192
  have hm := mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * (((W.totient : ℝ) / (W : ℝ)) * logR))
  linarith [show (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * (((W.totient : ℝ) / (W : ℝ)) * logR) *
      (1 + B_freq) ^ 192 =
    ((8 * Real.exp 1100 * (5 : ℝ) ^ 192) * (1 + B_freq) ^ 192) *
      (((W.totient : ℝ) / (W : ℝ)) * logR) by ring]


lemma norm_double_integral_sub_of_measurable_le
    (f g : ℝ → ℝ → ℂ)
    (hf_meas : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hg_meas : Measurable (fun p : ℝ × ℝ => g p.1 p.2))
    {Mf Mg M_tail T₁ δ_box : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hMtail : 0 ≤ M_tail) (hT1 : 1 ≤ T₁) (hδ : 0 ≤ δ_box)
    (hf_bd : ∀ ξ₁ ξ₂ : ℝ, ‖f ξ₁ ξ₂‖ ≤ Mf / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2))
    (hg_bd : ∀ ξ₁ ξ₂ : ℝ, ‖g ξ₁ ξ₂‖ ≤ Mg / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2))
    (hbox : ∀ ξ₁ ξ₂ : ℝ, |ξ₁| ≤ T₁ → |ξ₂| ≤ T₁ → ‖f ξ₁ ξ₂ - g ξ₁ ξ₂‖ ≤ δ_box)
    (htail : ∀ ξ₁ ξ₂ : ℝ, ‖f ξ₁ ξ₂ - g ξ₁ ξ₂‖ ≤ M_tail / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2)) :
    ((∫ p : ℝ × ℝ, g p.1 p.2 ∂(volume.prod volume)) = ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂) ∧
    ‖(∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f ξ₁ ξ₂) - (∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂)‖ ≤
      Real.pi ^ 2 * (δ_box * (1 + T₁ ^ 2) ^ 2 + M_tail / (1 + T₁ ^ 2)) := by
  let dom2_c : ℝ × ℝ → ℝ := fun p => (1 / (1 + p.1 ^ 2)) * (1 / (1 + p.2 ^ 2))
  have hdom2_c_int : Integrable dom2_c (volume.prod volume) :=
    integrable_inv_one_add_sq.1.mul_prod integrable_inv_one_add_sq.1
  have hf_prod_int : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hmeas_u : Measurable (Function.uncurry f) := hf_meas
    refine (hdom2_c_int.const_mul Mf).mono' hmeas_u.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1 : 1 + p.1 ^ 2 ≤ (1 + p.1 ^ 2) ^ 2 := by nlinarith [sq_nonneg p.1]
    have h2 : 1 + p.2 ^ 2 ≤ (1 + p.2 ^ 2) ^ 2 := by nlinarith [sq_nonneg p.2]
    have h12 : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2) ^ 2 * (1 + p.2 ^ 2) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    refine (hf_bd p.1 p.2).trans ?_
    have hrw : Mf * dom2_c p = Mf / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) := by
      dsimp [dom2_c]; field_simp
    rw [hrw]
    exact div_le_div_of_nonneg_left hMf (by positivity) h12
  have hg_prod_int : Integrable (Function.uncurry g) (volume.prod volume) := by
    have hmeas_u : Measurable (Function.uncurry g) := hg_meas
    refine (hdom2_c_int.const_mul Mg).mono' hmeas_u.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1 : 1 + p.1 ^ 2 ≤ (1 + p.1 ^ 2) ^ 2 := by nlinarith [sq_nonneg p.1]
    have h2 : 1 + p.2 ^ 2 ≤ (1 + p.2 ^ 2) ^ 2 := by nlinarith [sq_nonneg p.2]
    have h12 : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2) ^ 2 * (1 + p.2 ^ 2) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    refine (hg_bd p.1 p.2).trans ?_
    have hrw : Mg * dom2_c p = Mg / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) := by
      dsimp [dom2_c]; field_simp
    rw [hrw]
    exact div_le_div_of_nonneg_left hMg (by positivity) h12
  have hf_in_int : ∀ ξ₁ : ℝ, Integrable (f ξ₁) := by
    intro ξ₁
    have hslice : f ξ₁ = (fun p : ℝ × ℝ => f p.1 p.2) ∘ (fun ξ₂ : ℝ => (ξ₁, ξ₂)) := rfl
    have hm : Measurable (f ξ₁) := by
      rw [hslice]
      exact hf_meas.comp (measurable_const.prodMk measurable_id)
    refine (integrable_inv_one_add_sq.1.const_mul Mf).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ξ₂ => ?_)
    have h1 : (1 : ℝ) ≤ (1 + ξ₁ ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg ξ₁])
    have h2 : 1 + ξ₂ ^ 2 ≤ (1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2 := by
      have : 1 + ξ₂ ^ 2 ≤ (1 + ξ₂ ^ 2) ^ 2 := by nlinarith [sq_nonneg ξ₂]
      nlinarith
    have hrw : Mf * (1 / (1 + ξ₂ ^ 2)) = Mf / (1 + ξ₂ ^ 2) := mul_one_div Mf _
    rw [hrw]
    exact (hf_bd ξ₁ ξ₂).trans (div_le_div_of_nonneg_left hMf (by positivity) h2)
  have hg_in_int : ∀ ξ₁ : ℝ, Integrable (g ξ₁) := by
    intro ξ₁
    have hslice : g ξ₁ = (fun p : ℝ × ℝ => g p.1 p.2) ∘ (fun ξ₂ : ℝ => (ξ₁, ξ₂)) := rfl
    have hm : Measurable (g ξ₁) := by
      rw [hslice]
      exact hg_meas.comp (measurable_const.prodMk measurable_id)
    refine (integrable_inv_one_add_sq.1.const_mul Mg).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ξ₂ => ?_)
    have h1 : (1 : ℝ) ≤ (1 + ξ₁ ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg ξ₁])
    have h2 : 1 + ξ₂ ^ 2 ≤ (1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2 := by
      have : 1 + ξ₂ ^ 2 ≤ (1 + ξ₂ ^ 2) ^ 2 := by nlinarith [sq_nonneg ξ₂]
      nlinarith
    have hrw : Mg * (1 / (1 + ξ₂ ^ 2)) = Mg / (1 + ξ₂ ^ 2) := mul_one_div Mg _
    rw [hrw]
    exact (hg_bd ξ₁ ξ₂).trans (div_le_div_of_nonneg_left hMg (by positivity) h2)
  have hf_out_int : Integrable (fun ξ₁ : ℝ => ∫ ξ₂ : ℝ, f ξ₁ ξ₂) :=
    hf_prod_int.integral_prod_left
  have hg_out_int : Integrable (fun ξ₁ : ℝ => ∫ ξ₂ : ℝ, g ξ₁ ξ₂) :=
    hg_prod_int.integral_prod_left
  exact ⟨MeasureTheory.integral_prod (Function.uncurry g) hg_prod_int,
    norm_integral_sub_le_box_tail_2D hf_in_int hg_in_int hf_out_int hg_out_int
      (by linarith : 0 ≤ T₁) hδ hMtail hbox htail⟩

lemma norm_double_integral_sub_of_continuous_le
    (f g : ℝ → ℝ → ℂ)
    (hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg_cont : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    {Mf Mg T₁ δ_box : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hT1 : 1 ≤ T₁) (hδ : 0 ≤ δ_box)
    (hf_bd : ∀ ξ₁ ξ₂ : ℝ, ‖f ξ₁ ξ₂‖ ≤ Mf / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2))
    (hg_bd : ∀ ξ₁ ξ₂ : ℝ, ‖g ξ₁ ξ₂‖ ≤ Mg / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2))
    (hbox : ∀ ξ₁ ξ₂ : ℝ, |ξ₁| ≤ T₁ → |ξ₂| ≤ T₁ → ‖f ξ₁ ξ₂ - g ξ₁ ξ₂‖ ≤ δ_box) :
    ((∫ p : ℝ × ℝ, g p.1 p.2 ∂(volume.prod volume)) = ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂) ∧
    ‖(∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f ξ₁ ξ₂) - (∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂)‖ ≤
      Real.pi ^ 2 * (δ_box * (1 + T₁ ^ 2) ^ 2 + (Mf + Mg) / (1 + T₁ ^ 2)) :=
  norm_double_integral_sub_of_measurable_le f g hf_cont.measurable hg_cont.measurable
    hMf hMg (add_nonneg hMf hMg) hT1 hδ hf_bd hg_bd hbox (fun ξ₁ ξ₂ => by
      calc ‖f ξ₁ ξ₂ - g ξ₁ ξ₂‖ ≤ ‖f ξ₁ ξ₂‖ + ‖g ξ₁ ξ₂‖ := norm_sub_le _ _
        _ ≤ Mf / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) +
              Mg / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) :=
            add_le_add (hf_bd ξ₁ ξ₂) (hg_bd ξ₁ ξ₂)
        _ = (Mf + Mg) / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by ring)

lemma half_pi_cancel (a b : ℝ) :
    (1 / (2 * Real.pi)) * (Real.pi * (a + b)) = (1 / 2) * a + (1 / 2) * b := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

lemma quarter_pi_sq_cancel (a b : ℝ) :
    (1 / (2 * Real.pi)) ^ 2 * (Real.pi ^ 2 * (a + b)) = (1 / 4) * a + (1 / 4) * b := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

lemma box_half_cancel {C U : ℝ} (hC : C ≠ 0) (hU : U ≠ 0) (ε₁ : ℝ) :
    (1 / 2) * ((C * (ε₁ / (2 * C * U))) * U) = ε₁ / 4 := by
  field_simp [hC, hU]; ring

lemma box_quarter_cancel {C U : ℝ} (hC : C ≠ 0) (hU : U ≠ 0) (ε₁ : ℝ) :
    (1 / 4) * ((C * (ε₁ / (C * U))) * U) = ε₁ / 4 := by
  field_simp [hC, hU]

lemma probe2_rational_limit_alg (w1 w2 s t u v : ℂ)
    (_hst : s + t ≠ 0) (huv : u + v ≠ 0)
    (_hsu : s + u ≠ 0) (_hsv : s + v ≠ 0) (_htu : t + u ≠ 0) (_htv : t + v ≠ 0)
    (_hu : u ≠ 0) (_hv : v ≠ 0)
    (_hsuv : s + u + v ≠ 0) (_htuv : t + u + v ≠ 0)
    (_hstu : s + t + u ≠ 0) (_hstv : s + t + v ≠ 0)
    (hall1 : s + t + u + v ≠ 0) (_hall2 : (u + v) + (s + t) ≠ 0) :
    (w1 * w2) *
      (((1 / (s + t)) * ((1 / (u + v)) * ((1 / (s + u)) * ((1 / (s + v)) *
        ((1 / (t + u)) * ((1 / (t + v)) * (1 / (s + t + u + v)))))))) /
      ((1 / u) * ((1 / v) * ((1 / (s + u + v)) * ((1 / (t + u + v)) *
        ((1 / (s + t + u)) * (1 / (s + t + v)))))))) =
    ((u * w1) * (v * w2)) *
      ((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
        (1 + s * t / ((u + v) * ((u + v) + (s + t))))) := by
  have hquad : 1 + s * t / ((u + v) * ((u + v) + (s + t))) =
      ((s + u + v) * (t + u + v)) / ((u + v) * (s + t + u + v)) := by
    have h4 : (u + v) + (s + t) = s + t + u + v := by ring
    rw [h4]
    field_simp [huv, hall1]
    ring
  rw [hquad]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev, inv_inv]
  ring

set_option maxHeartbeats 800000 in
/-- Uniform bounded-frequency convergence of `siteInsertionPrimeLaplace / u_W` to
`siteInsertionLaplace`, completely uniform across all wheel moduli `W` with `ω(W) ≤ ω_max`. -/
theorem siteInsertionPrimeLaplace_div_uW_approx
    (ins : SiteInsertion) {B_freq : ℝ} (hB : 2 ≤ B_freq)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ (w₀_min J_min : ℕ) (R_min : ℝ),
      16 ≤ w₀_min ∧ 1 ≤ J_min ∧ 2 ≤ R_min ∧
      ∀ (ω_max : ℕ),
        ∃ uW_min : ℝ,
          totientLogErrConst ω_max 0 + 1 ≤ uW_min ∧
          ∀ {W w₀ N : ℕ} {logR : ℝ},
        1 ≤ W → W.primeFactors.card ≤ ω_max →
        w₀_min ≤ w₀ → (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W) →
        R_min ≤ logR → Real.exp ((J_min : ℝ) * logR) ≤ (N : ℝ) →
        uW_min ≤ ((W.totient : ℝ) / (W : ℝ)) * logR →
        ∀ {s t : ℂ},
          1 ≤ s.re → 1 ≤ t.re → ‖s‖ ≤ B_freq → ‖t‖ ≤ B_freq →
          let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
          ‖siteInsertionPrimeLaplace W N logR ins s t / (u_W : ℂ) -
            siteInsertionLaplace ins s t‖ ≤ ε₁ := by
  cases ins with
  | none =>
    rcases oneSitePrimeProd_div_uW_limit_approx 0
      (M_w := 2 * B_freq) (by linarith) hε₁ with
      ⟨w₀_min, J_min, R_min, hw₀, hJ, hR, hlim_ω⟩
    refine ⟨w₀_min, J_min, R_min, hw₀, hJ, by linarith, fun ω_max => ?_⟩
    rcases hlim_ω ω_max with ⟨uW_min, huW_m, hlim⟩
    refine ⟨uW_min, huW_m, ?_⟩
    intro W w₀ N logR hW1 hω hw₀_le hW_wheel hlogR hNJ huW s t hs ht hsn htn u_W
    have hlogR_pos : 0 < logR := by linarith
    have hnum : ∀ r : Fin 1, 1 ≤ ((fun _ : Fin 1 => s + t) r).re ∧
        ‖(fun _ : Fin 1 => s + t) r‖ ≤ 2 * B_freq := by
      intro r
      refine ⟨by simp [add_re]; linarith, ?_⟩
      exact (norm_add_le s t).trans (by linarith)
    have hden : ∀ r : Fin 0, 1 ≤ (Fin.elim0 r : ℂ).re ∧ ‖(Fin.elim0 r : ℂ)‖ ≤ 2 * B_freq :=
      fun r => Fin.elim0 r
    have hcancel : ∀ p ∈ primeUniverse W N,
        ((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ))) +
          (1 - ((p : ℂ) ^ (-s / (logR : ℂ)))) * (1 - ((p : ℂ) ^ (-t / (logR : ℂ)))) *
            siteProbePrimeWeight logR .none p 1 1 +
          (∑ r : Fin 0, (p : ℂ) ^ (-(Fin.elim0 r : ℂ) / (logR : ℂ))) =
          ∑ r : Fin 1, (p : ℂ) ^ (-((fun _ : Fin 1 => s + t) r) / (logR : ℂ)) := by
      intro p hp
      have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
      simp only [siteProbePrimeWeight, Fin.sum_univ_one, Fin.sum_univ_zero, mul_zero, add_zero]
      exact (cpow_add_neg_div_logR hp1 hlogR_pos s t).symm
    have hres := hlim hW1 hω hw₀_le hW_wheel hlogR hNJ huW .none hs ht
      (by simp) (by simp) (fun _ => s + t) Fin.elim0 hnum hden hcancel
    dsimp only [siteInsertionPrimeLaplace, siteFreqApply, siteInsertionLaplace, u_W]
    simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, div_one] using hres
  | one P =>
    let C_P : ℝ := 1 + Real.exp (P.cutoff * 1) * ∑ j ∈ P.exponents, |P.coeff j|
    have hCP_pos : 0 < C_P := by
      dsimp [C_P]
      have : 0 ≤ Real.exp (P.cutoff * 1) * ∑ j ∈ P.exponents, |P.coeff j| :=
        mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hC1_pos : 0 < c1SiteBound B_freq := c1SiteBound_pos (by linarith)
    let M_tail : ℝ := C_P * (c1SiteBound B_freq + (1 + B_freq))
    have hMtail_pos : 0 < M_tail := mul_pos hCP_pos (by linarith)
    let T₁ : ℝ := 1 + M_tail / ε₁
    have hT1_ge1 : 1 ≤ T₁ := (tail_cutoff_bound hMtail_pos hε₁).1
    have htail_small : (1 / 2) * (M_tail / (1 + T₁ ^ 2)) ≤ ε₁ / 2 := by
      have hm : M_tail / (1 + T₁ ^ 2) ≤ ε₁ := (tail_cutoff_bound hMtail_pos hε₁).2
      linarith
    let δ_box : ℝ := ε₁ / (2 * C_P * (1 + T₁ ^ 2))
    have hδ_box_pos : 0 < δ_box := by dsimp [δ_box]; positivity
    let M_w : ℝ := 2 * B_freq + 2 + T₁
    have hMw_ge2 : 2 ≤ M_w := by dsimp [M_w]; linarith
    rcases oneSitePrimeProd_div_uW_limit_approx 2 hMw_ge2 hδ_box_pos with
      ⟨w₀_min, J_min, R_min, hw₀, hJ, hR, hlim_ω⟩
    refine ⟨w₀_min, J_min, R_min, hw₀, hJ, le_trans hMw_ge2 hR, fun ω_max => ?_⟩
    rcases hlim_ω ω_max with ⟨uW_min, huW_m, hlim⟩
    refine ⟨uW_min, huW_m, ?_⟩
    intro W w₀ N logR hW1 hω hw₀_le hW_wheel hlogR hNJ huW s t hs ht hsn htn u_W
    have hlogR2 : 2 ≤ logR := le_trans (le_trans hMw_ge2 hR) hlogR
    have hlogR_pos : 0 < logR := by linarith
    have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
    have ht_pos : 0 < t.re := lt_of_lt_of_le zero_lt_one ht
    have hCtot_nn : 0 ≤ totientLogErrConst ω_max 0 := by
      have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
      simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
        add_zero, pow_zero, mul_one] at h0
      exact le_trans (abs_nonneg _) h0
    have huW_ge1 : 1 ≤ u_W := by
      have := le_trans huW_m huW; dsimp [u_W]; linarith
    have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
    let f : ℝ → ℂ := fun ξ =>
      P.laplaceWeight (vertLine ξ) *
        (oneSitePrimeProd W N logR (.one P) s t (vertLine ξ) 1 / (u_W : ℂ))
    let g : ℝ → ℂ := fun ξ =>
      P.bandLaplace (vertLine ξ) *
        ((s + t + vertLine ξ) / ((s + t) * (s + vertLine ξ) * (t + vertLine ξ)))
    have hPlw_bd : ∀ ξ : ℝ, ‖P.laplaceWeight (vertLine ξ)‖ ≤ C_P / (1 + ξ ^ 2) ^ 2 ∧
        ‖P.laplaceWeight (vertLine ξ)‖ ≤ C_P := by
      intro ξ
      have h1 := P.norm_laplaceWeight_le (σ := 1) le_rfl ξ
      have hv : (((1 : ℝ) : ℂ) + (ξ : ℂ) * I) = vertLine ξ := by simp [vertLine]
      rw [hv, show (1 : ℝ) ^ 2 + ξ ^ 2 = 1 + ξ ^ 2 by norm_num] at h1
      have hge1 : 1 ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      have hp25 : (1 + ξ ^ 2) ^ 2 ≤ (1 + ξ ^ 2) ^ 5 := pow_le_pow_right₀ hge1 (by omega)
      have hnum_le : Real.exp (P.cutoff * 1) * (∑ j ∈ P.exponents, |P.coeff j|) ≤ C_P := by
        dsimp [C_P]; linarith
      have hb2 : ‖P.laplaceWeight (vertLine ξ)‖ ≤ C_P / (1 + ξ ^ 2) ^ 2 :=
        h1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left hCP_pos.le (by positivity) hp25))
      have hp02 : (1 : ℝ) ≤ (1 + ξ ^ 2) ^ 2 := one_le_pow₀ hge1
      exact ⟨hb2, hb2.trans ((div_le_div_of_nonneg_left hCP_pos.le zero_lt_one hp02).trans_eq (div_one _))⟩
    have hPbw_bd : ∀ ξ : ℝ, ‖P.bandLaplace (vertLine ξ)‖ ≤ C_P / (1 + ξ ^ 2) ^ 2 := by
      intro ξ
      have h1 := P.norm_bandLaplace_le (σ := 1) le_rfl ξ
      have hv : (((1 : ℝ) : ℂ) + (ξ : ℂ) * I) = vertLine ξ := by simp [vertLine]
      rw [hv, show (1 : ℝ) ^ 2 + ξ ^ 2 = 1 + ξ ^ 2 by norm_num] at h1
      have hge1 : 1 ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      have hp24 : (1 + ξ ^ 2) ^ 2 ≤ (1 + ξ ^ 2) ^ 4 := pow_le_pow_right₀ hge1 (by omega)
      have hnum_le : Real.exp (P.cutoff * 1) * (∑ j ∈ P.exponents, |P.coeff j|) ≤ C_P := by
        dsimp [C_P]; linarith
      exact h1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
        (div_le_div_of_nonneg_left hCP_pos.le (by positivity) hp24))
    have hf_bd : ∀ ξ : ℝ, ‖f ξ‖ ≤ (C_P * c1SiteBound B_freq) / (1 + ξ ^ 2) ^ 2 := by
      intro ξ
      dsimp [f]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
      have hdiv : ‖oneSitePrimeProd W N logR (.one P) s t (vertLine ξ) 1‖ / u_W ≤ c1SiteBound B_freq :=
        oneSitePrimeProd_div_uW_le_c1SiteBound hW1 hω (le_trans hw₀ hw₀_le) hW_wheel
          hlogR2 (by linarith) N (by linarith) huW_pos (.one P) hs ht (by simp) (by simp) hsn
      calc ‖P.laplaceWeight (vertLine ξ)‖ *
            (‖oneSitePrimeProd W N logR (.one P) s t (vertLine ξ) 1‖ / u_W)
          ≤ (C_P / (1 + ξ ^ 2) ^ 2) * c1SiteBound B_freq :=
            mul_le_mul (hPlw_bd ξ).1 hdiv (by positivity) (by positivity)
        _ = (C_P * c1SiteBound B_freq) / (1 + ξ ^ 2) ^ 2 := by ring
    have hg_bd : ∀ ξ : ℝ, ‖g ξ‖ ≤ (C_P * (1 + B_freq)) / (1 + ξ ^ 2) ^ 2 := by
      intro ξ
      dsimp [g]
      rw [norm_mul]
      have hrat : ‖(s + t + vertLine ξ) / ((s + t) * (s + vertLine ξ) * (t + vertLine ξ))‖ ≤
          1 + B_freq := by
        have hst : 2 ≤ ‖s + t‖ := (norm_re_ge_lower (by norm_num) (by simp [add_re]; linarith)).1
        have hfac : (s + t + vertLine ξ) / ((s + t) * (s + vertLine ξ) * (t + vertLine ξ)) =
            (1 / (s + t)) * ((s + t + vertLine ξ) / ((s + vertLine ξ) * (t + vertLine ξ))) := by field_simp
        rw [hfac, norm_mul, norm_div, norm_one]
        have h1 : (1 : ℝ) / ‖s + t‖ ≤ 1 :=
          (one_div_le_one_div_of_le (by norm_num) hst).trans (by norm_num)
        have h2 := (norm_stu_factor_le hs ht (vertLine_re ξ).ge).trans (by linarith : 1 + ‖s‖ ≤ 1 + B_freq)
        nlinarith [norm_nonneg ((s + t + vertLine ξ) / ((s + vertLine ξ) * (t + vertLine ξ)))]
      calc ‖P.bandLaplace (vertLine ξ)‖ *
            ‖(s + t + vertLine ξ) / ((s + t) * (s + vertLine ξ) * (t + vertLine ξ))‖
          ≤ (C_P / (1 + ξ ^ 2) ^ 2) * (1 + B_freq) :=
            mul_le_mul (hPbw_bd ξ) hrat (norm_nonneg _) (by positivity)
        _ = (C_P * (1 + B_freq)) / (1 + ξ ^ 2) ^ 2 := by ring
    have hf_cont : Continuous f := by
      dsimp [f]
      refine (continuous_laplaceWeight_vertical P zero_lt_one).mul ?_
      exact (continuous_oneSitePrimeProd_param W N hlogR_pos (.one P)
        continuous_const continuous_const continuous_vertLine continuous_const).div_const _
    have hg_cont : Continuous g := by
      dsimp [g]
      unfold SmoothTruncProbe.bandLaplace
      refine (continuous_vertLine.mul (continuous_laplaceWeight_vertical P zero_lt_one)).mul ?_
      refine Continuous.div (by fun_prop) (by fun_prop) (fun ξ => ?_)
      exact mul_ne_zero
        (mul_ne_zero
          (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
          (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
        (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
    have hf_int : Integrable f := integrable_of_continuous_le_inv_one_add_sq hf_cont (fun ξ => by
      have hge1 : 1 + ξ ^ 2 ≤ (1 + ξ ^ 2) ^ 2 := by nlinarith [sq_nonneg ξ]
      exact (hf_bd ξ).trans (div_le_div_of_nonneg_left (mul_nonneg hCP_pos.le hC1_pos.le)
        (by positivity) hge1))
    have hg_int : Integrable g := integrable_of_continuous_le_inv_one_add_sq hg_cont (fun ξ => by
      have hge1 : 1 + ξ ^ 2 ≤ (1 + ξ ^ 2) ^ 2 := by nlinarith [sq_nonneg ξ]
      exact (hg_bd ξ).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hge1))
    have hbox : ∀ ξ : ℝ, |ξ| ≤ T₁ → ‖f ξ - g ξ‖ ≤ C_P * δ_box := by
      intro ξ hξ
      let u : ℂ := vertLine ξ
      have hu_re : 1 ≤ u.re := by simp [u]
      have hu_norm : ‖u‖ ≤ 1 + T₁ := by
        dsimp [u, vertLine]
        have := norm_add_le (1 : ℂ) ((ξ : ℂ) * I)
        rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs] at this
        linarith
      let num_w : Fin 3 → ℂ := ![s + t, s + u, t + u]
      let den_w : Fin 2 → ℂ := ![u, s + t + u]
      have hnum_b : ∀ r : Fin 3, 1 ≤ (num_w r).re ∧ ‖num_w r‖ ≤ M_w := by
        intro r; fin_cases r
        · exact ⟨by simp [num_w, add_re]; linarith,
            (norm_add_le s t).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, u]; linarith,
            (norm_add_le s u).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, u]; linarith,
            (norm_add_le t u).trans (by dsimp [M_w]; linarith)⟩
      have hden_b : ∀ r : Fin 2, 1 ≤ (den_w r).re ∧ ‖den_w r‖ ≤ M_w := by
        intro r; fin_cases r
        · exact ⟨by simp [den_w, u], hu_norm.trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [den_w, add_re, u]; linarith,
            ((norm_add_le (s + t) u).trans (add_le_add (norm_add_le s t) le_rfl)).trans
              (by dsimp [M_w]; linarith)⟩
      have hcancel : ∀ p ∈ primeUniverse W N,
          ((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ))) +
            (1 - ((p : ℂ) ^ (-s / (logR : ℂ)))) * (1 - ((p : ℂ) ^ (-t / (logR : ℂ)))) *
              siteProbePrimeWeight logR (.one P) p u 1 +
            (∑ r : Fin 2, (p : ℂ) ^ (-den_w r / (logR : ℂ))) =
            ∑ r : Fin 3, (p : ℂ) ^ (-num_w r / (logR : ℂ)) := by
        intro p hp
        have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, num_w, den_w, siteProbePrimeWeight,
          Matrix.cons_val_zero, Matrix.cons_val_succ]
        rw [cpow_add_neg_div_logR hp1 hlogR_pos (s + t) u,
          cpow_add_neg_div_logR hp1 hlogR_pos s t,
          cpow_add_neg_div_logR hp1 hlogR_pos s u,
          cpow_add_neg_div_logR hp1 hlogR_pos t u]
        ring
      have hlim_pt := hlim hW1 hω hw₀_le hW_wheel hlogR hNJ huW (.one P)
        hs ht hu_re (by simp) num_w den_w hnum_b hden_b hcancel
      have hrat_id :
          P.laplaceWeight u *
            ((∏ r : Fin 3, (1 / num_w r)) / (∏ r : Fin 2, (1 / den_w r))) = g ξ := by
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, num_w, den_w,
          Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
        dsimp only [g, u, SmoothTruncProbe.bandLaplace]
        have hst_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith : 2 ≤ (s + t).re)).2
        have hsu_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith : 2 ≤ (s + vertLine ξ).re)).2
        have htu_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith : 2 ≤ (t + vertLine ξ).re)).2
        have hu_ne := (norm_re_ge_lower zero_lt_one (by simp : 1 ≤ (vertLine ξ).re)).2
        have hstu_ne := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 3)
          (by simp [add_re]; linarith : 3 ≤ (s + t + vertLine ξ).re)).2
        field_simp [hst_ne, hsu_ne, htu_ne, hu_ne, hstu_ne]
      have hfg_eq : f ξ - g ξ = P.laplaceWeight u *
          (oneSitePrimeProd W N logR (.one P) s t u 1 / (u_W : ℂ) -
            ((∏ r : Fin 3, (1 / num_w r)) / (∏ r : Fin 2, (1 / den_w r)))) := by
        rw [← hrat_id]; dsimp [f, u]; ring
      rw [hfg_eq, norm_mul]
      exact mul_le_mul (hPlw_bd ξ).2 hlim_pt (norm_nonneg _) hCP_pos.le
    have htail_pt : ∀ ξ : ℝ, ‖f ξ - g ξ‖ ≤ M_tail / (1 + ξ ^ 2) ^ 2 := by
      intro ξ
      calc ‖f ξ - g ξ‖ ≤ ‖f ξ‖ + ‖g ξ‖ := norm_sub_le _ _
        _ ≤ (C_P * c1SiteBound B_freq) / (1 + ξ ^ 2) ^ 2 + (C_P * (1 + B_freq)) / (1 + ξ ^ 2) ^ 2 :=
            add_le_add (hf_bd ξ) (hg_bd ξ)
        _ = M_tail / (1 + ξ ^ 2) ^ 2 := by dsimp [M_tail]; ring
    have hlhs_eq :
        siteInsertionPrimeLaplace W N logR (.one P) s t / (u_W : ℂ) -
          siteInsertionLaplace (.one P) s t =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((∫ ξ : ℝ, f ξ) - (∫ ξ : ℝ, g ξ)) := by
      dsimp [siteInsertionPrimeLaplace, siteFreqApply, siteInsertionLaplace]
      rw [laplace2D_probe1Density P le_rfl hs_pos ht_pos]
      have hdiv_in : (∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) *
            oneSitePrimeProd W N logR (.one P) s t (vertLine ξ) 1) / (u_W : ℂ) =
          ∫ ξ : ℝ, f ξ := by
        dsimp [f]
        simp_rw [← mul_div_assoc]
        rw [integral_div]
      have hg_eq : (∫ τ : ℝ, P.bandLaplace (((1 : ℝ) : ℂ) + (τ : ℂ) * I) *
          ((s + t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) /
            ((s + t) * (s + (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) *
              (t + (((1 : ℝ) : ℂ) + (τ : ℂ) * I))))) = ∫ ξ : ℝ, g ξ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp [g, vertLine]
      rw [mul_div_assoc, hdiv_in, hg_eq, mul_sub]
    rw [hlhs_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_err := norm_integral_sub_le_box_tail_1D hf_int hg_int
      (by linarith) (mul_nonneg hCP_pos.le hδ_box_pos.le) hMtail_pos.le hbox htail_pt
    have hm := mul_le_mul_of_nonneg_left hint_err (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    have hsimp := half_pi_cancel ((C_P * δ_box) * (1 + T₁ ^ 2)) (M_tail / (1 + T₁ ^ 2))
    have hbox_half : (1 / 2) * ((C_P * δ_box) * (1 + T₁ ^ 2)) = ε₁ / 4 :=
      box_half_cancel hCP_pos.ne' (by positivity) ε₁
    rw [hsimp, hbox_half] at hm
    exact hm.trans ((add_le_add le_rfl htail_small).trans (by linarith [hε₁]))
  | two P1 P2 =>
    let C_P1 : ℝ := 1 + Real.exp (P1.cutoff * 1) * ∑ j ∈ P1.exponents, |P1.coeff j|
    let C_P2 : ℝ := 1 + Real.exp (P2.cutoff * 1) * ∑ j ∈ P2.exponents, |P2.coeff j|
    have hCP1_pos : 0 < C_P1 := by
      dsimp [C_P1]
      have : 0 ≤ Real.exp (P1.cutoff * 1) * ∑ j ∈ P1.exponents, |P1.coeff j| :=
        mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hCP2_pos : 0 < C_P2 := by
      dsimp [C_P2]
      have : 0 ≤ Real.exp (P2.cutoff * 1) * ∑ j ∈ P2.exponents, |P2.coeff j| :=
        mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    let C_P12 : ℝ := C_P1 * C_P2
    have hCP12_pos : 0 < C_P12 := mul_pos hCP1_pos hCP2_pos
    have hC1_pos : 0 < c1SiteBound B_freq := c1SiteBound_pos (by linarith)
    let C_rat2 : ℝ := (1 + B_freq) ^ 4
    have hCrat2_pos : 0 < C_rat2 := by dsimp [C_rat2]; positivity
    let M_tail : ℝ := C_P12 * (c1SiteBound B_freq + C_rat2)
    have hMtail_pos : 0 < M_tail := mul_pos hCP12_pos (add_pos hC1_pos hCrat2_pos)
    let T₁ : ℝ := 1 + M_tail / ε₁
    have hT1_ge1 : 1 ≤ T₁ := (tail_cutoff_bound hMtail_pos hε₁).1
    have htail_small : (1 / 4) * (M_tail / (1 + T₁ ^ 2)) ≤ ε₁ / 2 := by
      have hm : M_tail / (1 + T₁ ^ 2) ≤ ε₁ := (tail_cutoff_bound hMtail_pos hε₁).2
      linarith
    let δ_box : ℝ := ε₁ / (C_P12 * (1 + T₁ ^ 2) ^ 2)
    have hδ_box_pos : 0 < δ_box := by dsimp [δ_box]; positivity
    let M_w : ℝ := 2 * B_freq + 4 + 2 * T₁
    have hMw_ge2 : 2 ≤ M_w := by dsimp [M_w]; linarith
    rcases oneSitePrimeProd_div_uW_limit_approx 6 hMw_ge2 hδ_box_pos with
      ⟨w₀_min, J_min, R_min, hw₀, hJ, hR, hlim_ω⟩
    refine ⟨w₀_min, J_min, R_min, hw₀, hJ, le_trans hMw_ge2 hR, fun ω_max => ?_⟩
    rcases hlim_ω ω_max with ⟨uW_min, huW_m, hlim⟩
    refine ⟨uW_min, huW_m, ?_⟩
    intro W w₀ N logR hW1 hω hw₀_le hW_wheel hlogR hNJ huW s t hs ht hsn htn u_W
    have hlogR2 : 2 ≤ logR := le_trans (le_trans hMw_ge2 hR) hlogR
    have hlogR_pos : 0 < logR := by linarith
    have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
    have ht_pos : 0 < t.re := lt_of_lt_of_le zero_lt_one ht
    have hCtot_nn : 0 ≤ totientLogErrConst ω_max 0 := by
      have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
      simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
        add_zero, pow_zero, mul_one] at h0
      exact le_trans (abs_nonneg _) h0
    have huW_ge1 : 1 ≤ u_W := by
      have := le_trans huW_m huW; dsimp [u_W]; linarith
    have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
    let f : ℝ → ℝ → ℂ := fun ξ₁ ξ₂ =>
      (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
        (oneSitePrimeProd W N logR (.two P1 P2) s t (vertLine ξ₁) (vertLine ξ₂) / (u_W : ℂ))
    let g : ℝ → ℝ → ℂ := fun ξ₁ ξ₂ =>
      let u : ℂ := vertLine ξ₁
      let v : ℂ := vertLine ξ₂
      (P1.bandLaplace u * P2.bandLaplace v) *
        ((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
          (1 + s * t / ((u + v) * ((u + v) + (s + t)))))
    have hP1lw : ∀ ξ : ℝ, ‖P1.laplaceWeight (vertLine ξ)‖ ≤ C_P1 / (1 + ξ ^ 2) ^ 2 ∧
        ‖P1.laplaceWeight (vertLine ξ)‖ ≤ C_P1 ∧
        ‖P1.bandLaplace (vertLine ξ)‖ ≤ C_P1 / (1 + ξ ^ 2) ^ 2 := by
      intro ξ
      have h1 := P1.norm_laplaceWeight_le (σ := 1) le_rfl ξ
      have hb1 := P1.norm_bandLaplace_le (σ := 1) le_rfl ξ
      have hv : (((1 : ℝ) : ℂ) + (ξ : ℂ) * I) = vertLine ξ := by simp [vertLine]
      rw [hv, show (1 : ℝ) ^ 2 + ξ ^ 2 = 1 + ξ ^ 2 by norm_num] at h1 hb1
      have hge1 : 1 ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      have hnum_le : Real.exp (P1.cutoff * 1) * (∑ j ∈ P1.exponents, |P1.coeff j|) ≤ C_P1 := by
        dsimp [C_P1]; linarith
      have hl2 : ‖P1.laplaceWeight (vertLine ξ)‖ ≤ C_P1 / (1 + ξ ^ 2) ^ 2 :=
        h1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left hCP1_pos.le (by positivity) (pow_le_pow_right₀ hge1 (by omega))))
      have hband2 : ‖P1.bandLaplace (vertLine ξ)‖ ≤ C_P1 / (1 + ξ ^ 2) ^ 2 :=
        hb1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left hCP1_pos.le (by positivity) (pow_le_pow_right₀ hge1 (by omega))))
      exact ⟨hl2, hl2.trans ((div_le_div_of_nonneg_left hCP1_pos.le zero_lt_one
        (one_le_pow₀ hge1)).trans_eq (div_one _)), hband2⟩
    have hP2lw : ∀ ξ : ℝ, ‖P2.laplaceWeight (vertLine ξ)‖ ≤ C_P2 / (1 + ξ ^ 2) ^ 2 ∧
        ‖P2.laplaceWeight (vertLine ξ)‖ ≤ C_P2 ∧
        ‖P2.bandLaplace (vertLine ξ)‖ ≤ C_P2 / (1 + ξ ^ 2) ^ 2 := by
      intro ξ
      have h1 := P2.norm_laplaceWeight_le (σ := 1) le_rfl ξ
      have hb1 := P2.norm_bandLaplace_le (σ := 1) le_rfl ξ
      have hv : (((1 : ℝ) : ℂ) + (ξ : ℂ) * I) = vertLine ξ := by simp [vertLine]
      rw [hv, show (1 : ℝ) ^ 2 + ξ ^ 2 = 1 + ξ ^ 2 by norm_num] at h1 hb1
      have hge1 : 1 ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      have hnum_le : Real.exp (P2.cutoff * 1) * (∑ j ∈ P2.exponents, |P2.coeff j|) ≤ C_P2 := by
        dsimp [C_P2]; linarith
      have hl2 : ‖P2.laplaceWeight (vertLine ξ)‖ ≤ C_P2 / (1 + ξ ^ 2) ^ 2 :=
        h1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left hCP2_pos.le (by positivity) (pow_le_pow_right₀ hge1 (by omega))))
      have hband2 : ‖P2.bandLaplace (vertLine ξ)‖ ≤ C_P2 / (1 + ξ ^ 2) ^ 2 :=
        hb1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left hCP2_pos.le (by positivity) (pow_le_pow_right₀ hge1 (by omega))))
      exact ⟨hl2, hl2.trans ((div_le_div_of_nonneg_left hCP2_pos.le zero_lt_one
        (one_le_pow₀ hge1)).trans_eq (div_one _)), hband2⟩
    have hf_bd : ∀ ξ₁ ξ₂ : ℝ,
        ‖f ξ₁ ξ₂‖ ≤ (C_P12 * c1SiteBound B_freq) / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by
      intro ξ₁ ξ₂
      dsimp [f]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
      have hdiv : ‖oneSitePrimeProd W N logR (.two P1 P2) s t (vertLine ξ₁) (vertLine ξ₂)‖ / u_W ≤
          c1SiteBound B_freq :=
        oneSitePrimeProd_div_uW_le_c1SiteBound hW1 hω (le_trans hw₀ hw₀_le) hW_wheel
          hlogR2 (by linarith) N (by linarith) huW_pos (.two P1 P2) hs ht (by simp) (by simp) hsn
      have h12 : ‖P1.laplaceWeight (vertLine ξ₁)‖ * ‖P2.laplaceWeight (vertLine ξ₂)‖ ≤
          C_P12 / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by
        calc ‖P1.laplaceWeight (vertLine ξ₁)‖ * ‖P2.laplaceWeight (vertLine ξ₂)‖
            ≤ (C_P1 / (1 + ξ₁ ^ 2) ^ 2) * (C_P2 / (1 + ξ₂ ^ 2) ^ 2) :=
              mul_le_mul (hP1lw ξ₁).1 (hP2lw ξ₂).1 (norm_nonneg _) (by positivity)
          _ = C_P12 / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by dsimp [C_P12]; rw [div_mul_div_comm]
      calc (‖P1.laplaceWeight (vertLine ξ₁)‖ * ‖P2.laplaceWeight (vertLine ξ₂)‖) *
            (‖oneSitePrimeProd W N logR (.two P1 P2) s t (vertLine ξ₁) (vertLine ξ₂)‖ / u_W)
          ≤ (C_P12 / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2)) * c1SiteBound B_freq :=
            mul_le_mul h12 hdiv (by positivity) (by positivity)
        _ = (C_P12 * c1SiteBound B_freq) / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by ring
    have hg_bd : ∀ ξ₁ ξ₂ : ℝ,
        ‖g ξ₁ ξ₂‖ ≤ (C_P12 * C_rat2) / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by
      intro ξ₁ ξ₂
      dsimp [g]
      rw [norm_mul, norm_mul]
      have hrat := (norm_probe2_rational_le hs ht (vertLine_re ξ₁).ge (vertLine_re ξ₂).ge).trans
        (show (1 + ‖s‖) ^ 3 * (1 + ‖t‖) ≤ C_rat2 by
          dsimp [C_rat2]
          have h1 : (1 + ‖s‖) ^ 3 ≤ (1 + B_freq) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
          have h2 : 1 + ‖t‖ ≤ 1 + B_freq := by linarith
          calc (1 + ‖s‖) ^ 3 * (1 + ‖t‖) ≤ (1 + B_freq) ^ 3 * (1 + B_freq) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (1 + B_freq) ^ 4 := by ring)
      have h12 : ‖P1.bandLaplace (vertLine ξ₁)‖ * ‖P2.bandLaplace (vertLine ξ₂)‖ ≤
          C_P12 / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by
        calc ‖P1.bandLaplace (vertLine ξ₁)‖ * ‖P2.bandLaplace (vertLine ξ₂)‖
            ≤ (C_P1 / (1 + ξ₁ ^ 2) ^ 2) * (C_P2 / (1 + ξ₂ ^ 2) ^ 2) :=
              mul_le_mul (hP1lw ξ₁).2.2 (hP2lw ξ₂).2.2 (norm_nonneg _) (by positivity)
          _ = C_P12 / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by dsimp [C_P12]; rw [div_mul_div_comm]
      calc (‖P1.bandLaplace (vertLine ξ₁)‖ * ‖P2.bandLaplace (vertLine ξ₂)‖) * _
          ≤ (C_P12 / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2)) * C_rat2 :=
            mul_le_mul h12 hrat (norm_nonneg _) (by positivity)
        _ = (C_P12 * C_rat2) / ((1 + ξ₁ ^ 2) ^ 2 * (1 + ξ₂ ^ 2) ^ 2) := by ring
    have hf_cont2 : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
      dsimp [f]
      refine (((continuous_laplaceWeight_vertical P1 zero_lt_one).comp continuous_fst).mul
        ((continuous_laplaceWeight_vertical P2 zero_lt_one).comp continuous_snd)).mul ?_
      exact (continuous_oneSitePrimeProd_param W N hlogR_pos (.two P1 P2)
        continuous_const continuous_const
        (continuous_vertLine.comp continuous_fst)
        (continuous_vertLine.comp continuous_snd)).div_const _
    have hg_cont2 : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := by
      dsimp [g, SmoothTruncProbe.bandLaplace]
      have hw1 : Continuous (fun p : ℝ × ℝ => vertLine p.1 * P1.laplaceWeight (vertLine p.1)) :=
        (continuous_vertLine.comp continuous_fst).mul
          ((continuous_laplaceWeight_vertical P1 zero_lt_one).comp continuous_fst)
      have hw2 : Continuous (fun p : ℝ × ℝ => vertLine p.2 * P2.laplaceWeight (vertLine p.2)) :=
        (continuous_vertLine.comp continuous_snd).mul
          ((continuous_laplaceWeight_vertical P2 zero_lt_one).comp continuous_snd)
      refine (hw1.mul hw2).mul (Continuous.mul ?_ ?_)
      · refine Continuous.div (Continuous.mul ?_ ?_) continuous_const (fun _ =>
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
        · refine Continuous.div
            ((continuous_const.add (continuous_vertLine.comp continuous_fst)))
            ((continuous_const.add (continuous_vertLine.comp continuous_fst)).mul
              (continuous_const.add (continuous_vertLine.comp continuous_fst)))
            (fun p => mul_ne_zero
              (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
              (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
        · refine Continuous.div
            ((continuous_const.add (continuous_vertLine.comp continuous_snd)))
            ((continuous_const.add (continuous_vertLine.comp continuous_snd)).mul
              (continuous_const.add (continuous_vertLine.comp continuous_snd)))
            (fun p => mul_ne_zero
              (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
              (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2)
      · refine continuous_const.add (Continuous.div continuous_const
          (((continuous_vertLine.comp continuous_fst).add (continuous_vertLine.comp continuous_snd)).mul
            (((continuous_vertLine.comp continuous_fst).add (continuous_vertLine.comp continuous_snd)).add
              continuous_const))
          (fun p => mul_ne_zero
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith)).2
            (norm_re_ge_lower (by norm_num : (0 : ℝ) < 4) (by simp [add_re]; linarith)).2))
    have hbox : ∀ ξ₁ ξ₂ : ℝ, |ξ₁| ≤ T₁ → |ξ₂| ≤ T₁ → ‖f ξ₁ ξ₂ - g ξ₁ ξ₂‖ ≤ C_P12 * δ_box := by
      intro ξ₁ ξ₂ hξ₁ hξ₂
      let u : ℂ := vertLine ξ₁
      let v : ℂ := vertLine ξ₂
      have hu_re : 1 ≤ u.re := by simp [u]
      have hv_re : 1 ≤ v.re := by simp [v]
      have hu_n : ‖u‖ ≤ 1 + T₁ := by
        dsimp [u, vertLine]
        have := norm_add_le (1 : ℂ) ((ξ₁ : ℂ) * I)
        rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hv_n : ‖v‖ ≤ 1 + T₁ := by
        dsimp [v, vertLine]
        have := norm_add_le (1 : ℂ) ((ξ₂ : ℂ) * I)
        rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      let num_w : Fin 7 → ℂ := ![s + t, u + v, s + u, s + v, t + u, t + v, s + t + u + v]
      let den_w : Fin 6 → ℂ := ![u, v, s + u + v, t + u + v, s + t + u, s + t + v]
      have hnorm3 : ∀ {a b c : ℂ}, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun {a b c} =>
        (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
      have hnorm4 : ∀ {a b c d : ℂ}, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun {a b c d} =>
        (norm_add_le (a + b + c) d).trans (add_le_add hnorm3 le_rfl)
      have hnum_b : ∀ r : Fin 7, 1 ≤ (num_w r).re ∧ ‖num_w r‖ ≤ M_w := by
        intro r; fin_cases r
        · exact ⟨by simp [num_w, add_re]; linarith, (norm_add_le s t).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, u, v], (norm_add_le u v).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, u]; linarith, (norm_add_le s u).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, v]; linarith, (norm_add_le s v).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, u]; linarith, (norm_add_le t u).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, v]; linarith, (norm_add_le t v).trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [num_w, add_re, u, v]; linarith, hnorm4.trans (by dsimp [M_w]; linarith)⟩
      have hden_b : ∀ r : Fin 6, 1 ≤ (den_w r).re ∧ ‖den_w r‖ ≤ M_w := by
        intro r; fin_cases r
        · exact ⟨by simp [den_w, u], hu_n.trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [den_w, v], hv_n.trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [den_w, add_re, u, v]; linarith, hnorm3.trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [den_w, add_re, u, v]; linarith, hnorm3.trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [den_w, add_re, u]; linarith, hnorm3.trans (by dsimp [M_w]; linarith)⟩
        · exact ⟨by simp [den_w, add_re, v]; linarith, hnorm3.trans (by dsimp [M_w]; linarith)⟩
      have hcancel : ∀ p ∈ primeUniverse W N,
          ((p : ℂ) ^ (-s / (logR : ℂ))) * ((p : ℂ) ^ (-t / (logR : ℂ))) +
            (1 - ((p : ℂ) ^ (-s / (logR : ℂ)))) * (1 - ((p : ℂ) ^ (-t / (logR : ℂ)))) *
              siteProbePrimeWeight logR (.two P1 P2) p u v +
            (∑ r : Fin 6, (p : ℂ) ^ (-den_w r / (logR : ℂ))) =
            ∑ r : Fin 7, (p : ℂ) ^ (-num_w r / (logR : ℂ)) := by
        intro p hp
        have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, num_w, den_w, siteProbePrimeWeight,
          Matrix.cons_val_zero, Matrix.cons_val_succ]
        simp only [cpow_add_neg_div_logR hp1 hlogR_pos]
        ring
      have hlim_pt := hlim hW1 hω hw₀_le hW_wheel hlogR hNJ huW (.two P1 P2)
        hs ht hu_re hv_re num_w den_w hnum_b hden_b hcancel
      have hrat_id :
          (P1.laplaceWeight u * P2.laplaceWeight v) *
            ((∏ r : Fin 7, (1 / num_w r)) / (∏ r : Fin 6, (1 / den_w r))) = g ξ₁ ξ₂ := by
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, num_w, den_w,
          Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
        dsimp only [g, u, v, SmoothTruncProbe.bandLaplace]
        have hne_st := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2) (by simp [add_re]; linarith : 2 ≤ (s + t).re)).2
        have hne_uv := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
          (by simp [add_re]; linarith : 2 ≤ (vertLine ξ₁ + vertLine ξ₂).re)).2
        have hne_su := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
          (by simp [add_re]; linarith : 2 ≤ (s + vertLine ξ₁).re)).2
        have hne_sv := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
          (by simp [add_re]; linarith : 2 ≤ (s + vertLine ξ₂).re)).2
        have hne_tu := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
          (by simp [add_re]; linarith : 2 ≤ (t + vertLine ξ₁).re)).2
        have hne_tv := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 2)
          (by simp [add_re]; linarith : 2 ≤ (t + vertLine ξ₂).re)).2
        have hne_u := (norm_re_ge_lower zero_lt_one (by simp : 1 ≤ (vertLine ξ₁).re)).2
        have hne_v := (norm_re_ge_lower zero_lt_one (by simp : 1 ≤ (vertLine ξ₂).re)).2
        have hne_suv := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 3)
          (by simp [add_re]; linarith : 3 ≤ (s + vertLine ξ₁ + vertLine ξ₂).re)).2
        have hne_tuv := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 3)
          (by simp [add_re]; linarith : 3 ≤ (t + vertLine ξ₁ + vertLine ξ₂).re)).2
        have hne_stu := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 3)
          (by simp [add_re]; linarith : 3 ≤ (s + t + vertLine ξ₁).re)).2
        have hne_stv := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 3)
          (by simp [add_re]; linarith : 3 ≤ (s + t + vertLine ξ₂).re)).2
        have hne_all1 := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 4)
          (by simp [add_re]; linarith : 4 ≤ (s + t + vertLine ξ₁ + vertLine ξ₂).re)).2
        have hne_all2 := (norm_re_ge_lower (by norm_num : (0 : ℝ) < 4)
          (by simp [add_re]; linarith : 4 ≤ ((vertLine ξ₁ + vertLine ξ₂) + (s + t)).re)).2
        exact probe2_rational_limit_alg
          (P1.laplaceWeight (vertLine ξ₁)) (P2.laplaceWeight (vertLine ξ₂))
          s t (vertLine ξ₁) (vertLine ξ₂)
          hne_st hne_uv hne_su hne_sv hne_tu hne_tv hne_u hne_v
          hne_suv hne_tuv hne_stu hne_stv hne_all1 hne_all2
      have hfg_eq : f ξ₁ ξ₂ - g ξ₁ ξ₂ =
          (P1.laplaceWeight u * P2.laplaceWeight v) *
            (oneSitePrimeProd W N logR (.two P1 P2) s t u v / (u_W : ℂ) -
              ((∏ r : Fin 7, (1 / num_w r)) / (∏ r : Fin 6, (1 / den_w r)))) := by
        rw [← hrat_id]; dsimp [f, u, v]; ring
      rw [hfg_eq, norm_mul, norm_mul]
      have hw12 : ‖P1.laplaceWeight u‖ * ‖P2.laplaceWeight v‖ ≤ C_P12 :=
        mul_le_mul (hP1lw ξ₁).2.1 (hP2lw ξ₂).2.1 (norm_nonneg _) hCP1_pos.le
      exact mul_le_mul hw12 hlim_pt (norm_nonneg _) hCP12_pos.le
    rcases norm_double_integral_sub_of_continuous_le f g hf_cont2 hg_cont2
      (mul_nonneg hCP12_pos.le hC1_pos.le) (mul_nonneg hCP12_pos.le hCrat2_pos.le)
      hT1_ge1 (mul_nonneg hCP12_pos.le hδ_box_pos.le) hf_bd hg_bd hbox with
      ⟨hg_fubini, hint_err0⟩
    have hM_sum : C_P12 * c1SiteBound B_freq + C_P12 * C_rat2 = M_tail :=
      (mul_add C_P12 (c1SiteBound B_freq) C_rat2).symm
    have hint_err :
        ‖(∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f ξ₁ ξ₂) - (∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂)‖ ≤
          Real.pi ^ 2 * ((C_P12 * δ_box) * (1 + T₁ ^ 2) ^ 2 + M_tail / (1 + T₁ ^ 2)) := by
      simpa only [hM_sum] using hint_err0
    have hlhs_eq :
        siteInsertionPrimeLaplace W N logR (.two P1 P2) s t / (u_W : ℂ) -
          siteInsertionLaplace (.two P1 P2) s t =
        (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
          ((∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f ξ₁ ξ₂) - (∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂)) := by
      dsimp [siteInsertionPrimeLaplace, siteFreqApply, siteInsertionLaplace]
      rw [laplace2D_probe2Density P1 P2 le_rfl hs_pos ht_pos]
      have hdiv_in : (∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ,
            (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
              oneSitePrimeProd W N logR (.two P1 P2) s t (vertLine ξ₁) (vertLine ξ₂)) / (u_W : ℂ) =
          ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f ξ₁ ξ₂ := by
        rw [← integral_div]
        refine integral_congr_ae (Eventually.of_forall fun ξ₁ => ?_)
        dsimp only [f]
        simp_rw [← mul_div_assoc]
        rw [integral_div]
      have hg_prod_eq :
          (∫ p : ℝ × ℝ,
            let u : ℂ := ((1 : ℝ) : ℂ) + (p.1 : ℂ) * I
            let v : ℂ := ((1 : ℝ) : ℂ) + (p.2 : ℂ) * I
            probe2BromwichWeight P1 P2 1 p *
              ((((s + t + u) / ((s + u) * (t + u))) * ((s + t + v) / ((s + v) * (t + v))) / (s + t)) *
                (1 + s * t / ((u + v) * ((u + v) + (s + t))))) ∂(volume.prod volume)) =
          ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, g ξ₁ ξ₂ := by
        rw [← hg_fubini]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [g, probe2BromwichWeight, vertLine, Complex.ofReal_one]
      rw [mul_div_assoc, hdiv_in, hg_prod_eq, mul_sub]
    rw [hlhs_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hint_err (by positivity : (0 : ℝ) ≤ (1 / (2 * Real.pi)) ^ 2)
    have hsimp := quarter_pi_sq_cancel ((C_P12 * δ_box) * (1 + T₁ ^ 2) ^ 2) (M_tail / (1 + T₁ ^ 2))
    have hbox_q : (1 / 4) * ((C_P12 * δ_box) * (1 + T₁ ^ 2) ^ 2) = ε₁ / 4 :=
      box_quarter_cancel hCP12_pos.ne' (by positivity) ε₁
    rw [hsimp, hbox_q] at hm
    exact hm.trans ((add_le_add le_rfl htail_small).trans (by linarith [hε₁]))

end TruthMines.UnconditionalPrimeGaps
