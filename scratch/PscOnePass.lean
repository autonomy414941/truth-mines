import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Audit of the one-pass scalar-curvature loss estimate (Lemma 6.1, eqs. (6.7)-(6.12)) of
"Positive scalar curvature forces rational inessentiality" (OpenAI, 2026-09-23).
The geometric identity (4.3) enters only through the hypothesis `hS`; nothing here is a
formalization of scalar curvature. -/

open Real

namespace PscAudit

/-- `r ≤ (r² + s²)^(β/2)` for `0 < r < 1`, `β ≤ 1`: gives `λ ≥ B₀ r`. -/
theorem le_flux_weight {r s β : ℝ} (hr : 0 < r) (hr1 : r < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    r ≤ (r ^ 2 + s ^ 2) ^ (β / 2) := by
  have hsq : (r ^ 2) ^ (β / 2) = r ^ β := by
    rw [← rpow_natCast r 2, ← rpow_mul hr.le]; congr 1; push_cast; ring
  calc r = r ^ (1 : ℝ) := (rpow_one r).symm
    _ ≤ r ^ β := rpow_le_rpow_of_exponent_ge hr hr1.le hβ1
    _ = (r ^ 2) ^ (β / 2) := hsq.symm
    _ ≤ _ := rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg s)) (by positivity)

theorem flux_weight_le {r s m β : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) (h1 : r ≤ m)
    (h2 : s ≤ m) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (r ^ 2 + s ^ 2) ^ (β / 2) ≤ √2 * m ^ β := by
  have hsq : (m ^ 2) ^ (β / 2) = m ^ β := by
    rw [← rpow_natCast m 2, ← rpow_mul hm.le]; congr 1; push_cast; ring
  have h3 : r ^ 2 + s ^ 2 ≤ 2 * m ^ 2 := by
    have := pow_le_pow_left₀ hr.le h1 2
    have := pow_le_pow_left₀ hs.le h2 2
    linarith
  calc (r ^ 2 + s ^ 2) ^ (β / 2) ≤ (2 * m ^ 2) ^ (β / 2) :=
        rpow_le_rpow (by positivity) h3 (by positivity)
    _ = 2 ^ (β / 2) * m ^ β := by rw [mul_rpow (by norm_num) (by positivity), hsq]
    _ ≤ √2 * m ^ β := by
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hm.le β)
        rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `s^(-a₀) ≤ e³` for `s = q⁻³`, `a₀ = (2 + log q)⁻¹`. -/
theorem scale_rpow_le {q a0 s : ℝ} (hq : 2 ≤ q) (ha0 : a0 = (2 + log q)⁻¹)
    (hs : s = (q ^ 3)⁻¹) : s ^ (-a0) ≤ exp 3 := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < log q := log_pos (by linarith)
  have hsp : 0 < s := by rw [hs]; positivity
  rw [rpow_def_of_pos hsp]
  refine exp_le_exp.mpr ?_
  rw [hs, log_inv, log_pow, ha0]
  push_cast
  rw [show -(3 * log q) * -(2 + log q)⁻¹ = 3 * (log q * (2 + log q)⁻¹) by ring]
  have : log q * (2 + log q)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  linarith

/-- Eqs. (6.9)-(6.10). -/
theorem flux_weight_mul_le {q a0 s r b : ℝ} (hq : 2 ≤ q) (ha0 : a0 = (2 + log q)⁻¹)
    (hs : s = (q ^ 3)⁻¹) (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r)
    (hrb : s ≤ r → r ≤ 16 * b) :
    (r ^ 2 + s ^ 2) ^ ((1 - a0) / 2) * b ≤ √2 * (1 / q + 16 * exp 3 * b ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < log q := log_pos (by linarith)
  have ha0p : 0 < a0 := by rw [ha0]; positivity
  have ha0h : a0 < 1 := by rw [ha0]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsp : 0 < s := by rw [hs]; positivity
  have hsq : s ≤ 1 / q := by
    rw [hs, one_div]; exact inv_anti₀ hq0 (le_self_pow₀ (by linarith) (by norm_num))
  have hs1 : s ≤ 1 := hsq.trans (by rw [div_le_one hq0]; linarith)
  have hβ0 : 0 < 1 - a0 := by linarith
  have hβ1 : 1 - a0 ≤ 1 := by linarith
  have he : 0 ≤ 16 * exp 3 * b ^ 2 := by positivity
  have hqi : 0 ≤ 1 / q := by positivity
  rcases lt_or_ge r s with h | h
  · have h1 := flux_weight_le hr hsp hsp h.le le_rfl hβ0 hβ1
    have h3 : s ^ (1 - a0) * b ≤ 1 / q :=
      calc s ^ (1 - a0) * b ≤ 1 * s :=
            mul_le_mul (rpow_le_one hsp.le hs1 hβ0.le) (hbr.trans h.le) hb (by norm_num)
        _ ≤ 1 / q := by rw [one_mul]; exact hsq
    calc _ ≤ √2 * s ^ (1 - a0) * b := mul_le_mul_of_nonneg_right h1 hb
      _ = √2 * (s ^ (1 - a0) * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg 2)
  · have h1 := flux_weight_le hr hsp hr le_rfl h hβ0 hβ1
    have h4 : r ^ (-a0) ≤ exp 3 :=
      (rpow_le_rpow_of_nonpos hsp h (by linarith)).trans (scale_rpow_le hq ha0 hs)
    have h5 : r ^ (1 - a0) ≤ 16 * b * exp 3 := by
      rw [sub_eq_add_neg, rpow_add hr, rpow_one]
      exact mul_le_mul (hrb h) h4 (rpow_nonneg hr.le _) (by positivity)
    have h6 : r ^ (1 - a0) * b ≤ 16 * exp 3 * b ^ 2 :=
      (mul_le_mul_of_nonneg_right h5 hb).trans_eq (by ring)
    calc _ ≤ √2 * r ^ (1 - a0) * b := mul_le_mul_of_nonneg_right h1 hb
      _ = √2 * (r ^ (1 - a0) * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg 2)

/-- Eq. (6.7): the square completed in `z`, leaving `a₀ D²`. -/
theorem quadratic_absorb {a0 γ D z : ℝ} (ha : 0 < a0) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 - a0) :
    a0 * D ^ 2 ≤ D ^ 2 + z ^ 2 - 2 * (γ * z * D) := by
  have h1 : γ ^ 2 ≤ 1 - a0 := by
    calc γ ^ 2 = γ * γ := pow_two γ
      _ ≤ 1 * (1 - a0) := mul_le_mul (by linarith) hγ hγ0 (by norm_num)
      _ = 1 - a0 := one_mul _
  have h2 : γ ^ 2 * D ^ 2 ≤ (1 - a0) * D ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
  have h3 : 0 ≤ (z - γ * D) ^ 2 := sq_nonneg _
  have h4 : (z - γ * D) ^ 2 = z ^ 2 - 2 * (γ * z * D) + γ ^ 2 * D ^ 2 := by ring
  linarith

/-- Where the forcing is adverse and `r ≥ s`, the flux `r` is controlled by `b = |U|_{g_*}`. -/
theorem flux_le_of_adverse {L t N r b s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hrN : r ≤ N * t) (hNs : t < 1 / 4 → N = s) (hr : 0 < r)
    (hadv : 0 < L * b - L / 4 * (r * t)) (hsr : s ≤ r) : r ≤ 16 * b := by
  have ht4 : 1 / 4 ≤ t := by
    by_contra h
    have h' : t < 1 / 4 := lt_of_not_ge h
    rw [hNs h'] at hrN
    have : s * t < s * (1 / 4) := mul_lt_mul_of_pos_left h' hs
    linarith
  have h2 : r * t < 4 * b := by
    have : L * (r * t) < L * (4 * b) := by linarith
    exact lt_of_mul_lt_mul_left this hL.le
  have h3 : r * (1 / 4) ≤ r * t := mul_le_mul_of_nonneg_left ht4 hr.le
  linarith

/-- The algebra around (6.8): the `D²/λ` part of the forcing is absorbed by `a₀ D²`. -/
theorem absorb_forcing {L w a0 B0 lam r Y D z γ UD F X : ℝ} (hL : 0 < L) (hw : 0 < w)
    (ha : 0 < a0) (hB0 : B0 = 4 * L / (a0 * w)) (hlam : 0 < lam) (hlamr : B0 * r ≤ lam)
    (hYr : Y ≤ L * r) (hF : F ≤ Y) (hkey : lam * Y ≤ X)
    (hquad : a0 * D ^ 2 ≤ D ^ 2 + z ^ 2 - 2 * (γ * z * D))
    (hUD : UD = γ * z * D + (lam + D ^ 2 / lam) / w * F) :
    -(2 * X / w) ≤ D ^ 2 - 2 * UD + z ^ 2 := by
  have hB0p : 0 < B0 := by rw [hB0]; positivity
  have h1 : Y / lam ≤ a0 * w / 4 := by
    have h2 : Y * B0 ≤ L * lam :=
      calc Y * B0 ≤ L * r * B0 := mul_le_mul_of_nonneg_right hYr hB0p.le
        _ = L * (B0 * r) := by ring
        _ ≤ L * lam := mul_le_mul_of_nonneg_left hlamr hL.le
    have h3 : Y / lam ≤ L / B0 := by rw [div_le_div_iff₀ hlam hB0p]; exact h2
    have h4 : L / B0 = a0 * w / 4 := by rw [hB0]; field_simp
    linarith
  have h5 : D ^ 2 / lam * Y ≤ a0 * w / 4 * D ^ 2 :=
    calc D ^ 2 / lam * Y = D ^ 2 * (Y / lam) := by ring
      _ ≤ D ^ 2 * (a0 * w / 4) := mul_le_mul_of_nonneg_left h1 (sq_nonneg D)
      _ = _ := by ring
  have h6 : (lam + D ^ 2 / lam) / w * F ≤ X / w + a0 / 4 * D ^ 2 :=
    calc (lam + D ^ 2 / lam) / w * F ≤ (lam + D ^ 2 / lam) / w * Y :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = (lam * Y + D ^ 2 / lam * Y) / w := by ring
      _ ≤ (X + a0 * w / 4 * D ^ 2) / w := div_le_div_of_nonneg_right (add_le_add hkey h5) hw.le
      _ = _ := by field_simp
  have h7 : 0 ≤ a0 * D ^ 2 := by positivity
  have h8 : 2 * X / w = 2 * (X / w) := by ring
  rw [hUD, h8]; linarith

/-- One-coordinate loss, eq. (6.11), with `C₀ = 128 √2 e³`. -/
theorem one_coordinate_loss
    {q L w t N r lam D z Ul b UD dS a0 s B0 : ℝ}
    (hq : 2 ≤ q) (hL : 0 < L) (hw : 0 < w) (ht : 0 < t)
    (ha0 : a0 = (2 + log q)⁻¹) (hs : s = (q ^ 3)⁻¹) (hB0 : B0 = 4 * L / (a0 * w))
    (hN : 0 < N) (hNs : t < 1 / 4 → N = s)
    (hr : r = N * t / √(1 + (N * t) ^ 2))
    (hlam : lam = B0 * (r ^ 2 + s ^ 2) ^ ((1 - a0) / 2))
    (hb : 0 ≤ b) (hbr : b ≤ r) (hUl : Ul ≤ L * b)
    (hUD : UD = ((1 - a0) * r ^ 2 / (r ^ 2 + s ^ 2)) * z * D
      + (lam + D ^ 2 / lam) / w * (Ul - L / 4 * (r * t)))
    (hS : D ^ 2 - 2 * UD + z ^ 2 ≤ dS) :
    -(128 * √2 * exp 3) * (L ^ 2 / (a0 * w ^ 2)) * (1 / q + b ^ 2) ≤ dS := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < log q := log_pos (by linarith)
  have ha0p : 0 < a0 := by rw [ha0]; positivity
  have ha0h : a0 < 1 := by rw [ha0]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsp : 0 < s := by rw [hs]; positivity
  have hB0p : 0 < B0 := by rw [hB0]; positivity
  have hNt : 0 < N * t := mul_pos hN ht
  have hsq1 : 1 < √(1 + (N * t) ^ 2) := by
    rw [lt_sqrt (by norm_num)]; have : 0 < (N * t) ^ 2 := by positivity
    linarith
  have hrp : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]; exact lt_sqrt_of_sq_lt (by linarith)
  have hrNt : r ≤ N * t := by rw [hr]; exact div_le_self hNt.le hsq1.le
  have hsum : 0 < r ^ 2 + s ^ 2 := by positivity
  have hlamp : 0 < lam := by rw [hlam]; positivity
  have hlamr : B0 * r ≤ lam := by
    rw [hlam]
    exact mul_le_mul_of_nonneg_left (le_flux_weight hrp hr1 (by linarith) (by linarith)) hB0p.le
  have hrt : 0 ≤ L / 4 * (r * t) := by positivity
  have he3 : (1 : ℝ) ≤ exp 3 := one_le_exp (by norm_num)
  have hK : 0 ≤ √2 * (1 / q + 16 * exp 3 * b ^ 2) := by positivity
  have key : lam * (L * b - L / 4 * (r * t)) ≤ L * B0 * (√2 * (1 / q + 16 * exp 3 * b ^ 2)) := by
    rcases le_or_gt (L * b - L / 4 * (r * t)) 0 with hY0 | hY0
    · exact (mul_nonpos_of_nonneg_of_nonpos hlamp.le hY0).trans (by positivity)
    have h1 := flux_weight_mul_le hq ha0 hs hrp hb hbr
      (flux_le_of_adverse hL hsp hrNt hNs hrp hY0)
    calc lam * (L * b - L / 4 * (r * t)) ≤ lam * (L * b) :=
          mul_le_mul_of_nonneg_left (by linarith) hlamp.le
      _ = L * B0 * ((r ^ 2 + s ^ 2) ^ ((1 - a0) / 2) * b) := by rw [hlam]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hγ0 : 0 ≤ (1 - a0) * r ^ 2 / (r ^ 2 + s ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg r)) hsum.le
  have hγβ : (1 - a0) * r ^ 2 / (r ^ 2 + s ^ 2) ≤ 1 - a0 := by
    rw [div_le_iff₀ hsum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg s)) (by linarith)
  have hYr : L * b - L / 4 * (r * t) ≤ L * r := by
    have := mul_le_mul_of_nonneg_left hbr hL.le
    linarith
  have hmain := absorb_forcing hL hw ha0p hB0 hlamp hlamr hYr
    (by linarith : Ul - L / 4 * (r * t) ≤ L * b - L / 4 * (r * t)) key
    (quadratic_absorb (z := z) (D := D) ha0p hγ0 hγβ) hUD
  have hX : 2 * (L * B0 * (√2 * (1 / q + 16 * exp 3 * b ^ 2))) / w
      ≤ 128 * √2 * exp 3 * (L ^ 2 / (a0 * w ^ 2)) * (1 / q + b ^ 2) := by
    have h1 : 2 * (L * B0 * (√2 * (1 / q + 16 * exp 3 * b ^ 2))) / w
        = 8 * √2 * (L ^ 2 / (a0 * w ^ 2)) * (1 / q + 16 * exp 3 * b ^ 2) := by
      rw [hB0]; field_simp; ring
    have h2 : 1 / q + 16 * exp 3 * b ^ 2 ≤ 16 * exp 3 * (1 / q + b ^ 2) := by
      have h3 : 0 < 1 / q := by positivity
      have h4 : 1 / q ≤ 16 * exp 3 * (1 / q) := le_mul_of_one_le_left h3.le (by linarith)
      linarith
    rw [h1]
    calc _ ≤ 8 * √2 * (L ^ 2 / (a0 * w ^ 2)) * (16 * exp 3 * (1 / q + b ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  linarith

/-- Telescoping trace, eq. (6.12): the bound is the fibre dimension `n`, whatever `q` is. -/
theorem telescoping_trace {n q : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (U : ℕ → Fin n → ℝ) (h0 : P 0 = 1)
    (hstep : ∀ i, P (i + 1) = P i - Matrix.vecMulVec (U i) (U i))
    (hpos : (P q).PosSemidef) :
    ∑ i ∈ Finset.range q, ∑ j, (U i j) ^ 2 ≤ n := by
  have h : ∀ m, (P m).trace = n - ∑ i ∈ Finset.range m, ∑ j, (U i j) ^ 2 := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hstep, Matrix.trace_sub, ih, Finset.sum_range_succ]
      simp [Matrix.trace, Matrix.vecMulVec_apply, pow_two]; ring
  have := hpos.trace_nonneg
  rw [h q] at this; linarith

/-- One-pass loss, eq. (6.3): summing over `q` coordinates costs only `log q`. -/
theorem one_pass_loss {q : ℕ} {n C L w a0 : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C)
    (ha0 : a0 = (2 + log q)⁻¹) (S b : ℕ → ℝ)
    (hstep : ∀ i < q, S i - C * (L ^ 2 / (a0 * w ^ 2)) * (1 / q + b i ^ 2) ≤ S (i + 1))
    (htr : ∑ i ∈ Finset.range q, b i ^ 2 ≤ n) :
    S 0 - C * (n + 1) * (2 + log q) * (L ^ 2 / w ^ 2) ≤ S q := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h : ∀ m ≤ q, S 0 - C * (L ^ 2 / (a0 * w ^ 2)) *
      ∑ i ∈ Finset.range m, (1 / (q : ℝ) + b i ^ 2) ≤ S m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      rw [Finset.sum_range_succ, mul_add]; linarith
  have h1 := h q le_rfl
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [mul_one_div_cancel hq0.ne'] at h1
  have h2 : L ^ 2 / (a0 * w ^ 2) = (2 + log q) * (L ^ 2 / w ^ 2) := by
    rw [ha0]; field_simp
  rw [h2] at h1
  have h3 : C * ((2 + log q) * (L ^ 2 / w ^ 2)) * (1 + ∑ i ∈ Finset.range q, b i ^ 2)
      ≤ C * ((2 + log q) * (L ^ 2 / w ^ 2)) * (1 + n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [h3, h1, (by ring : C * (n + 1) * (2 + log q) * (L ^ 2 / w ^ 2)
    = C * ((2 + log q) * (L ^ 2 / w ^ 2)) * (1 + n))]

end PscAudit

#print axioms PscAudit.one_coordinate_loss
#print axioms PscAudit.telescoping_trace
#print axioms PscAudit.one_pass_loss
