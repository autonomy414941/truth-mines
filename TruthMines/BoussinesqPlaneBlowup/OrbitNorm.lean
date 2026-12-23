import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Analytic norms of orbit maps

A function on a space with commuting translations is studied through its orbit map `u : W → E`,
`u v = (translate by v)`. The norm `∑ ‖D^n u(0)‖ ρ^n / n!`, with values in `[0, ∞]`, controls all
derivatives along the translations. It is submultiplicative for bounded bilinear maps, a derivative
costs `1 / (ρ - ρ')`, and the part of positive order is small at a small radius.
-/

set_option autoImplicit false

open Finset
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {W E F G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Cauchy product of two series with values in `[0, ∞]`. -/
theorem ennreal_tsum_mul_tsum (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * ∑' n, g n = ∑' n, ∑ p ∈ antidiagonal n, f p.1 * g p.2 := by
  have h1 : (∑' n, f n) * ∑' n, g n = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [h1, ← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Finset.tsum_subtype]
  rfl

/-- The weight `ρ ^ n / n!`. -/
noncomputable def orbitWeight (ρ : ℝ≥0) (n : ℕ) : ℝ≥0 := ρ ^ n / n.factorial

theorem orbitWeight_zero (ρ : ℝ≥0) : orbitWeight ρ 0 = 1 := by simp [orbitWeight]

theorem orbitWeight_mono {ρ' ρ : ℝ≥0} (h : ρ' ≤ ρ) (n : ℕ) : orbitWeight ρ' n ≤ orbitWeight ρ n := by
  unfold orbitWeight; gcongr

/-- The analytic norm `∑ ‖D^n u(0)‖ ρ^n / n!`. -/
noncomputable def orbitNorm (ρ : ℝ≥0) (u : W → E) : ℝ≥0∞ :=
  ∑' n, ‖iteratedFDeriv ℝ n u 0‖ₑ * orbitWeight ρ n

theorem orbitNorm_mono {ρ' ρ : ℝ≥0} (h : ρ' ≤ ρ) (u : W → E) : orbitNorm ρ' u ≤ orbitNorm ρ u :=
  ENNReal.tsum_le_tsum fun n => by gcongr; exact orbitWeight_mono h n

theorem enorm_iteratedFDeriv_zero (u : W → E) (x : W) : ‖iteratedFDeriv ℝ 0 u x‖ₑ = ‖u x‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_inj]
  exact NNReal.eq norm_iteratedFDeriv_zero

theorem enorm_le_orbitNorm (ρ : ℝ≥0) (u : W → E) : ‖u 0‖ₑ ≤ orbitNorm ρ u := by
  calc ‖u 0‖ₑ = ‖iteratedFDeriv ℝ 0 u 0‖ₑ * orbitWeight ρ 0 := by
        rw [enorm_iteratedFDeriv_zero, orbitWeight_zero, ENNReal.coe_one, mul_one]
    _ ≤ _ := ENNReal.le_tsum (f := fun n => ‖iteratedFDeriv ℝ n u 0‖ₑ * orbitWeight ρ n) 0

theorem enorm_iteratedFDeriv_le (ρ : ℝ≥0) (u : W → E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n u 0‖ₑ * orbitWeight ρ n ≤ orbitNorm ρ u :=
  ENNReal.le_tsum (f := fun n => ‖iteratedFDeriv ℝ n u 0‖ₑ * orbitWeight ρ n) n

theorem orbitNorm_const (ρ : ℝ≥0) (c : E) : orbitNorm ρ (fun _ : W => c) = ‖c‖ₑ := by
  rw [orbitNorm, tsum_eq_single 0]
  · rw [enorm_iteratedFDeriv_zero, orbitWeight_zero, ENNReal.coe_one, mul_one]
  · intro n hn
    rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero, zero_mul]

theorem orbitNorm_add_le (ρ : ℝ≥0) {u w : W → E} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    orbitNorm ρ (fun v => u v + w v) ≤ orbitNorm ρ u + orbitNorm ρ w := by
  rw [orbitNorm, orbitNorm, orbitNorm, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h : iteratedFDeriv ℝ n (fun v => u v + w v) 0 =
      iteratedFDeriv ℝ n u 0 + iteratedFDeriv ℝ n w 0 :=
    iteratedFDeriv_add_apply (hu.contDiffAt.of_le (by exact_mod_cast le_top))
      (hw.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h, ← add_mul]
  gcongr
  exact enorm_add_le (iteratedFDeriv ℝ n u 0) (iteratedFDeriv ℝ n w 0)

theorem orbitNorm_neg (ρ : ℝ≥0) (u : W → E) : orbitNorm ρ (fun v => -u v) = orbitNorm ρ u := by
  refine tsum_congr fun n => ?_
  have h : iteratedFDeriv ℝ n (fun v => -u v) 0 = -iteratedFDeriv ℝ n u 0 :=
    iteratedFDeriv_neg_apply
  rw [h, enorm_neg]

theorem orbitNorm_sub_le (ρ : ℝ≥0) {u w : W → E} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    orbitNorm ρ (fun v => u v - w v) ≤ orbitNorm ρ u + orbitNorm ρ w := by
  simp only [sub_eq_add_neg]
  exact (orbitNorm_add_le ρ hu hw.neg).trans_eq (by rw [orbitNorm_neg])

/-- A bounded linear map acts on orbit maps. -/
theorem orbitNorm_clm_comp_le (ρ : ℝ≥0) (L : E →L[ℝ] F) {u : W → E} (hu : ContDiff ℝ ∞ u) :
    orbitNorm ρ (fun v => L (u v)) ≤ ‖L‖ₑ * orbitNorm ρ u := by
  rw [orbitNorm, orbitNorm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_assoc]
  gcongr
  have h := L.norm_iteratedFDeriv_comp_left (x := (0 : W)) (n := n) (N := ∞) hu.contDiffAt
    (by exact_mod_cast le_top)
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

/-- The terms of the norm of a product. -/
theorem enorm_iteratedFDeriv_bilin_le (ρ : ℝ≥0) (B : E →L[ℝ] F →L[ℝ] G) {u : W → E} {w : W → F}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => B (u v) (w v)) 0‖ₑ * orbitWeight ρ n ≤
      ‖B‖ₑ * ∑ p ∈ antidiagonal n, (‖iteratedFDeriv ℝ p.1 u 0‖ₑ * orbitWeight ρ p.1) *
        (‖iteratedFDeriv ℝ p.2 w 0‖ₑ * orbitWeight ρ p.2) := by
  have h := B.norm_iteratedFDeriv_le_of_bilinear hu hw 0 (n := n) (by exact_mod_cast le_top)
  have h' : ‖iteratedFDeriv ℝ n (fun v => B (u v) (w v)) 0‖ₑ ≤ ‖B‖ₑ * ∑ i ∈ range (n + 1),
      (n.choose i : ℝ≥0∞) * ‖iteratedFDeriv ℝ i u 0‖ₑ * ‖iteratedFDeriv ℝ (n - i) w 0‖ₑ := by
    simp only [enorm_eq_nnnorm]
    have h2 : ‖iteratedFDeriv ℝ n (fun v => B (u v) (w v)) 0‖₊ ≤ ‖B‖₊ * ∑ i ∈ range (n + 1),
        (n.choose i : ℝ≥0) * ‖iteratedFDeriv ℝ i u 0‖₊ * ‖iteratedFDeriv ℝ (n - i) w 0‖₊ := by
      rw [← NNReal.coe_le_coe]
      push_cast
      simpa only [coe_nnnorm] using h
    exact_mod_cast h2
  calc _ ≤ (‖B‖ₑ * ∑ i ∈ range (n + 1), (n.choose i : ℝ≥0∞) * ‖iteratedFDeriv ℝ i u 0‖ₑ *
          ‖iteratedFDeriv ℝ (n - i) w 0‖ₑ) * orbitWeight ρ n := by gcongr
    _ = ‖B‖ₑ * ∑ i ∈ range (n + 1), (‖iteratedFDeriv ℝ i u 0‖ₑ * orbitWeight ρ i) *
          (‖iteratedFDeriv ℝ (n - i) w 0‖ₑ * orbitWeight ρ (n - i)) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hw : ((n.choose i : ℝ≥0) * orbitWeight ρ n) =
            orbitWeight ρ i * orbitWeight ρ (n - i) := by
          have h1 : ((n.choose i * i.factorial * (n - i).factorial : ℕ) : ℝ≥0) = n.factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial hin]
          push_cast at h1
          have h2 : (i.factorial : ℝ≥0) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
          have h3 : ((n - i).factorial : ℝ≥0) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
          have h4 : (n.factorial : ℝ≥0) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
          have h5 : ρ ^ n = ρ ^ i * ρ ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
          unfold orbitWeight
          rw [h5]
          field_simp
          rw [← h1]
          ring
        have hw' : (n.choose i : ℝ≥0∞) * orbitWeight ρ n =
            orbitWeight ρ i * orbitWeight ρ (n - i) := by exact_mod_cast hw
        calc _ = ((n.choose i : ℝ≥0∞) * orbitWeight ρ n) * ‖iteratedFDeriv ℝ i u 0‖ₑ *
              ‖iteratedFDeriv ℝ (n - i) w 0‖ₑ := by ring
          _ = _ := by rw [hw']; ring
    _ = _ := by
        rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          (‖iteratedFDeriv ℝ i u 0‖ₑ * orbitWeight ρ i) *
            (‖iteratedFDeriv ℝ j w 0‖ₑ * orbitWeight ρ j)) n]

/-- The norm is submultiplicative for a bounded bilinear map. -/
theorem orbitNorm_bilin_le (ρ : ℝ≥0) (B : E →L[ℝ] F →L[ℝ] G) {u : W → E} {w : W → F}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    orbitNorm ρ (fun v => B (u v) (w v)) ≤ ‖B‖ₑ * orbitNorm ρ u * orbitNorm ρ w := by
  rw [mul_assoc, orbitNorm, orbitNorm, orbitNorm, ennreal_tsum_mul_tsum, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => enorm_iteratedFDeriv_bilin_le ρ B hu hw n

theorem add_mul_pow_le (a b : ℝ≥0) (n : ℕ) :
    a ^ (n + 1) + (n + 1) * a ^ n * b ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1) * a ^ (n + 1) * b
        ≤ a ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1) * a ^ (n + 1) * b + (n + 1) * a ^ n * b * b :=
          le_self_add
      _ = (a ^ (n + 1) + (n + 1) * a ^ n * b) * (a + b) := by push_cast; ring
      _ ≤ (a + b) ^ (n + 1) * (a + b) := by gcongr
      _ = _ := by ring

/-- A derivative costs `1 / σ` when the radius drops from `ρ' + σ` to `ρ'`. -/
theorem orbitNorm_fderiv_le {ρ' σ ρ : ℝ≥0} (hσ : 0 < σ) (hρ : ρ' + σ ≤ ρ) (u : W → E)
    (hu : ContDiff ℝ ∞ u) (e : W) :
    orbitNorm ρ' (fun v => fderiv ℝ u v e) ≤ (‖e‖₊ / σ : ℝ≥0) * orbitNorm ρ u := by
  have hterm : ∀ n, ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ u v e) 0‖ₑ * orbitWeight ρ' n ≤
      (‖e‖₊ / σ : ℝ≥0) * (‖iteratedFDeriv ℝ (n + 1) u 0‖ₑ * orbitWeight ρ (n + 1)) := by
    intro n
    have h1 : ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ u v e) 0‖₊ ≤
        ‖e‖₊ * ‖iteratedFDeriv ℝ (n + 1) u 0‖₊ := by
      have h := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ u) (c := e) (x := 0)
        (N := ∞) (n := n) (hu.fderiv_right (by simp)).contDiffAt (by exact_mod_cast le_top)
      rw [norm_iteratedFDeriv_fderiv] at h
      exact_mod_cast h
    have h2 : orbitWeight ρ' n * σ ≤ orbitWeight ρ (n + 1) := by
      unfold orbitWeight
      have h3 : ((n + 1).factorial : ℝ≥0) = (n + 1) * n.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h4 : (n.factorial : ℝ≥0) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h6 : (n + 1 : ℝ≥0) ≠ 0 := by positivity
      have h5 : (n + 1) * ρ' ^ n * σ ≤ ρ ^ (n + 1) := by
        calc _ ≤ (ρ' + σ) ^ (n + 1) := le_trans le_add_self (add_mul_pow_le ρ' σ n)
          _ ≤ _ := by gcongr
      rw [h3, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ρ' ^ n * σ * ((n + 1) * n.factorial) = ((n + 1) * ρ' ^ n * σ) * n.factorial := by ring
        _ ≤ _ := by gcongr
    have h8 : ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ u v e) 0‖₊ * orbitWeight ρ' n ≤
        (‖e‖₊ / σ) * (‖iteratedFDeriv ℝ (n + 1) u 0‖₊ * orbitWeight ρ (n + 1)) := by
      calc _ ≤ ‖e‖₊ * ‖iteratedFDeriv ℝ (n + 1) u 0‖₊ * orbitWeight ρ' n := by gcongr
        _ = (‖e‖₊ / σ) * (‖iteratedFDeriv ℝ (n + 1) u 0‖₊ * (orbitWeight ρ' n * σ)) := by
            field_simp
        _ ≤ _ := by gcongr
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h8
  calc _ ≤ ∑' n, (‖e‖₊ / σ : ℝ≥0) *
        (‖iteratedFDeriv ℝ (n + 1) u 0‖ₑ * orbitWeight ρ (n + 1)) := ENNReal.tsum_le_tsum hterm
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
          (fun n => ‖iteratedFDeriv ℝ n u 0‖ₑ * orbitWeight ρ n)

/-- The part of positive order is small at a small radius. -/
theorem orbitNorm_sub_const_le {ρ' ρ : ℝ≥0} (hρ : 0 < ρ) (h : ρ' ≤ ρ) {u : W → E}
    (hu : ContDiff ℝ ∞ u) :
    orbitNorm ρ' (fun v => u v - u 0) ≤ (ρ' / ρ : ℝ≥0) * orbitNorm ρ u := by
  rw [orbitNorm, orbitNorm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [enorm_iteratedFDeriv_zero]; simp
  · have h1 : iteratedFDeriv ℝ n (fun v => u v - u 0) 0 = iteratedFDeriv ℝ n u 0 := by
      have h2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (x := (0 : W)) (f := u)
        (g := fun _ => u 0) (hu.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const
      rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, sub_zero] at h2
      exact h2
    have h3 : orbitWeight ρ' n ≤ (ρ' / ρ) * orbitWeight ρ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      unfold orbitWeight
      have h4 : ρ' ^ (m + 1) ≤ ρ' / ρ * ρ ^ (m + 1) := by
        calc ρ' ^ (m + 1) = ρ' * ρ' ^ m := by ring
          _ ≤ ρ' * ρ ^ m := by gcongr
          _ = _ := by field_simp; ring
      calc _ ≤ (ρ' / ρ * ρ ^ (m + 1)) / (m + 1).factorial := by gcongr
        _ = _ := by rw [mul_div_assoc]
    rw [h1]
    calc _ ≤ ‖iteratedFDeriv ℝ n u 0‖ₑ * ((ρ' / ρ) * orbitWeight ρ n : ℝ≥0) := by gcongr
      _ = _ := by push_cast; ring

end TruthMines.BoussinesqPlaneBlowup
