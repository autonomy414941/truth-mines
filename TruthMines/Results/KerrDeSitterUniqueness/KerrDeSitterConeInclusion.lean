module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Inclusion of the Entire Kerr–de Sitter Family Inside the Nonlinear Magic-Square Cone

Proves analytically—across the entire 3-root Vieta parameter cone
`0 < l`, `Λ = 3 l`, `0 ≤ r_m ≤ r_p < r < r_c`, `u² < 1` (covering arbitrary
spins `0 ≤ a² < r_p²`, including the ultra-high-spin regime `3 a² > r_p²` where
Derdziński's Riemannian positivity `Re E_W > 0` fails, as well as arbitrarily
small `r_p → 0` and the Kerr–Nariai approach `r_c → r_p`)—that the exact
Boyer–Lindquist Kerr–de Sitter Petrov drift `g_p = ∇ ln(ρ e^{-2a})` and
area-gradient weight `W_L = Λ + (3 / 4) |∇ ln ρ|_{h₂}²` satisfy:

`|g_p|_{h₂}² < 18 W_L < 20 W_L`.

Together with `Q_ℂ ≡ 1` (`Q_r = 1 > 0`, `Q_i = 0`), this proves constructively
that every subextremal Kerr–de Sitter exterior lies strictly inside the open
Nonlinear Magic-Square rigidity cone `|Q_r g_p + Q_i g_t|_{h₂}² < 20 Q_r² |Q_ℂ|² W_L`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness

open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter

/-- Across the entire Kerr–de Sitter Vieta parameter cone, `(Λ / 3) a² < 1 / 4`. -/
theorem kds_vieta_la2_lt_quarter {l rm rp rc a2 : ℝ}
    (hl : 0 < l) (hrm : 0 ≤ rm) (hm_le_p : rm ≤ rp) (hrp : 0 < rp) (hp_le_c : rp ≤ rc)
    (ha2 : a2 = l * (rm * rp * rc * (rm + rp + rc)))
    (h1 : 1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a2) :
    l * a2 < 1 / 4 := by
  have hrc : 0 < rc := lt_of_lt_of_le hrp hp_le_c
  have ha_lt_rp2 : a2 < rp ^ 2 :=
    kds_spin_sq_lt_horizon_sq hl hrm hm_le_p hrp hrc ha2 h1
  have hrp2_le_rc2 : rp ^ 2 ≤ rc ^ 2 := by nlinarith
  have hrp2_le_rprc : rp ^ 2 ≤ rp * rc := by nlinarith
  have hnonneg : 0 ≤ rm ^ 2 + rm * rp + rm * rc := by positivity
  have hsum : 4 * a2 < (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + a2 := by
    linarith
  have hmul : l * (4 * a2) < l * ((rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + a2) :=
    mul_lt_mul_of_pos_left hsum hl
  linarith

/-- Exact algebraic identity `2 Δ_r - r Δ_r' = 2 (Λ / 3) r⁴ - 2 (M r - a²)`. -/
theorem kds_two_deltaR_sub_r_deriv_eq (Λ M a : ℝ) (p : OrbitPlane) :
    2 * kdsDeltaR Λ M a p - p.1 * kdsDeltaRDeriv Λ M a p =
      2 * (Λ / 3) * p.1 ^ 4 - 2 * (M * p.1 - a ^ 2) := by
  unfold kdsDeltaR kdsDeltaRDeriv
  ring

/-- Polar drift bound: the angular component of `|g_p|_{h₂}²` is bounded by
`18 * ((3 / 4) * angular |L|_{h₂}²)` across the entire Kerr–de Sitter cone. -/
theorem kds_gp_polar_sq_le_eighteen_quarter_three
    {Λ a : ℝ} {p : OrbitPlane}
    (hΛ : 0 < Λ) (hla2 : (Λ / 3) * a ^ 2 < 1 / 4)
    (hr : 0 < p.1) (ha_lt_r : a ^ 2 < p.1 ^ 2) (hu : p.2 ^ 2 < 1) :
    (kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
      (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p) -
        2 * a ^ 2 * p.2 / kdsSigma a p) ^ 2 ≤
    18 * ((3 / 4) * ((kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
      (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p)) ^ 2)) := by
  have hb : 0 < kdsPolarB p := kdsPolarB_pos hu
  have hDu : 0 < kdsDeltaU Λ a p := kdsDeltaU_pos hΛ.le a p
  have hSig : 0 < kdsSigma a p := kdsSigma_pos hr
  have hWpos : 0 < kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p := by positivity
  suffices hsq :
      (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p) -
        2 * a ^ 2 * p.2 / kdsSigma a p) ^ 2 ≤
      (27 / 2) * (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p)) ^ 2 by
    have hm := mul_le_mul_of_nonneg_left hsq hWpos.le
    linarith
  let la2 : ℝ := (Λ / 3) * a ^ 2
  have hla2' : la2 < 1 / 4 := hla2
  have hla2_nonneg : 0 ≤ la2 := by dsimp only [la2]; positivity
  have hQpos : 0 < 1 - la2 + 2 * la2 * p.2 ^ 2 := by
    have : 0 ≤ 2 * la2 * p.2 ^ 2 := by positivity
    linarith
  have hDom : kdsPolarB p * kdsDeltaU Λ a p ≤ (4 / 3) * (1 - la2 + 2 * la2 * p.2 ^ 2) := by
    have hid : (4 / 3) * (1 - la2 + 2 * la2 * p.2 ^ 2) - kdsPolarB p * kdsDeltaU Λ a p =
        (1 / 3) * (1 - 4 * la2) + p.2 ^ 2 * (1 + (5 / 3) * la2) + la2 * p.2 ^ 4 := by
      dsimp only [la2]; unfold kdsPolarB kdsDeltaU; ring
    have h1 : 0 ≤ (1 / 3) * (1 - 4 * la2) := by linarith
    have h2 : 0 ≤ p.2 ^ 2 * (1 + (5 / 3) * la2) := by positivity
    have h3 : 0 ≤ la2 * p.2 ^ 4 := by positivity
    linarith
  have ha_le_Sig : a ^ 2 ≤ kdsSigma a p := by
    unfold kdsSigma
    have : 0 ≤ a ^ 2 * p.2 ^ 2 := by positivity
    linarith
  let A : ℝ := (1 - la2 + 2 * la2 * p.2 ^ 2) / (kdsPolarB p * kdsDeltaU Λ a p)
  let B : ℝ := 2 * a ^ 2 / kdsSigma a p
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hB_le_two : B ≤ 2 := by
    dsimp only [B]
    rw [div_le_iff₀ hSig]
    linarith
  have hA_ge : (3 / 4 : ℝ) ≤ A := by
    dsimp only [A]
    rw [le_div_iff₀ (mul_pos hb hDu)]
    linarith
  have hB_le_A : B ≤ (8 / 3) * A := by linarith
  have hLHS :
      (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p) -
        2 * a ^ 2 * p.2 / kdsSigma a p) ^ 2 = p.2 ^ 2 * (A + B) ^ 2 := by
    dsimp only [A, B, la2]
    unfold kdsPolarBDeriv
    have hbDu_ne : kdsPolarB p * kdsDeltaU Λ a p ≠ 0 := (mul_pos hb hDu).ne'
    have h2bDu_ne : 2 * kdsPolarB p * kdsDeltaU Λ a p ≠ 0 := by positivity
    field_simp [hbDu_ne, h2bDu_ne, hSig.ne']
    ring
  have hRHS :
      (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p)) ^ 2 = p.2 ^ 2 * A ^ 2 := by
    dsimp only [A, la2]
    unfold kdsPolarBDeriv
    have hbDu_ne : kdsPolarB p * kdsDeltaU Λ a p ≠ 0 := (mul_pos hb hDu).ne'
    have h2bDu_ne : 2 * kdsPolarB p * kdsDeltaU Λ a p ≠ 0 := by positivity
    field_simp [hbDu_ne, h2bDu_ne]
  rw [hLHS, hRHS]
  have hAB : (A + B) ^ 2 ≤ (121 / 9) * A ^ 2 := by nlinarith
  have h121 : (121 / 9 : ℝ) ≤ 27 / 2 := by norm_num
  have hAB2 : (A + B) ^ 2 ≤ (27 / 2) * A ^ 2 := by nlinarith
  nlinarith [sq_nonneg p.2]

/-- Radial drift bound: the radial component of `|g_p|_{h₂}²` is strictly bounded by
`18 * (Λ + (3 / 4) * radial |L|_{h₂}²)` across the entire Kerr–de Sitter cone. -/
theorem kds_gp_radial_sq_lt_eighteen
    {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 < Λ) (hr : 0 < p.1) (hDr : 0 < kdsDeltaR Λ M a p)
    (ha_lt_Mr : a ^ 2 < M * p.1) :
    (kdsDeltaR Λ M a p / kdsSigma a p) *
      (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p) - 2 * p.1 / kdsSigma a p) ^ 2 <
    18 * (Λ + (3 / 4) * ((kdsDeltaR Λ M a p / kdsSigma a p) *
      (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p)) ^ 2)) := by
  let l : ℝ := Λ / 3
  have hl : 0 < l := by dsimp only [l]; linarith
  have hSig : 0 < kdsSigma a p := kdsSigma_pos hr
  have hr2_le_Sig : p.1 ^ 2 ≤ kdsSigma a p := by
    unfold kdsSigma
    have : 0 ≤ a ^ 2 * p.2 ^ 2 := by positivity
    linarith
  let Lr : ℝ := kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p)
  let Gr : ℝ := 2 * p.1 / kdsSigma a p
  have hquad : (Lr - Gr) ^ 2 ≤ 4 * Lr ^ 2 + (4 / 3) * Gr ^ 2 := by
    have : 0 ≤ 3 * (Lr + (1 / 3) * Gr) ^ 2 := by positivity
    linarith
  have hstep1 :
      (kdsDeltaR Λ M a p / kdsSigma a p) * (Lr - Gr) ^ 2 ≤
        4 * ((kdsDeltaR Λ M a p / kdsSigma a p) * Lr ^ 2) +
        (16 / 3) * (p.1 ^ 2 * kdsDeltaR Λ M a p / (kdsSigma a p) ^ 3) := by
    have hm := mul_le_mul_of_nonneg_left hquad (div_pos hDr hSig).le
    dsimp only [Gr] at hm
    have heq : (kdsDeltaR Λ M a p / kdsSigma a p) * (4 * Lr ^ 2 + (4 / 3) * (2 * p.1 / kdsSigma a p) ^ 2) =
        4 * ((kdsDeltaR Λ M a p / kdsSigma a p) * Lr ^ 2) +
        (16 / 3) * (p.1 ^ 2 * kdsDeltaR Λ M a p / (kdsSigma a p) ^ 3) := by
      field_simp [hSig.ne']; ring
    linarith
  have hSig_bound : p.1 ^ 2 * kdsDeltaR Λ M a p / (kdsSigma a p) ^ 3 ≤
      kdsDeltaR Λ M a p / (p.1 ^ 2 * kdsSigma a p) := by
    rw [div_le_div_iff₀ (pow_pos hSig 3) (mul_pos (sq_pos_of_pos hr) hSig)]
    have hSig2 : p.1 ^ 4 ≤ (kdsSigma a p) ^ 2 := by
      nlinarith [sq_nonneg (p.1 ^ 2), hr2_le_Sig]
    have hmul := mul_le_mul_of_nonneg_left hSig2 (mul_pos hDr hSig).le
    have hlhs : p.1 ^ 2 * kdsDeltaR Λ M a p * (p.1 ^ 2 * kdsSigma a p) =
        (kdsDeltaR Λ M a p * kdsSigma a p) * p.1 ^ 4 := by ring
    have hrhs : kdsDeltaR Λ M a p * (kdsSigma a p) ^ 3 =
        (kdsDeltaR Λ M a p * kdsSigma a p) * (kdsSigma a p) ^ 2 := by ring
    linarith
  suffices hcore :
      (16 / 3) * (kdsDeltaR Λ M a p) ^ 2 <
        54 * l * p.1 ^ 4 * kdsDeltaR Λ M a p +
        (19 / 8) * p.1 ^ 2 * (kdsDeltaRDeriv Λ M a p) ^ 2 by
    have hpos_denom : 0 < p.1 ^ 2 * kdsDeltaR Λ M a p * kdsSigma a p := by positivity
    have hdiv := (div_lt_div_iff_of_pos_right hpos_denom).mpr hcore
    have hL_rew :
        (16 / 3) * (kdsDeltaR Λ M a p) ^ 2 / (p.1 ^ 2 * kdsDeltaR Λ M a p * kdsSigma a p) =
          (16 / 3) * (kdsDeltaR Λ M a p / (p.1 ^ 2 * kdsSigma a p)) := by
      field_simp [hr.ne', hDr.ne', hSig.ne']
    have hR_rew :
        (54 * l * p.1 ^ 4 * kdsDeltaR Λ M a p + (19 / 8) * p.1 ^ 2 * (kdsDeltaRDeriv Λ M a p) ^ 2) /
          (p.1 ^ 2 * kdsDeltaR Λ M a p * kdsSigma a p) =
        54 * l * (p.1 ^ 2 / kdsSigma a p) +
        (19 / 2) * ((kdsDeltaR Λ M a p / kdsSigma a p) * Lr ^ 2) := by
      dsimp only [Lr]
      field_simp [hr.ne', hDr.ne', hSig.ne']
      ring
    rw [hL_rew, hR_rew] at hdiv
    have hr_div_le_one : p.1 ^ 2 / kdsSigma a p ≤ 1 := (div_le_one hSig).mpr hr2_le_Sig
    have h54 : 54 * l * (p.1 ^ 2 / kdsSigma a p) ≤ 18 * Λ := by
      have hl_eq : 3 * l = Λ := by dsimp only [l]; ring
      nlinarith
    linarith
  by_cases hcase : kdsDeltaR Λ M a p ≤ 5 * l * p.1 ^ 4
  · have h1 : (16 / 3) * (kdsDeltaR Λ M a p) ^ 2 ≤ (80 / 3) * l * p.1 ^ 4 * kdsDeltaR Λ M a p := by
      nlinarith
    have h2 : (80 / 3) * l * p.1 ^ 4 * kdsDeltaR Λ M a p < 54 * l * p.1 ^ 4 * kdsDeltaR Λ M a p := by
      have : 0 < l * p.1 ^ 4 * kdsDeltaR Λ M a p := by positivity
      linarith
    have h3 : 0 ≤ (19 / 8) * p.1 ^ 2 * (kdsDeltaRDeriv Λ M a p) ^ 2 := by positivity
    linarith
  · push Not at hcase
    have hid := kds_two_deltaR_sub_r_deriv_eq Λ M a p
    have hderiv_lb : (8 / 5) * kdsDeltaR Λ M a p < p.1 * kdsDeltaRDeriv Λ M a p := by
      dsimp only [l] at hcase
      linarith
    have hpos_lhs : 0 < (8 / 5) * kdsDeltaR Λ M a p := by positivity
    have hsq_lb : ((8 / 5) * kdsDeltaR Λ M a p) ^ 2 < (p.1 * kdsDeltaRDeriv Λ M a p) ^ 2 := by
      nlinarith
    have h152 : (16 / 3) * (kdsDeltaR Λ M a p) ^ 2 < (19 / 8) * p.1 ^ 2 * (kdsDeltaRDeriv Λ M a p) ^ 2 := by
      nlinarith [sq_pos_of_pos hDr]
    have h54_pos : 0 < 54 * l * p.1 ^ 4 * kdsDeltaR Λ M a p := by positivity
    linarith

/-- **All-Spin Kerr–de Sitter Magic-Square Cone Inclusion Theorem**:
Every Boyer–Lindquist Kerr–de Sitter spacetime across the entire subextremal
Vieta parameter cone (`0 < l`, `Λ = 3 l`, `0 ≤ r_m ≤ r_p < r_c`, `r_p ≤ r`,
`0 < Δ_r(r)`, `u² < 1`) satisfies `|g_p|_{h₂}² < 18 W_L < 20 W_L`. -/
theorem kds_strictly_inside_magic_square_cone
    {Λ l rm rp rc M a : ℝ} {p : OrbitPlane}
    (hl : 0 < l) (hΛ_eq : Λ = 3 * l)
    (hrm : 0 ≤ rm) (hm_le_p : rm ≤ rp) (hrp : 0 < rp) (hp_le_c : rp ≤ rc)
    (hr_ge : rp ≤ p.1) (hu : p.2 ^ 2 < 1) (hDr : 0 < kdsDeltaR Λ M a p)
    (ha2 : a ^ 2 = l * (rm * rp * rc * (rm + rp + rc)))
    (h2M : 2 * M = l * ((rp + rc) * (rm + rp) * (rm + rc)))
    (h1 : 1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a ^ 2) :
    kdsPetrovDriftGpNormSq Λ M a p < 18 * kdsWeylWeightWL Λ M a p ∧
    kdsPetrovDriftGpNormSq Λ M a p < 20 * kdsWeylWeightWL Λ M a p := by
  have hΛ : 0 < Λ := by linarith
  have hr : 0 < p.1 := lt_of_lt_of_le hrp hr_ge
  have hrc : 0 < rc := lt_of_lt_of_le hrp hp_le_c
  have hla2 : (Λ / 3) * a ^ 2 < 1 / 4 := by
    have h := kds_vieta_la2_lt_quarter hl hrm hm_le_p hrp hp_le_c ha2 h1
    rw [hΛ_eq]; linarith
  have ha_lt_rp2 : a ^ 2 < rp ^ 2 :=
    kds_spin_sq_lt_horizon_sq hl hrm hm_le_p hrp hrc ha2 h1
  have ha_lt_r2 : a ^ 2 < p.1 ^ 2 := lt_of_lt_of_le ha_lt_rp2 (by nlinarith)
  have ha_lt_Mr : a ^ 2 < M * p.1 :=
    kds_spin_sq_lt_mass_mul_radius hl hrm hm_le_p hrp hrc hr_ge ha2 h2M
  have hpol := kds_gp_polar_sq_le_eighteen_quarter_three hΛ hla2 hr ha_lt_r2 hu
  have hrad := kds_gp_radial_sq_lt_eighteen hΛ hr hDr ha_lt_Mr
  have h18 : kdsPetrovDriftGpNormSq Λ M a p < 18 * kdsWeylWeightWL Λ M a p := by
    unfold kdsPetrovDriftGpNormSq kdsWeylWeightWL kdsAreaGradNormSq
    linarith
  have hWL_pos : 0 < kdsWeylWeightWL Λ M a p := by
    unfold kdsWeylWeightWL kdsAreaGradNormSq
    have hb := kdsPolarB_pos hu
    have hDu := kdsDeltaU_pos hΛ.le a p
    have hSig := kdsSigma_pos (a := a) hr
    have : 0 ≤ (kdsDeltaR Λ M a p / kdsSigma a p) *
        (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p)) ^ 2 := by positivity
    have : 0 ≤ (kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
        (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p)) ^ 2 := by positivity
    linarith
  exact ⟨h18, by linarith⟩

end TruthMines.Results.KerrDeSitterUniqueness
end
