module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Window
import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ExponentialMoment

/-!
# Two-sided Wick comparison at arbitrary offsets and orientations

A common placement for the two observations gives both small matrix
errors. A logarithmic cutoff on the actual energies controls the upper
tail. Only this step uses that all four side lengths are even.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core

variable {N : ℕ} {L b : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β : ℝ}

/-- Connected two-point function in a torus, with arbitrary orientations. -/
def finiteCovariance (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ)
    (p q : BoxPlaquette b) : ℝ :=
  wilsonExpectation N L β (fun U =>
    torusPlaqDefect β (onTorus L p) U * torusPlaqDefect β (onTorus L q) U) -
  wilsonExpectation N L β (torusPlaqDefect β (onTorus L p)) *
  wilsonExpectation N L β (torusPlaqDefect β (onTorus L q))

/-- The free energy covariance for N² − 1 independent Maxwell colours. -/
def wickValue (N : ℕ) (p q : BoxPlaquette b) : ℝ :=
  (((N ^ 2 - 1 : ℕ) : ℝ) / 2) * (infMaxwellEntry p q) ^ 2

private theorem Window.cov_bound {ι : Type} {p : ι → BoxPlaquette b}
    (W : Window N L β p) (i j : ι) (hN : 1 ≤ N)
    {s t K H : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : t ≤ s) (hK : 0 ≤ K)
    (hi : W.cost i ≤ t * s) (hj : W.cost j ≤ t * s)
    (hH : ∀ r : Plaquette4D L, wilsonExpectation N L β (fun U =>
      Real.exp (torusPlaqDefect β r U)) ≤ H) :
    let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
    wickValue N (p i) (p j) - 8 * (D + 1) ^ 2 * s ≤ finiteCovariance N L β (p i) (p j) ∧
    finiteCovariance N L β (p i) (p j) ≤ wickValue N (p i) (p j) +
      5 * (D + 1) ^ 2 * s + 2 * K * t + (2 * β) ^ 2 * Real.exp (-K) * (2 * H) := by
  intro D
  have hm (k : ι) : (∫ ω, Real.exp (energy (W.u k ω)) ∂W.P) ≤ H :=
    (W.law (fun v => Real.exp (v k)) (Real.continuous_exp.comp (continuous_apply k))).trans_le
      (hH (onTorus L (p k)))
  have he : (∫ ω, energy (W.u i ω) * energy (W.u j ω) ∂W.P) -
      (∫ ω, energy (W.u i ω) ∂W.P) * (∫ ω, energy (W.u j ω) ∂W.P) =
        finiteCovariance N L β (p i) (p j) := by
    rw [W.law (fun v => v i * v j) ((continuous_apply i).mul (continuous_apply j)),
      W.law (fun v => v i) (continuous_apply i), W.law (fun v => v j) (continuous_apply j)]
    rfl
  have hs2 : t * s ≤ s ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ht hs.le
  have low := covariance_ge_wick_sub_of_l2Coupling hN W.mp
    (continuous_suLinearPlaquetteMap N) (hsNormSq_suLinearPlaquetteMap hN)
    (W.u_meas i) (W.u_meas j) (W.u_bound i) (W.u_bound j)
    (W.row_norm i) (W.row_norm j) hs.le hs1 (hi.trans hs2) (hj.trans hs2)
  have high := wick_upper hN W.mp (continuous_suLinearPlaquetteMap N)
    (hsNormSq_suLinearPlaquetteMap hN) (W.u_meas i) (W.u_meas j)
    hs hs1 ht hK (W.u_bound i) (W.u_bound j) (W.row_norm i) (W.row_norm j)
    hi hj (hm i) (hm j)
  dsimp only at low
  unfold energy at he
  rw [he, W.gram] at low high
  exact ⟨low, high⟩

private theorem tail_identity (D : ℕ) (H : ℝ) (hβ : 0 < β) :
    (2 * β) ^ 2 * Real.exp (-((4 * (D : ℝ) + 3) * Real.log β)) *
      (2 * (H * β ^ (4 * D))) = 8 * H / β := by
  have he : Real.exp ((4 * (D : ℝ) + 3) * Real.log β) = β ^ (4 * D + 3) := by
    rw [show 4 * (D : ℝ) + 3 = ((4 * D + 3 : ℕ) : ℝ) from by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log hβ]
  rw [Real.exp_neg, he, pow_add]
  field_simp
  ring

private theorem clipping_bound {D : ℕ} {R H X Y : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (he : Real.exp 1 < β)
    (hl : Y - 8 * ((D : ℝ) + 1) ^ 2 * (2 * R * rate β) ≤ X)
    (hu : X ≤ Y + 5 * ((D : ℝ) + 1) ^ 2 * (2 * R * rate β) +
      2 * ((4 * (D : ℝ) + 3) * Real.log β) * (1 / β ^ ((1 : ℝ) / 48)) +
      (2 * β) ^ 2 * Real.exp (-((4 * (D : ℝ) + 3) * Real.log β)) *
        (2 * (H * β ^ (4 * D)))) :
    |X - Y| ≤ (16 * ((D : ℝ) + 1) ^ 2 * R + 2 * (4 * (D : ℝ) + 3) + 8 * H) * rate β := by
  have hβ := (Real.exp_pos 1).trans he
  have hβ1 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans he
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hR0 := zero_lt_one.trans_le hR
  have hr := rate_positive he
  have hz : β ^ ((1 : ℝ) / 48) ≤ β := Real.rpow_le_self_of_one_le hβ1.le (by norm_num)
  have hs : 1 / β ≤ rate β :=
    (one_div_le_one_div_of_le (by positivity) hz).trans (scale_le_rate he)
  rw [tail_identity _ _ hβ, show 8 * H / β = 8 * H * (1 / β) from by ring,
    show 2 * ((4 * (D : ℝ) + 3) * Real.log β) * (1 / β ^ ((1 : ℝ) / 48)) =
      2 * (4 * (D : ℝ) + 3) * rate β from by unfold rate; ring] at hu
  have hl1 : 0 ≤ (4 * (D : ℝ) + 3) * rate β := by positivity
  have hl2 : 0 ≤ H * rate β := by positivity
  have hl3 : 0 ≤ ((D : ℝ) + 1) ^ 2 * R * rate β := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu, hl1, hl2, hl3, mul_le_mul_of_nonneg_left hs hH.le]

/-- The uniform remainder is logarithmic times β to the power −1/48. -/
theorem covariance_finite (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, Even (L i)) →
        (∀ i, 8 * tileScale β + 8 ≤ L i) →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
        ∀ p q : BoxPlaquette b, |finiteCovariance N L β p q - wickValue N p q| ≤ C * rate β := by
  obtain ⟨R, hR, hj⟩ := joint_curvature hN
  obtain ⟨H, hH, hmoment⟩ := exponential_moment hN
  let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hR0 := zero_lt_one.trans_le hR
  refine ⟨16 * (D + 1) ^ 2 * R + 2 * (4 * D + 3) + 8 * H, by positivity, ?_⟩
  filter_upwards [hj, hmoment] with β hβ hmomentβ
  obtain ⟨he, _, hs, h⟩ := hβ
  intro L inst hev hL b hb p q
  let obs : Fin 2 → BoxPlaquette b := ![p, q]
  obtain ⟨W, hw⟩ := h L hL hb obs
  have hp := rate_positive he
  have ht := (scale_le_rate he).trans (le_mul_of_one_le_left hp.le
    (show 1 ≤ 2 * R from by linarith))
  let t := 1 / β ^ ((1 : ℝ) / 48)
  let s := 2 * R * rate β
  have hw' : W.cost 0 + W.cost 1 ≤ t * s := by
    simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at hw
    unfold t s
    linarith only [hw]
  have hi : W.cost 0 ≤ t * s := (le_add_of_nonneg_right (W.cost_nonneg 1)).trans hw'
  have hj' : W.cost 1 ≤ t * s := (le_add_of_nonneg_left (W.cost_nonneg 0)).trans hw'
  have h4 : ∀ i, 4 ≤ L i := fun i => by have := hL i; omega
  have hlog := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans he)
  have hK : 0 ≤ (4 * D + 3) * Real.log β := by positivity
  have hcov := W.cov_bound 0 1 (by omega) (by positivity) hs ht hK hi hj'
    (hmomentβ L hev h4)
  exact clipping_bound (D := N ^ 2 - 1) hH hR he hcov.1 hcov.2

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
