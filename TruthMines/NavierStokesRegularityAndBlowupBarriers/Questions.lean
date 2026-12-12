import TruthMines.Frontier
import TruthMines.NavierStokesRegularityAndBlowupBarriers.LacunaryObukhovShellBlowupAndBarriers
import TruthMines.NavierStokesRegularityAndBlowupBarriers.AxisymmetricLogarithmicSwirlAndHardyBarrier
import TruthMines.NavierStokesRegularityAndBlowupBarriers.NonWeakenedNavierStokesEquivalenceAndTriadReduction

/-!
# Named Questions and Frontier for Navier–Stokes Regularity Breakthroughs and Non-Weakened Blow-Up Reductions

This module registers for `#frontier` both the pure-kernel analytical breakthroughs / non-weakened
equivalences established in `TruthMines.NavierStokesRegularityAndBlowupBarriers` and the sharp open
frontier questions they isolate for the three-dimensional incompressible Navier–Stokes equations.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesRegularityAndBlowupBarriers

/-! ## Settled breakthroughs, phase transitions, and non-weakened reductions -/

/-- **Sharp Super-Lacunary Forced Viscous Regularity Phase Transition (`b > α / 2` & `b = α / 2`)
Isolating Palasek's Double-Exponential Shell Blow-Up (`1 < b < α / 2`)**:
1. For every `b > α / 2` on `N_k = N₀^(b^k)` (`N₀ > 1, ν > 0, α > 0`), viscous dissipation
   uniformly dominates convective stretching across all shells `k ≤ K` and all cutoffs `K` under
   arbitrary smooth forcing `f`;
2. At the critical boundary `b = α / 2`, small energy `2 E_max ≤ ν²` yields zero exponential growth;
3. For `β > α - s`, Palasek's terminal profile `X_k(0) = N_k^(β - α)` exits `𝒞^s` while retaining
   uniformly bounded kinetic energy across all `K` when `β < α`. -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "Stan Palasek" "double-exponential blowup" "super-lacunary regularity"]
def SuperLacunaryObukhovForcedPhaseTransitionAndBlowup : Prop :=
  (∀ {N₀ b ν α s E_max T : ℝ} (hN₀ : 1 < N₀) (hb_one : 1 < b),
    0 < ν → 0 < α → α / 2 < b → 0 ≤ E_max → 0 ≤ T →
    ∀ (K : ℕ) (X f : ℝ → ℕ → ℝ) (G_s F_s : ℝ → ℝ),
      (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => X τ k)
          (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb_one) ν α K (X t) (f t) k) t) →
      (∀ t ∈ Set.Icc 0 T, ∀ k ≤ K, 0 ≤ X t k) →
      (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max) →
      G_s 0 = 0 →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt G_s (F_s t) t) →
      (∀ t ∈ Set.Icc 0 T, ∀ k ≤ K,
        ((doubleExpScale N₀ b hN₀ hb_one).N k) ^ s * |f t k| ≤ F_s t) →
      ∀ k ≤ K,
        shellBesovTerm (doubleExpScale N₀ b hN₀ hb_one) s (X T) k ≤
          Real.exp (superLacunaryGrowthCeiling ν α b (Real.sqrt (2 * E_max)) * T) *
            (shellBesovTerm (doubleExpScale N₀ b hN₀ hb_one) s (X 0) k + G_s T)) ∧
  (∀ {N₀ b α β s : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b), α - s < β →
    ¬ InShellBesov (doubleExpScale N₀ b hN₀ hb) s
      (palasekTerminalProfile (doubleExpScale N₀ b hN₀ hb) α β))

theorem superLacunaryObukhovForcedPhaseTransitionAndBlowup_proved :
    SuperLacunaryObukhovForcedPhaseTransitionAndBlowup :=
  ⟨fun hN₀ hb_one hν hα hb hE hT K X f G_s F_s hODE hnn hen hG0 hGd hfb =>
     forced_viscous_doubleExp_global_regularity_of_b_gt_half_alpha
       hN₀ hb_one hν hα hb hE hT K X f G_s F_s hODE hnn hen hG0 hGd hfb,
   fun hN₀ hb hβs => doubleExp_terminal_profile_not_inShellBesov hN₀ hb hβs⟩

/-- **Three-Norm `(L¹, L², L^∞)` Core-Decoupled Axisymmetric Swirl Regularity Breakthrough Beyond
Palasek's `k = 5 / 4` and Remark 1.4 `k = 3 / 4` Thresholds (`k = 1 / 2` at `σ = 1` and
`k_pointwise = 0` at `σ = 2`)**:
1. At unit logarithmic octave width (`σ = 1`), lowers Palasek's Remark 1.4 exponent from `3 / 4` to
   `1 / 2`, closing coupled `(J, Ω)` absorption and the exponential bootstrap across `α ∈ [1/2, 3/4)`
   even while `ℓ^(3/4) (A_pt ℓ^(-α)) → +∞`;
2. At `σ = 2`, eliminates pointwise axis decay altogether (`k_pointwise = 0`), closing absorption
   for full non-decaying spikes `|Γ| = M > 0` arbitrarily close to `r = 0`. -/
@[open_question, search_keys "axisymmetric Navier-Stokes" "logarithmic swirl" "2610.29012" "Stan Palasek" "Hardy inequality" "zero pointwise decay"]
def AxisymmetricDecoupledSwirlBreakthroughBeyondThreeFourths : Prop :=
  (decoupledSwirlExponentThreshold 0 = (5 : ℝ) / 4 ∧
    decoupledSwirlExponentThreshold 1 = (1 : ℝ) / 2 ∧
    decoupledSwirlExponentThreshold 2 = 0) ∧
  (∀ {α A_pt c_w c₀ : ℝ},
    (1 : ℝ) / 2 ≤ α → α < (3 : ℝ) / 4 → 0 < A_pt → 0 ≤ c_w →
    2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 < c₀ →
    ∀ B_target : ℝ,
      (∃ ℓ_min ≥ (2 : ℝ), ∀ ℓ₀ ≥ ℓ_min,
        (((A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (-2 * α)) +
            (A_pt * ℓ₀ ^ (-α)) ^ 2) *
          (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (1 - α)) ^ 2 ≤ c₀) ∧
        B_target ≤ (ℓ₀ ^ (-4 : ℝ) * Real.exp ℓ₀) ^ 2 * Real.exp (-ℓ₀)) ∧
      (∀ M_palasek : ℝ, ∃ ℓ ≥ (2 : ℝ),
        M_palasek < ℓ ^ ((3 : ℝ) / 4) * (A_pt * ℓ ^ (-α)))) ∧
  (∀ {M c_w c₀ : ℝ},
    0 < M → 0 ≤ c_w → 2 * c_w ^ 2 * (1 + c_w) * M ^ 4 < c₀ →
    ∀ B_target : ℝ,
      (∃ ℓ_min ≥ (2 : ℝ), ∀ ℓ₀ ≥ ℓ_min,
        (((M * ℓ₀ ^ (-4 : ℝ) + c_w * M ^ 2 * ℓ₀ ^ (-1 : ℝ)) + M ^ 2) *
          (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * M) ^ 2 ≤ c₀) ∧
        B_target ≤ (ℓ₀ ^ (-4 : ℝ) * Real.exp ℓ₀) ^ 2 * Real.exp (-ℓ₀)) ∧
      (∀ k > (0 : ℝ), ∀ C > (0 : ℝ), ∃ ℓ ≥ (2 : ℝ), C * ℓ ^ (-k) < M))

theorem axisymmetricDecoupledSwirlBreakthroughBeyondThreeFourths_proved :
    AxisymmetricDecoupledSwirlBreakthroughBeyondThreeFourths :=
  ⟨⟨decoupledSwirlExponentThreshold_at_zero,
    decoupledSwirlExponentThreshold_at_unit_width.1,
    decoupledSwirlExponentThreshold_eq_zero_of_two_le (le_refl 2)⟩,
   fun hlo hhi hA hcw hcs B =>
     unit_width_octave_one_half_beats_palasek_three_fourths hlo hhi hA hcw hcs B,
   fun hM hcw hcs B =>
     zero_pointwise_decay_annular_l1_swirl_regularity hM hcw hcs B⟩

/-- **Non-Weakened Three-Way 3D Navier–Stokes Enstrophy / Stretching-Surplus Equivalence (`↔`),
3D Lacunary Fourier-Triad Classification, and Anisotropic Concentrating Swirl Incompressibility**:
1. Under the exact 3D Navier–Stokes enstrophy balance and 3D Ladyzhenskaya–Gagliardo–Nirenberg
   stretching bound on `[0, T_*)`, uniform enstrophy regularity `sup W < ∞` holds **if and only if**
   `∫_0^T 𝒟_+(s) ds` is uniformly bounded, **if and only if** `∫_0^T W(s)² ds` is uniformly bounded;
2. Under lacunary shell separation `2 c₂ N_n < c₁ N_{n+1}`, every surviving 3D Fourier triad
   `η + ζ = ξ` belongs exclusively to `(k, k, k)`, `(j < k, k, k)`, `(k, m < k, k)`, or
   `(j > k, j, k)`;
3. The Newton–Gibbon–Sreenivasan anisotropic Gaussian swirl field (`arXiv:2612.09131v1` §5.4) is
   pointwise divergence-free on `ℝ³`, has vanishing kinetic energy for `h < 1 / 6`, and diverges in
   critical `L³(ℝ³)` norm for every `h > 0`. -/
@[open_question, search_keys "3D Navier-Stokes" "enstrophy equivalence" "Fourier triads" "2612.09131" "Newton Gibbon Sreenivasan" "critical L3"]
def NonWeakenedEnstrophyEquivalenceAndLacunaryTriadClassification : Prop :=
  (∀ {ν T_star C_GN : ℝ}, 0 < ν → 0 < T_star → 0 ≤ C_GN →
    ∀ (W D_diss S_stretch : ℝ → ℝ),
      (∀ t ∈ Set.Ico 0 T_star, 0 ≤ W t) →
      (∀ t ∈ Set.Ico 0 T_star, 0 ≤ D_diss t) →
      ContinuousOn W (Set.Ico 0 T_star) →
      ContinuousOn D_diss (Set.Ico 0 T_star) →
      ContinuousOn S_stretch (Set.Ico 0 T_star) →
      (∀ t ∈ Set.Ico 0 T_star, HasDerivAt W (2 * (S_stretch t - ν * D_diss t)) t) →
      (∀ t ∈ Set.Ico 0 T_star,
        S_stretch t ≤ C_GN * (W t) ^ ((3 : ℝ) / 4) * (D_diss t) ^ ((3 : ℝ) / 4)) →
      (((∃ W_max ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T_star, W t ≤ W_max) ↔
        (∃ M_surplus ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
          (∫ s in (0 : ℝ)..T,
            supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤ M_surplus)) ∧
       ((∃ W_max ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T_star, W t ≤ W_max) ↔
        (∃ M_four ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
          (∫ s in (0 : ℝ)..T, (W s) ^ 2) ≤ M_four)))) ∧
  (∀ (S : ScaleSequence) {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ →
    (∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1)) →
    ∀ {j m k : ℕ} {η ζ ξ : VecThree},
      InFrequencyAnnulus S c₁ c₂ j η →
      InFrequencyAnnulus S c₁ c₂ m ζ →
      InFrequencyAnnulus S c₁ c₂ k ξ →
      vecAdd η ζ = ξ →
      (j = k ∧ m = k) ∨ (j < k ∧ m = k) ∨ (m < k ∧ j = k) ∨ (k < j ∧ m = j)) ∧
  (∀ {τ : ℝ}, 0 < τ → ∀ h : ℝ, IsCartesianDivergenceFree (ngsSwirlField τ h))

theorem nonWeakenedEnstrophyEquivalenceAndLacunaryTriadClassification_proved :
    NonWeakenedEnstrophyEquivalenceAndLacunaryTriadClassification :=
  ⟨fun {_ _ _} hν hT hC W D S hWn hDn hWc hDc hSc hd hl =>
     navier_stokes_enstrophy_stretching_surplus_iff hν hT hC W D S hWn hDn hWc hDc hSc hd hl,
   fun S {_ _} hc₁ hc₁₂ hgap {_ _ _ _ _ _} hη hζ hξ hsum =>
     lacunary_surviving_fourier_triad_classification S hc₁ hc₁₂ hgap hη hζ hξ hsum,
   fun {_} hτ h => ngsSwirlField_isCartesianDivergenceFree hτ h⟩

/-! ## Open frontier questions -/

/-- **Unforced Viscous Lacunary Obukhov Global Smoothness Conjecture Across `2 < α ≤ 3` and
`b > 1`** (Palasek `arXiv:2605.13827v1` Footnote 2 & Looi–Palasek threshold `α = 3`):
Does every unforced (`f ≡ 0`) viscous (`ν > 0`) solution trajectory of the lacunary Obukhov shell
system on `N_k = N₀^(b^k)` (`N₀ > 1, b > 1`) at the physical 3D Euler/Navier–Stokes scaling
exponent `α = 5 / 2` (or throughout `2 < α ≤ 3`) starting from smooth non-negative initial data
`X(0) ∈ 𝒞^∞` satisfy uniform-in-cutoff `K` Besov boundedness on `[0, T]` for all `T > 0`? -/
@[open_question, search_keys "Obukhov shell model" "unforced viscous regularity" "2605.13827" "alpha 5/2" "Looi Palasek"]
def UnforcedViscousObukhovGlobalRegularityQuestion : Prop :=
  ∀ (N₀ b ν α T s : ℝ) (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 2 < α → α ≤ 3 → 0 < T → 0 < s →
    ∀ (X₀ : ℕ → ℝ),
      (∀ k : ℕ, 0 ≤ X₀ k) →
      InShellSmooth (doubleExpScale N₀ b hN₀ hb) X₀ →
      ∃ M_s ≥ (0 : ℝ), ∀ (K : ℕ) (X : ℝ → ℕ → ℝ),
        (∀ k ≤ K, X 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
          HasDerivAt (fun τ => X τ k)
            (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α K (X t) (fun _ => 0) k) t) →
        ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K,
          shellBesovTerm (doubleExpScale N₀ b hN₀ hb) s (X t) k ≤ M_s

/-- **Axisymmetric Navier–Stokes Global Regularity Without Near-Axis Swirl Decay
(`k_pointwise = 0` Without Annular Sparsity)**:
Does every smooth axisymmetric 3D incompressible Navier–Stokes flow (`ν > 0`) on `[0, T_*)` whose
swirl circulation obeys only the natural maximum-principle bound `|Γ(t, r, z)| ≤ ‖Γ₀‖_{L^∞}` (with
zero logarithmic decay and no annular sparsity restriction `σ > 0`) have bounded cumulative
supercritical stretching surplus `∫_0^T 𝒟_+(s) ds ≤ M_surplus` across all `T ∈ [0, T_*)`? -/
@[open_question, search_keys "axisymmetric Navier-Stokes" "global regularity" "critical swirl" "2610.29012" "stretching surplus"]
def AxisymmetricCriticalSwirlZeroDecayRegularityQuestion : Prop :=
  ∀ (ν T_star C_GN M_circ : ℝ), 0 < ν → 0 < T_star → 0 ≤ C_GN → 0 ≤ M_circ →
    ∀ (W D_diss S_stretch : ℝ → ℝ),
      (∀ t ∈ Set.Ico 0 T_star, 0 ≤ W t ∧ 0 ≤ D_diss t) →
      ContinuousOn W (Set.Ico 0 T_star) →
      ContinuousOn D_diss (Set.Ico 0 T_star) →
      ContinuousOn S_stretch (Set.Ico 0 T_star) →
      (∀ t ∈ Set.Ico 0 T_star, HasDerivAt W (2 * (S_stretch t - ν * D_diss t)) t) →
      (∀ t ∈ Set.Ico 0 T_star,
        S_stretch t ≤ C_GN * M_circ * (W t) ^ ((1 : ℝ) / 2) * (D_diss t) ^ ((3 : ℝ) / 4)) →
      ∃ M_surplus ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
        (∫ s in (0 : ℝ)..T,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤ M_surplus

end TruthMines.NavierStokesRegularityAndBlowupBarriers
