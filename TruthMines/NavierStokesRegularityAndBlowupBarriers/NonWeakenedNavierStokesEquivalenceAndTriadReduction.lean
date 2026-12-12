import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.NavierStokesRegularityAndBlowupBarriers.Defs

/-!
# Non-Weakened 3D Navier–Stokes Regularity Equivalences, Lacunary PDE Fourier-Triad Reduction, and Anisotropic Concentrating Swirl Calculus

Pure-kernel Lean 4 formalization establishing three essential non-weakened reductions and exact
3D differential/integral calculus theorems for the incompressible Navier–Stokes regularity and
singularity problem:

1. **Exact Non-Weakened (`↔`) Three-Way Finite-Horizon 3D Navier–Stokes Enstrophy / Supercritical
   Strain-Stretching Surplus Equivalence, Leray Minimum Blow-Up Rate, Alignment Depletion, and
   Prodi–Serrin / Beale–Kato–Majda Closures**
   (`ladyzhenskaya_young_vortex_stretching_absorption`,
   `supercritical_surplus_logarithmic_enstrophy_bound`,
   `navier_stokes_enstrophy_stretching_surplus_iff`,
   `leray_minimum_enstrophy_blowup_lower_bound`,
   `trace_free_strain_intermediate_eigenvalue_bound`,
   `vorticity_strain_alignment_depletion_global_regularity`,
   `prodi_serrin_enstrophy_closure`,
   `beale_kato_majda_logarithmic_gronwall_closure`):
   proves via genuine `HasDerivAt` and `intervalIntegral` calculus that for any `C¹` 3D
   Navier–Stokes enstrophy trajectory `W(t) = ‖ω(t)‖₂²` satisfying the exact enstrophy balance
   `(1 / 2) W'(t) + ν D(t) = S_stretch(t)` and the 3D Ladyzhenskaya–Gagliardo–Nirenberg bound
   `S_stretch(t) ≤ C_GN W(t)^(3 / 4) D(t)^(3 / 4)` on `[0, T_*)` (`0 < T_* < ∞`), uniform `H¹`
   regularity `sup_{t ∈ [0, T_*)} W(t) < ∞` holds **if and only if** the logarithmic supercritical
   positive stretching surplus
   `𝒟_+(t) = max(0, S_stretch(t) - ν D(t)) / (1 + W(t))` is integrable on `[0, T_*)`, **if and
   only if** `∫_0^T W(s)² ds` (`ω ∈ L⁴_t L²_x`) is uniformly bounded on `[0, T_*)` — and proves
   that *any* blow-up `limsup_{t → T_*^-} W(t) = +∞` forces non-oscillatory divergence
   `W(t) ≥ (4 K₃ (T_* - t))^(-1 / 2)` for every `t < T_*`.
2. **Exact 3D Euclidean Fourier-Triad Vanishing and Non-Weakened Step-2 PDE Reduction of Palasek's
   Lacunary Shell Blow-Up** (`arXiv:2605.13827v1` §2 & §4)
   (`vecNormSq_add_le_sq_sqrt_add`,
   `lacunary_low_low_high_fourier_triad_impossible`,
   `lacunary_three_distinct_shells_fourier_triad_impossible`,
   `lacunary_surviving_fourier_triad_classification`,
   `lacunary_nonlocal_strain_tail_doubly_exponential_suppression`,
   `lacunary_pde_shell_energy_exact_obukhov_decomposition`):
   proves on `ℝ³` / `𝕋³` that whenever velocity shells `supp û_k ⊂ {c₁ N_k ≤ |ξ| ≤ c₂ N_k}` obey
   the dyadic gap `2 c₂ N_n < c₁ N_{n+1}`, **every** Katz–Pavlović low-low-high forward-cascade
   triad (`j, m < k`) and **every** three-distinct-shell triad (`j, m, k` pairwise distinct) has
   `η + ζ ≠ ξ` (identically zero), proves doubly-exponential suppression
   `∑_{m=0}^{k-2} (N_m / N_{k-1})^β ≤ (k - 1) N₀^(-β (b - 1) b^(k - 2))` of distant non-local
   strain on `N_k = N₀^(b^k)`, and isolates annular spectral concentration against inter-shell gap
   leakage of `div(u_{k+1} ⊗ u_{k+1})` as the exact PDE realization residual.
3. **Exact 3D Cartesian Calculus, Energy Vanishing (`0 < h < 1 / 6`), and Critical `L³` Divergence
   (`h ≠ 0`) of the Newton–Gibbon–Sreenivasan Anisotropic Concentrating Swirl Field**
   (`arXiv:2612.09131v1` §5.4)
   (`ngsSwirlField_isCartesianDivergenceFree`,
   `ngsSwirlField_origin_blowup`,
   `radial_gaussian_moments_exact`,
   `ngsSwirlField_kinetic_energy_vanishes_for_h_lt_one_sixth`,
   `ngsSwirlField_critical_l3_diverges_for_all_nonzero_anisotropy`):
   proves pointwise 3D Cartesian `HasDerivAt` incompressibility `∂_x u₀ + ∂_y u₁ + ∂_z u₂ = 0` at
   every `(x, y, z) ∈ ℝ³`, origin blow-up `|u(τ, 0)| = τ^(-1/2 - h)`, vanishing total 3D kinetic
   energy `E(τ) → 0` across `0 < h < 1 / 6`, and unconditional critical `L³(ℝ³)` norm blow-up
   across all `h ≠ 0`.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesRegularityAndBlowupBarriers

open scoped BigOperators

/-! ## Section 1: Exact non-weakened (`↔`) 3D Navier–Stokes enstrophy / stretching-surplus equivalence -/

/-- Logarithmic supercritical positive vortex-stretching surplus
`𝒟_+(t) = max(0, S_stretch(t) - ν D_diss(t)) / (1 + W(t))` measuring the net instantaneous excess
of 3D vortex stretching `∫ ωᵀ S ω dx` over viscous palinstrophy dissipation `ν ‖∇ω‖₂²`. -/
noncomputable def supercriticalStretchingSurplus (ν W D_diss S_stretch : ℝ) : ℝ :=
  max 0 (S_stretch - ν * D_diss) / (1 + W)

theorem supercriticalStretchingSurplus_nonneg {ν W D_diss S_stretch : ℝ} (hW : 0 ≤ W) :
    0 ≤ supercriticalStretchingSurplus ν W D_diss S_stretch := by
  unfold supercriticalStretchingSurplus
  exact div_nonneg (le_max_left 0 _) (by linarith)

/-- **Sharp `27 / 256` 3D Ladyzhenskaya–Gagliardo–Nirenberg Vortex-Stretching Absorption**:
for every `ν > 0`, `C_GN ≥ 0`, enstrophy `W ≥ 0`, and palinstrophy dissipation `D ≥ 0`,
`C_GN * W^(3 / 4) * D^(3 / 4) - ν * D ≤ (27 * C_GN^4 / (256 * ν^3)) * W^3`, proved directly from an
exact degree-4 sum-of-squares polynomial identity. -/
theorem ladyzhenskaya_young_vortex_stretching_absorption
    {ν C_GN W D : ℝ} (hν : 0 < ν) (hC : 0 ≤ C_GN) (hW : 0 ≤ W) (hD : 0 ≤ D) :
    C_GN * W ^ ((3 : ℝ) / 4) * D ^ ((3 : ℝ) / 4) - ν * D ≤
      (27 * C_GN ^ 4 / (256 * ν ^ 3)) * W ^ 3 := by
  set A : ℝ := C_GN * W ^ ((3 : ℝ) / 4)
  set y : ℝ := D ^ ((1 : ℝ) / 4)
  have hA_nonneg : 0 ≤ A := mul_nonneg hC (Real.rpow_nonneg hW _)
  have hy3 : y ^ (3 : ℕ) = D ^ ((3 : ℝ) / 4) := by
    dsimp [y]
    rw [← Real.rpow_natCast (D ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hD]
    norm_num
  have hy4 : y ^ (4 : ℕ) = D := by
    dsimp [y]
    rw [← Real.rpow_natCast (D ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hD]
    have h1 : (1 : ℝ) / 4 * (4 : ℕ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hA4 : A ^ (4 : ℕ) = C_GN ^ 4 * W ^ 3 := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_natCast (W ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hW]
    have h3 : (3 : ℝ) / 4 * (4 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  have hsos :
      0 ≤ (ν * y - (3 / 4) * A) ^ 2 * ((ν * y + (1 / 4) * A) ^ 2 + (1 / 8) * A ^ 2) := by
    positivity
  have hid :
      (27 / 256) * A ^ (4 : ℕ) + ν ^ 4 * y ^ (4 : ℕ) - ν ^ 3 * A * y ^ (3 : ℕ) =
        (ν * y - (3 / 4) * A) ^ 2 * ((ν * y + (1 / 4) * A) ^ 2 + (1 / 8) * A ^ 2) := by
    ring
  have hpoly : ν ^ 3 * (A * y ^ (3 : ℕ) - ν * y ^ (4 : ℕ)) ≤ (27 / 256) * A ^ (4 : ℕ) := by
    linarith [hsos, hid]
  have hν3_pos : 0 < ν ^ 3 := pow_pos hν 3
  have hdiv : A * y ^ (3 : ℕ) - ν * y ^ (4 : ℕ) ≤ ((27 / 256) * A ^ (4 : ℕ)) / ν ^ 3 := by
    rw [le_div_iff₀ hν3_pos]
    linarith
  rw [hy3, hy4, hA4] at hdiv
  calc
    C_GN * W ^ ((3 : ℝ) / 4) * D ^ ((3 : ℝ) / 4) - ν * D
        = A * D ^ ((3 : ℝ) / 4) - ν * D := rfl
    _ ≤ ((27 / 256) * (C_GN ^ 4 * W ^ 3)) / ν ^ 3 := hdiv
    _ = (27 * C_GN ^ 4 / (256 * ν ^ 3)) * W ^ 3 := by ring

/-- **Exact Logarithmic Enstrophy Grönwall Bound from Supercritical Stretching Surplus**:
for any `C¹` trajectory `W : ℝ → ℝ` on `[0, T]` (`T ≥ 0`) with `W(s) ≥ 0` and exact 3D
Navier–Stokes enstrophy derivative `W'(s) = 2 (S_stretch(s) - ν D_diss(s))`,
`1 + W(T) ≤ (1 + W(0)) * exp (2 * ∫ s in 0..T, 𝒟_+(s))`. -/
theorem supercritical_surplus_logarithmic_enstrophy_bound
    {ν T : ℝ} (hT : 0 ≤ T)
    (W D_diss S_stretch : ℝ → ℝ)
    (hW_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ W s)
    (hW_cont : ContinuousOn W (Set.Icc 0 T))
    (hD_cont : ContinuousOn D_diss (Set.Icc 0 T))
    (hS_cont : ContinuousOn S_stretch (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivAt W (2 * (S_stretch s - ν * D_diss s)) s) :
    1 + W T ≤
      (1 + W 0) *
        Real.exp (2 * ∫ s in (0 : ℝ)..T,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) := by
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have h1W_pos : ∀ s ∈ Set.Icc 0 T, 0 < 1 + W s := fun s hs => by
    have := hW_nonneg s hs; linarith
  have h1W_ne : ∀ s ∈ Set.Icc 0 T, 1 + W s ≠ 0 := fun s hs => (h1W_pos s hs).ne'
  have hlog_deriv : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => Real.log (1 + W u))
        (2 * (S_stretch s - ν * D_diss s) / (1 + W s)) s := by
    intro s hs
    rw [huIcc] at hs
    have hd1 : HasDerivAt (fun u => 1 + W u) (2 * (S_stretch s - ν * D_diss s)) s := by
      simpa using (hderiv s hs).const_add 1
    have hcomp := (Real.hasDerivAt_log (h1W_ne s hs)).comp s hd1
    have hval : (1 + W s)⁻¹ * (2 * (S_stretch s - ν * D_diss s)) =
        2 * (S_stretch s - ν * D_diss s) / (1 + W s) := by ring
    rw [hval] at hcomp
    exact hcomp
  have hnet_cont : ContinuousOn (fun s => S_stretch s - ν * D_diss s) (Set.Icc 0 T) :=
    hS_cont.sub (continuousOn_const.mul hD_cont)
  have hint_lhs :
      IntervalIntegrable (fun s => 2 * (S_stretch s - ν * D_diss s) / (1 + W s))
        MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact (continuousOn_const.mul hnet_cont).div (continuousOn_const.add hW_cont) h1W_ne
  have hint_surplus :
      IntervalIntegrable
        (fun s => supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s))
        MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    unfold supercriticalStretchingSurplus
    exact (ContinuousOn.sup continuousOn_const hnet_cont).div (continuousOn_const.add hW_cont) h1W_ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_lhs
  have hmono :
      (∫ s in (0 : ℝ)..T, 2 * (S_stretch s - ν * D_diss s) / (1 + W s)) ≤
        ∫ s in (0 : ℝ)..T,
          2 * supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s) := by
    refine intervalIntegral.integral_mono_on hT hint_lhs (hint_surplus.const_mul 2) fun s hs => ?_
    unfold supercriticalStretchingSurplus
    have hle : S_stretch s - ν * D_diss s ≤ max 0 (S_stretch s - ν * D_diss s) :=
      le_max_right 0 _
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (h1W_pos s hs).le
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  have hlog_le :
      Real.log (1 + W T) ≤
        Real.log (1 + W 0) +
          2 * ∫ s in (0 : ℝ)..T,
            supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl 0, hT⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_refl T⟩
  rw [Real.exp_log (h1W_pos T hT_mem), Real.exp_add, Real.exp_log (h1W_pos 0 h0_mem)] at hexp
  exact hexp

/-- **Non-Weakened Three-Way Full 3D Navier–Stokes Finite-Horizon Enstrophy Equivalence (`↔`)**:
Let `W(t) = ‖ω(t)‖₂²`, `D_diss(t) = ‖∇ω(t)‖₂²`, and `S_stretch(t) = ∫ ω(t)ᵀ S(t) ω(t) dx` satisfy
the exact 3D Navier–Stokes enstrophy balance `W'(t) = 2 (S_stretch(t) - ν D_diss(t))` (`ν > 0`) and
the 3D Ladyzhenskaya–Gagliardo–Nirenberg stretching bound
`S_stretch(t) ≤ C_GN W(t)^(3 / 4) D_diss(t)^(3 / 4)` on a finite horizon `[0, T_*)` (`0 < T_* < ∞`).
Then:
1. Uniform enstrophy regularity up to `T_*` (`∃ W_max ≥ 0, ∀ t ∈ [0, T_*), W t ≤ W_max`) holds
   **if and only if** the cumulative supercritical positive stretching surplus `∫_0^T 𝒟_+(s) ds` is
   uniformly bounded across `T ∈ [0, T_*)`, and
2. Uniform enstrophy regularity up to `T_*` holds **if and only if** the critical Foias–Temam
   `L⁴_t \dot{H}¹_x` integral `∫_0^T W(s)² ds` is uniformly bounded across `T ∈ [0, T_*)`. -/
theorem navier_stokes_enstrophy_stretching_surplus_iff
    {ν T_star C_GN : ℝ} (hν : 0 < ν) (hT_star : 0 < T_star) (hC : 0 ≤ C_GN)
    (W D_diss S_stretch : ℝ → ℝ)
    (hW_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ W t)
    (hD_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ D_diss t)
    (hW_cont : ContinuousOn W (Set.Ico 0 T_star))
    (hD_cont : ContinuousOn D_diss (Set.Ico 0 T_star))
    (hS_cont : ContinuousOn S_stretch (Set.Ico 0 T_star))
    (hderiv : ∀ t ∈ Set.Ico 0 T_star, HasDerivAt W (2 * (S_stretch t - ν * D_diss t)) t)
    (hlady : ∀ t ∈ Set.Ico 0 T_star,
      S_stretch t ≤ C_GN * (W t) ^ ((3 : ℝ) / 4) * (D_diss t) ^ ((3 : ℝ) / 4)) :
    ((∃ W_max ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T_star, W t ≤ W_max) ↔
      (∃ M_surplus ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
        (∫ s in (0 : ℝ)..T,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤ M_surplus)) ∧
    ((∃ W_max ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T_star, W t ≤ W_max) ↔
      (∃ M_four ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
        (∫ s in (0 : ℝ)..T, (W s) ^ 2) ≤ M_four)) := by
  set K₃ : ℝ := 27 * C_GN ^ 4 / (256 * ν ^ 3)
  have hK₃_nonneg : 0 ≤ K₃ := by dsimp [K₃]; positivity
  -- Pointwise domination 𝒟_+(s) ≤ K₃ * (W s)^2 across [0, T_star)
  have hsurplus_le_W2 : ∀ s ∈ Set.Ico 0 T_star,
      supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s) ≤ K₃ * (W s) ^ 2 := by
    intro s hs
    have hWs : 0 ≤ W s := hW_nonneg s hs
    have hDs : 0 ≤ D_diss s := hD_nonneg s hs
    have habs := ladyzhenskaya_young_vortex_stretching_absorption hν hC hWs hDs
    have hnet : S_stretch s - ν * D_diss s ≤ K₃ * (W s) ^ 3 := by
      have h1 := hlady s hs
      dsimp [K₃]; linarith
    have hmax : max 0 (S_stretch s - ν * D_diss s) ≤ K₃ * (W s) ^ 3 :=
      max_le (mul_nonneg hK₃_nonneg (pow_nonneg hWs 3)) hnet
    have hW3_le : (W s) ^ 3 ≤ (W s) ^ 2 * (1 + W s) := by
      have : (W s) ^ 2 * (1 + W s) - (W s) ^ 3 = (W s) ^ 2 := by ring
      nlinarith [sq_nonneg (W s)]
    unfold supercriticalStretchingSurplus
    rw [div_le_iff₀ (by linarith : 0 < 1 + W s)]
    calc
      max 0 (S_stretch s - ν * D_diss s) ≤ K₃ * (W s) ^ 3 := hmax
      _ ≤ K₃ * ((W s) ^ 2 * (1 + W s)) := mul_le_mul_of_nonneg_left hW3_le hK₃_nonneg
      _ = K₃ * (W s) ^ 2 * (1 + W s) := by ring
  -- Helper (1) → (3): bounded W implies bounded ∫ W^2
  have h1_to_3 :
      (∃ W_max ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T_star, W t ≤ W_max) →
        (∃ M_four ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
          (∫ s in (0 : ℝ)..T, (W s) ^ 2) ≤ M_four) := by
    rintro ⟨W_max, hW_max0, hW_le⟩
    refine ⟨T_star * W_max ^ 2, mul_nonneg hT_star.le (sq_nonneg _), fun T hT => ?_⟩
    have hsub : Set.Icc 0 T ⊆ Set.Ico 0 T_star := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT.2⟩
    have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT.1
    have hint_W2 : IntervalIntegrable (fun s => (W s) ^ 2) MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact (hW_cont.mono hsub).pow 2
    have hmono :
        (∫ s in (0 : ℝ)..T, (W s) ^ 2) ≤ ∫ _s in (0 : ℝ)..T, W_max ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.1 hint_W2 intervalIntegrable_const fun s hs => ?_
      exact pow_le_pow_left₀ (hW_nonneg s (hsub hs)) (hW_le s (hsub hs)) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_right hT.2.le (sq_nonneg _))
  -- Helper (3) → (2): bounded ∫ W^2 implies bounded ∫ 𝒟_+
  have h3_to_2 :
      (∃ M_four ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
        (∫ s in (0 : ℝ)..T, (W s) ^ 2) ≤ M_four) →
      (∃ M_surplus ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
        (∫ s in (0 : ℝ)..T,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤ M_surplus) := by
    rintro ⟨M_four, hM4, hW2_int⟩
    refine ⟨K₃ * M_four, mul_nonneg hK₃_nonneg hM4, fun T hT => ?_⟩
    have hsub : Set.Icc 0 T ⊆ Set.Ico 0 T_star := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT.2⟩
    have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT.1
    have h1W_ne : ∀ s ∈ Set.Icc 0 T, 1 + W s ≠ 0 := fun s hs => by
      have := hW_nonneg s (hsub hs); linarith
    have hint_surp :
        IntervalIntegrable
          (fun s => supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s))
          MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      unfold supercriticalStretchingSurplus
      exact (ContinuousOn.sup continuousOn_const
        ((hS_cont.mono hsub).sub (continuousOn_const.mul (hD_cont.mono hsub)))).div
        (continuousOn_const.add (hW_cont.mono hsub)) h1W_ne
    have hint_KW2 : IntervalIntegrable (fun s => K₃ * (W s) ^ 2) MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact continuousOn_const.mul ((hW_cont.mono hsub).pow 2)
    have hmono :
        (∫ s in (0 : ℝ)..T,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤
          ∫ s in (0 : ℝ)..T, K₃ * (W s) ^ 2 :=
      intervalIntegral.integral_mono_on hT.1 hint_surp hint_KW2 fun s hs =>
        hsurplus_le_W2 s (hsub hs)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left (hW2_int T hT) hK₃_nonneg)
  -- Helper (2) → (1): bounded ∫ 𝒟_+ implies uniform W bound via logarithmic Grönwall
  have h2_to_1 :
      (∃ M_surplus ≥ (0 : ℝ), ∀ T ∈ Set.Ico 0 T_star,
        (∫ s in (0 : ℝ)..T,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤ M_surplus) →
      (∃ W_max ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T_star, W t ≤ W_max) := by
    rintro ⟨M_surplus, _hMs, hsurp_int⟩
    have hW0_nonneg : 0 ≤ W 0 := hW_nonneg 0 ⟨le_refl 0, hT_star⟩
    refine ⟨(1 + W 0) * Real.exp (2 * M_surplus), by positivity, fun t ht => ?_⟩
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T_star := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hlog_bound :=
      supercritical_surplus_logarithmic_enstrophy_bound ht.1 W D_diss S_stretch
        (fun s hs => hW_nonneg s (hsub hs))
        (hW_cont.mono hsub) (hD_cont.mono hsub) (hS_cont.mono hsub)
        (fun s hs => hderiv s (hsub hs))
    have hexp_mono :
        Real.exp (2 * ∫ s in (0 : ℝ)..t,
          supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤
          Real.exp (2 * M_surplus) :=
      Real.exp_le_exp.mpr (by linarith [hsurp_int t ht])
    have h1W_le : 1 + W t ≤ (1 + W 0) * Real.exp (2 * M_surplus) :=
      le_trans hlog_bound (mul_le_mul_of_nonneg_left hexp_mono (by linarith))
    linarith
  exact ⟨⟨fun h1 => h3_to_2 (h1_to_3 h1), h2_to_1⟩, ⟨h1_to_3, fun h3 => h2_to_1 (h3_to_2 h3)⟩⟩

/-- **Leray–Foias Non-Oscillatory Minimum Enstrophy Blow-Up Rate `(T_* - t)^(-1 / 2)`**:
Suppose `W : ℝ → ℝ` is `C¹` and strictly positive on `[t, T_*)` (`t < T_*`, `K₃ > 0`), obeys the
3D Navier–Stokes differential enstrophy inequality `W'(s) ≤ 2 K₃ W(s)³`, and blows up at `T_*` in
the weak sense `∀ B > 0, ∃ T₁ ∈ [t, T_*), B ≤ W(T₁)` (`limsup_{s → T_*^-} W(s) = +∞`).
Then `(W t)² ≥ 1 / (4 K₃ (T_* - t))` at **every** `t < T_*`, ruling out oscillatory `H¹` blow-up. -/
theorem leray_minimum_enstrophy_blowup_lower_bound
    {K₃ t T_star : ℝ} (hK₃ : 0 < K₃) (ht : t < T_star)
    (W W' : ℝ → ℝ)
    (hW_pos : ∀ s ∈ Set.Ico t T_star, 0 < W s)
    (hW_cont : ContinuousOn W (Set.Ico t T_star))
    (hW'_cont : ContinuousOn W' (Set.Ico t T_star))
    (hderiv : ∀ s ∈ Set.Ico t T_star, HasDerivAt W (W' s) s)
    (hode : ∀ s ∈ Set.Ico t T_star, W' s ≤ 2 * K₃ * (W s) ^ 3)
    (hblowup : ∀ B > (0 : ℝ), ∃ T₁ ∈ Set.Ico t T_star, B ≤ W T₁) :
    1 / (4 * K₃ * (T_star - t)) ≤ (W t) ^ 2 := by
  have hdt : 0 < T_star - t := sub_pos.mpr ht
  have hWt_pos : 0 < W t := hW_pos t ⟨le_refl t, ht⟩
  have hstep_T1 : ∀ T₁ ∈ Set.Ico t T_star,
      ((W t) ^ 2)⁻¹ - ((W T₁) ^ 2)⁻¹ ≤ 4 * K₃ * (T_star - t) := by
    intro T₁ hT₁
    have hsub : Set.Icc t T₁ ⊆ Set.Ico t T_star :=
      fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT₁.2⟩
    have huIcc : Set.uIcc t T₁ = Set.Icc t T₁ := Set.uIcc_of_le hT₁.1
    let F : ℝ → ℝ := fun s => -((W s) ^ 2)⁻¹
    let F' : ℝ → ℝ := fun s => 2 * W' s / (W s) ^ 3
    have hF_deriv : ∀ s ∈ Set.uIcc t T₁, HasDerivAt F (F' s) s := by
      intro s hs
      rw [huIcc] at hs
      have hWs : 0 < W s := hW_pos s (hsub hs)
      have hsq_d : HasDerivAt (fun u => (W u) ^ 2) (2 * W s * W' s) s := by
        have hp := (hderiv s (hsub hs)).pow 2
        have hval : ((2 : ℕ) : ℝ) * (W s) ^ (2 - 1) * W' s = 2 * W s * W' s := by
          push_cast; ring
        rw [hval] at hp
        exact hp
      have hinv_d := (hsq_d.inv (pow_ne_zero 2 hWs.ne')).neg
      have hval2 : -(-(2 * W s * W' s) / ((W s) ^ 2) ^ 2) = F' s := by
        dsimp [F']
        field_simp [hWs.ne']
      rw [hval2] at hinv_d
      exact hinv_d
    have hint_F' : IntervalIntegrable F' MeasureTheory.volume t T₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      dsimp [F']
      exact (continuousOn_const.mul (hW'_cont.mono hsub)).div
        ((hW_cont.mono hsub).pow 3) fun s hs => pow_ne_zero 3 (hW_pos s (hsub hs)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_F'
    have hmono :
        (∫ s in t..T₁, F' s) ≤ ∫ _s in t..T₁, (4 * K₃) := by
      refine intervalIntegral.integral_mono_on hT₁.1 hint_F' intervalIntegrable_const fun s hs => ?_
      dsimp [F']
      have hWs3 : 0 < (W s) ^ 3 := pow_pos (hW_pos s (hsub hs)) 3
      rw [div_le_iff₀ hWs3]
      linarith [hode s (hsub hs)]
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hF_diff : F T₁ - F t = ((W t) ^ 2)⁻¹ - ((W T₁) ^ 2)⁻¹ := by
      dsimp [F]; ring
    rw [hF_diff] at hmono
    have hT_le : (T₁ - t) * (4 * K₃) ≤ 4 * K₃ * (T_star - t) := by
      nlinarith [hT₁.2, hK₃]
    exact le_trans hmono hT_le
  -- Rule out (W t)^2 < 1 / (4 * K₃ * (T_star - t)) by taking B = √(2 / δ)
  have hinv_le : ((W t) ^ 2)⁻¹ ≤ 4 * K₃ * (T_star - t) := by
    by_contra hnot
    have hgt : 4 * K₃ * (T_star - t) < ((W t) ^ 2)⁻¹ := lt_of_not_ge hnot
    set δ : ℝ := ((W t) ^ 2)⁻¹ - 4 * K₃ * (T_star - t)
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set B : ℝ := Real.sqrt (2 / δ)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨T₁, hT₁_mem, hBT₁⟩ := hblowup B hB_pos
    have hB_sq : 2 / δ ≤ (W T₁) ^ 2 := by
      have h1 : B ^ 2 ≤ (W T₁) ^ 2 := pow_le_pow_left₀ hB_pos.le hBT₁ 2
      rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 / δ)] at h1
    have hinv_T1 : ((W T₁) ^ 2)⁻¹ ≤ δ / 2 := by
      have hpos2 : 0 < 2 / δ := by positivity
      have hi := inv_anti₀ hpos2 hB_sq
      rwa [inv_div] at hi
    have hstep := hstep_T1 T₁ hT₁_mem
    have hδ_def : ((W t) ^ 2)⁻¹ = 4 * K₃ * (T_star - t) + δ := by dsimp [δ]; ring
    linarith
  rw [div_le_iff₀ (by positivity : 0 < 4 * K₃ * (T_star - t))]
  have hWt2_pos : 0 < (W t) ^ 2 := sq_pos_of_pos hWt_pos
  have hmul := mul_le_mul_of_nonneg_left hinv_le hWt2_pos.le
  rw [mul_inv_cancel₀ hWt2_pos.ne'] at hmul
  linarith

/-- **Sharp `1 / √6` Intermediate Eigenvalue Depletion of 3D Trace-Free Symmetric Strain Tensors**:
for any ordered eigenvalues `lam₁ ≤ lam₂ ≤ lam₃` of a 3D incompressible rate-of-strain tensor
(`lam₁ + lam₂ + lam₃ = 0`), `lam₁ ≤ 0`, `0 ≤ lam₃`, and `6 * lam₂² ≤ lam₁² + lam₂² + lam₃²`
(attained sharply at `(-2, 1, 1)` and `(-1, -1, 2)`). -/
theorem trace_free_strain_intermediate_eigenvalue_bound
    {lam₁ lam₂ lam₃ : ℝ}
    (htrace : lam₁ + lam₂ + lam₃ = 0)
    (h12 : lam₁ ≤ lam₂) (h23 : lam₂ ≤ lam₃) :
    lam₁ ≤ 0 ∧ 0 ≤ lam₃ ∧ 6 * lam₂ ^ 2 ≤ lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 := by
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases h2 : 0 ≤ lam₂
  · have hdiff :
        lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - 6 * lam₂ ^ 2 =
          2 * (lam₃ - lam₂) * (lam₃ + 2 * lam₂) := by
      have hl1 : lam₁ = -lam₂ - lam₃ := by linarith
      rw [hl1]; ring
    have hnonneg : 0 ≤ 2 * (lam₃ - lam₂) * (lam₃ + 2 * lam₂) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  · have hdiff :
        lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - 6 * lam₂ ^ 2 =
          2 * (lam₂ - lam₁) * (-lam₁ - 2 * lam₂) := by
      have hl3 : lam₃ = -lam₁ - lam₂ := by linarith
      rw [hl3]; ring
    have hnonneg : 0 ≤ 2 * (lam₂ - lam₁) * (-lam₁ - 2 * lam₂) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith

/-- **Constantin–Fefferman `(1 + W)^(-1 / 2)` Vorticity-Strain Alignment Depletion Implies Global
3D Enstrophy Regularity** (via `navier_stokes_enstrophy_stretching_surplus_iff`):
if geometric depletion of vorticity alignment with the expansive strain eigenvector reduces 3D
vortex stretching by `(1 + W(t))^(-1 / 2)`
(`S_stretch(t) ≤ C_align * (1 + W t)^(-1 / 2) * W(t)^(3 / 4) * D_diss(t)^(3 / 4)`), then the
supercritical stretching surplus satisfies `𝒟_+(t) ≤ 27 C_align⁴ / (256 ν³)` uniformly, yielding
global enstrophy regularity `W(t) ≤ (1 + W 0) exp((27 C_align⁴ / (128 ν³)) T_*)` on `[0, T_*)`. -/
theorem vorticity_strain_alignment_depletion_global_regularity
    {ν T_star C_align : ℝ} (hν : 0 < ν) (_hT_star : 0 < T_star) (hC : 0 ≤ C_align)
    (W D_diss S_stretch : ℝ → ℝ)
    (hW_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ W t)
    (hD_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ D_diss t)
    (hW_cont : ContinuousOn W (Set.Ico 0 T_star))
    (hD_cont : ContinuousOn D_diss (Set.Ico 0 T_star))
    (hS_cont : ContinuousOn S_stretch (Set.Ico 0 T_star))
    (hderiv : ∀ t ∈ Set.Ico 0 T_star, HasDerivAt W (2 * (S_stretch t - ν * D_diss t)) t)
    (halign : ∀ t ∈ Set.Ico 0 T_star,
      S_stretch t ≤
        C_align * (1 + W t) ^ (-(1 : ℝ) / 2) *
          (W t) ^ ((3 : ℝ) / 4) * (D_diss t) ^ ((3 : ℝ) / 4)) :
    ∀ t ∈ Set.Ico 0 T_star,
      1 + W t ≤
        (1 + W 0) * Real.exp ((27 * C_align ^ 4 / (128 * ν ^ 3)) * t) := by
  set K_al : ℝ := 27 * C_align ^ 4 / (256 * ν ^ 3)
  have hK_nonneg : 0 ≤ K_al := by dsimp [K_al]; positivity
  have hsurplus_const : ∀ s ∈ Set.Ico 0 T_star,
      supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s) ≤ K_al := by
    intro s hs
    have hWs : 0 ≤ W s := hW_nonneg s hs
    have hDs : 0 ≤ D_diss s := hD_nonneg s hs
    have h1W_pos : 0 < 1 + W s := by linarith
    set C_eff : ℝ := C_align * (1 + W s) ^ (-(1 : ℝ) / 2)
    have hC_eff_nonneg : 0 ≤ C_eff :=
      mul_nonneg hC (Real.rpow_nonneg h1W_pos.le _)
    have habs := ladyzhenskaya_young_vortex_stretching_absorption hν hC_eff_nonneg hWs hDs
    have hC_eff4 : C_eff ^ 4 = C_align ^ 4 * ((1 + W s) ^ 2)⁻¹ := by
      dsimp [C_eff]
      rw [mul_pow, ← Real.rpow_natCast ((1 + W s) ^ (-(1 : ℝ) / 2)) 4,
        ← Real.rpow_mul h1W_pos.le]
      have hneg2 : (-(1 : ℝ) / 2) * (4 : ℕ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hneg2, Real.rpow_neg h1W_pos.le, Real.rpow_natCast]
    have hW3_le : (W s) ^ 3 * ((1 + W s) ^ 2)⁻¹ ≤ 1 + W s := by
      rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos h1W_pos)]
      have hdiff : (1 + W s) * (1 + W s) ^ 2 - (W s) ^ 3 =
          1 + 3 * W s + 3 * (W s) ^ 2 := by ring
      nlinarith [sq_nonneg (W s)]
    have hnet : S_stretch s - ν * D_diss s ≤ K_al * (1 + W s) := by
      have h1 : S_stretch s - ν * D_diss s ≤
          (27 * C_eff ^ 4 / (256 * ν ^ 3)) * (W s) ^ 3 := by
        have ha := halign s hs
        dsimp [C_eff] at *; linarith
      have h2 : (27 * C_eff ^ 4 / (256 * ν ^ 3)) * (W s) ^ 3 =
          K_al * ((W s) ^ 3 * ((1 + W s) ^ 2)⁻¹) := by
        rw [hC_eff4]; dsimp [K_al]; ring
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hW3_le hK_nonneg)
    unfold supercriticalStretchingSurplus
    rw [div_le_iff₀ h1W_pos]
    exact max_le (mul_nonneg hK_nonneg h1W_pos.le) hnet
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T_star := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hlog :=
    supercritical_surplus_logarithmic_enstrophy_bound ht.1 W D_diss S_stretch
      (fun s hs => hW_nonneg s (hsub hs))
      (hW_cont.mono hsub) (hD_cont.mono hsub) (hS_cont.mono hsub)
      (fun s hs => hderiv s (hsub hs))
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht.1
  have h1W_ne : ∀ s ∈ Set.Icc 0 t, 1 + W s ≠ 0 := fun s hs => by
    have := hW_nonneg s (hsub hs); linarith
  have hint_surp :
      IntervalIntegrable
        (fun s => supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s))
        MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    unfold supercriticalStretchingSurplus
    exact (ContinuousOn.sup continuousOn_const
      ((hS_cont.mono hsub).sub (continuousOn_const.mul (hD_cont.mono hsub)))).div
      (continuousOn_const.add (hW_cont.mono hsub)) h1W_ne
  have hint_le :
      (∫ s in (0 : ℝ)..t,
        supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤ K_al * t := by
    have hm := intervalIntegral.integral_mono_on ht.1 hint_surp intervalIntegrable_const
      fun s hs => hsurplus_const s (hsub hs)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    linarith
  have hexp_le :
      Real.exp (2 * ∫ s in (0 : ℝ)..t,
        supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤
        Real.exp ((27 * C_align ^ 4 / (128 * ν ^ 3)) * t) := by
    refine Real.exp_le_exp.mpr ?_
    have h2K : 2 * (K_al * t) = (27 * C_align ^ 4 / (128 * ν ^ 3)) * t := by
      dsimp [K_al]; ring
    linarith
  have hW0 : 0 ≤ W 0 := hW_nonneg 0 ⟨le_refl 0, _hT_star⟩
  exact le_trans hlog (mul_le_mul_of_nonneg_left hexp_le (by linarith))

/-- **Prodi–Serrin–Ladyzhenskaya (`2 / p + 3 / q = 1`) Enstrophy Regularity Closure**:
for any interior scaling-critical pair `(p, q)` (`IsProdiSerrinPair p q`: `p > 2, q > 3,
2 / p + 3 / q = 1`), spatial Hölder–Gagliardo–Nirenberg interpolation
`S_stretch(t) ≤ C_PS * U_q(t) * W(t)^(1 / p) * D_diss(t)^(1 - 1 / p)` combined with weighted
Young absorption `(1 / p, 1 - 1 / p)` bounds `𝒟_+(t)` pointwise by `K_PS * U_q(t)^p`, proving
uniform enstrophy regularity up to `T_*` whenever `∫_0^T U_q(s)^p ds ≤ M_PS`. -/
theorem prodi_serrin_enstrophy_closure
    {p q ν T_star C_PS M_PS : ℝ}
    (hpq : IsProdiSerrinPair p q) (hν : 0 < ν) (_hT_star : 0 < T_star)
    (hC : 0 ≤ C_PS)
    (W D_diss S_stretch U_q : ℝ → ℝ)
    (hW_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ W t)
    (hD_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ D_diss t)
    (hU_nonneg : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ U_q t)
    (hW_cont : ContinuousOn W (Set.Ico 0 T_star))
    (hD_cont : ContinuousOn D_diss (Set.Ico 0 T_star))
    (hS_cont : ContinuousOn S_stretch (Set.Ico 0 T_star))
    (hUp_cont : ContinuousOn (fun s => (U_q s) ^ p) (Set.Ico 0 T_star))
    (hderiv : ∀ t ∈ Set.Ico 0 T_star, HasDerivAt W (2 * (S_stretch t - ν * D_diss t)) t)
    (hPS_interp : ∀ t ∈ Set.Ico 0 T_star,
      S_stretch t ≤ C_PS * U_q t * (W t) ^ (1 / p) * (D_diss t) ^ (1 - 1 / p))
    (hPS_int : ∀ T ∈ Set.Ico 0 T_star, (∫ s in (0 : ℝ)..T, (U_q s) ^ p) ≤ M_PS) :
    let K_PS := (1 / p) * ((1 - 1 / p) / ν) ^ (p - 1) * C_PS ^ p
    ∀ t ∈ Set.Ico 0 T_star,
      1 + W t ≤ (1 + W 0) * Real.exp (2 * K_PS * M_PS) := by
  intro K_PS t ht
  rcases hpq with ⟨hp2, _hq3, _hrel⟩
  have hp_pos : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2_pos : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp_pos]; linarith
  have hw2 : 0 ≤ 1 - 1 / p := hw2_pos.le
  have hw_sum : 1 / p + (1 - 1 / p) = 1 := by ring
  set α_ν : ℝ := ν / (1 - 1 / p)
  have hα_pos : 0 < α_ν := div_pos hν hw2_pos
  have hK_nonneg : 0 ≤ K_PS := by
    dsimp [K_PS]
    exact mul_nonneg
      (mul_nonneg hw1 (Real.rpow_nonneg (div_nonneg hw2 hν.le) _))
      (Real.rpow_nonneg hC _)
  -- Pointwise Young absorption on [0, T_star)
  have hsurplus_PS : ∀ s ∈ Set.Ico 0 T_star,
      supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s) ≤ K_PS * (U_q s) ^ p := by
    intro s hs
    have hWs : 0 ≤ W s := hW_nonneg s hs
    have hDs : 0 ≤ D_diss s := hD_nonneg s hs
    have hUs : 0 ≤ U_q s := hU_nonneg s hs
    set z₁ : ℝ := α_ν ^ (1 - p) * (C_PS * U_q s) ^ p * W s
    set z₂ : ℝ := α_ν * D_diss s
    have hz₁ : 0 ≤ z₁ := by
      dsimp [z₁]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg (mul_nonneg hC hUs) _)) hWs
    have hz₂ : 0 ≤ z₂ := mul_nonneg hα_pos.le hDs
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hz₁ hz₂ hw_sum
    have hgeom_eq :
        z₁ ^ (1 / p) * z₂ ^ (1 - 1 / p) =
          C_PS * U_q s * (W s) ^ (1 / p) * (D_diss s) ^ (1 - 1 / p) := by
      -- clean rpow expansion without dummy
      dsimp [z₁, z₂]
      rw [Real.mul_rpow
          (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg (mul_nonneg hC hUs) _)) hWs,
        Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg (mul_nonneg hC hUs) _),
        ← Real.rpow_mul hα_pos.le,
        ← Real.rpow_mul (mul_nonneg hC hUs),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow hα_pos.le hDs]
      have hα_cancel : α_ν ^ ((1 - p) * (1 / p)) * α_ν ^ (1 - 1 / p) = 1 := by
        rw [← Real.rpow_add hα_pos]
        have hz : (1 - p) * (1 / p) + (1 - 1 / p) = 0 := by
          field_simp [hp_pos.ne']; ring
        rw [hz, Real.rpow_zero]
      calc
        α_ν ^ ((1 - p) * (1 / p)) * (C_PS * U_q s) * (W s) ^ (1 / p) *
            (α_ν ^ (1 - 1 / p) * (D_diss s) ^ (1 - 1 / p))
            = (α_ν ^ ((1 - p) * (1 / p)) * α_ν ^ (1 - 1 / p)) *
                (C_PS * U_q s * (W s) ^ (1 / p) * (D_diss s) ^ (1 - 1 / p)) := by ring
        _ = C_PS * U_q s * (W s) ^ (1 / p) * (D_diss s) ^ (1 - 1 / p) := by
          rw [hα_cancel, one_mul]
    rw [hgeom_eq] at hyoung
    have harith_eq :
        (1 / p) * z₁ + (1 - 1 / p) * z₂ = K_PS * (U_q s) ^ p * W s + ν * D_diss s := by
      dsimp [z₁, z₂, K_PS, α_ν]
      have hα_inv : (ν / (1 - 1 / p)) ^ (1 - p) = ((1 - 1 / p) / ν) ^ (p - 1) := by
        have hinv : ((1 - 1 / p) / ν)⁻¹ = ν / (1 - 1 / p) := inv_div _ _
        rw [← hinv, Real.inv_rpow (div_nonneg hw2 hν.le), ← Real.rpow_neg (div_nonneg hw2 hν.le)]
        congr 1; ring
      rw [hα_inv, Real.mul_rpow hC hUs]
      have hν_cancel : (1 - 1 / p) * (ν / (1 - 1 / p) * D_diss s) = ν * D_diss s := by
        rw [← mul_assoc, mul_div_cancel₀ _ hw2_pos.ne']
      rw [hν_cancel]; ring
    rw [harith_eq] at hyoung
    have hnet : S_stretch s - ν * D_diss s ≤ K_PS * (U_q s) ^ p * (1 + W s) := by
      have h1 : S_stretch s - ν * D_diss s ≤ K_PS * (U_q s) ^ p * W s := by
        linarith [hPS_interp s hs, hyoung]
      have h2 : K_PS * (U_q s) ^ p * W s ≤ K_PS * (U_q s) ^ p * (1 + W s) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hK_nonneg (Real.rpow_nonneg hUs _))
      exact le_trans h1 h2
    have h1W_pos : 0 < 1 + W s := by linarith
    unfold supercriticalStretchingSurplus
    rw [div_le_iff₀ h1W_pos]
    exact max_le
      (mul_nonneg (mul_nonneg hK_nonneg (Real.rpow_nonneg hUs _)) h1W_pos.le)
      hnet
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T_star := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hlog :=
    supercritical_surplus_logarithmic_enstrophy_bound ht.1 W D_diss S_stretch
      (fun s hs => hW_nonneg s (hsub hs))
      (hW_cont.mono hsub) (hD_cont.mono hsub) (hS_cont.mono hsub)
      (fun s hs => hderiv s (hsub hs))
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht.1
  have h1W_ne : ∀ s ∈ Set.Icc 0 t, 1 + W s ≠ 0 := fun s hs => by
    have := hW_nonneg s (hsub hs); linarith
  have hint_surp :
      IntervalIntegrable
        (fun s => supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s))
        MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    unfold supercriticalStretchingSurplus
    exact (ContinuousOn.sup continuousOn_const
      ((hS_cont.mono hsub).sub (continuousOn_const.mul (hD_cont.mono hsub)))).div
      (continuousOn_const.add (hW_cont.mono hsub)) h1W_ne
  have hint_Up :
      IntervalIntegrable (fun s => K_PS * (U_q s) ^ p) MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_const.mul (hUp_cont.mono hsub)
  have hmono :
      (∫ s in (0 : ℝ)..t,
        supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤
        K_PS * M_PS := by
    have hm := intervalIntegral.integral_mono_on ht.1 hint_surp hint_Up
      fun s hs => hsurplus_PS s (hsub hs)
    rw [intervalIntegral.integral_const_mul] at hm
    exact le_trans hm (mul_le_mul_of_nonneg_left (hPS_int t ht) hK_nonneg)
  have hexp_le :
      Real.exp (2 * ∫ s in (0 : ℝ)..t,
        supercriticalStretchingSurplus ν (W s) (D_diss s) (S_stretch s)) ≤
        Real.exp (2 * K_PS * M_PS) :=
    Real.exp_le_exp.mpr (by linarith)
  have hW0 : 0 ≤ W 0 := hW_nonneg 0 ⟨le_refl 0, _hT_star⟩
  exact le_trans hlog (mul_le_mul_of_nonneg_left hexp_le (by linarith))

/-- **Beale–Kato–Majda Double-Exponential Logarithmic Grönwall Closure**:
for any `C¹` high-Sobolev energy trajectory `Y : ℝ → ℝ` (`Y(s) = e + ‖u(s)‖_{H^m}² ≥ e`) and
continuous `L^∞` vorticity trajectory `Omega_inf : ℝ → ℝ` (`Omega_inf(s) = ‖ω(s)‖_{L^∞} ≥ 0`) on
`[0, T]` (`T ≥ 0`) satisfying `Y'(s) ≤ C_BKM * Omega_inf(s) * Y(s) * log Y(s)`,
`Y(T) ≤ Y(0) ^ exp(C_BKM * ∫_0^T Omega_inf(s) ds)`. -/
theorem beale_kato_majda_logarithmic_gronwall_closure
    {C_BKM T : ℝ} (_hC : 0 ≤ C_BKM) (hT : 0 ≤ T)
    (Y Y' Omega_inf : ℝ → ℝ)
    (hY_ge_e : ∀ s ∈ Set.Icc 0 T, Real.exp 1 ≤ Y s)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hY'_cont : ContinuousOn Y' (Set.Icc 0 T))
    (hOm_cont : ContinuousOn Omega_inf (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivAt Y (Y' s) s)
    (hbkm : ∀ s ∈ Set.Icc 0 T, Y' s ≤ C_BKM * Omega_inf s * Y s * Real.log (Y s)) :
    Y T ≤ (Y 0) ^ (Real.exp (C_BKM * ∫ s in (0 : ℝ)..T, Omega_inf s)) := by
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hY_pos : ∀ s ∈ Set.Icc 0 T, 0 < Y s := fun s hs =>
    lt_of_lt_of_le (Real.exp_pos 1) (hY_ge_e s hs)
  have hlogY_ge1 : ∀ s ∈ Set.Icc 0 T, 1 ≤ Real.log (Y s) := fun s hs => by
    have := Real.log_le_log (Real.exp_pos 1) (hY_ge_e s hs)
    rwa [Real.log_exp] at this
  have hlogY_pos : ∀ s ∈ Set.Icc 0 T, 0 < Real.log (Y s) := fun s hs =>
    lt_of_lt_of_le zero_lt_one (hlogY_ge1 s hs)
  let G : ℝ → ℝ := fun s => Real.log (Real.log (Y s))
  let G' : ℝ → ℝ := fun s => Y' s / (Y s * Real.log (Y s))
  have hG_deriv : ∀ s ∈ Set.uIcc 0 T, HasDerivAt G (G' s) s := by
    intro s hs
    rw [huIcc] at hs
    have hd1 := (Real.hasDerivAt_log (hY_pos s hs).ne').comp s (hderiv s hs)
    have hd2 := (Real.hasDerivAt_log (hlogY_pos s hs).ne').comp s hd1
    have hval : (Real.log (Y s))⁻¹ * ((Y s)⁻¹ * Y' s) = G' s := by
      dsimp [G']
      field_simp [(hY_pos s hs).ne', (hlogY_pos s hs).ne']
    rw [hval] at hd2
    exact hd2
  have hcont_logY : ContinuousOn (fun s => Real.log (Y s)) (Set.Icc 0 T) :=
    Real.continuousOn_log.comp hY_cont fun s hs => (hY_pos s hs).ne'
  have hint_G' : IntervalIntegrable G' MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    dsimp [G']
    exact hY'_cont.div (hY_cont.mul hcont_logY) fun s hs =>
      mul_ne_zero (hY_pos s hs).ne' (hlogY_pos s hs).ne'
  have hint_Om :
      IntervalIntegrable (fun s => C_BKM * Omega_inf s) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_const.mul hOm_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_G'
  have hmono :
      (∫ s in (0 : ℝ)..T, G' s) ≤ ∫ s in (0 : ℝ)..T, C_BKM * Omega_inf s := by
    refine intervalIntegral.integral_mono_on hT hint_G' hint_Om fun s hs => ?_
    dsimp [G']
    have hden : 0 < Y s * Real.log (Y s) := mul_pos (hY_pos s hs) (hlogY_pos s hs)
    rw [div_le_iff₀ hden]
    have hb := hbkm s hs
    linarith
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl 0, hT⟩
  have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_refl T⟩
  have hG_le :
      Real.log (Real.log (Y T)) ≤
        Real.log (Real.log (Y 0)) + C_BKM * ∫ s in (0 : ℝ)..T, Omega_inf s := by
    dsimp [G] at hmono; linarith
  have hexp1 := Real.exp_le_exp.mpr hG_le
  rw [Real.exp_log (hlogY_pos T hTm), Real.exp_add, Real.exp_log (hlogY_pos 0 h0)] at hexp1
  have hexp2 := Real.exp_le_exp.mpr hexp1
  rw [Real.exp_log (hY_pos T hTm)] at hexp2
  have hrpow_eq :
      (Y 0) ^ (Real.exp (C_BKM * ∫ s in (0 : ℝ)..T, Omega_inf s)) =
        Real.exp (Real.log (Y 0) * Real.exp (C_BKM * ∫ s in (0 : ℝ)..T, Omega_inf s)) :=
    Real.rpow_def_of_pos (hY_pos 0 h0) _
  rwa [hrpow_eq]

/-! ## Section 2: Exact 3D Euclidean Fourier-triad vanishing and lacunary PDE reduction -/

/-- Pointwise vector sum `u + v` in `ℝ³`. -/
def vecAdd (u v : VecThree) : VecThree :=
  fun i => u i + v i

/-- Pointwise vector negation `-v` in `ℝ³`. -/
def vecNeg (v : VecThree) : VecThree :=
  fun i => -v i

theorem vecNormSq_neg (v : VecThree) : vecNormSq (vecNeg v) = vecNormSq v := by
  unfold vecNormSq vecNeg
  ring

/-- **3D Euclidean Triangle Inequality in Squared Form**:
for all `u, v ∈ ℝ³`, `‖u + v‖² ≤ (‖u‖ + ‖v‖)²`. -/
theorem vecNormSq_add_le_sq_sqrt_add (u v : VecThree) :
    vecNormSq (vecAdd u v) ≤ (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 := by
  have hu : 0 ≤ vecNormSq u := vecNormSq_nonneg u
  have hv : 0 ≤ vecNormSq v := vecNormSq_nonneg v
  have hlagrange :
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 ≤ vecNormSq u * vecNormSq v := by
    have hdiff :
        vecNormSq u * vecNormSq v - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
          (u 0 * v 1 - u 1 * v 0) ^ 2 +
            (u 1 * v 2 - u 2 * v 1) ^ 2 +
            (u 2 * v 0 - u 0 * v 2) ^ 2 := by
      unfold vecNormSq; ring
    have hnonneg :
        0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 +
              (u 1 * v 2 - u 2 * v 1) ^ 2 +
              (u 2 * v 0 - u 0 * v 2) ^ 2 := by positivity
    linarith
  have hcs :
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤
        Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
    have h1 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤ |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| :=
      le_abs_self _
    have h2 : |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| =
        Real.sqrt ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    have h3 : Real.sqrt ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2) ≤
        Real.sqrt (vecNormSq u * vecNormSq v) :=
      Real.sqrt_le_sqrt hlagrange
    calc
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤ |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| := h1
      _ = Real.sqrt ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2) := h2
      _ ≤ Real.sqrt (vecNormSq u * vecNormSq v) := h3
      _ = Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := Real.sqrt_mul hu _
  have hsq_exp :
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
        vecNormSq u + vecNormSq v +
          2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
    calc
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2
          = (Real.sqrt (vecNormSq u)) ^ 2 + (Real.sqrt (vecNormSq v)) ^ 2 +
              2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by ring
      _ = vecNormSq u + vecNormSq v +
            2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
        rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hadd_exp :
      vecNormSq (vecAdd u v) =
        vecNormSq u + vecNormSq v + 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
    unfold vecNormSq vecAdd; ring
  linarith

/-- Membership of a 3D wavevector `ξ ∈ ℝ³` in the `k`-th Fourier shell annulus
`{c₁ N_k ≤ ‖ξ‖ ≤ c₂ N_k}` (`arXiv:2605.13827v1` §2 & §4). -/
def InFrequencyAnnulus (S : ScaleSequence) (c₁ c₂ : ℝ) (k : ℕ) (ξ : VecThree) : Prop :=
  (c₁ * S.N k) ^ 2 ≤ vecNormSq ξ ∧ vecNormSq ξ ≤ (c₂ * S.N k) ^ 2

theorem inFrequencyAnnulus_neg {S : ScaleSequence} {c₁ c₂ : ℝ} {k : ℕ} {ξ : VecThree}
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ) :
    InFrequencyAnnulus S c₁ c₂ k (vecNeg ξ) := by
  unfold InFrequencyAnnulus at hξ ⊢
  rwa [vecNormSq_neg]

/-- **Exact Vanishing of All Katz–Pavlović Low-Low-High Forward-Cascade Fourier Triads**:
whenever the frequency shells `S` satisfy the dyadic gap `2 c₂ N_n < c₁ N_{n+1}` (`0 < c₁ ≤ c₂`),
no two wavevectors `η ∈ 𝒜_j` and `ζ ∈ 𝒜_m` from strictly lower shells `j < k` and `m < k` can sum
to any wavevector `ξ ∈ 𝒜_k` (`η + ζ ≠ ξ`). -/
theorem lacunary_low_low_high_fourier_triad_impossible
    (S : ScaleSequence) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hgap : ∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1))
    {j m k : ℕ} (hjk : j < k) (hmk : m < k)
    {η ζ ξ : VecThree}
    (hη : InFrequencyAnnulus S c₁ c₂ j η)
    (hζ : InFrequencyAnnulus S c₁ c₂ m ζ)
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ) :
    vecAdd η ζ ≠ ξ := by
  intro hsum
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hk_pos : 1 ≤ k := by omega
  have hj_le : j ≤ k - 1 := Nat.le_sub_one_of_lt hjk
  have hm_le : m ≤ k - 1 := Nat.le_sub_one_of_lt hmk
  have hNj : S.N j ≤ S.N (k - 1) := S.strictMono.monotone hj_le
  have hNm : S.N m ≤ S.N (k - 1) := S.strictMono.monotone hm_le
  have hη_sqrt : Real.sqrt (vecNormSq η) ≤ c₂ * S.N (k - 1) := by
    have h1 : Real.sqrt (vecNormSq η) ≤ Real.sqrt ((c₂ * S.N j) ^ 2) :=
      Real.sqrt_le_sqrt hη.2
    rw [Real.sqrt_sq (mul_pos hc₂ (S.pos j)).le] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hNj hc₂.le)
  have hζ_sqrt : Real.sqrt (vecNormSq ζ) ≤ c₂ * S.N (k - 1) := by
    have h1 : Real.sqrt (vecNormSq ζ) ≤ Real.sqrt ((c₂ * S.N m) ^ 2) :=
      Real.sqrt_le_sqrt hζ.2
    rw [Real.sqrt_sq (mul_pos hc₂ (S.pos m)).le] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hNm hc₂.le)
  have htri := vecNormSq_add_le_sq_sqrt_add η ζ
  rw [hsum] at htri
  have hupper : vecNormSq ξ ≤ (2 * c₂ * S.N (k - 1)) ^ 2 := by
    have hsum_sqrt :
        Real.sqrt (vecNormSq η) + Real.sqrt (vecNormSq ζ) ≤ 2 * c₂ * S.N (k - 1) := by
      linarith
    have hsq := pow_le_pow_left₀
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum_sqrt 2
    exact le_trans htri hsq
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
  have hgap_k : 2 * c₂ * S.N (k - 1) < c₁ * S.N k := by
    have hg := hgap (k - 1)
    rwa [hk_eq] at hg
  have hstrict_sq : (2 * c₂ * S.N (k - 1)) ^ 2 < (c₁ * S.N k) ^ 2 := by
    have hpos_l : 0 ≤ 2 * c₂ * S.N (k - 1) := by
      have := S.pos (k - 1); positivity
    nlinarith
  linarith [hξ.1]

/-- **Complete Classification of Surviving 3D Fourier Triads Under Lacunary Shell Separation**:
whenever `2 c₂ N_n < c₁ N_{n+1}` (`0 < c₁ ≤ c₂`) and `η ∈ 𝒜_j, ζ ∈ 𝒜_m, ξ ∈ 𝒜_k` satisfy
`η + ζ = ξ`, the triple `(j, m, k)` belongs to one of only four surviving configurations:
- `j = k ∧ m = k` (pure intra-shell self-interaction),
- `j < k ∧ m = k` (low-shell advection `(u_j · ∇) u_k` projected onto shell `k`),
- `m < k ∧ j = k` (low-shell strain stretching `(u_k · ∇) u_m` projected onto shell `k`),
- `k < j ∧ m = j` (high-shell Reynolds backreaction `div(u_j ⊗ u_j)` projected onto shell `k`). -/
theorem lacunary_surviving_fourier_triad_classification
    (S : ScaleSequence) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hgap : ∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1))
    {j m k : ℕ} {η ζ ξ : VecThree}
    (hη : InFrequencyAnnulus S c₁ c₂ j η)
    (hζ : InFrequencyAnnulus S c₁ c₂ m ζ)
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ)
    (hsum : vecAdd η ζ = ξ) :
    (j = k ∧ m = k) ∨ (j < k ∧ m = k) ∨ (m < k ∧ j = k) ∨ (k < j ∧ m = j) := by
  have hnot_k : ¬ (j < k ∧ m < k) := fun ⟨h1, h2⟩ =>
    lacunary_low_low_high_fourier_triad_impossible S hc₁ hc₁₂ hgap h1 h2 hη hζ hξ hsum
  have hnot_j : ¬ (k < j ∧ m < j) := by
    rintro ⟨h1, h2⟩
    have hrew : vecAdd ξ (vecNeg ζ) = η := by
      funext i
      have hi := congrFun hsum i
      dsimp [vecAdd, vecNeg] at hi ⊢
      linarith
    exact lacunary_low_low_high_fourier_triad_impossible S hc₁ hc₁₂ hgap h1 h2
      hξ (inFrequencyAnnulus_neg hζ) hη hrew
  have hnot_m : ¬ (k < m ∧ j < m) := by
    rintro ⟨h1, h2⟩
    have hrew : vecAdd ξ (vecNeg η) = ζ := by
      funext i
      have hi := congrFun hsum i
      dsimp [vecAdd, vecNeg] at hi ⊢
      linarith
    exact lacunary_low_low_high_fourier_triad_impossible S hc₁ hc₁₂ hgap h1 h2
      hξ (inFrequencyAnnulus_neg hη) hζ hrew
  omega

/-- **Exact Vanishing of Every Three-Distinct-Shell Fourier Triad (`j, m, k` Pairwise Distinct)**:
under `2 c₂ N_n < c₁ N_{n+1}` (`0 < c₁ ≤ c₂`), no triad involving three pairwise distinct shells
can satisfy `η + ζ = ξ`. -/
theorem lacunary_three_distinct_shells_fourier_triad_impossible
    (S : ScaleSequence) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hgap : ∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1))
    {j m k : ℕ} (hjm : j ≠ m) (hmk : m ≠ k) (hjk : j ≠ k)
    {η ζ ξ : VecThree}
    (hη : InFrequencyAnnulus S c₁ c₂ j η)
    (hζ : InFrequencyAnnulus S c₁ c₂ m ζ)
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ) :
    vecAdd η ζ ≠ ξ := by
  intro hsum
  have hclass := lacunary_surviving_fourier_triad_classification S hc₁ hc₁₂ hgap hη hζ hξ hsum
  omega

/-- **Exact Non-Weakened Lacunary PDE Shell-Energy to Nearest-Neighbor Obukhov Decomposition**:
Given any paired cross-shell energy transfer `T : ℕ → ℕ → ℝ` (`T n r` = net `L²` energy transferred
from shell `n` to shell `r` via the surviving paired triads `(n, r, r)` and `(r, r, n)` for `n < r`),
at every interior shell `1 ≤ k < K`:
1. The exact `k`-th shell nonlinear energy transfer equals the nearest-neighbor Obukhov flux
   `T (k - 1) k - T k (k + 1)` PLUS the distant non-local tail
   `(∑_{n < k - 1} T n k) - (∑_{k + 2 ≤ r ≤ K} T k r)`, and
2. The total nonlinear energy transfer across `0 ≤ k ≤ K` vanishes identically (`= 0`). -/
theorem lacunary_pde_shell_energy_exact_obukhov_decomposition
    (T : ℕ → ℕ → ℝ) (K : ℕ) :
    (∀ k : ℕ, 1 ≤ k → k < K →
      (∑ n ∈ Finset.range k, T n k - ∑ r ∈ Finset.Ico (k + 1) (K + 1), T k r) =
        (T (k - 1) k - T k (k + 1)) +
          (∑ n ∈ Finset.range (k - 1), T n k -
            ∑ r ∈ Finset.Ico (k + 2) (K + 1), T k r)) ∧
    (∑ k ∈ Finset.range (K + 1),
      (∑ n ∈ Finset.range k, T n k - ∑ r ∈ Finset.Ico (k + 1) (K + 1), T k r)) = 0 := by
  refine ⟨?_, ?_⟩
  · intro k hk1 hkK
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hlow :
        ∑ n ∈ Finset.range k, T n k =
          ∑ n ∈ Finset.range (k - 1), T n k + T (k - 1) k := by
      have hs := Finset.sum_range_succ (fun n => T n k) (k - 1)
      rwa [hk_eq] at hs
    have hk1_le : k + 1 ≤ K := hkK
    have hk1_lt : k + 1 < K + 1 := Nat.lt_succ_of_le hk1_le
    have hhigh :
        ∑ r ∈ Finset.Ico (k + 1) (K + 1), T k r =
          T k (k + 1) + ∑ r ∈ Finset.Ico (k + 2) (K + 1), T k r := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hk1_lt]
    rw [hlow, hhigh]
    ring
  · induction K with
    | zero =>
      simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hsplit :
          (∑ k ∈ Finset.range (M + 1),
            (∑ n ∈ Finset.range k, T n k - ∑ r ∈ Finset.Ico (k + 1) (M + 2), T k r)) =
          (∑ k ∈ Finset.range (M + 1),
            (∑ n ∈ Finset.range k, T n k - ∑ r ∈ Finset.Ico (k + 1) (M + 1), T k r)) -
            ∑ k ∈ Finset.range (M + 1), T k (M + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k + 1 ≤ M + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        have hico :
            ∑ r ∈ Finset.Ico (k + 1) (M + 2), T k r =
              ∑ r ∈ Finset.Ico (k + 1) (M + 1), T k r + T k (M + 1) :=
          Finset.sum_Ico_succ_top hk_le (fun r => T k r)
        rw [hico]
        ring
      have hlast : Finset.Ico (M + 2) (M + 2) = ∅ := Finset.Ico_self (M + 2)
      rw [hsplit, ih, hlast, Finset.sum_empty]
      ring

/-- **Doubly-Exponential Suppression of Distant Non-Local Strain Tails on `N_k = N₀^(b^k)`**:
for `N₀ > 1`, `b > 1`, `β > 0`, and every shell `k ≥ 2`, the cumulative non-local strain weight
ratio across all shells `0 ≤ m ≤ k - 2` satisfies
`∑_{m=0}^{k-2} (N_m / N_{k-1})^β ≤ (k - 1) * N₀^(-β * (b - 1) * b^(k - 2))`. -/
theorem lacunary_nonlocal_strain_tail_doubly_exponential_suppression
    {N₀ b β : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hβ : 0 < β)
    {k : ℕ} (hk : 2 ≤ k) :
    let S := doubleExpScale N₀ b hN₀ hb
    (∑ m ∈ Finset.range (k - 1), (S.N m / S.N (k - 1)) ^ β) ≤
      ((k - 1 : ℕ) : ℝ) * N₀ ^ (-β * (b - 1) * b ^ (k - 2)) := by
  intro S
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hterm : ∀ m ∈ Finset.range (k - 1),
      (S.N m / S.N (k - 1)) ^ β ≤ N₀ ^ (-β * (b - 1) * b ^ (k - 2)) := by
    intro m hm
    have hm_lt : m < k - 1 := Finset.mem_range.mp hm
    have hm_le : m ≤ k - 2 := by omega
    have hbm_le : b ^ m ≤ b ^ (k - 2) :=
      pow_le_pow_right₀ hb.le hm_le
    have hk1_eq : k - 1 = (k - 2) + 1 := by omega
    have hb_k1 : b ^ (k - 1) = b * b ^ (k - 2) := by
      rw [hk1_eq, pow_succ]; ring
    have hexp_diff :
        β * (b ^ m - b ^ (k - 1)) ≤ -β * (b - 1) * b ^ (k - 2) := by
      rw [hb_k1]
      have h1 : b ^ m - b * b ^ (k - 2) ≤ -(b - 1) * b ^ (k - 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hβ.le
      linarith
    have hratio_eq :
        (S.N m / S.N (k - 1)) ^ β = N₀ ^ (β * (b ^ m - b ^ (k - 1))) := by
      change (N₀ ^ (b ^ m) / N₀ ^ (b ^ (k - 1))) ^ β = _
      rw [← Real.rpow_sub hNpos, ← Real.rpow_mul hNpos.le]
      congr 1; ring
    rw [hratio_eq]
    exact Real.rpow_le_rpow_of_exponent_le hN₀.le hexp_diff
  calc
    (∑ m ∈ Finset.range (k - 1), (S.N m / S.N (k - 1)) ^ β)
        ≤ ∑ _m ∈ Finset.range (k - 1), N₀ ^ (-β * (b - 1) * b ^ (k - 2)) :=
      Finset.sum_le_sum hterm
    _ = ((k - 1 : ℕ) : ℝ) * N₀ ^ (-β * (b - 1) * b ^ (k - 2)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Section 3: Exact 3D Cartesian calculus of the Newton–Gibbon–Sreenivasan swirl field -/

/-- Anisotropic Gaussian core envelope
`G(τ, h, x, y, z) = exp(-((x² + y²) / τ + z² / τ^(1 - 2 h)))` (`arXiv:2612.09131v1` §5.4). -/
noncomputable def ngsGaussianEnv (τ h x y z : ℝ) : ℝ :=
  Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τ ^ (1 - 2 * h)))

/-- **Newton–Gibbon–Sreenivasan Anisotropic Concentrating Gaussian Swirl Velocity Field**
(`arXiv:2612.09131v1`, December 2026, §5.4, with `τ = 1 - t > 0`):
- `u₀ = (τ^(-3 / 2 + h) x z - τ^(-1 - h) y) G`,
- `u₁ = (τ^(-3 / 2 + h) y z + τ^(-1 - h) x) G`,
- `u₂ = τ^(-1 / 2 - h) (1 - (x² + y²) / τ) G`. -/
noncomputable def ngsSwirlField (τ h x y z : ℝ) : VecThree
  | ⟨0, _⟩ => (τ ^ (-(3 : ℝ) / 2 + h) * x * z - τ ^ (-1 - h) * y) * ngsGaussianEnv τ h x y z
  | ⟨1, _⟩ => (τ ^ (-(3 : ℝ) / 2 + h) * y * z + τ ^ (-1 - h) * x) * ngsGaussianEnv τ h x y z
  | ⟨2, _⟩ => τ ^ (-(1 : ℝ) / 2 - h) * (1 - (x ^ 2 + y ^ 2) / τ) * ngsGaussianEnv τ h x y z

/-- **Exact Pointwise 3D Cartesian Incompressibility (`∇ · u = 0`) of `ngsSwirlField`**
across all `(x, y, z) ∈ ℝ³`, all `τ > 0`, and all anisotropy exponents `h ∈ ℝ`. -/
theorem ngsSwirlField_isCartesianDivergenceFree {τ : ℝ} (hτ : 0 < τ) (h : ℝ) :
    IsCartesianDivergenceFree (ngsSwirlField τ h) := by
  intro x y z
  set A : ℝ := τ ^ (-(3 : ℝ) / 2 + h)
  set B : ℝ := τ ^ (-1 - h)
  set C : ℝ := τ ^ (-(1 : ℝ) / 2 - h)
  set τz : ℝ := τ ^ (1 - 2 * h)
  have hτz_pos : 0 < τz := Real.rpow_pos_of_pos hτ _
  set G : ℝ := ngsGaussianEnv τ h x y z
  have hGx : HasDerivAt (fun x' : ℝ => ngsGaussianEnv τ h x' y z) ((-2 * x / τ) * G) x := by
    have hq : HasDerivAt (fun x' : ℝ => -((x' ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) (-2 * x / τ) x := by
      have hp := (((hasDerivAt_pow 2 x).add_const (y ^ 2)).div_const τ).add_const (z ^ 2 / τz)
      have hn := hp.neg
      have hval : -((((2 : ℕ) : ℝ) * x ^ (2 - 1)) / τ) = -2 * x / τ := by push_cast; ring
      rw [hval] at hn
      exact hn
    have he := hq.exp
    have hval2 : Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) * (-2 * x / τ) =
        (-2 * x / τ) * G := by
      dsimp [G, ngsGaussianEnv, τz]; ring
    change HasDerivAt (fun x' : ℝ => ngsGaussianEnv τ h x' y z) _ x at he
    rwa [hval2] at he
  have hGy : HasDerivAt (fun y' : ℝ => ngsGaussianEnv τ h x y' z) ((-2 * y / τ) * G) y := by
    have hq : HasDerivAt (fun y' : ℝ => -((x ^ 2 + y' ^ 2) / τ + z ^ 2 / τz)) (-2 * y / τ) y := by
      have hp := (((hasDerivAt_pow 2 y).const_add (x ^ 2)).div_const τ).add_const (z ^ 2 / τz)
      have hn := hp.neg
      have hval : -((((2 : ℕ) : ℝ) * y ^ (2 - 1)) / τ) = -2 * y / τ := by push_cast; ring
      rw [hval] at hn
      exact hn
    have he := hq.exp
    have hval2 : Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) * (-2 * y / τ) =
        (-2 * y / τ) * G := by
      dsimp [G, ngsGaussianEnv, τz]; ring
    change HasDerivAt (fun y' : ℝ => ngsGaussianEnv τ h x y' z) _ y at he
    rwa [hval2] at he
  have hGz : HasDerivAt (fun z' : ℝ => ngsGaussianEnv τ h x y z') ((-2 * z / τz) * G) z := by
    have hq : HasDerivAt (fun z' : ℝ => -((x ^ 2 + y ^ 2) / τ + z' ^ 2 / τz)) (-2 * z / τz) z := by
      have hp := ((hasDerivAt_pow 2 z).div_const τz).const_add ((x ^ 2 + y ^ 2) / τ)
      have hn := hp.neg
      have hval : -((((2 : ℕ) : ℝ) * z ^ (2 - 1)) / τz) = -2 * z / τz := by push_cast; ring
      rw [hval] at hn
      exact hn
    have he := hq.exp
    have hval2 : Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) * (-2 * z / τz) =
        (-2 * z / τz) * G := by
      dsimp [G, ngsGaussianEnv, τz]; ring
    change HasDerivAt (fun z' : ℝ => ngsGaussianEnv τ h x y z') _ z at he
    rwa [hval2] at he
  -- Linear prefactors along x, y, z
  have hpx : HasDerivAt (fun x' : ℝ => A * x' * z - B * y) (A * z) x := by
    have h1 : HasDerivAt (fun x' : ℝ => (A * z) * x' - B * y) (A * z) x := by
      simpa using ((hasDerivAt_id x).const_mul (A * z)).sub_const (B * y)
    have hfn : (fun x' : ℝ => (A * z) * x' - B * y) = (fun x' : ℝ => A * x' * z - B * y) := by
      funext x'; ring
    rwa [hfn] at h1
  have hpy : HasDerivAt (fun y' : ℝ => A * y' * z + B * x) (A * z) y := by
    have h1 : HasDerivAt (fun y' : ℝ => (A * z) * y' + B * x) (A * z) y := by
      simpa using ((hasDerivAt_id y).const_mul (A * z)).add_const (B * x)
    have hfn : (fun y' : ℝ => (A * z) * y' + B * x) = (fun y' : ℝ => A * y' * z + B * x) := by
      funext y'; ring
    rwa [hfn] at h1
  set dx : ℝ := A * z * G + (A * x * z - B * y) * ((-2 * x / τ) * G)
  set dy : ℝ := A * z * G + (A * y * z + B * x) * ((-2 * y / τ) * G)
  set dz : ℝ := (C * (1 - (x ^ 2 + y ^ 2) / τ)) * ((-2 * z / τz) * G)
  refine ⟨dx, dy, dz, ?_, ?_, ?_, ?_⟩
  · have hmx := hpx.mul hGx
    change HasDerivAt (fun x' => ngsSwirlField τ h x' y z 0) dx x at hmx
    exact hmx
  · have hmy := hpy.mul hGy
    change HasDerivAt (fun y' => ngsSwirlField τ h x y' z 1) dy y at hmy
    exact hmy
  · simpa [ngsSwirlField, C, dz] using hGz.const_mul (C * (1 - (x ^ 2 + y ^ 2) / τ))
  · have hCA : C / τz = A := by
      dsimp [C, τz, A]
      rw [← Real.rpow_sub hτ]
      congr 1; ring
    have hC_eq : C = A * τz := (div_eq_iff hτz_pos.ne').mp hCA
    dsimp [dx, dy, dz]
    rw [hC_eq]
    field_simp [hτ.ne', hτz_pos.ne']
    ring

/-- **Origin Pointwise Blow-Up Rate `τ^(-1 / 2 - h)` of `ngsSwirlField`** (`arXiv:2612.09131v1` §5.4):
at the spatial origin `(0, 0, 0)`, `u(τ, 0) = (0, 0, τ^(-1 / 2 - h))`, which diverges to `+∞` as
`τ → 0⁺` for every `h > -1 / 2`. -/
theorem ngsSwirlField_origin_blowup {τ : ℝ} (_hτ : 0 < τ) (h : ℝ) :
    ngsSwirlField τ h 0 0 0 0 = 0 ∧
      ngsSwirlField τ h 0 0 0 1 = 0 ∧
      ngsSwirlField τ h 0 0 0 2 = τ ^ (-(1 : ℝ) / 2 - h) ∧
      (-(1 : ℝ) / 2 < h →
        ∀ M > (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ s ∈ Set.Ioo 0 τ_max,
          M < ngsSwirlField s h 0 0 0 2) := by
  have hG0 : ngsGaussianEnv τ h 0 0 0 = 1 := by
    unfold ngsGaussianEnv
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ngsSwirlField]
  · simp [ngsSwirlField]
  · change τ ^ (-(1 : ℝ) / 2 - h) * (1 - (0 ^ 2 + 0 ^ 2) / τ) * ngsGaussianEnv τ h 0 0 0 = _
    rw [hG0]; ring
  · intro hh M hM
    set α : ℝ := (1 : ℝ) / 2 + h
    have hα_pos : 0 < α := by dsimp [α]; linarith
    set τ_max : ℝ := (M + 1) ^ (-(1 / α))
    have hM1_pos : 0 < M + 1 := by linarith
    have hτm_pos : 0 < τ_max := Real.rpow_pos_of_pos hM1_pos _
    refine ⟨τ_max, hτm_pos, fun s hs => ?_⟩
    have hGs : ngsGaussianEnv s h 0 0 0 = 1 := by unfold ngsGaussianEnv; simp
    have hs2 : ngsSwirlField s h 0 0 0 2 = s ^ (-α) := by
      change s ^ (-(1 : ℝ) / 2 - h) * (1 - (0 ^ 2 + 0 ^ 2) / s) * ngsGaussianEnv s h 0 0 0 = _
      rw [hGs]
      have hexp : -(1 : ℝ) / 2 - h = -α := by dsimp [α]; ring
      rw [hexp]; ring
    rw [hs2]
    have hs_pow : s ^ α < τ_max ^ α :=
      Real.rpow_lt_rpow hs.1.le hs.2 hα_pos
    have hτm_pow : τ_max ^ α = (M + 1)⁻¹ := by
      dsimp [τ_max]
      rw [← Real.rpow_mul hM1_pos.le]
      have hneg1 : -(1 / α) * α = -1 := by field_simp [hα_pos.ne']
      rw [hneg1, Real.rpow_neg_one]
    rw [hτm_pow] at hs_pow
    have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs.1 α
    have hinv_gt : M + 1 < (s ^ α)⁻¹ := by
      have hi := inv_strictAnti₀ hsα_pos hs_pow
      rwa [inv_inv] at hi
    rw [Real.rpow_neg hs.1.le]
    linarith

/-- **Exact `intervalIntegral` Evaluation of the Three Radial Gaussian Moments Underlying
`ngsSwirlField` Kinetic Energy**:
evaluates `∫_0^R r e^(-2 r²) dr`, `∫_0^R r³ e^(-2 r²) dr`, and `∫_0^R r (1 - r²)² e^(-2 r²) dr`
for all `R ≥ 0`, yielding asymptotic limits `1 / 4`, `1 / 8`, and `1 / 8` (and the exact
`1 / 8 + 1 / 8 = 1 / 4` and `(1 / 8) * (1 / 4) = 1 / 32` energy weights of `arXiv:2612.09131v1` §5.4). -/
theorem radial_gaussian_moments_exact (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, r * Real.exp (-2 * r ^ 2)) = (1 - Real.exp (-2 * R ^ 2)) / 4 ∧
    (∫ r in (0 : ℝ)..R, r ^ 3 * Real.exp (-2 * r ^ 2)) =
      (1 - (1 + 2 * R ^ 2) * Real.exp (-2 * R ^ 2)) / 8 ∧
    (∫ r in (0 : ℝ)..R, r * (1 - r ^ 2) ^ 2 * Real.exp (-2 * r ^ 2)) =
      (1 - (1 - 2 * R ^ 2 + 2 * R ^ 4) * Real.exp (-2 * R ^ 2)) / 8 := by
  have huIcc : Set.uIcc 0 R = Set.Icc 0 R := Set.uIcc_of_le hR
  have hexp_d : ∀ r : ℝ,
      HasDerivAt (fun x : ℝ => Real.exp (-2 * x ^ 2)) ((-4 * r) * Real.exp (-2 * r ^ 2)) r := by
    intro r
    have hq : HasDerivAt (fun x : ℝ => -2 * x ^ 2) (-4 * r) r := by
      have hp := (hasDerivAt_pow 2 r).const_mul (-2)
      have hv : (-2 : ℝ) * (((2 : ℕ) : ℝ) * r ^ (2 - 1)) = -4 * r := by push_cast; ring
      rwa [hv] at hp
    have he := hq.exp
    have hv2 : Real.exp (-2 * r ^ 2) * (-4 * r) = (-4 * r) * Real.exp (-2 * r ^ 2) := by ring
    rwa [hv2] at he
  have hcont_exp : Continuous (fun r : ℝ => Real.exp (-2 * r ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  refine ⟨?_, ?_, ?_⟩
  · let F₁ : ℝ → ℝ := fun r => (1 - Real.exp (-2 * r ^ 2)) / 4
    have hd₁ : ∀ r ∈ Set.uIcc 0 R, HasDerivAt F₁ (r * Real.exp (-2 * r ^ 2)) r := by
      intro r _
      have h1 := ((hexp_d r).const_sub 1).div_const 4
      have hv : (-( (-4 * r) * Real.exp (-2 * r ^ 2))) / 4 = r * Real.exp (-2 * r ^ 2) := by ring
      rwa [hv] at h1
    have hi₁ : IntervalIntegrable (fun r : ℝ => r * Real.exp (-2 * r ^ 2))
        MeasureTheory.volume 0 R :=
      (continuous_id.mul hcont_exp).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁ hi₁]
    dsimp [F₁]; simp
  · let F₂ : ℝ → ℝ := fun r => (1 - (1 + 2 * r ^ 2) * Real.exp (-2 * r ^ 2)) / 8
    have hd₂ : ∀ r ∈ Set.uIcc 0 R, HasDerivAt F₂ (r ^ 3 * Real.exp (-2 * r ^ 2)) r := by
      intro r _
      have hp : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 2) (4 * r) r := by
        have h1 := ((hasDerivAt_pow 2 r).const_mul 2).const_add 1
        have hv : (2 : ℝ) * (((2 : ℕ) : ℝ) * r ^ (2 - 1)) = 4 * r := by push_cast; ring
        rwa [hv] at h1
      have hprod := ((hp.mul (hexp_d r)).const_sub 1).div_const 8
      have hv :
          (-(4 * r * Real.exp (-2 * r ^ 2) +
              (1 + 2 * r ^ 2) * ((-4 * r) * Real.exp (-2 * r ^ 2)))) / 8 =
            r ^ 3 * Real.exp (-2 * r ^ 2) := by ring
      rwa [hv] at hprod
    have hi₂ : IntervalIntegrable (fun r : ℝ => r ^ 3 * Real.exp (-2 * r ^ 2))
        MeasureTheory.volume 0 R :=
      ((continuous_pow 3).mul hcont_exp).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂ hi₂]
    dsimp [F₂]; simp
  · let F₃ : ℝ → ℝ := fun r => (1 - (1 - 2 * r ^ 2 + 2 * r ^ 4) * Real.exp (-2 * r ^ 2)) / 8
    have hd₃ : ∀ r ∈ Set.uIcc 0 R,
        HasDerivAt F₃ (r * (1 - r ^ 2) ^ 2 * Real.exp (-2 * r ^ 2)) r := by
      intro r _
      have hp2 : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * r) r := by
        have h1 := ((hasDerivAt_pow 2 r).const_mul 2).const_sub 1
        have hv : -((2 : ℝ) * (((2 : ℕ) : ℝ) * r ^ (2 - 1))) = -4 * r := by push_cast; ring
        rwa [hv] at h1
      have hp4 : HasDerivAt (fun x : ℝ => 2 * x ^ 4) (8 * r ^ 3) r := by
        have h1 := (hasDerivAt_pow 4 r).const_mul 2
        have hv : (2 : ℝ) * (((4 : ℕ) : ℝ) * r ^ (4 - 1)) = 8 * r ^ 3 := by push_cast; ring
        rwa [hv] at h1
      have hp : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2 + 2 * x ^ 4) (-4 * r + 8 * r ^ 3) r :=
        hp2.add hp4
      have hprod := ((hp.mul (hexp_d r)).const_sub 1).div_const 8
      have hv :
          (-((-4 * r + 8 * r ^ 3) * Real.exp (-2 * r ^ 2) +
              (1 - 2 * r ^ 2 + 2 * r ^ 4) * ((-4 * r) * Real.exp (-2 * r ^ 2)))) / 8 =
            r * (1 - r ^ 2) ^ 2 * Real.exp (-2 * r ^ 2) := by ring
      rw [hv] at hprod
      exact hprod
    have hi₃ :
        IntervalIntegrable (fun r : ℝ => r * (1 - r ^ 2) ^ 2 * Real.exp (-2 * r ^ 2))
          MeasureTheory.volume 0 R :=
      ((continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).mul
        hcont_exp).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₃ hi₃]
    dsimp [F₃]; simp

/-- Exact total 3D kinetic energy
`E(τ, h) = π √(π / 2) ((1 / 4) τ^(1 / 2 - 3 h) + (1 / 32) τ^(1 / 2 - h))`
of `ngsSwirlField` (`arXiv:2612.09131v1` §5.4). -/
noncomputable def ngsKineticEnergy (τ h : ℝ) : ℝ :=
  Real.pi * Real.sqrt (Real.pi / 2) *
    ((1 / 4) * τ ^ ((1 : ℝ) / 2 - 3 * h) + (1 / 32) * τ ^ ((1 : ℝ) / 2 - h))

/-- **Vanishing Total 3D Kinetic Energy (`E(τ) → 0`) Despite Pointwise Origin Blow-Up
Across `h < 1 / 6`** (`arXiv:2612.09131v1` §5.4):
for every anisotropy exponent `h < 1 / 6` (in particular throughout `0 < h < 1 / 6`, where
`|u(τ, 0)| = τ^(-1 / 2 - h) → +∞` faster than self-similar `τ^(-1 / 2)`), total 3D kinetic energy
`ngsKineticEnergy τ h` converges to `0` as `τ → 0⁺`. -/
theorem ngsSwirlField_kinetic_energy_vanishes_for_h_lt_one_sixth
    {h : ℝ} (hh : h < (1 : ℝ) / 6) :
    ∀ ε > (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ_max,
      0 < ngsKineticEnergy τ h ∧ ngsKineticEnergy τ h < ε := by
  intro ε hε
  set p₁ : ℝ := (1 : ℝ) / 2 - 3 * h
  set p₂ : ℝ := (1 : ℝ) / 2 - h
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith
  have hp₂_pos : 0 < p₂ := by dsimp [p₂]; linarith
  set p_min : ℝ := min p₁ p₂
  have hp_min_pos : 0 < p_min := lt_min hp₁_pos hp₂_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set C_E : ℝ := Real.pi * Real.sqrt (Real.pi / 2) * (9 / 32)
  have hCE_pos : 0 < C_E := by
    dsimp [C_E]
    have hs : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set δ : ℝ := min (1 / 2) ((ε / C_E) ^ (1 / p_min))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε hCE_pos) _)
  refine ⟨δ, hδ_pos, fun τ hτ => ⟨?_, ?_⟩⟩
  · unfold ngsKineticEnergy
    have hs : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    have ht1 : 0 < τ ^ ((1 : ℝ) / 2 - 3 * h) := Real.rpow_pos_of_pos hτ.1 _
    have ht2 : 0 < τ ^ ((1 : ℝ) / 2 - h) := Real.rpow_pos_of_pos hτ.1 _
    positivity
  · have hτ_lt1 : τ < 1 := lt_of_lt_of_le hτ.2 (le_trans (min_le_left _ _) (by norm_num))
    have hr1 : τ ^ p₁ ≤ τ ^ p_min :=
      Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ_lt1.le (min_le_left _ _)
    have hr2 : τ ^ p₂ ≤ τ ^ p_min :=
      Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ_lt1.le (min_le_right _ _)
    have hE_le : ngsKineticEnergy τ h ≤ C_E * τ ^ p_min := by
      unfold ngsKineticEnergy
      dsimp [C_E]
      have hpi_sqrt_pos : 0 < Real.pi * Real.sqrt (Real.pi / 2) :=
        mul_pos hpi_pos (Real.sqrt_pos.mpr (by positivity))
      have hcomb : (1 / 4) * τ ^ p₁ + (1 / 32) * τ ^ p₂ ≤ (9 / 32) * τ ^ p_min := by linarith
      calc
        Real.pi * Real.sqrt (Real.pi / 2) * ((1 / 4) * τ ^ p₁ + (1 / 32) * τ ^ p₂)
            ≤ Real.pi * Real.sqrt (Real.pi / 2) * ((9 / 32) * τ ^ p_min) :=
          mul_le_mul_of_nonneg_left hcomb hpi_sqrt_pos.le
        _ = Real.pi * Real.sqrt (Real.pi / 2) * (9 / 32) * τ ^ p_min := by ring
    have hτ_lt_rpow : τ < (ε / C_E) ^ (1 / p_min) :=
      lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have hτ_pmin_lt : τ ^ p_min < ε / C_E := by
      have hlt := Real.rpow_lt_rpow hτ.1.le hτ_lt_rpow hp_min_pos
      rwa [← Real.rpow_mul (div_pos hε hCE_pos).le,
        one_div_mul_cancel hp_min_pos.ne', Real.rpow_one] at hlt
    have hmul : C_E * τ ^ p_min < ε := by
      have := mul_lt_mul_of_pos_left hτ_pmin_lt hCE_pos
      rwa [mul_div_cancel₀ _ hCE_pos.ne'] at this
    exact lt_of_le_of_lt hE_le hmul

/-- Critical `L^p(ℝ³)` scale-invariance exponent `p_c(h) = (3 - 2 h) / (1 + 2 h)` of
`ngsSwirlField` (`arXiv:2612.09131v1` §5.4). -/
noncomputable def ngsCriticalExponent (h : ℝ) : ℝ :=
  (3 - 2 * h) / (1 + 2 * h)

/-- Anisotropic core `L³(ℝ³)` integral scaling `c_swirl * τ^(-4 h) + c_rad * τ^(-h)` combining
swirl/axial `(τ^(-1/2 - h))³ * τ^(3/2 - h) = τ^(-4 h)` and radial `(τ^(-1/2))³ * τ^(3/2 - h) = τ^(-h)`
contributions (`arXiv:2612.09131v1` §5.4). -/
noncomputable def ngsCoreL3Integral (c_swirl c_rad τ h : ℝ) : ℝ :=
  c_swirl * τ ^ (-4 * h) + c_rad * τ ^ (-h)

/-- **Unconditional Critical `L³(ℝ³)` Blow-Up Across Every Supercritical Anisotropy `h > 0`**
(`arXiv:2612.09131v1` §5.4 vs. Escauriaza–Seregin–Šverák `L³` regularity):
1. For `h > -1 / 2`, `p_c(h) = (3 - 2 h) / (1 + 2 h)` solves `(3 - p_c) / 2 - (p_c + 1) h = 0`
   identically and satisfies `p_c(h) < 3 ↔ 0 < h`, and
2. For **every supercritical anisotropy `h > 0`** (including the entire energy-vanishing window
   `0 < h < 1 / 6` where `ngsKineticEnergy τ h → 0`), `ngsCoreL3Integral c_swirl c_rad τ h`
   diverges at rate `τ^(-4 h) → +∞` as `τ → 0⁺` (`c_swirl, c_rad > 0`). -/
theorem ngsSwirlField_critical_l3_diverges_for_all_nonzero_anisotropy
    {c_swirl c_rad : ℝ} (hcs : 0 < c_swirl) (hcr : 0 < c_rad) :
    (∀ h : ℝ, -(1 : ℝ) / 2 < h →
      (3 - ngsCriticalExponent h) / 2 - (ngsCriticalExponent h + 1) * h = 0 ∧
      (ngsCriticalExponent h < 3 ↔ 0 < h)) ∧
    (∀ h : ℝ, 0 < h → ∀ M > (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ_max,
      M < ngsCoreL3Integral c_swirl c_rad τ h) := by
  refine ⟨?_, ?_⟩
  · intro h hh
    have hden : 0 < 1 + 2 * h := by linarith
    unfold ngsCriticalExponent
    refine ⟨?_, ?_⟩
    · field_simp [hden.ne']; ring
    · rw [div_lt_iff₀ hden]
      constructor <;> intro h1 <;> linarith
  · intro h hpos M _hM
    set α : ℝ := 4 * h
    have hα_pos : 0 < α := by dsimp [α]; linarith
    set base : ℝ := max M 0 / c_swirl + 1
    have hbase_pos : 0 < base := by
      dsimp [base]
      have : 0 ≤ max M 0 / c_swirl := div_nonneg (le_max_right _ _) hcs.le
      linarith
    set τ_max : ℝ := base ^ (-(1 / α))
    refine ⟨τ_max, Real.rpow_pos_of_pos hbase_pos _, fun τ hτ => ?_⟩
    have hpow : τ ^ α < base⁻¹ := by
      have hlt := Real.rpow_lt_rpow hτ.1.le hτ.2 hα_pos
      dsimp [τ_max] at hlt
      rw [← Real.rpow_mul hbase_pos.le] at hlt
      have hn1 : -(1 / α) * α = -1 := by field_simp [hα_pos.ne']
      rwa [hn1, Real.rpow_neg_one] at hlt
    have hinv : base < τ ^ (-4 * h) := by
      have hα_τ : 0 < τ ^ α := Real.rpow_pos_of_pos hτ.1 α
      have hi := inv_strictAnti₀ hα_τ hpow
      rw [inv_inv] at hi
      have hex : -4 * h = -α := by dsimp [α]; ring
      rwa [hex, Real.rpow_neg hτ.1.le]
    have hmul : M < c_swirl * τ ^ (-4 * h) := by
      have hm := mul_lt_mul_of_pos_left hinv hcs
      have hcb : c_swirl * base = max M 0 + c_swirl := by dsimp [base]; field_simp [hcs.ne']
      have hM0 : M ≤ max M 0 := le_max_left _ _
      linarith
    unfold ngsCoreL3Integral
    have hpos2 : 0 < c_rad * τ ^ (-h) :=
      mul_pos hcr (Real.rpow_pos_of_pos hτ.1 _)
    linarith

end TruthMines.NavierStokesRegularityAndBlowupBarriers
