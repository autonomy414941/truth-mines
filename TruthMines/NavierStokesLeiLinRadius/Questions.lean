import TruthMines.Frontier
import TruthMines.NavierStokesLeiLinRadius.LacunaryTwoArcLowerBound
import TruthMines.NavierStokesLeiLinRadius.GlobalMildRegularity

/-!
# Named Questions and Frontier for 3D Navier–Stokes Critical Lei–Lin Bilinear Constants and Global Regularity Radius

Registers the negative answer to Zhang & Liu's open integrated-ratio question (`arXiv:2612.05338v1`,
§2 Remark & §3) via traceless outer-product solenoidal tensor duality on `ℝ³` and `𝕋³` together with
the independent collision-free two-arc lacunary lower bound on `𝕋³`, the global mild regularity and
`𝒳¹(𝕋³)` persistence threshold `R_μ = (32 / 11) μ` for `𝒳¹(𝕋³)` data on `𝕋³`, and the classical
large-data 3D periodic global regularity problem formulated in `𝒳¹(𝕋³)`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.NavierStokesLeiLinRadius

/-! ## Settled open questions and improved critical regularity thresholds -/

/-- **Negative Answer to the `2 / (3 √3)` Integrated Lei–Lin Ratio Question on `ℝ³` and `𝕋³`
with Two-Sided Bounds on `C_opt(𝕋³)`** (`arXiv:2612.05338v1`, §2 Remark after Proposition 4 & §3
Conclusion):
1. Solenoidal polarization-direction tensor duality using the traceless symmetric `3 × 3` outer-product
   tensor `M(p, a)_{i,j} = (9 / 70)(p̂_i p̂_j - δ_{ij} / 3) - (29 / 100)(Re(â_i conj(â_j)) - δ_{ij} / 3)`
   proves the improved integrated bilinear upper bound `C ≤ 11 / 32 = 0.34375 < 2 / (3 √3) ≈ 0.384900`
   for the physical 3D Navier–Stokes convective nonlinearity `𝒩(u) = -ℙ[(u · ∇) u]` simultaneously
   on Euclidean space `ℝ³` (with strong measurability and `𝒳⁻¹(ℝ³)` Bochner integrability of
   `𝒩_{ℝ³}(u)`, directly answering Zhang & Liu's `ℝ³` integrated-ratio question negatively) and on
   the periodic torus `𝕋³` (with `𝒳⁻¹(𝕋³)` summability of `𝒩_{𝕋³}(u)`), showing that the integrated
   ratios remain bounded strictly away from the single-pair kernel supremum `C_* = 2 / (3 √3)`
   (while the exact optimal integrated constants `C_opt(ℝ³), C_opt(𝕋³) ≤ 11 / 32` remain open);
2. An independent periodic construction via collision-free orthogonal two-arc lacunary mode
   interactions on `𝕋³` proves the explicit lower bound
   `C_opt(𝕋³) ≥ 3 / 25 + 18 / (25 √13) > 31969 / 100000`, bracketing the optimal periodic critical
   Lei–Lin bilinear constant inside `[3 / 25 + 18 / (25 √13), 11 / 32] ⊂ (0.31969, 0.34375]`
   (leaving a gap of approximately `0.02406`). -/
@[open_question, search_keys "Navier-Stokes" "Lei-Lin space" "2612.05338" "Zhang Liu" "bilinear constant" "solenoidal tensor duality"]
def NavierStokesLeiLinBilinearBoundsResolution : Prop :=
  ((11 : ℝ) / 32 < 2 / (3 * Real.sqrt 3)) ∧
  ((31969 : ℝ) / 100000 < twoArcLacunaryConstant ∧
    twoArcLacunaryConstant < (11 : ℝ) / 32) ∧
  (∀ u : TorusVelocity,
    IsMeanZero u → IsTorusDivergenceFree u → IsTorusRealitySymmetric u →
    TorusSummableXOne u →
      TorusSummableXMinusOne (torusConvectiveNonlinearity u) ∧
      torusXMinusOneNorm (torusConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∑' p : Wavevector,
            if p = 0 then (0 : ℝ)
            else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p)) ^ 2 ≤
        (11 / 32 : ℝ) * torusXMinusOneNorm u * torusXOneNorm u) ∧
  (∀ u : R3FourierVelocity,
    AEStronglyMeasurable u volume →
    IsR3DivergenceFree u → IsR3RealitySymmetric u →
    Integrable (fun ξ : Vec3R => cVecNorm (u ξ) / vecNorm ξ) volume →
    Integrable (fun ξ : Vec3R => vecNorm ξ * cVecNorm (u ξ)) volume →
      AEStronglyMeasurable (r3ConvectiveNonlinearity u) volume ∧
      Integrable (fun ξ : Vec3R => cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ) volume ∧
      r3XMinusOneNorm (r3ConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∫ ξ : Vec3R, solenoidalDualTensor ξ (u ξ) i j * cVecNorm (u ξ)) ^ 2 ≤
        (11 / 32 : ℝ) * r3XMinusOneNorm u * r3XOneNorm u) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ u : TorusVelocity,
      IsMeanZero u ∧ IsTorusDivergenceFree u ∧ IsTorusRealitySymmetric u ∧
      TorusSummableXOne u ∧
      0 < torusXMinusOneNorm u ∧ 0 < torusXOneNorm u ∧
      (twoArcLacunaryConstant - ε) * torusXMinusOneNorm u * torusXOneNorm u ≤
        torusXMinusOneNorm (torusConvectiveNonlinearity u))

theorem navierStokesLeiLinBilinearBoundsResolution_proved :
    NavierStokesLeiLinBilinearBoundsResolution :=
  ⟨eleven_div_32_lt_zhang_liu_constant,
   ⟨lacunary_constant_gt_31969_div_100000, twoArcLacunaryConstant_lt_11_div_32⟩,
   fun _ hmz hdiv hreal hu1 =>
     torus_tsum_navierStokes_leiLin_bilinear_bound_11_32 hmz hdiv hreal hu1,
   fun _ hmeas hdiv hreal hum1 hu1 =>
     r3_navierStokes_leiLin_bilinear_bound_11_32 hmeas hdiv hreal hum1 hu1,
   two_arc_lacunary_lower_bound⟩

/-- **Global Mild Regularity and `𝒳¹(𝕋³)` Persistence Below `R_μ = (32 / 11) μ` for `𝒳¹(𝕋³)` Data
of 3D Periodic Incompressible Navier–Stokes**:
1. Establishes the explicit critical Lei–Lin `𝒳⁻¹(𝕋³)` smallness threshold
   `R_μ = (32 / 11) μ ≈ 2.9090909 μ` for global mild regularity of smoother periodic initial data
   `u₀ ∈ 𝒳¹(𝕋³)` (`TorusSummableXOne u₀`, a smaller data class than `𝒳⁻¹(𝕋³)`, where
   Ambrose–Lopes Filho–Nussenzveig Lopes `arXiv:2205.12383`, Theorem 1 proved periodic mild
   well-posedness below an unspecified sufficiently small `ε₀ > 0`), exceeding the unit-normalized
   periodic transfers `μ`, `2 μ`, and `(3 √3 / 2) μ ≈ 2.5980762 μ` (`+11.97%`) of the `ℝ³`
   rough-data `u₀ ∈ 𝒳⁻¹(ℝ³)` thresholds of Lei–Lin (2011), Dascaliuc–Pham–Thomann (2024), and
   Zhang & Liu (`arXiv:2612.05338v1`, Theorem 1, formulated under `(2π)^{-3}` Fourier normalization);
2. Establishes global-in-time infinite-dimensional mild existence, uniqueness among all mean-zero,
   divergence-free, Hermitian reality-symmetric Duhamel mild solutions in `C([0, ∞); 𝒳⁰(𝕋³))`
   (`IsTorusNavierStokesMildSolution μ u₀ v`), persistence `u ∈ C([0, ∞); 𝒳¹(𝕋³))`,
   `𝒳⁻¹(𝕋³)` Lyapunov monotonicity, global `L¹(0, ∞; 𝒳¹(𝕋³))` viscous dissipation, and uniform
   global `𝒳⁰(𝕋³)` bounds for every divergence-free, mean-zero, Hermitian reality-symmetric
   `u₀ ∈ 𝒳¹(𝕋³)` (`TorusSummableXOne u₀`) satisfying `‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ`;
3. Exhibits for every `μ > 0` an explicit divergence-free 3D initial velocity field `u₀ ∈ 𝒳¹(𝕋³)`
   with `(3 √3 / 2) μ < ‖u₀‖_{𝒳⁻¹(𝕋³)} = (14 / 5) μ < (32 / 11) μ` and genuinely nonvanishing
   convective nonlinearity `𝒩_{𝕋³}(u₀) ≠ 0` admitting a unique global mild solution. -/
@[open_question, search_keys "3D Navier-Stokes" "Lei-Lin space" "global existence radius" "2612.05338" "32/11"]
def TorusNavierStokesExpandedLeiLinGlobalRegularityRadius : Prop :=
  (∀ μ : ℝ, 0 < μ → zhangLiuRadius μ < solenoidalDualityRadius μ) ∧
  (∀ μ : ℝ, 0 < μ →
    ∀ u₀ : TorusVelocity,
      IsMeanZero u₀ → IsTorusDivergenceFree u₀ → IsTorusRealitySymmetric u₀ →
      TorusSummableXOne u₀ →
      torusXMinusOneNorm u₀ < solenoidalDualityRadius μ →
        ∃ u : ℝ → TorusVelocity,
          IsTorusNavierStokesMildSolution μ u₀ u ∧
          (∀ t : ℝ, 0 ≤ t → TorusSummableXOne (u t)) ∧
          IsContinuousInXOneOn (Ici (0 : ℝ)) u ∧
          (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
            torusXMinusOneNorm (u t₂) +
              (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) *
                ∫ s in t₁..t₂, torusXOneNorm (u s) ≤
            torusXMinusOneNorm (u t₁)) ∧
          (∀ T : ℝ, 0 ≤ T →
            ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) ≤
              torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)) ∧
          (∀ t : ℝ, 0 ≤ t →
            torusXZeroNorm (u t) ≤
              torusXZeroNorm u₀ *
                Real.exp (2 * (torusXMinusOneNorm u₀ /
                  (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)))) ∧
          (∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
            ∀ t : ℝ, 0 ≤ t → v t = u t)) ∧
  (∀ μ : ℝ, 0 < μ →
    ∃ u₀ : TorusVelocity,
      IsMeanZero u₀ ∧ IsTorusDivergenceFree u₀ ∧ IsTorusRealitySymmetric u₀ ∧
      TorusSummableXOne u₀ ∧
      torusXMinusOneNorm u₀ = (14 / 5 : ℝ) * μ ∧
      zhangLiuRadius μ < torusXMinusOneNorm u₀ ∧
      torusXMinusOneNorm u₀ < solenoidalDualityRadius μ ∧
      torusConvectiveNonlinearity u₀ ![1, 1, 0] 2 =
        -Complex.I * (((7 / 10 : ℝ) * μ : ℝ) : ℂ) ^ 2 ∧
      torusConvectiveNonlinearity u₀ ≠ 0 ∧
      ∃ u : ℝ → TorusVelocity,
        IsTorusNavierStokesMildSolution μ u₀ u ∧
        IsContinuousInXOneOn (Ici (0 : ℝ)) u ∧
        (∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
          ∀ t : ℝ, 0 ≤ t → v t = u t))

theorem torusNavierStokesExpandedLeiLinGlobalRegularityRadius_proved :
    TorusNavierStokesExpandedLeiLinGlobalRegularityRadius :=
  ⟨fun _ hμ => zhangLiuRadius_lt_solenoidalDualityRadius hμ,
   fun _ hμ _ hmz₀ hdiv₀ hreal₀ hu₀_1 hsmall =>
     torus_navierStokes_global_mild_existence_32_11 hμ hmz₀ hdiv₀ hreal₀ hu₀_1 hsmall,
   fun _ hμ => torus_navierStokes_beyond_zhang_liu_witness hμ⟩

/-! ## Open frontier questions -/

/-- **Large-Data Global Mild Regularity of 3D Periodic Incompressible Navier–Stokes in `𝒳¹(𝕋³)`**
(the classical large-data 3D periodic Navier–Stokes global regularity problem formulated in the
Lei–Lin Fourier-`L¹` space `𝒳¹(𝕋³)`):
For every viscosity `μ > 0` and every mean-zero, divergence-free, Hermitian reality-symmetric
initial Fourier velocity field `u₀ ∈ 𝒳¹(𝕋³)` (without assuming `‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ`),
does there exist a global-in-time mild solution `u : ℝ → TorusVelocity` of the 3D incompressible
periodic Navier–Stokes equations satisfying `IsTorusNavierStokesMildSolution μ u₀ u`,
`∀ t ≥ 0, TorusSummableXOne (u t)`, and `IsContinuousInXOneOn [0, ∞) u`? -/
@[open_question, search_keys "3D Navier-Stokes" "global regularity" "Millennium problem" "Lei-Lin space" "large initial data"]
def NavierStokesGlobalMildRegularityArbitraryLeiLinDataQuestion : Prop :=
  ∀ μ : ℝ, 0 < μ →
    ∀ u₀ : TorusVelocity,
      IsMeanZero u₀ → IsTorusDivergenceFree u₀ → IsTorusRealitySymmetric u₀ →
      TorusSummableXOne u₀ →
        ∃ u : ℝ → TorusVelocity,
          IsTorusNavierStokesMildSolution μ u₀ u ∧
          (∀ t : ℝ, 0 ≤ t → TorusSummableXOne (u t)) ∧
          IsContinuousInXOneOn (Ici (0 : ℝ)) u

end TruthMines.NavierStokesLeiLinRadius
