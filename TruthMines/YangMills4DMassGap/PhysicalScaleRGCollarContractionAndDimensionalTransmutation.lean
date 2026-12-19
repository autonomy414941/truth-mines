module

public import TruthMines.YangMills4DMassGap.CoarseEffectiveRGSusceptibilityAndOSQuotientBridge

/-!
# Two-Loop Asymptotic-Freedom RG Scale-Depth & Perturbative Anti-Screening, Physical-Block 3D Collar-to-Coarse Contraction & Transverse Spacetime Isotropy, and `c_RG`-Free Multi-Channel `OSQuotientSpace` Continuum Mass-Gap & Non-Triviality Equivalence

This module advances the multi-scale Wilson–Balaban `2^k`-decimated effective renormalization-group
tower (`rgScaleLattice k`, `pureRGDecimate k`, `iteratedPushWeight k`, `iteratedCondExpectation k`)
at physical block spacing `2^{k_n} a(\beta_n) \in (d_{\mathrm{RG}}/2, d_{\mathrm{RG}}]` toward the
unconditional continuum mass-gap main theorem by establishing three core results in pure Lean 4:

1. **Exact Two-Loop Asymptotic-Freedom RG Running-Step Law, Dimensional-Transmutation Scale
   Separation, and Unconditional `\Omega_N(\beta^{-7/4})` Perturbative RG Anti-Screening**
   (`asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening`):
   - Proves exact dyadic physical-scale additivity
     `dyadicPhysicalRGScale (2^m * d_RG) a = dyadicPhysicalRGScale d_RG a + m` (`0 < a ≤ d_RG`),
     the closed-form logarithm of `twoLoopLatticeSpacing N Λ_L β`, the **exact non-asymptotic
     two-sided two-loop RG running-step sandwich**
     `(12 \pi^2 / (11 N^2)) \beta - (51 / 121) \ln(\beta / (2 N b_0)) + \ln(\Lambda_L d_{\mathrm{RG}}) - \ln 2 < k_{\mathrm{phys}}(\beta) \ln 2 \le (12 \pi^2 / (11 N^2)) \beta - (51 / 121) \ln(\beta / (2 N b_0)) + \ln(\Lambda_L d_{\mathrm{RG}})`,
     the dimensional-transmutation exponential block-factor sandwich on `2^{k_{\mathrm{phys}}(\beta)}`,
     and the exact asymptotic-freedom linear RG running slope
     `\lim_{\beta \to +\infty} k_{\mathrm{phys}}(\beta) / \beta = 12 \pi^2 / (11 N^2 \ln 2) > 0`;
   - Defines the computable UV perturbative RG horizon `uvPerturbativeRGScale N β`, proves that
     every rung `0 \le r \le \mathrm{uvPerturbativeRGScale}\,N\,\beta` automatically satisfies
     `constructiveMultiscaleThreshold N r \le \beta` with logarithmic growth
     `\lim_{\beta \to +\infty} \mathrm{uvPerturbativeRGScale}\,N\,\beta / \ln \beta = 1 / (4 \ln 2)`
     and dimensional-transmutation scale separation
     `\mathrm{uvPerturbativeRGScale}\,N\,\beta / k_{\mathrm{phys}}(\beta) \to 0`;
   - Evaluates the `2^k / \beta^2` coarse `0^{++}` glueball coercivity bounds at the UV crossover
     `k = \mathrm{uvPerturbativeRGScale}\,N\,\beta` to establish **unconditional (`\beta`-only,
     4D-volume-uniform) `\Omega_N(\beta^{-7/4})` variance, positive-time drop, and 3D/4D
     susceptibility lower bounds** for both `zeroSliceOctahedralScalarPlaquette` and
     `sliceZeroMomentumOctahedralClover 0`, proving that `\beta^2 \operatorname{Var}_{w_{r_{\mathrm{UV}}(\beta)}}(O_{0^{++}}) \gtrsim \beta^{1/4} \to +\infty`
     diverges unconditionally via infrared anti-screening along the weak-coupling RG flow.

2. **Physical-Block (`\ell = 2^k`) 3D Spatial-Collar Conditional-Variance Contraction to All-Channel
   Coarse & Microscopic Exponential Clustering, Antipodal Coarse Collar Sufficiency, and 4D
   Spacetime-Isotropic Equal-Time Spatial Dominance**
   (`coarseEffectiveRG_physicalBlockCollar_and_transverseIsotropy_reduction`):
   - Defines `HasCoarseSpatialBoundaryCovarianceDecay` and `zeroSlicePlanarSpatialClover`, proves
     exact coarse-to-fine collar and folded-past link support pullback along `pureRGDecimate k`, and
     shows that `HasSpatialCollarConditionalVarianceFloor` across physical block thickness `2^k`
     (`1 \le k`, `0 < q_{\mathrm{RG}} < 1`) simultaneously implies:
     (a) step-by-step and antipodal `(0, M_0)` coarse spatial-collar covariance decay on `w_k`,
     (b) universal unit-prefactor coarse exponential clustering `C^{w_k}_O(\tau) \le q_{\mathrm{RG}}^\tau \operatorname{Var}_{w_k}(O)`
         and finite temporal & mass-tilted coarse RG susceptibilities for **every** continuous
         zero-slice coarse observable `O` (`\forall \tau \le M_0`), and
     (c) simultaneous microscopic `1 \times 1` fine-lattice even-time exponential clustering
         `C_F(2 t) \le C_F(0) \exp(-((-\ln q_{\mathrm{RG}}) / 2^k) (2 t))` on `L_k`;
   - Conversely proves that **single-pair antipodal `(0, M_0)` coarse collar covariance decay**
     `HasCoarseSpatialBoundaryCovarianceDecay N M M_0 0 M_0 w_k (q_{\mathrm{RG}}^{M_0})` suffices
     by itself for all-time coarse exponential clustering and susceptibility bounds;
   - Establishes **all-lag (`\forall \tau : \mathbb{N}`, even and odd `\tau`, `1 \le k`) positive
     semidefiniteness and Cauchy–Schwarz** for the coarse two-point bilinear form
     `(A, B) \mapsto \operatorname{Cov}_{w_k}(A, B \circ T_0^\tau)`, proves unit-prefactor (`1 \times`)
     planar dominance `C^{w_k}_{O_{\mathrm{oct}}(0)}(\tau) \le C^{w_k}_{O_{23}(0)}(\tau)`, and on
     4D-symmetric coarse tori `M = fun _ => 2 * M_0` combines `Equiv.swap 0 1` invariance of the
     transverse `(2, 3)`-plane clover `O_{23}(0)` to dominate the 4D Euclidean-time correlator and
     mass-tilted susceptibility of `O_{\mathrm{oct}}(0)` by the **pure equal-time 3D spatial
     correlator** `weightedAxisConnectedCorrelator w_k 1 (O_{23} 0) \tau` on `x_0 = 0`.

3. **Single-Input (`c_{\mathrm{RG}}`-Free & Per-Channel-Hypothesis-Free) Physical-Scale 3D Collar
   Contraction to Multi-Channel `OSQuotientSpace` Continuum Mass-Gap Theorem & Exact `0^{++}`
   Non-Triviality Equivalence (`\leftrightarrow`)**
   (`physicalScaleCollar_varianceNormalized_osQuotient_and_nontriviality_iff`):
   - Using uniform equal-time coarse-variance normalization
     `Z_{\mathrm{var}}(n, o) = (\operatorname{Var}_{w_{k_n}}(O_{\mathrm{ext}}(n, o)))^{-1/2}`,
     constructs the multi-channel continuum Osterwalder–Schrader Hilbert space `OSQuotientSpace hΓ`
     and self-adjoint transfer contraction semigroup `osQuotientShift hΓ hbd r` (`\|T_1\|_{\mathrm{op}} \le q_{\mathrm{RG}} < 1`,
     `\|T_r \Psi\|^2 \le \exp(-2 ((-\ln q_{\mathrm{RG}})/\delta_{\mathrm{RG}}) (r \delta_{\mathrm{RG}})) \|\Psi\|^2`,
     `|Γ o_1 o_2 r| \le q_{\mathrm{RG}}^{r + 1}`, exact `C = +1` vs. `C = -1` superselection, and
     simultaneous microscopic `1 \times 1` fine-lattice exponential decay at physical rate
     `\ge (-\ln q_{\mathrm{RG}}) / d_{\mathrm{RG}}`) from **physical-block 3D spatial-collar
     contraction alone** — requiring **zero `c_{\mathrm{RG}}` assumption** and **zero per-channel
     decay hypotheses** across arbitrary finite channel families `\iota`;
   - Proves the **exact three-way continuum `0^{++}` non-triviality equivalence (`\leftrightarrow`)**
     `osChannelClass hΓ none \ne 0 \leftrightarrow 0 < Γ none none 0 \leftrightarrow \exists c_{\mathrm{RG}} > 0, \forall^\infty j, c_{\mathrm{RG}} \operatorname{Var}_{w_{k_{\varphi(j)}}}(O_{\mathrm{oct}}) \le C^{w_{k_{\varphi(j)}}}_{O_{\mathrm{oct}}}(1)`,
     shows via continuum OS log-convexity `(Γ o o 0)^{r + 1} \le Γ o o r` that survival of **any**
     channel `osChannelClass hΓ o \ne 0` automatically sandwiches `osQuotientSpectralGap hΓ hbd \delta_{\mathrm{RG}}`
     inside `[ (-\ln q_{\mathrm{RG}}) / d_{\mathrm{RG}}, (2 (-\ln (Γ o o 0))) / d_{\mathrm{RG}} ]`,
     and provides the unified continuous-time `H_{\mathrm{cont}}` + `OSQuotientSpace` corollary when
     `0 < c_{\mathrm{RG}} < 1` holds on `O_{\mathrm{oct}}`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology BigOperators

/-! ## Public Definitions: UV Perturbative RG Horizon, Coarse Spatial-Boundary Collar Covariance
Decay, and Zero-Slice Planar Spatial Clover -/

/-- Computable ultraviolet perturbative / small-field dyadic RG horizon
`r_UV(N, β) = ⌊(1 / 4) log₂ ⌊β / (12 exp(c₁(N) / 6))⌋₊⌋`, across which every intermediate RG scale
`0 ≤ r ≤ uvPerturbativeRGScale N β` satisfies `12 · 16^r · exp(c₁(N) / 6) ≤ β` (and hence
`constructiveMultiscaleThreshold N r ≤ β` whenever `constructiveWeakCouplingThreshold N ≤ β`). -/
noncomputable def uvPerturbativeRGScale (N : ℕ) (β : ℝ) : ℕ :=
  (dyadicFloorLog2 (Nat.floor (β / (12 * Real.exp (stage1CancelRate N / 6))))) / 4

/-- Coarse effective-RG 3D spatial-boundary-collar covariance–variance contraction between folded
spatial collars `IsFoldedBoundarySpatialLink M₀ s₁` and `IsFoldedBoundarySpatialLink M₀ s₂` on an
even-time coarse 4D `SU(N)` periodic torus `M` (`M 0 = 2 * M₀`) under density `w`. -/
def HasCoarseSpatialBoundaryCovarianceDecay (N : ℕ) (M : Fin 4 → ℕ) [∀ α, NeZero (M α)]
    (M₀ s₁ s₂ : ℕ) (w : GaugeConfig N M → ℝ) (q : ℝ) : Prop :=
  ∀ (h g : GaugeConfig N M → ℝ), Continuous h → Continuous g →
    (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), h (gaugeTransform γ V) = h V) →
    (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), g (gaugeTransform γ V) = g V) →
    (∀ V₁ V₂ : GaugeConfig N M,
      (∀ e : Link4D M, IsFoldedBoundarySpatialLink M₀ s₁ e → V₁ e = V₂ e) → h V₁ = h V₂) →
    (∀ V₁ V₂ : GaugeConfig N M,
      (∀ e : Link4D M, IsFoldedBoundarySpatialLink M₀ s₂ e → V₁ e = V₂ e) → g V₁ = g V₂) →
    (weightedCovariance w h g) ^ 2 ≤
      q ^ 2 * weightedVariance w h * weightedVariance w g

/-- Zero-slice 4-quadrant planar spatial clover observable in spatial coordinate plane
`q : { p : Fin 3 × Fin 3 // p.1 < p.2 }` (`(1, 2)`, `(1, 3)`, or `(2, 3)`) centered at site
`(0, x_1, x_2, x_3)`, normalized to range `[-1, 1]` so that
`zeroSliceOctahedralScalarPlaquette x U = (1 / 3) * ∑ q, zeroSlicePlanarSpatialClover q x U`. -/
noncomputable def zeroSlicePlanarSpatialClover {N : ℕ} {L : Fin 4 → ℕ}
    (q : { p : Fin 3 × Fin 3 // p.1 < p.2 }) (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  (∑ b : Bool × Bool,
    (plaquetteHolonomy U (zeroSliceCloverPlaquette x (q, b.1, b.2))).1.trace.re) /
    (4 * (N : ℝ))

/-! ## Section 1: Exact Two-Loop Asymptotic-Freedom RG Scale-Depth Law, Dimensional-Transmutation
Scale Separation, and Unconditional `Ω_N(β^{-7/4})` Perturbative RG Anti-Screening -/

private theorem dyadicFloorLog2_eq_iff_m50 {n k : ℕ} (hn : 1 ≤ n) :
    dyadicFloorLog2 n = k ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  have hb := (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := 2)).1.1 n hn
  constructor
  · intro heq
    rwa [← heq]
  · rintro ⟨hlo, hhi⟩
    set j := dyadicFloorLog2 n
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj1_le_k : j + 1 ≤ k := hlt
      have hpow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj1_le_k
      omega
    · have hk1_le_j : k + 1 ≤ j := hgt
      have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk1_le_j
      omega

private theorem dyadicPhysicalRGScale_two_pow_mul_m50
    (m : ℕ) {d_RG a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ d_RG) :
    dyadicPhysicalRGScale (((2 ^ m : ℕ) : ℝ) * d_RG) a =
      dyadicPhysicalRGScale d_RG a + m := by
  set k := dyadicPhysicalRGScale d_RG a
  have h1_le_div : (1 : ℝ) ≤ d_RG / a := (one_le_div ha_pos).mpr ha_le
  have hfl_ge1 : 1 ≤ Nat.floor (d_RG / a) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt1 : d_RG / a < 1 := (Nat.floor_eq_zero.mp h0)
    linarith)
  have hk_win :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := 2)).1.1
      (Nat.floor (d_RG / a)) hfl_ge1
  change 2 ^ k ≤ Nat.floor (d_RG / a) ∧ Nat.floor (d_RG / a) < 2 ^ (k + 1) at hk_win
  have hdiv_lo : ((2 ^ k : ℕ) : ℝ) ≤ d_RG / a :=
    le_trans (by exact_mod_cast hk_win.1) (Nat.floor_le (by positivity))
  have hdiv_hi : d_RG / a < ((2 ^ (k + 1) : ℕ) : ℝ) := by
    have hlt_succ : d_RG / a < ((Nat.floor (d_RG / a) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (d_RG / a)
    have hsucc_le : Nat.floor (d_RG / a) + 1 ≤ 2 ^ (k + 1) := hk_win.2
    exact lt_of_lt_of_le hlt_succ (by exact_mod_cast hsucc_le)
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hmul_div : (((2 ^ m : ℕ) : ℝ) * d_RG) / a = ((2 ^ m : ℕ) : ℝ) * (d_RG / a) :=
    mul_div_assoc _ _ _
  have hnew_lo : ((2 ^ (k + m) : ℕ) : ℝ) ≤ (((2 ^ m : ℕ) : ℝ) * d_RG) / a := by
    rw [hmul_div, show 2 ^ (k + m) = 2 ^ m * 2 ^ k by rw [pow_add, Nat.mul_comm], Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hdiv_lo (le_of_lt h2m_pos)
  have hnew_hi : (((2 ^ m : ℕ) : ℝ) * d_RG) / a < ((2 ^ (k + m + 1) : ℕ) : ℝ) := by
    rw [hmul_div, show 2 ^ (k + m + 1) = 2 ^ m * 2 ^ (k + 1) by
      rw [show k + m + 1 = (k + 1) + m by omega, pow_add, Nat.mul_comm], Nat.cast_mul]
    exact mul_lt_mul_of_pos_left hdiv_hi h2m_pos
  have hfl_new_lo : 2 ^ (k + m) ≤ Nat.floor ((((2 ^ m : ℕ) : ℝ) * d_RG) / a) :=
    Nat.le_floor hnew_lo
  have hfl_new_hi : Nat.floor ((((2 ^ m : ℕ) : ℝ) * d_RG) / a) < 2 ^ (k + m + 1) := by
    have hd_nn : 0 ≤ d_RG := le_trans (le_of_lt ha_pos) ha_le
    have hle : ((Nat.floor ((((2 ^ m : ℕ) : ℝ) * d_RG) / a) : ℕ) : ℝ) ≤
        (((2 ^ m : ℕ) : ℝ) * d_RG) / a :=
      Nat.floor_le (div_nonneg (mul_nonneg (le_of_lt h2m_pos) hd_nn) (le_of_lt ha_pos))
    exact_mod_cast lt_of_le_of_lt hle hnew_hi
  have hfl_new_ge1 : 1 ≤ Nat.floor ((((2 ^ m : ℕ) : ℝ) * d_RG) / a) :=
    le_trans (Nat.one_le_pow (k + m) 2 (by decide)) hfl_new_lo
  unfold dyadicPhysicalRGScale
  exact (dyadicFloorLog2_eq_iff_m50 hfl_new_ge1).mpr ⟨hfl_new_lo, hfl_new_hi⟩

private theorem log_twoLoopLatticeSpacing_eq_m50
    {N : ℕ} (hN : 1 ≤ N) {Λ_L β : ℝ} (hΛ : 0 < Λ_L) (hβ : 0 < β) :
    Real.log (twoLoopLatticeSpacing N Λ_L β) =
      -Real.log Λ_L +
        ((51 : ℝ) / 121) * Real.log (β / (2 * (N : ℝ) * betaCoeff0 N)) -
        ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)) * β := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0_pos : 0 < betaCoeff0 N := betaCoeff0_pos hN
  set c : ℝ := 2 * (N : ℝ) * betaCoeff0 N with hc_def
  have hc_pos : 0 < c := by positivity
  have hdiv_pos : 0 < c / β := div_pos hc_pos hβ
  have hrpow_pos : 0 < (c / β) ^ (-(51 : ℝ) / 121) := Real.rpow_pos_of_pos hdiv_pos _
  have hexp_pos : 0 < Real.exp (-β / (4 * (N : ℝ) * betaCoeff0 N)) := Real.exp_pos _
  have hΛ_inv_pos : 0 < Λ_L⁻¹ := inv_pos.mpr hΛ
  unfold twoLoopLatticeSpacing
  rw [← hc_def,
    Real.log_mul (ne_of_gt (mul_pos hΛ_inv_pos hrpow_pos)) (ne_of_gt hexp_pos),
    Real.log_mul (ne_of_gt hΛ_inv_pos) (ne_of_gt hrpow_pos),
    Real.log_inv,
    Real.log_rpow hdiv_pos,
    Real.log_exp]
  have hlog_inv_div : Real.log (c / β) = -Real.log (β / c) := by
    rw [show c / β = (β / c)⁻¹ by rw [inv_div], Real.log_inv]
  have hslope : -β / (4 * (N : ℝ) * betaCoeff0 N) =
      -((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)) * β := by
    have hinv := inv_four_mul_betaCoeff0 hN
    calc -β / (4 * (N : ℝ) * betaCoeff0 N)
        = -(1 / (4 * (N : ℝ) * betaCoeff0 N)) * β := by ring
      _ = -((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)) * β := by rw [hinv]
  rw [hlog_inv_div, hslope]
  ring

private theorem dyadicPhysicalRGScale_twoLoop_sandwich_m50
    {N : ℕ} (hN : 1 ≤ N) {Λ_L d_RG β : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hβ : 0 < β)
    (ha_le : twoLoopLatticeSpacing N Λ_L β ≤ d_RG) :
    let a := twoLoopLatticeSpacing N Λ_L β
    let k := dyadicPhysicalRGScale d_RG a
    let c := 2 * (N : ℝ) * betaCoeff0 N
    let α_AF := (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)
    (α_AF * β - ((51 : ℝ) / 121) * Real.log (β / c) + Real.log (Λ_L * d_RG) - Real.log 2 <
        (k : ℝ) * Real.log 2 ∧
      (k : ℝ) * Real.log 2 ≤
        α_AF * β - ((51 : ℝ) / 121) * Real.log (β / c) + Real.log (Λ_L * d_RG)) ∧
    (((Λ_L * d_RG) / 2) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β) <
        ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤
        (Λ_L * d_RG) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β)) := by
  intro a k c α_AF
  have ha_pos : 0 < a := twoLoopLatticeSpacing_pos hN hΛ hβ
  have hwin :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 ha_pos ha_le
  change d_RG / 2 < ((2 ^ k : ℕ) : ℝ) * a ∧ ((2 ^ k : ℕ) : ℝ) * a ≤ d_RG at hwin
  have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0_pos : 0 < betaCoeff0 N := betaCoeff0_pos hN
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  -- Algebraic inverse of `twoLoopLatticeSpacing N Λ_L β`:
  have ha_inv_eq :
      a⁻¹ = Λ_L * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β) := by
    have hdiv_pos : 0 < c / β := div_pos hc_pos hβ
    have hrpow_inv : ((c / β) ^ (-(51 : ℝ) / 121))⁻¹ = (β / c) ^ (-(51 : ℝ) / 121) := by
      rw [← Real.inv_rpow (le_of_lt hdiv_pos), inv_div]
    have hexp_inv : (Real.exp (-β / (4 * (N : ℝ) * betaCoeff0 N)))⁻¹ = Real.exp (α_AF * β) := by
      rw [← Real.exp_neg]
      congr 1
      have hinv := inv_four_mul_betaCoeff0 hN
      dsimp only [α_AF]
      calc -(-β / (4 * (N : ℝ) * betaCoeff0 N))
          = (1 / (4 * (N : ℝ) * betaCoeff0 N)) * β := by ring
        _ = ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)) * β := by rw [hinv]
    dsimp only [a]
    unfold twoLoopLatticeSpacing
    rw [← ( rfl : c = 2 * (N : ℝ) * betaCoeff0 N ),
      mul_inv, mul_inv, inv_inv, hrpow_inv, hexp_inv]
  have hexp_lo :
      ((Λ_L * d_RG) / 2) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β) <
        ((2 ^ k : ℕ) : ℝ) := by
    have h1 : (d_RG / 2) * a⁻¹ < ((2 ^ k : ℕ) : ℝ) := by
      have hm := mul_lt_mul_of_pos_right hwin.1 (inv_pos.mpr ha_pos)
      rwa [mul_inv_cancel_right₀ (ne_of_gt ha_pos)] at hm
    calc ((Λ_L * d_RG) / 2) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β)
        = (d_RG / 2) * (Λ_L * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β)) := by ring
      _ = (d_RG / 2) * a⁻¹ := by rw [← ha_inv_eq]
      _ < ((2 ^ k : ℕ) : ℝ) := h1
  have hexp_hi :
      ((2 ^ k : ℕ) : ℝ) ≤
        (Λ_L * d_RG) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β) := by
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ d_RG * a⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right hwin.2 (inv_nonneg.mpr (le_of_lt ha_pos))
      rwa [mul_inv_cancel_right₀ (ne_of_gt ha_pos)] at hm
    calc ((2 ^ k : ℕ) : ℝ)
        ≤ d_RG * a⁻¹ := h1
      _ = d_RG * (Λ_L * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β)) := by rw [ha_inv_eq]
      _ = (Λ_L * d_RG) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β) := by ring
  -- Take logarithms of `d_RG / 2 < 2^k * a ≤ d_RG`:
  have hlog_pow : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog_a : Real.log a =
      -Real.log Λ_L + ((51 : ℝ) / 121) * Real.log (β / c) - α_AF * β :=
    log_twoLoopLatticeSpacing_eq_m50 hN hΛ hβ
  have hlog_prod :
      Real.log (((2 ^ k : ℕ) : ℝ) * a) =
        (k : ℝ) * Real.log 2 - Real.log Λ_L +
          ((51 : ℝ) / 121) * Real.log (β / c) - α_AF * β := by
    rw [Real.log_mul (ne_of_gt hpow_pos) (ne_of_gt ha_pos), hlog_pow, hlog_a]
    ring
  have hlog_d_half : Real.log (d_RG / 2) = Real.log d_RG - Real.log 2 :=
    Real.log_div (ne_of_gt hd_RG) (by norm_num)
  have hlog_Λd : Real.log (Λ_L * d_RG) = Real.log Λ_L + Real.log d_RG :=
    Real.log_mul (ne_of_gt hΛ) (ne_of_gt hd_RG)
  have hlog_lt : Real.log (d_RG / 2) < Real.log (((2 ^ k : ℕ) : ℝ) * a) :=
    Real.log_lt_log (half_pos hd_RG) hwin.1
  have hlog_le : Real.log (((2 ^ k : ℕ) : ℝ) * a) ≤ Real.log d_RG :=
    Real.log_le_log (mul_pos hpow_pos ha_pos) hwin.2
  refine ⟨⟨?_, ?_⟩, ⟨hexp_lo, hexp_hi⟩⟩
  · linarith
  · linarith

private theorem tendsto_dyadicPhysicalRGScale_div_beta_m50
    {N : ℕ} (hN : 1 ≤ N) {Λ_L d_RG : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) :
    Tendsto
      (fun β : ℝ =>
        ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ) / β)
      atTop
      (nhds ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2))) := by
  set α_AF : ℝ := (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)
  set c : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0_pos : 0 < betaCoeff0 N := betaCoeff0_pos hN
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_ne : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
  -- Show `(Real.log (β / c)) / β → 0` as `β → +∞`:
  have hlog_div_zero : Tendsto (fun β : ℝ => Real.log (β / c) / β) atTop (nhds 0) := by
    have hlog_id :=
      (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 (by norm_num)).comp tendsto_id
    have hlog_β : Tendsto (fun β : ℝ => Real.log β / β) atTop (nhds 0) := by
      simpa using hlog_id
    have hconst_β : Tendsto (fun β : ℝ => Real.log c / β) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub := hlog_β.sub hconst_β
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    rw [Real.log_div (ne_of_gt hβ) (ne_of_gt hc_pos), sub_div]
  let L_lo : ℝ → ℝ := fun β =>
    α_AF / Real.log 2 -
      ((51 : ℝ) / (121 * Real.log 2)) * (Real.log (β / c) / β) +
      ((Real.log (Λ_L * d_RG) - Real.log 2) / Real.log 2) / β
  let L_hi : ℝ → ℝ := fun β =>
    α_AF / Real.log 2 -
      ((51 : ℝ) / (121 * Real.log 2)) * (Real.log (β / c) / β) +
      (Real.log (Λ_L * d_RG) / Real.log 2) / β
  have htarget_eq :
      α_AF / Real.log 2 = (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2) := by
    dsimp only [α_AF]
    rw [div_div]
  have hlo_lim : Tendsto L_lo atTop
      (nhds ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2))) := by
    have h1 : Tendsto (fun β : ℝ => ((51 : ℝ) / (121 * Real.log 2)) * (Real.log (β / c) / β))
        atTop (nhds 0) := by
      simpa using hlog_div_zero.const_mul ((51 : ℝ) / (121 * Real.log 2))
    have h2 : Tendsto (fun β : ℝ => ((Real.log (Λ_L * d_RG) - Real.log 2) / Real.log 2) / β)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 := (tendsto_const_nhds (x := α_AF / Real.log 2)).sub h1 |>.add h2
    simpa [L_lo, htarget_eq] using h3
  have hhi_lim : Tendsto L_hi atTop
      (nhds ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2))) := by
    have h1 : Tendsto (fun β : ℝ => ((51 : ℝ) / (121 * Real.log 2)) * (Real.log (β / c) / β))
        atTop (nhds 0) := by
      simpa using hlog_div_zero.const_mul ((51 : ℝ) / (121 * Real.log 2))
    have h2 : Tendsto (fun β : ℝ => (Real.log (Λ_L * d_RG) / Real.log 2) / β)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 := (tendsto_const_nhds (x := α_AF / Real.log 2)).sub h1 |>.add h2
    simpa [L_hi, htarget_eq] using h3
  have ha0 : Tendsto (twoLoopLatticeSpacing N Λ_L) atTop (nhds 0) :=
    tendsto_twoLoopLatticeSpacing_zero hN hΛ
  have ha_le_ev : ∀ᶠ β in atTop, twoLoopLatticeSpacing N Λ_L β ≤ d_RG :=
    (ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0, ha_le_ev] with β hβ ha_le
    have hsand := (dyadicPhysicalRGScale_twoLoop_sandwich_m50 hN hΛ hd_RG hβ ha_le).1.1
    have hmul_pos : 0 < β * Real.log 2 := mul_pos hβ hln2_pos
    rw [le_div_iff₀ hβ]
    have hdiv := (div_le_iff₀ hln2_pos).mpr (le_of_lt hsand)
    have hlhs : L_lo β * β =
        (α_AF * β - ((51 : ℝ) / 121) * Real.log (β / c) +
          Real.log (Λ_L * d_RG) - Real.log 2) / Real.log 2 := by
      dsimp only [L_lo]
      field_simp [ne_of_gt hβ, hln2_ne]
      ring
    rw [hlhs]
    exact hdiv
  · filter_upwards [Filter.eventually_gt_atTop 0, ha_le_ev] with β hβ ha_le
    have hsand := (dyadicPhysicalRGScale_twoLoop_sandwich_m50 hN hΛ hd_RG hβ ha_le).1.2
    rw [div_le_iff₀ hβ]
    have hdiv := (le_div_iff₀ hln2_pos).mpr hsand
    have hrhs : L_hi β * β =
        (α_AF * β - ((51 : ℝ) / 121) * Real.log (β / c) +
          Real.log (Λ_L * d_RG)) / Real.log 2 := by
      dsimp only [L_hi]
      field_simp [ne_of_gt hβ, hln2_ne]
    rw [hrhs]
    exact hdiv

private theorem uvPerturbativeRGScale_window_and_threshold_m50
    {N : ℕ} {β : ℝ}
    (hβ_base : 12 * Real.exp (stage1CancelRate N / 6) ≤ β) :
    let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
    let r_UV : ℕ := uvPerturbativeRGScale N β
    ((16 ^ r_UV : ℕ) : ℝ) ≤ β / K_uv ∧
    (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) < ((2 ^ r_UV : ℕ) : ℝ) ∧
    (constructiveWeakCouplingThreshold N ≤ β →
      ∀ r : ℕ, r ≤ r_UV → constructiveMultiscaleThreshold N r ≤ β) := by
  intro K_uv r_UV
  have hK_pos : 0 < K_uv := by dsimp only [K_uv]; positivity
  have hX_ge1 : (1 : ℝ) ≤ β / K_uv := (one_le_div hK_pos).mpr hβ_base
  have hX_pos : 0 < β / K_uv := lt_of_lt_of_le zero_lt_one hX_ge1
  have hfl_ge1 : 1 ≤ Nat.floor (β / K_uv) := Nat.le_floor (by exact_mod_cast hX_ge1)
  set L₂ : ℕ := dyadicFloorLog2 (Nat.floor (β / K_uv))
  have hL₂_win :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := 2)).1.1
      (Nat.floor (β / K_uv)) hfl_ge1
  change 2 ^ L₂ ≤ Nat.floor (β / K_uv) ∧ Nat.floor (β / K_uv) < 2 ^ (L₂ + 1) at hL₂_win
  have hr_eq : r_UV = L₂ / 4 := rfl
  have h4r_le : 4 * r_UV ≤ L₂ := by rw [hr_eq]; exact Nat.mul_div_le L₂ 4
  have hL₂_lt : L₂ + 1 ≤ 4 * r_UV + 4 := by rw [hr_eq]; omega
  -- 1. Upper bound `16 ^ r_UV ≤ β / K_uv`:
  have h16_eq : 16 ^ r_UV = 2 ^ (4 * r_UV) := by
    rw [pow_mul]
    norm_num
  have h16_le_nat : 16 ^ r_UV ≤ Nat.floor (β / K_uv) := by
    rw [h16_eq]
    exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4r_le) hL₂_win.1
  have h16_le : ((16 ^ r_UV : ℕ) : ℝ) ≤ β / K_uv :=
    le_trans (by exact_mod_cast h16_le_nat) (Nat.floor_le (le_of_lt hX_pos))
  -- 2. Lower bound `(1 / (2 * K_uv ^ (1/4))) * β ^ (1/4) < 2 ^ r_UV`:
  have hX_lt_pow : β / K_uv < ((2 ^ (4 * r_UV + 4) : ℕ) : ℝ) := by
    have h1 : β / K_uv < ((Nat.floor (β / K_uv) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (β / K_uv)
    have h2 : Nat.floor (β / K_uv) + 1 ≤ 2 ^ (4 * r_UV + 4) :=
      le_trans hL₂_win.2 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL₂_lt)
    exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
  have hpow4_id : ((2 ^ (4 * r_UV + 4) : ℕ) : ℝ) = (2 * ((2 ^ r_UV : ℕ) : ℝ)) ^ (4 : ℕ) := by
    have hn : 2 ^ (4 * r_UV + 4) = (2 * 2 ^ r_UV) ^ 4 := by
      calc 2 ^ (4 * r_UV + 4)
          = 2 ^ 4 * (2 ^ 4) ^ r_UV := by rw [pow_add, Nat.mul_comm, ← pow_mul]
        _ = 2 ^ 4 * (2 ^ r_UV) ^ 4 := by rw [← pow_mul, Nat.mul_comm 4 r_UV, pow_mul]
        _ = (2 * 2 ^ r_UV) ^ 4 := (mul_pow 2 (2 ^ r_UV) 4).symm
    rw [hn]
    push_cast
    rfl
  rw [hpow4_id] at hX_lt_pow
  have hbase_pos : 0 < 2 * ((2 ^ r_UV : ℕ) : ℝ) := by positivity
  have hrpow_lt :
      (β / K_uv) ^ ((1 : ℝ) / 4) < ((2 * ((2 ^ r_UV : ℕ) : ℝ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (le_of_lt hX_pos) hX_lt_pow (by norm_num)
  have hrhs_rpow : ((2 * ((2 ^ r_UV : ℕ) : ℝ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) =
      2 * ((2 ^ r_UV : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
    norm_num
  rw [hrhs_rpow, Real.div_rpow (by linarith : 0 ≤ β) (le_of_lt hK_pos)] at hrpow_lt
  have hK4_pos : 0 < K_uv ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hK_pos _
  have h2r_gt :
      (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) < ((2 ^ r_UV : ℕ) : ℝ) := by
    have h1 : (β ^ ((1 : ℝ) / 4) / K_uv ^ ((1 : ℝ) / 4)) / 2 < ((2 ^ r_UV : ℕ) : ℝ) :=
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    calc (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4)
        = (β ^ ((1 : ℝ) / 4) / K_uv ^ ((1 : ℝ) / 4)) / 2 := by
            field_simp [ne_of_gt hK4_pos]
      _ < ((2 ^ r_UV : ℕ) : ℝ) := h1
  -- 3. Automatic discharge of `constructiveMultiscaleThreshold N r ≤ β` for all `r ≤ r_UV`:
  refine ⟨h16_le, h2r_gt, fun hβ_wc r hr => ?_⟩
  unfold constructiveMultiscaleThreshold
  refine max_le hβ_wc ?_
  have h16_r : ((16 : ℝ) ^ r) ≤ ((16 ^ r_UV : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hr
  have hmul : K_uv * ((16 : ℝ) ^ r) ≤ β := by
    calc K_uv * ((16 : ℝ) ^ r)
        ≤ K_uv * ((16 ^ r_UV : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h16_r (le_of_lt hK_pos)
      _ ≤ K_uv * (β / K_uv) := mul_le_mul_of_nonneg_left h16_le (le_of_lt hK_pos)
      _ = β := mul_div_cancel₀ β (ne_of_gt hK_pos)
  dsimp only [K_uv] at hmul
  linarith

private theorem tendsto_uvPerturbativeRGScale_and_scaleSeparation_m50
    (N : ℕ) :
    Tendsto (uvPerturbativeRGScale N) atTop atTop ∧
    Tendsto
      (fun β : ℝ => ((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β)
      atTop
      (nhds (1 / (4 * Real.log 2))) ∧
    (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
      (∀ᶠ β in atTop,
        uvPerturbativeRGScale N β <
          dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β)) ∧
      Tendsto
        (fun β : ℝ =>
          ((uvPerturbativeRGScale N β : ℕ) : ℝ) /
            ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ))
        atTop (nhds 0)) := by
  set K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
  have hK_pos : 0 < K_uv := by dsimp only [K_uv]; positivity
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4ln2_pos : 0 < 4 * Real.log 2 := by positivity
  -- Logarithmic sandwich on `uvPerturbativeRGScale N β` for `β ≥ K_uv`:
  have hlog_sand : ∀ {β : ℝ}, K_uv ≤ β →
      (Real.log (β / K_uv) - 4 * Real.log 2) / (4 * Real.log 2) <
        ((uvPerturbativeRGScale N β : ℕ) : ℝ) ∧
      ((uvPerturbativeRGScale N β : ℕ) : ℝ) ≤
        Real.log (β / K_uv) / (4 * Real.log 2) := by
    intro β hβ
    rcases uvPerturbativeRGScale_window_and_threshold_m50 (N := N) hβ with ⟨h16_le, h2r_gt, _⟩
    set r_UV := uvPerturbativeRGScale N β
    have hX_pos : 0 < β / K_uv := div_pos (lt_of_lt_of_le hK_pos hβ) hK_pos
    have h16_pos : (0 : ℝ) < ((16 ^ r_UV : ℕ) : ℝ) := by positivity
    have hlog_hi_raw : Real.log ((16 ^ r_UV : ℕ) : ℝ) ≤ Real.log (β / K_uv) :=
      Real.log_le_log h16_pos h16_le
    have hlog16 : Real.log ((16 ^ r_UV : ℕ) : ℝ) = (r_UV : ℝ) * (4 * Real.log 2) := by
      have hpow : (16 ^ r_UV : ℕ) = 2 ^ (4 * r_UV) := by rw [pow_mul]; norm_num
      rw [hpow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast; ring
    rw [hlog16] at hlog_hi_raw
    have hhi : (r_UV : ℝ) ≤ Real.log (β / K_uv) / (4 * Real.log 2) :=
      (le_div_iff₀ h4ln2_pos).mpr hlog_hi_raw
    -- Lower bound from `(1 / (2 * K_uv ^ (1/4))) * β ^ (1/4) < 2 ^ r_UV`:
    have hβ_pos : 0 < β := lt_of_lt_of_le hK_pos hβ
    have hK4_pos : 0 < K_uv ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hK_pos _
    have hlhs_pos : 0 < (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hβ_pos _)
    have hlog_lo_raw :
        Real.log ((1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4)) <
          Real.log ((2 ^ r_UV : ℕ) : ℝ) :=
      Real.log_lt_log hlhs_pos h2r_gt
    have hlog2r : Real.log ((2 ^ r_UV : ℕ) : ℝ) = (r_UV : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog_lhs :
        Real.log ((1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4)) =
          (Real.log (β / K_uv) - 4 * Real.log 2) / 4 := by
      have heq_lhs :
          (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) =
            ((β / K_uv) ^ ((1 : ℝ) / 4)) / 2 := by
        rw [Real.div_rpow (le_of_lt hβ_pos) (le_of_lt hK_pos)]
        field_simp [ne_of_gt hK4_pos]
      rw [heq_lhs,
        Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)) (by norm_num),
        Real.log_rpow hX_pos]
      ring
    rw [hlog2r, hlog_lhs] at hlog_lo_raw
    have hlo : (Real.log (β / K_uv) - 4 * Real.log 2) / (4 * Real.log 2) < (r_UV : ℝ) := by
      rw [div_lt_iff₀ h4ln2_pos]
      linarith
    exact ⟨hlo, hhi⟩
  -- 1. `uvPerturbativeRGScale N → +∞`:
  have huv_top : Tendsto (uvPerturbativeRGScale N) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    have hdiv_top : Tendsto (fun β : ℝ => β / K_uv) atTop atTop :=
      Filter.Tendsto.atTop_div_const hK_pos tendsto_id
    have hlog_top : Tendsto (fun β : ℝ => Real.log (β / K_uv)) atTop atTop :=
      Real.tendsto_log_atTop.comp hdiv_top
    filter_upwards [Filter.eventually_ge_atTop K_uv,
      hlog_top.eventually_ge_atTop (((R + 1 : ℕ) : ℝ) * (4 * Real.log 2))] with β hβ hlg
    have hlo := (hlog_sand hβ).1
    have h1 : (R : ℝ) ≤ (Real.log (β / K_uv) - 4 * Real.log 2) / (4 * Real.log 2) := by
      rw [le_div_iff₀ h4ln2_pos]
      push_cast at hlg
      linarith
    exact_mod_cast le_of_lt (lt_of_le_of_lt h1 hlo)
  -- 2. `(uvPerturbativeRGScale N β : ℝ) / Real.log β → 1 / (4 * Real.log 2)`:
  have huv_log_lim :
      Tendsto (fun β : ℝ => ((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β)
        atTop (nhds (1 / (4 * Real.log 2))) := by
    let U_lo : ℝ → ℝ := fun β =>
      1 / (4 * Real.log 2) -
        ((Real.log K_uv + 4 * Real.log 2) / (4 * Real.log 2)) / Real.log β
    let U_hi : ℝ → ℝ := fun β =>
      1 / (4 * Real.log 2) - (Real.log K_uv / (4 * Real.log 2)) / Real.log β
    have hU_lo : Tendsto U_lo atTop (nhds (1 / (4 * Real.log 2))) := by
      have h1 : Tendsto
          (fun β : ℝ => ((Real.log K_uv + 4 * Real.log 2) / (4 * Real.log 2)) / Real.log β)
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa [U_lo] using (tendsto_const_nhds (x := 1 / (4 * Real.log 2))).sub h1
    have hU_hi : Tendsto U_hi atTop (nhds (1 / (4 * Real.log 2))) := by
      have h1 : Tendsto
          (fun β : ℝ => (Real.log K_uv / (4 * Real.log 2)) / Real.log β)
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa [U_hi] using (tendsto_const_nhds (x := 1 / (4 * Real.log 2))).sub h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hU_lo hU_hi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max K_uv 2)] with β hβ
      have hβK : K_uv ≤ β := le_trans (le_max_left _ _) hβ
      have hβ2 : (2 : ℝ) ≤ β := le_trans (le_max_right _ _) hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ2
      have hlg_pos : 0 < Real.log β := Real.log_pos (by linarith)
      have hlo := le_of_lt (hlog_sand hβK).1
      rw [Real.log_div (ne_of_gt hβ_pos) (ne_of_gt hK_pos)] at hlo
      have hdiv := div_le_div_of_nonneg_right hlo (le_of_lt hlg_pos)
      have hlhs : U_lo β =
          ((Real.log β - Real.log K_uv - 4 * Real.log 2) / (4 * Real.log 2)) / Real.log β := by
        dsimp only [U_lo]
        field_simp [ne_of_gt h4ln2_pos, ne_of_gt hlg_pos]
        ring
      rwa [hlhs]
    · filter_upwards [Filter.eventually_ge_atTop (max K_uv 2)] with β hβ
      have hβK : K_uv ≤ β := le_trans (le_max_left _ _) hβ
      have hβ2 : (2 : ℝ) ≤ β := le_trans (le_max_right _ _) hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ2
      have hlg_pos : 0 < Real.log β := Real.log_pos (by linarith)
      have hhi := (hlog_sand hβK).2
      rw [Real.log_div (ne_of_gt hβ_pos) (ne_of_gt hK_pos)] at hhi
      have hdiv := div_le_div_of_nonneg_right hhi (le_of_lt hlg_pos)
      have hrhs : U_hi β =
          ((Real.log β - Real.log K_uv) / (4 * Real.log 2)) / Real.log β := by
        dsimp only [U_hi]
        field_simp [ne_of_gt h4ln2_pos, ne_of_gt hlg_pos]
      rwa [← hrhs] at hdiv
  -- 3. Scale separation `uvPerturbativeRGScale N β / dyadicPhysicalRGScale d_RG (a(β)) → 0`:
  refine ⟨huv_top, huv_log_lim, fun hN Λ_L d_RG hΛ hd_RG => ?_⟩
  have hk_div_β := tendsto_dyadicPhysicalRGScale_div_beta_m50 hN hΛ hd_RG
  set s_AF : ℝ := (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2)
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s_AF := by
    dsimp only [s_AF]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have huv_div_β :
      Tendsto (fun β : ℝ => ((uvPerturbativeRGScale N β : ℕ) : ℝ) / β) atTop (nhds 0) := by
    have hlog_β : Tendsto (fun β : ℝ => Real.log β / β) atTop (nhds 0) := by
      simpa using
        (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 (by norm_num)).comp tendsto_id
    have hprod := huv_log_lim.mul hlog_β
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with β hβ2
    have hlg_ne : Real.log β ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    field_simp [hlg_ne]
  have hquot :
      Tendsto
        (fun β : ℝ =>
          (((uvPerturbativeRGScale N β : ℕ) : ℝ) / β) /
            (((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ) / β))
        atTop (nhds (0 / s_AF)) :=
    huv_div_β.div hk_div_β (ne_of_gt hs_pos)
  rw [zero_div] at hquot
  have hratio_zero :
      Tendsto
        (fun β : ℝ =>
          ((uvPerturbativeRGScale N β : ℕ) : ℝ) /
            ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ))
        atTop (nhds 0) := by
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact div_div_div_cancel_right₀ (ne_of_gt hβ) _ _
  have hlt_ev : ∀ᶠ β in atTop,
      uvPerturbativeRGScale N β <
        dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) := by
    have hk_pos_ev : ∀ᶠ β in atTop,
        0 < ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        hk_div_β.eventually (lt_mem_nhds (half_lt_self hs_pos))] with β hβ hgt
      have hm := mul_lt_mul_of_pos_right hgt hβ
      rw [div_mul_cancel₀ _ (ne_of_gt hβ)] at hm
      exact lt_trans (mul_pos (half_pos hs_pos) hβ) hm
    filter_upwards [hk_pos_ev,
      hratio_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with β hkp hlt1
    have hr_lt :
        ((uvPerturbativeRGScale N β : ℕ) : ℝ) <
          ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ) := by
      rwa [div_lt_one hkp] at hlt1
    exact_mod_cast hr_lt
  exact ⟨hlt_ev, hratio_zero⟩

/-- **Flagship Theorem 1 (Exact Two-Loop Asymptotic-Freedom RG Scale-Depth Law, Dimensional
Transmutation, and Unconditional `Ω_N(β^{-7/4})` Perturbative RG Anti-Screening)**:
1. **Exact Dyadic Rescaling, Closed-Form Two-Loop RG Running-Step Sandwich, and Asymptotic-Freedom
   Linear Slope**:
   - `dyadicPhysicalRGScale (2^m * d_RG) a = dyadicPhysicalRGScale d_RG a + m` (`0 < a ≤ d_RG`);
   - Exact logarithm identity for `twoLoopLatticeSpacing N Λ_L β`, non-asymptotic two-sided
     running-step sandwich on `(dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℝ) * ln 2`,
     dimensional-transmutation exponential block-size sandwich on `2^{k_phys(β)}`, and asymptotic
     linear slope `lim_{β → +∞} k_phys(β) / β = 12 π² / (11 N² ln 2)`.
2. **Computable UV Perturbative Horizon `uvPerturbativeRGScale N β` & Scale Separation**:
   - Automatic discharge `∀ r ≤ uvPerturbativeRGScale N β, constructiveMultiscaleThreshold N r ≤ β`,
     two-sided `β^{1/4}` block-factor bounds, logarithmic divergence rate `1 / (4 ln 2)`, and
     asymptotic scale separation `uvPerturbativeRGScale N β / k_phys(β) → 0` as `β → +∞`.
3. **Unconditional `Ω_N(β^{-7/4})` Infrared Anti-Screening Enhancement (`2 ≤ N`)**:
   At `r_UV = uvPerturbativeRGScale N β` (`max (constructiveWeakCouplingThreshold N) (192 exp(c₁(N)/6)) ≤ β`),
   `1 ≤ r_UV` and both `zeroSliceOctahedralScalarPlaquette y` (`y 0 = 0`) and
   `sliceZeroMomentumOctahedralClover 0` satisfy **4D-volume-uniform (`M`-independent)
   `c_anti(N) * β^{-7/4}`** variance, positive-time correlator drop, and 3D/4D coarse susceptibility
   lower bounds, so `β² Var_{w_{r_UV(β)}}(O_{0^{++}}) ≥ c_anti(N) β^{1/4}` grows unboundedly as
   `β → +∞`. -/
theorem asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening
    {N : ℕ} :
    ((∀ (m : ℕ) {d_RG a : ℝ}, 0 < a → a ≤ d_RG →
        dyadicPhysicalRGScale (((2 ^ m : ℕ) : ℝ) * d_RG) a =
          dyadicPhysicalRGScale d_RG a + m) ∧
      (1 ≤ N → ∀ {Λ_L β : ℝ}, 0 < Λ_L → 0 < β →
        Real.log (twoLoopLatticeSpacing N Λ_L β) =
          -Real.log Λ_L +
            ((51 : ℝ) / 121) * Real.log (β / (2 * (N : ℝ) * betaCoeff0 N)) -
            ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)) * β) ∧
      (1 ≤ N → ∀ {Λ_L d_RG β : ℝ},
        0 < Λ_L → 0 < d_RG → 0 < β → twoLoopLatticeSpacing N Λ_L β ≤ d_RG →
          let k := dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β)
          let c := 2 * (N : ℝ) * betaCoeff0 N
          let α_AF := (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2)
          (α_AF * β - ((51 : ℝ) / 121) * Real.log (β / c) +
              Real.log (Λ_L * d_RG) - Real.log 2 < (k : ℝ) * Real.log 2 ∧
            (k : ℝ) * Real.log 2 ≤
              α_AF * β - ((51 : ℝ) / 121) * Real.log (β / c) + Real.log (Λ_L * d_RG)) ∧
          (((Λ_L * d_RG) / 2) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β) <
              ((2 ^ k : ℕ) : ℝ) ∧
            ((2 ^ k : ℕ) : ℝ) ≤
              (Λ_L * d_RG) * (β / c) ^ (-(51 : ℝ) / 121) * Real.exp (α_AF * β))) ∧
      (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
        Tendsto
          (fun β : ℝ =>
            ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ) / β)
          atTop
          (nhds ((12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2))))) ∧
    ((∀ {β : ℝ}, 12 * Real.exp (stage1CancelRate N / 6) ≤ β →
        let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
        let r_UV : ℕ := uvPerturbativeRGScale N β
        ((16 ^ r_UV : ℕ) : ℝ) ≤ β / K_uv ∧
        (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) < ((2 ^ r_UV : ℕ) : ℝ) ∧
        (constructiveWeakCouplingThreshold N ≤ β →
          ∀ r : ℕ, r ≤ r_UV → constructiveMultiscaleThreshold N r ≤ β)) ∧
      Tendsto (uvPerturbativeRGScale N) atTop atTop ∧
      Tendsto
        (fun β : ℝ => ((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β)
        atTop (nhds (1 / (4 * Real.log 2))) ∧
      (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
        (∀ᶠ β in atTop,
          uvPerturbativeRGScale N β <
            dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β)) ∧
        Tendsto
          (fun β : ℝ =>
            ((uvPerturbativeRGScale N β : ℕ) : ℝ) /
              ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ))
          atTop (nhds 0))) ∧
    (2 ≤ N →
      let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
      let c_oct_anti : ℝ :=
        ((N : ℝ) ^ 2 - 1) / (41472 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 4))
      let c_zm_anti : ℝ :=
        ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 4))
      0 < c_oct_anti ∧
      0 < c_zm_anti ∧
      ∀ {β : ℝ},
        max (constructiveWeakCouplingThreshold N) (16 * K_uv) ≤ β →
        let r_UV : ℕ := uvPerturbativeRGScale N β
        1 ≤ r_UV ∧
        ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          2 ≤ M_half 0 →
          (∀ i : Fin 3, 3 ≤ M_half i.succ) →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r_UV M i.succ : ℕ) : ℝ)) →
          let Lk := rgScaleLattice r_UV M
          let wk := iteratedPushWeight r_UV (boltzmannWeight (N := N) (L := Lk) β)
          let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
          (∀ {y : Site4D M}, y 0 = 0 →
            c_oct_anti * β ^ (-(7 : ℝ) / 4) ≤
              weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
            c_oct_anti * β ^ ((1 : ℝ) / 4) ≤
              β ^ 2 * weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
            ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
              c_oct_anti * β ^ (-(7 : ℝ) / 4) ≤
                weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (N := N) y) 0 -
                  weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (N := N) y) τ) ∧
          c_zm_anti * β ^ (-(7 : ℝ) / 4) ≤ weightedVariance wk O_zm ∧
          c_zm_anti * β ^ (-(7 : ℝ) / 4) ≤ coarseTemporalSusceptibility wk O_zm ∧
          c_zm_anti * β ^ ((1 : ℝ) / 4) ≤ β ^ 2 * weightedVariance wk O_zm ∧
          c_zm_anti * β ^ ((1 : ℝ) / 4) ≤ β ^ 2 * coarseTemporalSusceptibility wk O_zm) := by
  rcases tendsto_uvPerturbativeRGScale_and_scaleSeparation_m50 N with
    ⟨huv_top, huv_log, huv_sep⟩
  refine ⟨⟨dyadicPhysicalRGScale_two_pow_mul_m50,
      fun hN _ _ hΛ hβ => log_twoLoopLatticeSpacing_eq_m50 hN hΛ hβ,
      fun hN _ _ _ hΛ hd hβ hle => dyadicPhysicalRGScale_twoLoop_sandwich_m50 hN hΛ hd hβ hle,
      fun hN _ _ hΛ hd => tendsto_dyadicPhysicalRGScale_div_beta_m50 hN hΛ hd⟩,
    ⟨fun hβ => uvPerturbativeRGScale_window_and_threshold_m50 hβ,
      huv_top, huv_log, huv_sep⟩,
    ?_⟩
  intro hN K_uv c_oct_anti c_zm_anti
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hK_pos : 0 < K_uv := by dsimp only [K_uv]; positivity
  have hK4_pos : 0 < K_uv ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hK_pos _
  have hcoct_pos : 0 < c_oct_anti := by
    dsimp only [c_oct_anti]
    exact div_pos hN21_pos (by positivity)
  have hczm_pos : 0 < c_zm_anti := by
    dsimp only [c_zm_anti]
    exact div_pos hN21_pos (by positivity)
  refine ⟨hcoct_pos, hczm_pos, fun {β} hβ_max => ?_⟩
  set r_UV : ℕ := uvPerturbativeRGScale N β
  have hβ_wc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_max
  have hβ_16K : 16 * K_uv ≤ β := le_trans (le_max_right _ _) hβ_max
  have hβ_K : K_uv ≤ β := by linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity : 0 < 16 * K_uv) hβ_16K
  rcases uvPerturbativeRGScale_window_and_threshold_m50 (N := N) hβ_K with
    ⟨_, h2r_gt, hthresh_all⟩
  have hthresh_rUV : constructiveMultiscaleThreshold N r_UV ≤ β :=
    hthresh_all hβ_wc r_UV le_rfl
  -- Prove `1 ≤ r_UV` from `16 * K_uv ≤ β`:
  have hr_ge1 : 1 ≤ r_UV := by
    have hX_ge16 : (16 : ℝ) ≤ β / K_uv := (le_div_iff₀ hK_pos).mpr (by linarith)
    have hfl_ge16 : 16 ≤ Nat.floor (β / K_uv) := Nat.le_floor hX_ge16
    have hfl_ge1 : 1 ≤ Nat.floor (β / K_uv) := by omega
    have hwin :=
      (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := 2)).1.1
        (Nat.floor (β / K_uv)) hfl_ge1
    have hlt_pow : 16 < 2 ^ (dyadicFloorLog2 (Nat.floor (β / K_uv)) + 1) :=
      lt_of_le_of_lt hfl_ge16 hwin.2
    have hge4 : 4 ≤ dyadicFloorLog2 (Nat.floor (β / K_uv)) := by
      by_contra hlt4
      have hle4 : dyadicFloorLog2 (Nat.floor (β / K_uv)) + 1 ≤ 4 := by omega
      have hp : 2 ^ (dyadicFloorLog2 (Nat.floor (β / K_uv)) + 1) ≤ 2 ^ 4 :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle4
      omega
    dsimp only [r_UV, uvPerturbativeRGScale]
    change 1 ≤ (dyadicFloorLog2 (Nat.floor (β / K_uv))) / 4
    omega
  refine ⟨hr_ge1, fun {M M_half} _ heven hM0 hMs hlogLs => ?_⟩
  intro Lk wk O_zm
  have hM2_all : ∀ α : Fin 4, 2 ≤ M_half α := by
    intro α
    fin_cases α
    · exact hM0
    · exact le_trans (by decide : 2 ≤ 3) (hMs 0)
    · exact le_trans (by decide : 2 ≤ 3) (hMs 1)
    · exact le_trans (by decide : 2 ≤ 3) (hMs 2)
  -- Power identity `(β ^ (1/4)) / β^2 = β ^ (-7/4)`:
  have hpow_74 : β ^ ((1 : ℝ) / 4) / β ^ 2 = β ^ (-(7 : ℝ) / 4) := by
    have hsq : β ^ 2 = β ^ ((2 : ℝ)) := (Real.rpow_ofNat β 2).symm
    rw [hsq, ← Real.rpow_sub hβ_pos]
    norm_num
  have h2r_cast : ((2 : ℝ) ^ r_UV) = ((2 ^ r_UV : ℕ) : ℝ) := by push_cast; rfl
  -- 1. Octahedral `0^{++}` bounds at `r_UV`:
  have hoct_part :
      ∀ {y : Site4D M}, y 0 = 0 →
        c_oct_anti * β ^ (-(7 : ℝ) / 4) ≤
          weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
        c_oct_anti * β ^ ((1 : ℝ) / 4) ≤
          β ^ 2 * weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
        ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
          c_oct_anti * β ^ (-(7 : ℝ) / 4) ≤
            weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (N := N) y) 0 -
              weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (N := N) y) τ := by
    intro y hy0
    have hm48 :=
      (coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival hN r_UV).2.2
        heven hM0 hMs hthresh_rUV hlogLs hy0
    dsimp only at hm48
    have hkey_oct :
        c_oct_anti * β ^ ((1 : ℝ) / 4) ≤ coarseOctahedralGlueballVarianceConst N r_UV := by
      unfold coarseOctahedralGlueballVarianceConst
      rw [h2r_cast]
      have hle_2r :
          (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) ≤ ((2 ^ r_UV : ℕ) : ℝ) :=
        le_of_lt h2r_gt
      have hfac_pos : 0 ≤ ((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2) :=
        div_nonneg (le_of_lt hN21_pos) (by positivity)
      calc c_oct_anti * β ^ ((1 : ℝ) / 4)
          = ((1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4)) *
              (((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2)) := by
                dsimp only [c_oct_anti]
                field_simp [ne_of_gt hNr_pos, ne_of_gt hK4_pos]
                ring
        _ ≤ ((2 ^ r_UV : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hle_2r hfac_pos
    have hkey_div :
        c_oct_anti * β ^ (-(7 : ℝ) / 4) ≤
          coarseOctahedralGlueballVarianceConst N r_UV / β ^ 2 := by
      calc c_oct_anti * β ^ (-(7 : ℝ) / 4)
          = (c_oct_anti * β ^ ((1 : ℝ) / 4)) / β ^ 2 := by
              rw [← hpow_74, mul_div_assoc]
        _ ≤ coarseOctahedralGlueballVarianceConst N r_UV / β ^ 2 :=
              div_le_div_of_nonneg_right hkey_oct (sq_nonneg β)
    have hvar_lo : c_oct_anti * β ^ (-(7 : ℝ) / 4) ≤
        weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) :=
      le_trans hkey_div hm48.2.1.2.2.2.1
    have hβ2_var :
        c_oct_anti * β ^ ((1 : ℝ) / 4) ≤
          β ^ 2 * weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) := by
      have hm := mul_le_mul_of_nonneg_left hm48.2.1.2.2.2.1 (sq_nonneg β)
      rw [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hβ_pos))] at hm
      exact le_trans hkey_oct hm
    refine ⟨hvar_lo, hβ2_var, fun {τ} hτ1 hτ_hi =>
      le_trans hkey_div (hm48.2.1.2.2.1 hτ1 hτ_hi)⟩
  -- 2. Zero-momentum `0^{++}` variance & 4D spacetime susceptibility bounds (`1 ≤ r_UV`, sharpened `1296` denominator):
  have hm49_zm :=
    (coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction (N := N)).2.2
      hN r_UV heven hM2_all hthresh_rUV hlogLs
  dsimp only at hm49_zm
  rcases hm49_zm.2.2.2.1 hr_ge1 with ⟨hzm_var_raw, hzm_susc_raw⟩
  have hkey_zm :
      c_zm_anti * β ^ ((1 : ℝ) / 4) ≤
        ((2 : ℝ) ^ r_UV) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) := by
    rw [h2r_cast]
    have hle_2r :
        (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) ≤ ((2 ^ r_UV : ℕ) : ℝ) :=
      le_of_lt h2r_gt
    have hfac_pos : 0 ≤ ((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2) :=
      div_nonneg (le_of_lt hN21_pos) (by positivity)
    calc c_zm_anti * β ^ ((1 : ℝ) / 4)
        = ((1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4)) *
            (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) := by
              dsimp only [c_zm_anti]
              field_simp [ne_of_gt hNr_pos, ne_of_gt hK4_pos]
              ring
      _ ≤ ((2 ^ r_UV : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hle_2r hfac_pos
  have hzm_rhs_eq :
      ((2 : ℝ) ^ r_UV) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) =
        (((2 : ℝ) ^ r_UV) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2))) / β ^ 2 := by
    field_simp [ne_of_gt hNr_pos, ne_of_gt (sq_pos_of_pos hβ_pos)]
  have hkey_zm_div :
      c_zm_anti * β ^ (-(7 : ℝ) / 4) ≤
        ((2 : ℝ) ^ r_UV) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) := by
    rw [hzm_rhs_eq]
    calc c_zm_anti * β ^ (-(7 : ℝ) / 4)
        = (c_zm_anti * β ^ ((1 : ℝ) / 4)) / β ^ 2 := by
            rw [← hpow_74, mul_div_assoc]
      _ ≤ (((2 : ℝ) ^ r_UV) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2))) / β ^ 2 :=
            div_le_div_of_nonneg_right hkey_zm (sq_nonneg β)
  have hzm_var : c_zm_anti * β ^ (-(7 : ℝ) / 4) ≤ weightedVariance wk O_zm :=
    le_trans hkey_zm_div hzm_var_raw
  have hzm_susc : c_zm_anti * β ^ (-(7 : ℝ) / 4) ≤ coarseTemporalSusceptibility wk O_zm :=
    le_trans hkey_zm_div hzm_susc_raw
  have hβ2_zm_var : c_zm_anti * β ^ ((1 : ℝ) / 4) ≤ β ^ 2 * weightedVariance wk O_zm := by
    have hm := mul_le_mul_of_nonneg_left hzm_var_raw (sq_nonneg β)
    rw [hzm_rhs_eq, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hβ_pos))] at hm
    exact le_trans hkey_zm hm
  have hβ2_zm_susc :
      c_zm_anti * β ^ ((1 : ℝ) / 4) ≤ β ^ 2 * coarseTemporalSusceptibility wk O_zm := by
    have hm := mul_le_mul_of_nonneg_left hzm_susc_raw (sq_nonneg β)
    rw [hzm_rhs_eq, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hβ_pos))] at hm
    exact le_trans hkey_zm hm
  exact ⟨hoct_part, hzm_var, hzm_susc, hβ2_zm_var, hβ2_zm_susc⟩

/-! ## Section 2: Physical-Block (`ℓ = 2^k`) 3D Spatial-Collar Contraction to Coarse & Microscopic
Exponential Clustering, Antipodal Coarse Collar Sufficiency, All-Lag Coarse OS Bilinear Dominance,
and 4D Spacetime-Isotropic Equal-Time Spatial Reduction -/

private theorem rgScaleLattice_apply_m50 :
    ∀ (k : ℕ) (M : Fin 4 → ℕ) (α : Fin 4), rgScaleLattice k M α = 2 ^ k * M α
  | 0, M, α => by simp [rgScaleLattice]
  | k + 1, M, α => by
      change 2 * rgScaleLattice k M α = 2 ^ (k + 1) * M α
      rw [rgScaleLattice_apply_m50 k M α, pow_succ']
      ring

private theorem pureDecimatedGaugeConfig_congr_foldedBoundarySpatial_m50
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ s : ℕ}
    (heven : M 0 = 2 * M₀)
    {U₁ U₂ : GaugeConfig N (fun α => 2 * M α)}
    (heq : ∀ ef : Link4D (fun α => 2 * M α),
      IsFoldedBoundarySpatialLink (2 * M₀) (2 * s) ef → U₁ ef = U₂ ef) :
    ∀ ec : Link4D M,
      IsFoldedBoundarySpatialLink M₀ s ec →
        pureDecimatedGaugeConfig U₁ ec = pureDecimatedGaugeConfig U₂ ec := by
  intro ec ⟨hμ, ht⟩
  have hval_lt : (ec.1 0).val < M 0 := ZMod.val_lt (ec.1 0)
  have h2lt : 2 * (ec.1 0).val < 2 * M 0 := by omega
  have hev0 : (embedEvenSite ec.1 0).val = 2 * (ec.1 0).val := by
    unfold embedEvenSite
    exact ZMod.val_natCast_of_lt h2lt
  have hsh0 : (shiftSite (embedEvenSite ec.1) ec.2 0).val = 2 * (ec.1 0).val := by
    unfold shiftSite
    rw [Function.update_of_ne (Ne.symm hμ), hev0]
  have hbd_left : IsFoldedBoundarySpatialLink (2 * M₀) (2 * s) (embedEvenSite ec.1, ec.2) := by
    refine ⟨hμ, ?_⟩
    dsimp only
    rw [hev0]
    omega
  have hbd_right :
      IsFoldedBoundarySpatialLink (2 * M₀) (2 * s)
        (shiftSite (embedEvenSite ec.1) ec.2, ec.2) := by
    refine ⟨hμ, ?_⟩
    dsimp only
    rw [hsh0]
    omega
  unfold pureDecimatedGaugeConfig
  rw [heq _ hbd_left, heq _ hbd_right]

private theorem pureRGDecimate_congr_foldedBoundarySpatial_m50
    {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ s : ℕ}
      (_heven : M 0 = 2 * M₀)
      {U₁ U₂ : GaugeConfig N (rgScaleLattice k M)}
      (_heq : ∀ ef : Link4D (rgScaleLattice k M),
        IsFoldedBoundarySpatialLink (2 ^ k * M₀) (s * 2 ^ k) ef → U₁ ef = U₂ ef)
      (ec : Link4D M) (_hec : IsFoldedBoundarySpatialLink M₀ s ec),
      pureRGDecimate k U₁ ec = pureRGDecimate k U₂ ec
  | 0, M, _, M₀, s, _, U₁, U₂, heq, ec, hec => by
      dsimp only [pureRGDecimate, rgScaleLattice] at heq ⊢
      exact heq ec (by simpa using hec)
  | k + 1, M, _, M₀, s, heven, U₁, U₂, heq, ec, hec => by
      dsimp only [pureRGDecimate]
      refine pureRGDecimate_congr_foldedBoundarySpatial_m50 k heven ?_ ec hec
      intro em hem
      have heven_k : rgScaleLattice k M 0 = 2 * (2 ^ k * M₀) := by
        rw [rgScaleLattice_apply_m50 k M 0, heven]
        ring
      refine pureDecimatedGaugeConfig_congr_foldedBoundarySpatial_m50 heven_k ?_ em hem
      intro ef hef
      have hM_eq : 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ := by rw [pow_succ']; ring
      have hs_eq : 2 * (s * 2 ^ k) = s * 2 ^ (k + 1) := by rw [pow_succ']; ring
      rw [hM_eq, hs_eq] at hef
      exact heq ef hef

private theorem pureDecimatedGaugeConfig_congr_pastFolded_m50
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ s : ℕ}
    (heven : M 0 = 2 * M₀)
    {U₁ U₂ : GaugeConfig N (fun α => 2 * M α)}
    (heq : ∀ ef : Link4D (fun α => 2 * M α),
      IsPastFoldedLink (2 * M₀) (2 * s) ef → U₁ ef = U₂ ef) :
    ∀ ec : Link4D M,
      IsPastFoldedLink M₀ s ec →
        pureDecimatedGaugeConfig U₁ ec = pureDecimatedGaugeConfig U₂ ec := by
  intro ec hec
  have hval_lt : (ec.1 0).val < M 0 := ZMod.val_lt (ec.1 0)
  have h2lt : 2 * (ec.1 0).val < 2 * M 0 := by omega
  have hev0 : (embedEvenSite ec.1 0).val = 2 * (ec.1 0).val := by
    unfold embedEvenSite
    exact ZMod.val_natCast_of_lt h2lt
  unfold pureDecimatedGaugeConfig
  by_cases hμ : ec.2 = 0
  · unfold IsPastFoldedLink at hec
    simp only [hμ, ↓reduceIte] at hec
    have h2lt1 : 2 * (ec.1 0).val + 1 < 2 * M 0 := by omega
    have hsh0 : (shiftSite (embedEvenSite ec.1) ec.2 0).val = 2 * (ec.1 0).val + 1 := by
      rw [hμ]
      unfold shiftSite
      rw [Function.update_self]
      unfold embedEvenSite
      have hadd :
          ((2 * (ec.1 0).val : ℕ) : ZMod (2 * M 0)) + 1 =
            ((2 * (ec.1 0).val + 1 : ℕ) : ZMod (2 * M 0)) := by
        push_cast; rfl
      rw [hadd]
      exact ZMod.val_natCast_of_lt h2lt1
    have hp_left : IsPastFoldedLink (2 * M₀) (2 * s) (embedEvenSite ec.1, ec.2) := by
      unfold IsPastFoldedLink
      simp only [hμ, ↓reduceIte]
      rw [hev0]
      omega
    have hp_right :
        IsPastFoldedLink (2 * M₀) (2 * s) (shiftSite (embedEvenSite ec.1) ec.2, ec.2) := by
      unfold IsPastFoldedLink
      simp only [hμ, ↓reduceIte]
      have hsh0' : (shiftSite (embedEvenSite ec.1) 0 0).val = 2 * (ec.1 0).val + 1 := by
        simpa only [hμ] using hsh0
      rw [hsh0']
      omega
    rw [heq _ hp_left, heq _ hp_right]
  · unfold IsPastFoldedLink at hec
    simp only [hμ, ↓reduceIte] at hec
    have hsh0 : (shiftSite (embedEvenSite ec.1) ec.2 0).val = 2 * (ec.1 0).val := by
      unfold shiftSite
      rw [Function.update_of_ne (Ne.symm hμ), hev0]
    have hp_left : IsPastFoldedLink (2 * M₀) (2 * s) (embedEvenSite ec.1, ec.2) := by
      unfold IsPastFoldedLink
      simp only [hμ, ↓reduceIte]
      rw [hev0]
      omega
    have hp_right :
        IsPastFoldedLink (2 * M₀) (2 * s) (shiftSite (embedEvenSite ec.1) ec.2, ec.2) := by
      unfold IsPastFoldedLink
      simp only [hμ, ↓reduceIte]
      rw [hsh0]
      omega
    rw [heq _ hp_left, heq _ hp_right]

private theorem pureRGDecimate_congr_pastFolded_m50
    {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ s : ℕ}
      (_heven : M 0 = 2 * M₀)
      {U₁ U₂ : GaugeConfig N (rgScaleLattice k M)}
      (_heq : ∀ ef : Link4D (rgScaleLattice k M),
        IsPastFoldedLink (2 ^ k * M₀) (s * 2 ^ k) ef → U₁ ef = U₂ ef)
      (ec : Link4D M) (_hec : IsPastFoldedLink M₀ s ec),
      pureRGDecimate k U₁ ec = pureRGDecimate k U₂ ec
  | 0, M, _, M₀, s, _, U₁, U₂, heq, ec, hec => by
      dsimp only [pureRGDecimate, rgScaleLattice] at heq ⊢
      exact heq ec (by simpa using hec)
  | k + 1, M, _, M₀, s, heven, U₁, U₂, heq, ec, hec => by
      dsimp only [pureRGDecimate]
      refine pureRGDecimate_congr_pastFolded_m50 k heven ?_ ec hec
      intro em hem
      have heven_k : rgScaleLattice k M 0 = 2 * (2 ^ k * M₀) := by
        rw [rgScaleLattice_apply_m50 k M 0, heven]
        ring
      refine pureDecimatedGaugeConfig_congr_pastFolded_m50 heven_k ?_ em hem
      intro ef hef
      have hM_eq : 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ := by rw [pow_succ']; ring
      have hs_eq : 2 * (s * 2 ^ k) = s * 2 ^ (k + 1) := by rw [pow_succ']; ring
      rw [hM_eq, hs_eq] at hef
      exact heq ef hef

private theorem weightedExpectation_comp_pureRGDecimate_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {G : GaugeConfig N M → ℝ} (hG : Continuous G) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    wilsonExpectation N Lk β (G ∘ pureRGDecimate k) = weightedExpectation wk G := by
  intro Lk wk
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
    continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U :=
    boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  rcases ((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g).2.2.2.2 with ⟨hpush_O, _⟩
  exact (hpush_O hG).1

private theorem wilsonCovariance_comp_pureRGDecimate_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O₁ O₂ : GaugeConfig N M → ℝ}
    (hO₁ : Continuous O₁) (hO₂ : Continuous O₂) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    wilsonExpectation N Lk β (O₁ ∘ pureRGDecimate k) = weightedExpectation wk O₁ ∧
    wilsonVariance N Lk β (O₁ ∘ pureRGDecimate k) = weightedVariance wk O₁ ∧
    wilsonCovariance N Lk β (O₁ ∘ pureRGDecimate k) (O₂ ∘ pureRGDecimate k) =
      weightedCovariance wk O₁ O₂ := by
  intro Lk wk
  have hμ₁ := weightedExpectation_comp_pureRGDecimate_m50 k (M := M) β hO₁
  have hμ₂ := weightedExpectation_comp_pureRGDecimate_m50 k (M := M) β hO₂
  have hvar₁ : wilsonVariance N Lk β (O₁ ∘ pureRGDecimate k) = weightedVariance wk O₁ := by
    unfold wilsonVariance weightedVariance
    rw [hμ₁]
    exact weightedExpectation_comp_pureRGDecimate_m50 k (M := M) β
      ((hO₁.sub continuous_const).pow 2)
  have hcov : wilsonCovariance N Lk β (O₁ ∘ pureRGDecimate k) (O₂ ∘ pureRGDecimate k) =
      weightedCovariance wk O₁ O₂ := by
    unfold wilsonCovariance weightedCovariance
    rw [hμ₁, hμ₂]
    exact weightedExpectation_comp_pureRGDecimate_m50 k (M := M) β
      ((hO₁.sub continuous_const).mul (hO₂.sub continuous_const))
  exact ⟨hμ₁, hvar₁, hcov⟩

private theorem weightedExpectation_add_m50
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw : Continuous w)
    (f g : GaugeConfig N M → ℝ) (hf : Continuous f) (hg : Continuous g) :
    weightedExpectation w (fun V => f V + g V) =
      weightedExpectation w f + weightedExpectation w g := by
  unfold weightedExpectation
  rw [← add_div]
  congr 1
  have hpt : (fun V => (f V + g V) * w V) = fun V => f V * w V + g V * w V := by
    funext V; ring
  rw [hpt]
  exact integral_add
    ((hf.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem weightedExpectation_const_mul_m50
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (c : ℝ) (f : GaugeConfig N M → ℝ) :
    weightedExpectation w (fun V => c * f V) = c * weightedExpectation w f := by
  unfold weightedExpectation
  have hpt : (fun V => (c * f V) * w V) = fun V => c * (f V * w V) := by funext V; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private theorem weightedExpectation_const_m50
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hden : ∫ V, w V ∂(configHaar N M) ≠ 0) (c : ℝ) :
    weightedExpectation w (fun _ => c) = c := by
  unfold weightedExpectation
  rw [integral_const_mul, mul_div_cancel_right₀ c hden]

private theorem timeShiftConfig_eq_configTranslate_m50
    {N : ℕ} {M : Fin 4 → ℕ} (t : ZMod (M 0)) (V : GaugeConfig N M) :
    timeShiftConfig t V =
      configTranslate (Function.update (0 : Site4D M) 0 t) V := by
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply, configTranslate_apply]
  have hs :
      timeShiftSite t x = siteTranslate (Function.update (0 : Site4D M) 0 t) x := by
    ext α
    unfold timeShiftSite siteTranslate
    by_cases hα : α = 0
    · subst hα; simp [add_comm]
    · simp [hα]
  rw [hs]

private theorem weightedConnectedCorrelator_eq_cov_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {H : GaugeConfig N M → ℝ} (hH : Continuous H) (τ : ℕ) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    weightedConnectedCorrelator wk H τ =
      weightedCovariance wk H (fun V => H (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
  intro wk
  let Lk := rgScaleLattice k M
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
    continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U :=
    boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hwk_info := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g
  have hwk_cont : Continuous wk := hwk_info.1
  have hden_pos : 0 < ∫ V, wk V ∂(configHaar N M) := by
    rw [hwk_info.2.2.1]
    exact partitionFunction_pos N Lk β
  have htr := (coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence
    (N := N)).1.1 k (M := M) β (Function.update (0 : Site4D M) 0 ((τ : ℕ) : ZMod (M 0)))
  have hts_eq :
      (fun V : GaugeConfig N M => H (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        fun V => H (configTranslate (Function.update (0 : Site4D M) 0 ((τ : ℕ) : ZMod (M 0))) V) := by
    funext V
    rw [timeShiftConfig_eq_configTranslate_m50]
  have hmean_ts :
      weightedExpectation wk (fun V => H (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        weightedExpectation wk H := by
    rw [hts_eq]
    exact htr.2.2.2.1 hH
  unfold weightedConnectedCorrelator weightedCovariance
  rw [hmean_ts]
  set μH := weightedExpectation wk H
  let HT : GaugeConfig N M → ℝ := fun V => H (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)
  have hHT : Continuous HT := hH.comp (continuous_timeShiftConfig _)
  have hpt :
      (fun V : GaugeConfig N M => (H V - μH) * (HT V - μH)) =
      fun V =>
        ((H V * HT V) + ((-μH) * HT V)) + (((-μH) * H V) + μH ^ 2) := by
    funext V; ring
  change weightedExpectation wk (fun V => H V * HT V) - μH ^ 2 =
    weightedExpectation wk (fun V => (H V - μH) * (HT V - μH))
  rw [hpt,
    weightedExpectation_add_m50 hwk_cont
      (fun V => (H V * HT V) + ((-μH) * HT V))
      (fun V => ((-μH) * H V) + μH ^ 2)
      ((hH.mul hHT).add (continuous_const.mul hHT))
      ((continuous_const.mul hH).add continuous_const),
    weightedExpectation_add_m50 hwk_cont
      (fun V => H V * HT V) (fun V => (-μH) * HT V)
      (hH.mul hHT) (continuous_const.mul hHT),
    weightedExpectation_add_m50 hwk_cont
      (fun V => (-μH) * H V) (fun _ => μH ^ 2)
      (continuous_const.mul hH) continuous_const,
    weightedExpectation_const_mul_m50,
    weightedExpectation_const_mul_m50,
    weightedExpectation_const_m50 (ne_of_gt hden_pos)]
  dsimp only [HT]
  rw [hmean_ts]
  dsimp only [μH]
  ring

private theorem sliceConnectedCorrelator_comp_pureRGDecimate_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO : Continuous O) (τ : ℕ) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) (2 ^ k * τ) =
      weightedConnectedCorrelator wk O τ := by
  intro Lk wk
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hμ := weightedExpectation_comp_pureRGDecimate_m50 k (M := M) β hO
  let μO := weightedExpectation wk O
  let G : GaugeConfig N M → ℝ :=
    fun V => (O V - μO) * (O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V) - μO)
  have hG_cont : Continuous G :=
    (hO.sub continuous_const).mul ((hO.comp (continuous_timeShiftConfig _)).sub continuous_const)
  have hcomp_eq :
      (fun U : GaugeConfig N Lk =>
        ((O ∘ pureRGDecimate k) U - μO) *
          ((O ∘ pureRGDecimate k) (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (Lk 0))) U) - μO)) =
      (G ∘ pureRGDecimate k) := by
    funext U
    dsimp only [G, Function.comp_apply]
    rw [hm44.1.2.2.2.2.2 τ U]
  rw [weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hO τ]
  have htr := (coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence
    (N := N)).1.1 k (M := M) β (Function.update (0 : Site4D M) 0 ((τ : ℕ) : ZMod (M 0)))
  have hmean_ts :
      weightedExpectation wk (fun V => O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) = μO := by
    have hfn :
        (fun V : GaugeConfig N M => O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
          fun V => O (configTranslate (Function.update (0 : Site4D M) 0 ((τ : ℕ) : ZMod (M 0))) V) := by
      funext V; rw [timeShiftConfig_eq_configTranslate_m50]
    rw [hfn]
    exact htr.2.2.2.1 hO
  unfold sliceConnectedCorrelator weightedCovariance
  rw [hμ, hmean_ts]
  change wilsonExpectation N Lk β
      (fun U =>
        ((O ∘ pureRGDecimate k) U - μO) *
          ((O ∘ pureRGDecimate k) (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (Lk 0))) U) - μO)) =
    weightedExpectation wk G
  rw [hcomp_eq]
  exact weightedExpectation_comp_pureRGDecimate_m50 k (M := M) β hG_cont

private theorem physicalBlockCollar_to_coarse_and_fine_clustering_m50
    {N : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β q_RG : ℝ} (hq_pos : 0 < q_RG) (hq_lt1 : q_RG < 1)
    (hcollar : ∀ s : ℕ, s < M₀ →
      HasSpatialCollarConditionalVarianceFloor N (rgScaleLattice k M)
        (2 ^ k * M₀) (s * 2 ^ k) (2 ^ k) β q_RG) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    (HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ k) β q_RG ∧
      (∀ s : ℕ, s < M₀ →
        HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s (s + 1) wk q_RG) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ M₀ →
        HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 m wk (q_RG ^ m))) ∧
    (∀ {O : GaugeConfig N M → ℝ},
      IsZeroSliceSpatialObservable O →
      Continuous O →
      (∀ {τ : ℕ}, τ ≤ M₀ →
        0 ≤ weightedConnectedCorrelator wk O τ ∧
        weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
      (0 ≤ β →
        (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
        coarseTemporalSusceptibility wk O ≤
          ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
        ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
          coarseMassTiltedSusceptibility wk μ_RG O ≤
            ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
              weightedVariance wk O)) ∧
    (∀ {F : GaugeConfig N Lk → ℝ},
      IsZeroSliceSpatialObservable F →
      Continuous F →
      ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
        0 ≤ sliceConnectedCorrelator N Lk β F (2 * t) ∧
        sliceConnectedCorrelator N Lk β F (2 * t) ≤
          sliceConnectedCorrelator N Lk β F 0 *
            Real.exp (-((-Real.log q_RG) / ((2 ^ k : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ))) := by
  intro Lk wk
  have heven_Lk0 : Lk 0 = 2 * (2 ^ k * M₀) := by
    dsimp only [Lk]
    rw [rgScaleLattice_apply_m50 k M 0, heven_M0]
    ring
  have h2b_eq : 2 * 2 ^ (k - 1) = 2 ^ k := by
    cases k with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
  have hb_ge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    rw [← h2b_eq]
    omega
  have h2k_pos : 0 < 2 ^ k := by omega
  have hcent : HasCenteredGaugeInvariantSlabCovarianceDecay N Lk (2 ^ k * M₀) (2 ^ k) β q_RG := by
    refine (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
      heven_Lk0 h2k_ge2 β q_RG).mpr ?_
    intro s hs
    have hs_lt : s < M₀ := by
      have h1 : (s + 1) * 2 ^ k ≤ M₀ * 2 ^ k := by
        simpa only [Nat.mul_comm (2 ^ k) M₀] using hs
      have h2 : s + 1 ≤ M₀ := Nat.le_of_mul_le_mul_right h1 h2k_pos
      omega
    exact hcollar s hs_lt
  have hblk : HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ k) β q_RG :=
    (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      heven_Lk0 h2k_ge2 β q_RG).mpr hcent
  have hsp_fine : ∀ s : ℕ, (s + 1) * 2 ^ k ≤ 2 ^ k * M₀ →
      HasSpatialBoundarySliceCovarianceDecay N Lk (2 ^ k * M₀)
        (s * 2 ^ k) ((s + 1) * 2 ^ k) β q_RG :=
    hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance heven_Lk0 h2k_ge2 hcent
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hpull_collar :
      ∀ {s₁ s₂ : ℕ} {q : ℝ},
        HasSpatialBoundarySliceCovarianceDecay N Lk (2 ^ k * M₀)
          (s₁ * 2 ^ k) (s₂ * 2 ^ k) β q →
        HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s₁ s₂ wk q := by
    intro s₁ s₂ q hf h g hh hg hhg hgg hh_bd hg_bd
    let hf_obs : GaugeConfig N Lk → ℝ := h ∘ pureRGDecimate k
    let gf_obs : GaugeConfig N Lk → ℝ := g ∘ pureRGDecimate k
    have hhf_cont : Continuous hf_obs := hh.comp hm44.1.2.1
    have hgf_cont : Continuous gf_obs := hg.comp hm44.1.2.1
    have hhf_g : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
        hf_obs (gaugeTransform Γ U) = hf_obs U := by
      intro Γ U
      rcases hm44.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
      dsimp only [hf_obs, Function.comp_apply]
      rw [hγ, hhg]
    have hgf_g : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
        gf_obs (gaugeTransform Γ U) = gf_obs U := by
      intro Γ U
      rcases hm44.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
      dsimp only [gf_obs, Function.comp_apply]
      rw [hγ, hgg]
    have hhf_bd : ∀ U₁ U₂ : GaugeConfig N Lk,
        (∀ ef : Link4D Lk, IsFoldedBoundarySpatialLink (2 ^ k * M₀) (s₁ * 2 ^ k) ef →
          U₁ ef = U₂ ef) →
        hf_obs U₁ = hf_obs U₂ := by
      intro U₁ U₂ heq
      dsimp only [hf_obs, Function.comp_apply]
      exact hh_bd _ _ fun ec hec =>
        pureRGDecimate_congr_foldedBoundarySpatial_m50 k heven_M0 heq ec hec
    have hgf_bd : ∀ U₁ U₂ : GaugeConfig N Lk,
        (∀ ef : Link4D Lk, IsFoldedBoundarySpatialLink (2 ^ k * M₀) (s₂ * 2 ^ k) ef →
          U₁ ef = U₂ ef) →
        gf_obs U₁ = gf_obs U₂ := by
      intro U₁ U₂ heq
      dsimp only [gf_obs, Function.comp_apply]
      exact hg_bd _ _ fun ec hec =>
        pureRGDecimate_congr_foldedBoundarySpatial_m50 k heven_M0 heq ec hec
    have hfine_ineq := hf hf_obs gf_obs hhf_cont hgf_cont hhf_g hgf_g hhf_bd hgf_bd
    have hp12 := wilsonCovariance_comp_pureRGDecimate_m50 k (M := M) β hh hg
    have hp22 := wilsonCovariance_comp_pureRGDecimate_m50 k (M := M) β hg hg
    dsimp only [hf_obs, gf_obs] at hfine_ineq
    rwa [hp12.2.2, hp12.2.1, hp22.2.1] at hfine_ineq
  have hcoarse_step : ∀ s : ℕ, s < M₀ →
      HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s (s + 1) wk q_RG := by
    intro s hs_lt
    have hs_le : (s + 1) * 2 ^ k ≤ 2 ^ k * M₀ := by
      rw [Nat.mul_comm (2 ^ k) M₀]
      exact Nat.mul_le_mul_right (2 ^ k) (by omega : s + 1 ≤ M₀)
    exact hpull_collar (hsp_fine s hs_le)
  have hcoarse_0m : ∀ m : ℕ, 1 ≤ m → m ≤ M₀ →
      HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 m wk (q_RG ^ m) := by
    intro m hm1 hm_le
    have hcent_m :=
      hasCenteredGaugeInvariantSlabCovarianceDecay_mul_thickness heven_Lk0 h2k_ge2 hcent hm1
    have hm2k_ge2 : 2 ≤ m * 2 ^ k := by nlinarith
    have hsp_m :=
      hasSpatialBoundarySliceCovarianceDecay_of_centeredSlabCovariance heven_Lk0 hm2k_ge2 hcent_m
    have h0_le : (0 + 1) * (m * 2 ^ k) ≤ 2 ^ k * M₀ := by
      rw [Nat.zero_add, Nat.one_mul, Nat.mul_comm (2 ^ k) M₀]
      exact Nat.mul_le_mul_right (2 ^ k) hm_le
    have h0 := hsp_m 0 h0_le
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0
    have h0' :
        HasSpatialBoundarySliceCovarianceDecay N Lk (2 ^ k * M₀)
          (0 * 2 ^ k) (m * 2 ^ k) β (q_RG ^ m) := by
      simpa only [Nat.zero_mul] using h0
    exact hpull_collar h0'
  have hfine_even :
      ∀ {F : GaugeConfig N Lk → ℝ},
        IsZeroSliceSpatialObservable F →
        Continuous F →
        ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
          0 ≤ sliceConnectedCorrelator N Lk β F (2 * t) ∧
          sliceConnectedCorrelator N Lk β F (2 * t) ≤
            sliceConnectedCorrelator N Lk β F 0 *
              Real.exp (-((-Real.log q_RG) / ((2 ^ k : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ)) := by
    intro F hF_zs hF_cont t ht
    have hblk_2b : HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 * 2 ^ (k - 1)) β q_RG := by
      rwa [h2b_eq]
    have hdiv_b : ((2 ^ k * M₀) / (2 * 2 ^ (k - 1))) * 2 ^ (k - 1) = 2 ^ (k - 1) * M₀ := by
      rw [h2b_eq, Nat.mul_comm (2 ^ k) M₀, Nat.mul_div_cancel M₀ h2k_pos, Nat.mul_comm]
    have ht' : t ≤ ((2 ^ k * M₀) / (2 * 2 ^ (k - 1))) * 2 ^ (k - 1) := by rwa [hdiv_b]
    have hres := sliceConnectedCorrelator_even_le_of_blockTransferContraction
      heven_Lk0 hb_ge1 hq_pos hblk_2b hF_zs hF_cont ht'
    rwa [h2b_eq] at hres
  have hcoarse_obs :
      ∀ {O : GaugeConfig N M → ℝ},
        IsZeroSliceSpatialObservable O →
        Continuous O →
        (∀ {τ : ℕ}, τ ≤ M₀ →
          0 ≤ weightedConnectedCorrelator wk O τ ∧
          weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
        (0 ≤ β →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
          coarseTemporalSusceptibility wk O ≤
            ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
          ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
            coarseMassTiltedSusceptibility wk μ_RG O ≤
              ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
                weightedVariance wk O) := by
    intro O hO_zs hO_cont
    let F : GaugeConfig N Lk → ℝ := O ∘ pureRGDecimate k
    have hF_zs : IsZeroSliceSpatialObservable F :=
      ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).1 k).1 hO_zs
    have hF_cont : Continuous F := hO_cont.comp hm44.1.2.1
    have hF0_eq : sliceConnectedCorrelator N Lk β F 0 = weightedVariance wk O := by
      have h0_var : sliceConnectedCorrelator N Lk β F 0 = wilsonVariance N Lk β F := by
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      rw [h0_var]
      exact (wilsonCovariance_comp_pureRGDecimate_m50 k (M := M) β hO_cont hO_cont).2.1
    have hall_τ : ∀ {τ : ℕ}, τ ≤ M₀ →
        0 ≤ weightedConnectedCorrelator wk O τ ∧
        weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O := by
      intro τ hτ
      let t : ℕ := 2 ^ (k - 1) * τ
      have ht_le : t ≤ 2 ^ (k - 1) * M₀ := Nat.mul_le_mul_left _ hτ
      have h2t_eq : 2 * t = 2 ^ k * τ := by
        dsimp only [t]
        rw [← Nat.mul_assoc, h2b_eq]
      rcases hfine_even hF_zs hF_cont ht_le with ⟨hnn, hbd⟩
      rw [h2t_eq, sliceConnectedCorrelator_comp_pureRGDecimate_m50 k (M := M) β hO_cont τ]
        at hnn hbd
      rw [hF0_eq] at hbd
      have hexp_eq :
          Real.exp (-((-Real.log q_RG) / ((2 ^ k : ℕ) : ℝ)) * ((2 ^ k * τ : ℕ) : ℝ)) =
            q_RG ^ τ := by
        have hpow_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        have harg :
            -((-Real.log q_RG) / ((2 ^ k : ℕ) : ℝ)) * ((2 ^ k * τ : ℕ) : ℝ) =
              (τ : ℝ) * Real.log q_RG := by
          push_cast
          field_simp [hpow_ne]
        rw [harg, Real.exp_nat_mul, Real.exp_log hq_pos]
      rw [hexp_eq, mul_comm (weightedVariance wk O) (q_RG ^ τ)] at hbd
      exact ⟨hnn, hbd⟩
    refine ⟨hall_τ, fun hβ0 hO_g => ?_⟩
    have hmid : weightedConnectedCorrelator wk O M₀ ≤ q_RG ^ M₀ * weightedVariance wk O :=
      (hall_τ le_rfl).2
    have hm49_susc :=
      (coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence (N := N)).1.2.1
        k heven_M0 hM₀ hβ0 hO_zs hO_g hO_cont
    exact ⟨hm49_susc.1.2.2.2.2.1 (le_of_lt hq_pos) hq_lt1 hmid,
      fun {μ_RG} hμ_nn hμ_lt =>
        (hm49_susc.2.1 hq_pos hq_lt1 hμ_nn hμ_lt hmid).2.2⟩
  exact ⟨⟨hblk, hcoarse_step, hcoarse_0m⟩, hcoarse_obs, hfine_even⟩

private theorem antipodal_coarseCollar_to_allTime_clustering_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β q_RG : ℝ} (hβ0 : 0 ≤ β) (hq_nn : 0 ≤ q_RG)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_g : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O)
    (hantipodal :
      HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 M₀
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β))
        (q_RG ^ M₀)) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    (∀ {τ : ℕ}, τ ≤ M₀ →
      weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
    (q_RG < 1 →
      coarseTemporalSusceptibility wk O ≤ ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
      (0 < q_RG → ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
        coarseMassTiltedSusceptibility wk μ_RG O ≤
          ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
            weightedVariance wk O)) := by
  intro wk
  let g : GaugeConfig N M → ℝ := fun V => O (timeShiftConfig ((M₀ : ℕ) : ZMod (M 0)) V)
  have hg_cont : Continuous g := hO_cont.comp (continuous_timeShiftConfig _)
  have hg_g : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M),
      g (gaugeTransform γ V) = g V := by
    intro γ V
    dsimp only [g]
    have hgt :
        timeShiftConfig ((M₀ : ℕ) : ZMod (M 0)) (gaugeTransform γ V) =
          gaugeTransform (fun x => γ (timeShiftSite ((M₀ : ℕ) : ZMod (M 0)) x))
            (timeShiftConfig ((M₀ : ℕ) : ZMod (M 0)) V) := by
      funext ⟨x, μ⟩
      rw [timeShiftConfig_apply]
      unfold gaugeTransform
      dsimp only
      rw [timeShiftConfig_apply, timeShiftSite_shiftSite]
    rw [hgt, hO_g]
  have hO_bd0 : ∀ V₁ V₂ : GaugeConfig N M,
      (∀ e : Link4D M, IsFoldedBoundarySpatialLink M₀ 0 e → V₁ e = V₂ e) → O V₁ = O V₂ := by
    intro V₁ V₂ heq
    refine hO_zs V₁ V₂ fun e hμ hx0 => heq e ⟨hμ, Or.inl ?_⟩
    rw [hx0, ZMod.val_zero]
  have hg_bdM : ∀ V₁ V₂ : GaugeConfig N M,
      (∀ e : Link4D M, IsFoldedBoundarySpatialLink M₀ M₀ e → V₁ e = V₂ e) → g V₁ = g V₂ := by
    intro V₁ V₂ heq
    dsimp only [g]
    refine hO_zs _ _ fun e hμ hx0 => ?_
    rcases e with ⟨x, μ⟩
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine heq (timeShiftSite ((M₀ : ℕ) : ZMod (M 0)) x, μ) ⟨hμ, Or.inl ?_⟩
    dsimp only at hx0 ⊢
    unfold timeShiftSite
    simp only [Function.update_self, hx0, zero_add]
    have hlt : M₀ < M 0 := by omega
    exact ZMod.val_natCast_of_lt hlt
  have hsq_bd := hantipodal O g hO_cont hg_cont hO_g hg_g hO_bd0 hg_bdM
  have hm49_tr := (coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence
    (N := N)).1.1 k (M := M) β (Function.update (0 : Site4D M) 0 ((M₀ : ℕ) : ZMod (M 0)))
  have hg_eq_tr :
      g = fun V =>
        O (configTranslate (Function.update (0 : Site4D M) 0 ((M₀ : ℕ) : ZMod (M 0))) V) := by
    funext V
    dsimp only [g]
    rw [timeShiftConfig_eq_configTranslate_m50]
  have hmean_g : weightedExpectation wk g = weightedExpectation wk O := by
    rw [hg_eq_tr]
    exact hm49_tr.2.2.2.1 hO_cont
  have hvar_g : weightedVariance wk g = weightedVariance wk O := by
    unfold weightedVariance
    rw [hmean_g, hg_eq_tr]
    exact hm49_tr.2.2.2.1 ((hO_cont.sub continuous_const).pow 2)
  have hcov_eq : weightedCovariance wk O g = weightedConnectedCorrelator wk O M₀ :=
    (weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hO_cont M₀).symm
  rw [hcov_eq, hvar_g] at hsq_bd
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ0 hO_zs hO_g hO_cont
  have hCM_nn : 0 ≤ weightedConnectedCorrelator wk O M₀ := hm45_os.2.1 M₀
  have hvar_nn : 0 ≤ weightedVariance wk O := by
    have h0 : weightedConnectedCorrelator wk O 0 = weightedVariance wk O := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    rw [← h0]
    exact hm45_os.2.1 0
  have hrhs_nn : 0 ≤ q_RG ^ M₀ * weightedVariance wk O :=
    mul_nonneg (pow_nonneg hq_nn M₀) hvar_nn
  have hmid_le : weightedConnectedCorrelator wk O M₀ ≤ q_RG ^ M₀ * weightedVariance wk O := by
    have hsq_eq : (q_RG ^ M₀) ^ 2 * weightedVariance wk O * weightedVariance wk O =
        (q_RG ^ M₀ * weightedVariance wk O) ^ 2 := by ring
    rw [hsq_eq] at hsq_bd
    nlinarith [sq_nonneg (weightedConnectedCorrelator wk O M₀ - q_RG ^ M₀ * weightedVariance wk O)]
  have hup :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.2
      k heven_M0 hM₀ hβ0 hO_zs hO_g hO_cont hq_nn hmid_le
  refine ⟨hup.1, fun hq_lt1 => ?_⟩
  have hm49_susc :=
    (coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence (N := N)).1.2.1
      k heven_M0 hM₀ hβ0 hO_zs hO_g hO_cont
  exact ⟨hm49_susc.1.2.2.2.2.1 hq_nn hq_lt1 hmid_le,
    fun hq_pos {μ_RG} hμ_nn hμ_lt =>
      (hm49_susc.2.1 hq_pos hq_lt1 hμ_nn hμ_lt hmid_le).2.2⟩

private theorem wilsonCovariance_zeroSlice_timeShift_symm_m50
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M_half0 : ℕ}
    (heven : L 0 = 2 * M_half0) (β : ℝ)
    {F G : GaugeConfig N L → ℝ}
    (hF_zs : IsZeroSliceSpatialObservable F) (hG_zs : IsZeroSliceSpatialObservable G)
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (t : ℕ) :
    wilsonCovariance N L β F (fun U => G (timeShiftConfig ((t : ℕ) : ZMod (L 0)) U)) =
      wilsonCovariance N L β G (fun U => F (timeShiftConfig ((t : ℕ) : ZMod (L 0)) U)) := by
  set τ : ZMod (L 0) := ((t : ℕ) : ZMod (L 0))
  have hts_mp := measurePreserving_timeShiftConfig N L τ
  have hprod_symm :
      wilsonExpectation N L β (fun U => F U * G (timeShiftConfig τ U)) =
        wilsonExpectation N L β (fun U => G U * F (timeShiftConfig τ U)) := by
    have href_mp := measurePreserving_siteReflectConfig (N := N) (L := L)
    have href_int :
        (∫ U, (F U * G (timeShiftConfig τ U)) * boltzmannWeight β U ∂(configHaar N L)) =
          ∫ U, (F U * G (timeShiftConfig (-τ) U)) * boltzmannWeight β U ∂(configHaar N L) := by
      have h1 := href_mp.integral_comp'
        (g := fun U => (F U * G (timeShiftConfig (-τ) U)) * boltzmannWeight β U)
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only [siteReflectMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hFU : F (siteReflectConfig U) = F U := hF_zs.siteReflectConfig_eq heven U
      have hcomm : timeShiftConfig (-τ) (siteReflectConfig U) =
          siteReflectConfig (timeShiftConfig τ U) :=
        (siteReflectConfig_timeShiftConfig τ U).symm
      have hGU : G (timeShiftConfig (-τ) (siteReflectConfig U)) = G (timeShiftConfig τ U) := by
        rw [hcomm]
        exact hG_zs.siteReflectConfig_eq heven (timeShiftConfig τ U)
      have hwU : boltzmannWeight β (siteReflectConfig U) = boltzmannWeight β U := by
        unfold boltzmannWeight; rw [wilsonAction_siteReflectConfig]
      rw [hFU, hGU, hwU]
    have hts_int :
        (∫ U, (F U * G (timeShiftConfig (-τ) U)) * boltzmannWeight β U ∂(configHaar N L)) =
          ∫ U, (G U * F (timeShiftConfig τ U)) * boltzmannWeight β U ∂(configHaar N L) := by
      calc (∫ U, (F U * G (timeShiftConfig (-τ) U)) * boltzmannWeight β U ∂(configHaar N L))
          = ∫ W, (F W * G (timeShiftConfig (-τ) W)) * boltzmannWeight β W ∂(configHaar N L) := rfl
        _ = ∫ U, (fun W => (F W * G (timeShiftConfig (-τ) W)) * boltzmannWeight β W)
              (timeShiftConfig τ U) ∂(configHaar N L) :=
              (hts_mp.integral_comp'
                (g := fun W => (F W * G (timeShiftConfig (-τ) W)) * boltzmannWeight β W)).symm
        _ = ∫ U, (G U * F (timeShiftConfig τ U)) * boltzmannWeight β U ∂(configHaar N L) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
              dsimp only
              have hcancel : timeShiftConfig (-τ) (timeShiftConfig τ U) = U := by
                rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
              have hw_ts : boltzmannWeight β (timeShiftConfig τ U) = boltzmannWeight β U := by
                unfold boltzmannWeight; rw [wilsonAction_timeShiftConfig]
              rw [hcancel, hw_ts, mul_comm (F (timeShiftConfig τ U)) (G U)]
    unfold wilsonExpectation
    rw [href_int, hts_int]
  have hmean_ts : ∀ {H : GaugeConfig N L → ℝ},
      wilsonExpectation N L β (fun U => H (timeShiftConfig τ U)) =
        wilsonExpectation N L β H := by
    intro H
    unfold wilsonExpectation
    congr 1
    calc (∫ U, H (timeShiftConfig τ U) * boltzmannWeight β U ∂(configHaar N L))
        = ∫ U, (fun W => H W * boltzmannWeight β W) (timeShiftConfig τ U) ∂(configHaar N L) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            dsimp only
            have hw_ts : boltzmannWeight β (timeShiftConfig τ U) = boltzmannWeight β U := by
              unfold boltzmannWeight; rw [wilsonAction_timeShiftConfig]
            rw [hw_ts]
      _ = ∫ W, H W * boltzmannWeight β W ∂(configHaar N L) :=
            hts_mp.integral_comp' (g := fun W => H W * boltzmannWeight β W)
  set μF := wilsonExpectation N L β F
  set μG := wilsonExpectation N L β G
  let GT : GaugeConfig N L → ℝ := fun U => G (timeShiftConfig τ U)
  let FT : GaugeConfig N L → ℝ := fun U => F (timeShiftConfig τ U)
  have hGT_cont : Continuous GT := hG_cont.comp (continuous_timeShiftConfig τ)
  have hFT_cont : Continuous FT := hF_cont.comp (continuous_timeShiftConfig τ)
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) :=
    continuous_boltzmannWeight β
  have hden_ne : ∫ U, boltzmannWeight β U ∂(configHaar N L) ≠ 0 :=
    ne_of_gt (partitionFunction_pos N L β)
  unfold wilsonCovariance
  rw [hmean_ts (H := G), hmean_ts (H := F)]
  change weightedExpectation (boltzmannWeight β) (fun U => (F U - μF) * (GT U - μG)) =
    weightedExpectation (boltzmannWeight β) (fun U => (G U - μG) * (FT U - μF))
  have hexpL :
      (fun U : GaugeConfig N L => (F U - μF) * (GT U - μG)) =
        fun U => ((F U * GT U) + ((-μF) * GT U)) + (((-μG) * F U) + μF * μG) := by
    funext U; ring
  have hexpR :
      (fun U : GaugeConfig N L => (G U - μG) * (FT U - μF)) =
        fun U => ((G U * FT U) + ((-μG) * FT U)) + (((-μF) * G U) + μF * μG) := by
    funext U; ring
  rw [hexpL, hexpR,
    weightedExpectation_add_m50 hbw_cont
      (fun U => (F U * GT U) + ((-μF) * GT U))
      (fun U => ((-μG) * F U) + μF * μG)
      ((hF_cont.mul hGT_cont).add (continuous_const.mul hGT_cont))
      ((continuous_const.mul hF_cont).add continuous_const),
    weightedExpectation_add_m50 hbw_cont
      (fun U => F U * GT U) (fun U => (-μF) * GT U)
      (hF_cont.mul hGT_cont) (continuous_const.mul hGT_cont),
    weightedExpectation_add_m50 hbw_cont
      (fun U => (-μG) * F U) (fun _ => μF * μG)
      (continuous_const.mul hF_cont) continuous_const,
    weightedExpectation_add_m50 hbw_cont
      (fun U => (G U * FT U) + ((-μG) * FT U))
      (fun U => ((-μF) * G U) + μF * μG)
      ((hG_cont.mul hFT_cont).add (continuous_const.mul hFT_cont))
      ((continuous_const.mul hG_cont).add continuous_const),
    weightedExpectation_add_m50 hbw_cont
      (fun U => G U * FT U) (fun U => (-μG) * FT U)
      (hG_cont.mul hFT_cont) (continuous_const.mul hFT_cont),
    weightedExpectation_add_m50 hbw_cont
      (fun U => (-μF) * G U) (fun _ => μF * μG)
      (continuous_const.mul hG_cont) continuous_const,
    weightedExpectation_const_mul_m50 (boltzmannWeight β) (-μF) GT,
    weightedExpectation_const_mul_m50 (boltzmannWeight β) (-μG) F,
    weightedExpectation_const_mul_m50 (boltzmannWeight β) (-μG) FT,
    weightedExpectation_const_mul_m50 (boltzmannWeight β) (-μF) G,
    weightedExpectation_const_m50 hden_ne (μF * μG)]
  change (wilsonExpectation N L β (fun U => F U * G (timeShiftConfig τ U)) +
      (-μF) * wilsonExpectation N L β (fun U => G (timeShiftConfig τ U))) +
      ((-μG) * wilsonExpectation N L β F + μF * μG) =
    (wilsonExpectation N L β (fun U => G U * F (timeShiftConfig τ U)) +
      (-μG) * wilsonExpectation N L β (fun U => F (timeShiftConfig τ U))) +
      ((-μF) * wilsonExpectation N L β G + μF * μG)
  rw [hmean_ts (H := G), hmean_ts (H := F), hprod_symm]
  dsimp only [μF, μG]
  ring

private theorem quad_form_discriminant_le_m50
    {a b c : ℝ}
    (hq : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    2 * b ≤ a + c ∧ -2 * b ≤ a + c ∧ b ^ 2 ≤ a * c := by
  have h1 := hq 1 (-1)
  have h2 := hq 1 1
  have ha_nn : 0 ≤ a := by simpa using hq 1 0
  have hc_nn : 0 ≤ c := by simpa using hq 0 1
  refine ⟨by linarith, by linarith, ?_⟩
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · subst ha0
    by_contra hlt
    have hb_ne : b ≠ 0 := by
      intro hb0; subst hb0; linarith
    have hx := hq (-(c + 1) / (2 * b)) 1
    have hsimp :
        0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) * 1 + c * 1 ^ 2 = -1 := by
      field_simp [hb_ne]
      ring
    linarith
  · have hx := hq (-b) a
    have hfact : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [hfact] at hx
    have hdiff_nn : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hx ha_pos
    linarith

private theorem coarseOS_allLag_bilinear_psd_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ0 : 0 ≤ β)
    {A B : GaugeConfig N M → ℝ}
    (hA_zs : IsZeroSliceSpatialObservable A) (hB_zs : IsZeroSliceSpatialObservable B)
    (hA_g : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), A (gaugeTransform γ V) = A V)
    (hB_g : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), B (gaugeTransform γ V) = B V)
    (hA_cont : Continuous A) (hB_cont : Continuous B)
    (τ : ℕ) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
      weightedCovariance wk B (fun V => A (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ∧
    2 * |weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))| ≤
      weightedConnectedCorrelator wk A τ + weightedConnectedCorrelator wk B τ ∧
    (weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))) ^ 2 ≤
      weightedConnectedCorrelator wk A τ * weightedConnectedCorrelator wk B τ := by
  intro wk
  let Lk := rgScaleLattice k M
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have heven_Lk0 : Lk 0 = 2 * (2 ^ k * M₀) := by
    dsimp only [Lk]
    rw [rgScaleLattice_apply_m50 k M 0, heven_M0]
    ring
  let FA : GaugeConfig N Lk → ℝ := A ∘ pureRGDecimate k
  let FB : GaugeConfig N Lk → ℝ := B ∘ pureRGDecimate k
  have hFA_zs : IsZeroSliceSpatialObservable FA :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hA_zs
  have hFB_zs : IsZeroSliceSpatialObservable FB :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hB_zs
  have hFA_cont : Continuous FA := hA_cont.comp hm44.1.2.1
  have hFB_cont : Continuous FB := hB_cont.comp hm44.1.2.1
  have hBT_pull :
      ((fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ∘ pureRGDecimate k) =
        fun U => FB (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (Lk 0))) U) := by
    funext U
    dsimp only [FB, Function.comp_apply]
    rw [hm44.1.2.2.2.2.2 τ U]
  have hAT_pull :
      ((fun V => A (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ∘ pureRGDecimate k) =
        fun U => FA (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (Lk 0))) U) := by
    funext U
    dsimp only [FA, Function.comp_apply]
    rw [hm44.1.2.2.2.2.2 τ U]
  have hBT_cont : Continuous (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) :=
    hB_cont.comp (continuous_timeShiftConfig _)
  have hAT_cont : Continuous (fun V => A (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) :=
    hA_cont.comp (continuous_timeShiftConfig _)
  have hcov_AB :
      weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        wilsonCovariance N Lk β FA
          (fun U => FB (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (Lk 0))) U)) := by
    rw [← (wilsonCovariance_comp_pureRGDecimate_m50 k (M := M) β hA_cont hBT_cont).2.2, hBT_pull]
  have hcov_BA :
      weightedCovariance wk B (fun V => A (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        wilsonCovariance N Lk β FB
          (fun U => FA (timeShiftConfig (((2 ^ k * τ : ℕ) : ZMod (Lk 0))) U)) := by
    rw [← (wilsonCovariance_comp_pureRGDecimate_m50 k (M := M) β hB_cont hAT_cont).2.2, hAT_pull]
  have hsymm :
      weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        weightedCovariance wk B (fun V => A (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
    rw [hcov_AB, hcov_BA]
    exact wilsonCovariance_zeroSlice_timeShift_symm_m50 heven_Lk0 β
      hFA_zs hFB_zs hFA_cont hFB_cont (2 ^ k * τ)
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
    continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U :=
    boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hwk_cont : Continuous wk :=
    ((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g).1
  have hquad : ∀ x y : ℝ,
      0 ≤ weightedConnectedCorrelator wk A τ * x ^ 2 +
        2 * weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) *
          x * y +
        weightedConnectedCorrelator wk B τ * y ^ 2 := by
    intro x y
    let Oxy : GaugeConfig N M → ℝ := fun V => x * A V + y * B V
    have hOxy_zs : IsZeroSliceSpatialObservable Oxy := fun V₁ V₂ h => by
      dsimp only [Oxy]; rw [hA_zs V₁ V₂ h, hB_zs V₁ V₂ h]
    have hOxy_g : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M),
        Oxy (gaugeTransform γ V) = Oxy V := fun γ V => by
      dsimp only [Oxy]; rw [hA_g γ V, hB_g γ V]
    have hOxy_cont : Continuous Oxy :=
      (continuous_const.mul hA_cont).add (continuous_const.mul hB_cont)
    have hnn :=
      ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ0 hOxy_zs hOxy_g hOxy_cont).2.1 τ
    rw [weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hOxy_cont τ] at hnn
    have hCA := weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hA_cont τ
    have hCB := weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hB_cont τ
    set s_c : ZMod (M 0) := ((τ : ℕ) : ZMod (M 0))
    let AT : GaugeConfig N M → ℝ := fun V => A (timeShiftConfig s_c V)
    let BT : GaugeConfig N M → ℝ := fun V => B (timeShiftConfig s_c V)
    have hmean_lin :
        weightedExpectation wk Oxy = x * weightedExpectation wk A + y * weightedExpectation wk B := by
      dsimp only [Oxy]
      rw [weightedExpectation_add_m50 hwk_cont (fun V => x * A V) (fun V => y * B V)
        (continuous_const.mul hA_cont) (continuous_const.mul hB_cont),
        weightedExpectation_const_mul_m50, weightedExpectation_const_mul_m50]
    have hmean_linT :
        weightedExpectation wk (fun V => Oxy (timeShiftConfig s_c V)) =
          x * weightedExpectation wk AT + y * weightedExpectation wk BT := by
      change weightedExpectation wk (fun V => x * AT V + y * BT V) = _
      rw [weightedExpectation_add_m50 hwk_cont (fun V => x * AT V) (fun V => y * BT V)
        (continuous_const.mul hAT_cont) (continuous_const.mul hBT_cont),
        weightedExpectation_const_mul_m50, weightedExpectation_const_mul_m50]
    let cA : GaugeConfig N M → ℝ := fun V => A V - weightedExpectation wk A
    let cB : GaugeConfig N M → ℝ := fun V => B V - weightedExpectation wk B
    let cAT : GaugeConfig N M → ℝ := fun V => AT V - weightedExpectation wk AT
    let cBT : GaugeConfig N M → ℝ := fun V => BT V - weightedExpectation wk BT
    have hcA : Continuous cA := hA_cont.sub continuous_const
    have hcB : Continuous cB := hB_cont.sub continuous_const
    have hcAT : Continuous cAT := hAT_cont.sub continuous_const
    have hcBT : Continuous cBT := hBT_cont.sub continuous_const
    have hexp_cov :
        weightedCovariance wk Oxy (fun V => Oxy (timeShiftConfig s_c V)) =
          x ^ 2 * weightedCovariance wk A AT +
          (x * y) * weightedCovariance wk A BT +
          (x * y) * weightedCovariance wk B AT +
          y ^ 2 * weightedCovariance wk B BT := by
      unfold weightedCovariance
      rw [hmean_lin, hmean_linT]
      have hpt :
          (fun V : GaugeConfig N M =>
            (Oxy V - (x * weightedExpectation wk A + y * weightedExpectation wk B)) *
            (Oxy (timeShiftConfig s_c V) -
              (x * weightedExpectation wk AT + y * weightedExpectation wk BT))) =
          fun V =>
            ((x ^ 2) * (cA V * cAT V) + (x * y) * (cA V * cBT V)) +
            ((x * y) * (cB V * cAT V) + (y ^ 2) * (cB V * cBT V)) := by
        funext V
        dsimp only [Oxy, AT, BT, cA, cB, cAT, cBT]
        ring
      rw [hpt,
        weightedExpectation_add_m50 hwk_cont
          (fun V => (x ^ 2) * (cA V * cAT V) + (x * y) * (cA V * cBT V))
          (fun V => (x * y) * (cB V * cAT V) + (y ^ 2) * (cB V * cBT V))
          ((continuous_const.mul (hcA.mul hcAT)).add (continuous_const.mul (hcA.mul hcBT)))
          ((continuous_const.mul (hcB.mul hcAT)).add (continuous_const.mul (hcB.mul hcBT))),
        weightedExpectation_add_m50 hwk_cont
          (fun V => (x ^ 2) * (cA V * cAT V)) (fun V => (x * y) * (cA V * cBT V))
          (continuous_const.mul (hcA.mul hcAT)) (continuous_const.mul (hcA.mul hcBT)),
        weightedExpectation_add_m50 hwk_cont
          (fun V => (x * y) * (cB V * cAT V)) (fun V => (y ^ 2) * (cB V * cBT V))
          (continuous_const.mul (hcB.mul hcAT)) (continuous_const.mul (hcB.mul hcBT)),
        weightedExpectation_const_mul_m50, weightedExpectation_const_mul_m50,
        weightedExpectation_const_mul_m50, weightedExpectation_const_mul_m50]
      dsimp only [cA, cB, cAT, cBT]
      ring
    dsimp only [s_c, AT, BT] at hexp_cov
    change 0 ≤ weightedCovariance wk Oxy (fun V => Oxy (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) at hnn
    rw [hexp_cov, ← hCA, ← hCB, ← hsymm] at hnn
    linarith
  rcases quad_form_discriminant_le_m50 hquad with ⟨hpos_bd, hneg_bd, hsq_bd⟩
  have habs_bd :
      2 * |weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))| ≤
        weightedConnectedCorrelator wk A τ + weightedConnectedCorrelator wk B τ := by
    rcases le_or_gt 0
      (weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))) with hge | hlt
    · rwa [abs_of_nonneg hge]
    · rw [abs_of_neg hlt]; linarith
  exact ⟨hsymm, habs_bd, hsq_bd⟩

private theorem plaquetteHolonomy_eq_of_four_links_m50
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (U₁ : GaugeConfig N L₁) (U₂ : GaugeConfig N L₂)
    (p₁ : Plaquette4D L₁) (p₂ : Plaquette4D L₂)
    (h1 : U₁ (p₁.1.1, p₁.1.2.1) = U₂ (p₂.1.1, p₂.1.2.1))
    (h2 : U₁ (shiftSite p₁.1.1 p₁.1.2.1, p₁.1.2.2) = U₂ (shiftSite p₂.1.1 p₂.1.2.1, p₂.1.2.2))
    (h3 : U₁ (shiftSite p₁.1.1 p₁.1.2.2, p₁.1.2.1) = U₂ (shiftSite p₂.1.1 p₂.1.2.2, p₂.1.2.1))
    (h4 : U₁ (p₁.1.1, p₁.1.2.2) = U₂ (p₂.1.1, p₂.1.2.2)) :
    plaquetteHolonomy U₁ p₁ = plaquetteHolonomy U₂ p₂ := by
  unfold plaquetteHolonomy
  rw [h1, h2, h3, h4]

private theorem zeroSlicePlanarSpatialClover_congr_of_pull_m50
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (F : GaugeConfig N L₂ → GaugeConfig N L₁)
    (q₁ q₂ : { p : Fin 3 × Fin 3 // p.1 < p.2 })
    (x₁ : Site4D L₁) (x₂ : Site4D L₂) (V : GaugeConfig N L₂)
    (h : ∀ b : Bool × Bool,
      let p₁ := zeroSliceCloverPlaquette x₁ (q₁, b.1, b.2)
      let p₂ := zeroSliceCloverPlaquette x₂ (q₂, b.1, b.2)
      F V (p₁.1.1, p₁.1.2.1) = V (p₂.1.1, p₂.1.2.1) ∧
      F V (shiftSite p₁.1.1 p₁.1.2.1, p₁.1.2.2) = V (shiftSite p₂.1.1 p₂.1.2.1, p₂.1.2.2) ∧
      F V (shiftSite p₁.1.1 p₁.1.2.2, p₁.1.2.1) = V (shiftSite p₂.1.1 p₂.1.2.2, p₂.1.2.1) ∧
      F V (p₁.1.1, p₁.1.2.2) = V (p₂.1.1, p₂.1.2.2)) :
    zeroSlicePlanarSpatialClover q₁ x₁ (F V) = zeroSlicePlanarSpatialClover q₂ x₂ V := by
  unfold zeroSlicePlanarSpatialClover
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases h b with ⟨h1, h2, h3, h4⟩
  exact congrArg (fun M_mat : SUN N => M_mat.1.trace.re)
    (plaquetteHolonomy_eq_of_four_links_m50 (F V) V _ _ h1 h2 h3 h4)

private theorem zeroSlicePlanarSpatialClover_basic_m50
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (q : { p : Fin 3 × Fin 3 // p.1 < p.2 }) (x : Site4D L) :
    Continuous (zeroSlicePlanarSpatialClover (N := N) q x) ∧
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      zeroSlicePlanarSpatialClover q x (gaugeTransform γ U) =
        zeroSlicePlanarSpatialClover q x U) ∧
    IsZeroSliceSpatialObservable (zeroSlicePlanarSpatialClover (N := N) q x) ∧
    (∀ U : GaugeConfig N L,
      zeroSlicePlanarSpatialClover q x (chargeConjConfig U) =
        zeroSlicePlanarSpatialClover q x U) ∧
    (∀ U : GaugeConfig N L, |zeroSlicePlanarSpatialClover q x U| ≤ 1) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold zeroSlicePlanarSpatialClover
    refine (continuous_finsetSum _ fun b _ => ?_).div_const _
    exact Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)
  · intro γ U
    unfold zeroSlicePlanarSpatialClover
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [trace_plaquetteHolonomy_gaugeTransform]
  · intro U₁ U₂ heq
    unfold zeroSlicePlanarSpatialClover
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb_base0 :
        (zeroSliceCloverPlaquette x (q, b.1, b.2)).1.1 0 = 0 := by
      unfold zeroSliceCloverPlaquette unshiftSiteIf
      dsimp only
      cases b.1 <;> cases b.2 <;>
        simp [Function.update_of_ne (Fin.succ_ne_zero _).symm]
    let p := zeroSliceCloverPlaquette x (q, b.1, b.2)
    have hp1 : p.1.2.1 = q.1.1.succ := rfl
    have hp2 : p.1.2.2 = q.1.2.succ := rfl
    have hsh1_0 : (shiftSite p.1.1 p.1.2.1) 0 = 0 := by
      rw [hp1]
      unfold shiftSite
      rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, hb_base0]
    have hsh2_0 : (shiftSite p.1.1 p.1.2.2) 0 = 0 := by
      rw [hp2]
      unfold shiftSite
      rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, hb_base0]
    have hl1 : U₁ (p.1.1, p.1.2.1) = U₂ (p.1.1, p.1.2.1) :=
      heq (p.1.1, p.1.2.1) (by rw [hp1]; exact Fin.succ_ne_zero _) hb_base0
    have hl2 : U₁ (shiftSite p.1.1 p.1.2.1, p.1.2.2) = U₂ (shiftSite p.1.1 p.1.2.1, p.1.2.2) :=
      heq (shiftSite p.1.1 p.1.2.1, p.1.2.2) (by rw [hp2]; exact Fin.succ_ne_zero _) hsh1_0
    have hl3 : U₁ (shiftSite p.1.1 p.1.2.2, p.1.2.1) = U₂ (shiftSite p.1.1 p.1.2.2, p.1.2.1) :=
      heq (shiftSite p.1.1 p.1.2.2, p.1.2.1) (by rw [hp1]; exact Fin.succ_ne_zero _) hsh2_0
    have hl4 : U₁ (p.1.1, p.1.2.2) = U₂ (p.1.1, p.1.2.2) :=
      heq (p.1.1, p.1.2.2) (by rw [hp2]; exact Fin.succ_ne_zero _) hb_base0
    have hhol := plaquetteHolonomy_eq_of_four_links_m50 U₁ U₂ p p hl1 hl2 hl3 hl4
    change (plaquetteHolonomy U₁ p).1.trace.re = (plaquetteHolonomy U₂ p).1.trace.re
    rw [hhol]
  · intro U
    unfold zeroSlicePlanarSpatialClover
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    let p := zeroSliceCloverPlaquette x (q, b.1, b.2)
    have hcc :
        (plaquetteHolonomy (chargeConjConfig U) p).1 =
          matrixEntryConj (plaquetteHolonomy U p).1 := by
      unfold plaquetteHolonomy chargeConjConfig
      rw [← map_inv (sunChargeConj N), ← map_inv (sunChargeConj N),
        ← map_mul (sunChargeConj N), ← map_mul (sunChargeConj N), ← map_mul (sunChargeConj N)]
      rfl
    change (plaquetteHolonomy (chargeConjConfig U) p).1.trace.re =
      (plaquetteHolonomy U p).1.trace.re
    rw [hcc]
    unfold matrixEntryConj Matrix.trace
    simp only [Matrix.diag_apply]
    have hre : ∀ i : Fin N,
        (starRingEnd ℂ ((plaquetteHolonomy U p).1 i i)).re = ((plaquetteHolonomy U p).1 i i).re :=
      fun _ => Complex.conj_re _
    change (∑ i : Fin N, starRingEnd ℂ ((plaquetteHolonomy U p).1 i i)).re =
      (∑ i : Fin N, (plaquetteHolonomy U p).1 i i).re
    simp [Complex.re_sum, hre]
  · intro U
    unfold zeroSlicePlanarSpatialClover
    rw [abs_div, abs_of_pos h4N_pos, div_le_one h4N_pos]
    calc |∑ b : Bool × Bool,
            (plaquetteHolonomy U (zeroSliceCloverPlaquette x (q, b.1, b.2))).1.trace.re|
        ≤ ∑ b : Bool × Bool,
            |(plaquetteHolonomy U (zeroSliceCloverPlaquette x (q, b.1, b.2))).1.trace.re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Bool × Bool, (N : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact abs_re_trace_le_dim_of_mem_unitaryGroup
            ((Matrix.mem_specialUnitaryGroup_iff.mp
              (plaquetteHolonomy U (zeroSliceCloverPlaquette x (q, b.1, b.2))).2).1)
      _ = 4 * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            nsmul_eq_mul]
          norm_num

private theorem zeroSliceOctahedral_eq_avg_planarSpatialClover_m50
    {N : ℕ} {L : Fin 4 → ℕ} (x : Site4D L) (U : GaugeConfig N L) :
    zeroSliceOctahedralScalarPlaquette x U =
      (1 / 3 : ℝ) *
        ∑ q : { p : Fin 3 × Fin 3 // p.1 < p.2 },
          zeroSlicePlanarSpatialClover q x U := by
  unfold zeroSliceOctahedralScalarPlaquette zeroSlicePlanarSpatialClover
  rw [← Finset.sum_div]
  have hsum :
      (∑ c : CloverIdx,
        (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) =
      ∑ q : { p : Fin 3 × Fin 3 // p.1 < p.2 },
        ∑ b : Bool × Bool,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x (q, b.1, b.2))).1.trace.re := by
    rw [Fintype.sum_prod_type]
  rw [hsum]
  ring

private theorem zeroSliceOctahedral_eq_three_planes_m50
    {N : ℕ} {L : Fin 4 → ℕ} (x : Site4D L) (U : GaugeConfig N L) :
    let q12 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 1), by decide⟩
    let q13 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 2), by decide⟩
    let q23 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(1, 2), by decide⟩
    zeroSliceOctahedralScalarPlaquette x U =
      (1 / 3 : ℝ) *
        (zeroSlicePlanarSpatialClover q12 x U +
          zeroSlicePlanarSpatialClover q13 x U +
          zeroSlicePlanarSpatialClover q23 x U) := by
  intro q12 q13 q23
  rw [zeroSliceOctahedral_eq_avg_planarSpatialClover_m50 x U]
  congr 1
  have huniv :
      (Finset.univ : Finset { p : Fin 3 × Fin 3 // p.1 < p.2 }) = {q12, q13, q23} := by
    ext ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    dsimp only [q12, q13, q23]
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
    have hij_val : i < j := hij
    omega
  have hne12_13 : q12 ≠ q13 := by decide
  have hne12_23 : q12 ≠ q23 := by decide
  have hne13_23 : q13 ≠ q23 := by decide
  rw [huniv,
    Finset.sum_insert (by simp [hne12_13, hne12_23]),
    Finset.sum_insert (by simp [hne13_23]),
    Finset.sum_singleton, add_assoc]

private theorem avg3_correlator_le_of_equal_correlators_m50
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ0 : 0 ≤ β)
    {P₁ P₂ P₃ : GaugeConfig N M → ℝ}
    (hP₁_zs : IsZeroSliceSpatialObservable P₁)
    (hP₂_zs : IsZeroSliceSpatialObservable P₂)
    (hP₃_zs : IsZeroSliceSpatialObservable P₃)
    (hP₁_g : ∀ γ V, P₁ (gaugeTransform γ V) = P₁ V)
    (hP₂_g : ∀ γ V, P₂ (gaugeTransform γ V) = P₂ V)
    (hP₃_g : ∀ γ V, P₃ (gaugeTransform γ V) = P₃ V)
    (hP₁_c : Continuous P₁) (hP₂_c : Continuous P₂) (hP₃_c : Continuous P₃)
    {τ : ℕ}
    (h13 : weightedConnectedCorrelator
      (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) P₁ τ =
      weightedConnectedCorrelator
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) P₃ τ)
    (h23 : weightedConnectedCorrelator
      (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) P₂ τ =
      weightedConnectedCorrelator
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) P₃ τ) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    weightedConnectedCorrelator wk (fun V => (1 / 3 : ℝ) * (P₁ V + P₂ V + P₃ V)) τ ≤
      weightedConnectedCorrelator wk P₃ τ := by
  intro wk
  let Lk := rgScaleLattice k M
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
    continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U :=
    boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hwk_cont : Continuous wk :=
    ((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g).1
  have h12_psd := coarseOS_allLag_bilinear_psd_m50 k heven_M0 hM₀ hβ0
    hP₁_zs hP₂_zs hP₁_g hP₂_g hP₁_c hP₂_c τ
  have h13_psd := coarseOS_allLag_bilinear_psd_m50 k heven_M0 hM₀ hβ0
    hP₁_zs hP₃_zs hP₁_g hP₃_g hP₁_c hP₃_c τ
  have h23_psd := coarseOS_allLag_bilinear_psd_m50 k heven_M0 hM₀ hβ0
    hP₂_zs hP₃_zs hP₂_g hP₃_g hP₂_c hP₃_c τ
  let O_avg : GaugeConfig N M → ℝ := fun V => (1 / 3 : ℝ) * (P₁ V + P₂ V + P₃ V)
  have hO_cont : Continuous O_avg :=
    continuous_const.mul ((hP₁_c.add hP₂_c).add hP₃_c)
  rw [weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hO_cont τ]
  have hC1 := weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hP₁_c τ
  have hC2 := weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hP₂_c τ
  have hC3 := weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hP₃_c τ
  set s_c : ZMod (M 0) := ((τ : ℕ) : ZMod (M 0))
  let P₁T : GaugeConfig N M → ℝ := fun V => P₁ (timeShiftConfig s_c V)
  let P₂T : GaugeConfig N M → ℝ := fun V => P₂ (timeShiftConfig s_c V)
  let P₃T : GaugeConfig N M → ℝ := fun V => P₃ (timeShiftConfig s_c V)
  have hP₁T_c : Continuous P₁T := hP₁_c.comp (continuous_timeShiftConfig _)
  have hP₂T_c : Continuous P₂T := hP₂_c.comp (continuous_timeShiftConfig _)
  have hP₃T_c : Continuous P₃T := hP₃_c.comp (continuous_timeShiftConfig _)
  have hμ_avg :
      weightedExpectation wk O_avg =
        (1 / 3 : ℝ) *
          (weightedExpectation wk P₁ + weightedExpectation wk P₂ + weightedExpectation wk P₃) := by
    dsimp only [O_avg]
    rw [weightedExpectation_const_mul_m50,
      weightedExpectation_add_m50 hwk_cont (fun V => P₁ V + P₂ V) P₃ (hP₁_c.add hP₂_c) hP₃_c,
      weightedExpectation_add_m50 hwk_cont P₁ P₂ hP₁_c hP₂_c]
  have hμ_avgT :
      weightedExpectation wk (fun V => O_avg (timeShiftConfig s_c V)) =
        (1 / 3 : ℝ) *
          (weightedExpectation wk P₁T + weightedExpectation wk P₂T +
            weightedExpectation wk P₃T) := by
    change weightedExpectation wk (fun V => (1 / 3 : ℝ) * (P₁T V + P₂T V + P₃T V)) = _
    rw [weightedExpectation_const_mul_m50,
      weightedExpectation_add_m50 hwk_cont (fun V => P₁T V + P₂T V) P₃T
        (hP₁T_c.add hP₂T_c) hP₃T_c,
      weightedExpectation_add_m50 hwk_cont P₁T P₂T hP₁T_c hP₂T_c]
  let d₁ : GaugeConfig N M → ℝ := fun V => P₁ V - weightedExpectation wk P₁
  let d₂ : GaugeConfig N M → ℝ := fun V => P₂ V - weightedExpectation wk P₂
  let d₃ : GaugeConfig N M → ℝ := fun V => P₃ V - weightedExpectation wk P₃
  let d₁T : GaugeConfig N M → ℝ := fun V => P₁T V - weightedExpectation wk P₁T
  let d₂T : GaugeConfig N M → ℝ := fun V => P₂T V - weightedExpectation wk P₂T
  let d₃T : GaugeConfig N M → ℝ := fun V => P₃T V - weightedExpectation wk P₃T
  have hd₁ : Continuous d₁ := hP₁_c.sub continuous_const
  have hd₂ : Continuous d₂ := hP₂_c.sub continuous_const
  have hd₃ : Continuous d₃ := hP₃_c.sub continuous_const
  have hd₁T : Continuous d₁T := hP₁T_c.sub continuous_const
  have hd₂T : Continuous d₂T := hP₂T_c.sub continuous_const
  have hd₃T : Continuous d₃T := hP₃T_c.sub continuous_const
  unfold weightedCovariance
  rw [hμ_avg, hμ_avgT]
  let tDiag : GaugeConfig N M → ℝ := fun V => (d₁ V * d₁T V + d₂ V * d₂T V) + d₃ V * d₃T V
  let tCross : GaugeConfig N M → ℝ :=
    fun V => ((d₁ V * d₂T V + d₂ V * d₁T V) + (d₁ V * d₃T V + d₃ V * d₁T V)) +
      (d₂ V * d₃T V + d₃ V * d₂T V)
  have htDiag_c : Continuous tDiag :=
    ((hd₁.mul hd₁T).add (hd₂.mul hd₂T)).add (hd₃.mul hd₃T)
  have htCross_c : Continuous tCross :=
    (((hd₁.mul hd₂T).add (hd₂.mul hd₁T)).add ((hd₁.mul hd₃T).add (hd₃.mul hd₁T))).add
      ((hd₂.mul hd₃T).add (hd₃.mul hd₂T))
  have hpt :
      (fun V : GaugeConfig N M =>
        (O_avg V -
          (1 / 3 : ℝ) *
            (weightedExpectation wk P₁ + weightedExpectation wk P₂ + weightedExpectation wk P₃)) *
        (O_avg (timeShiftConfig s_c V) -
          (1 / 3 : ℝ) *
            (weightedExpectation wk P₁T + weightedExpectation wk P₂T +
              weightedExpectation wk P₃T))) =
      fun V => (1 / 9 : ℝ) * (tDiag V + tCross V) := by
    funext V
    dsimp only [O_avg, P₁T, P₂T, P₃T, d₁, d₂, d₃, d₁T, d₂T, d₃T, tDiag, tCross]
    ring
  change weightedExpectation wk
      (fun V =>
        (O_avg V -
          (1 / 3 : ℝ) *
            (weightedExpectation wk P₁ + weightedExpectation wk P₂ + weightedExpectation wk P₃)) *
        (O_avg (timeShiftConfig s_c V) -
          (1 / 3 : ℝ) *
            (weightedExpectation wk P₁T + weightedExpectation wk P₂T +
              weightedExpectation wk P₃T))) ≤ _
  rw [hpt, weightedExpectation_const_mul_m50,
    weightedExpectation_add_m50 hwk_cont tDiag tCross htDiag_c htCross_c]
  have hE_diag :
      weightedExpectation wk tDiag =
        (weightedCovariance wk P₁ P₁T + weightedCovariance wk P₂ P₂T) +
          weightedCovariance wk P₃ P₃T := by
    dsimp only [tDiag]
    rw [weightedExpectation_add_m50 hwk_cont
        (fun V => d₁ V * d₁T V + d₂ V * d₂T V) (fun V => d₃ V * d₃T V)
        ((hd₁.mul hd₁T).add (hd₂.mul hd₂T)) (hd₃.mul hd₃T),
      weightedExpectation_add_m50 hwk_cont
        (fun V => d₁ V * d₁T V) (fun V => d₂ V * d₂T V)
        (hd₁.mul hd₁T) (hd₂.mul hd₂T)]
    rfl
  have hE_cross :
      weightedExpectation wk tCross =
        ((weightedCovariance wk P₁ P₂T + weightedCovariance wk P₂ P₁T) +
          (weightedCovariance wk P₁ P₃T + weightedCovariance wk P₃ P₁T)) +
          (weightedCovariance wk P₂ P₃T + weightedCovariance wk P₃ P₂T) := by
    dsimp only [tCross]
    rw [weightedExpectation_add_m50 hwk_cont
        (fun V => (d₁ V * d₂T V + d₂ V * d₁T V) + (d₁ V * d₃T V + d₃ V * d₁T V))
        (fun V => d₂ V * d₃T V + d₃ V * d₂T V)
        (((hd₁.mul hd₂T).add (hd₂.mul hd₁T)).add ((hd₁.mul hd₃T).add (hd₃.mul hd₁T)))
        ((hd₂.mul hd₃T).add (hd₃.mul hd₂T)),
      weightedExpectation_add_m50 hwk_cont
        (fun V => d₁ V * d₂T V + d₂ V * d₁T V)
        (fun V => d₁ V * d₃T V + d₃ V * d₁T V)
        ((hd₁.mul hd₂T).add (hd₂.mul hd₁T))
        ((hd₁.mul hd₃T).add (hd₃.mul hd₁T)),
      weightedExpectation_add_m50 hwk_cont
        (fun V => d₁ V * d₂T V) (fun V => d₂ V * d₁T V)
        (hd₁.mul hd₂T) (hd₂.mul hd₁T),
      weightedExpectation_add_m50 hwk_cont
        (fun V => d₁ V * d₃T V) (fun V => d₃ V * d₁T V)
        (hd₁.mul hd₃T) (hd₃.mul hd₁T),
      weightedExpectation_add_m50 hwk_cont
        (fun V => d₂ V * d₃T V) (fun V => d₃ V * d₂T V)
        (hd₂.mul hd₃T) (hd₃.mul hd₂T)]
    rfl
  rw [hE_diag, hE_cross]
  dsimp only [s_c, P₁T, P₂T, P₃T] at *
  rw [← hC1, ← hC2, ← hC3, ← h12_psd.1, ← h13_psd.1, ← h23_psd.1]
  have hb12 :
      2 * weightedCovariance wk P₁ (fun V => P₂ (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ≤
        weightedConnectedCorrelator wk P₁ τ + weightedConnectedCorrelator wk P₂ τ :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) h12_psd.2.1
  have hb13 :
      2 * weightedCovariance wk P₁ (fun V => P₃ (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ≤
        weightedConnectedCorrelator wk P₁ τ + weightedConnectedCorrelator wk P₃ τ :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) h13_psd.2.1
  have hb23 :
      2 * weightedCovariance wk P₂ (fun V => P₃ (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ≤
        weightedConnectedCorrelator wk P₂ τ + weightedConnectedCorrelator wk P₃ τ :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) h23_psd.2.1
  linarith

private theorem zeroSlicePlanarSpatialClover_zero_pullSpatialPerm_symmTorus_m50
    {N m : ℕ}
    (q : { p : Fin 3 × Fin 3 // p.1 < p.2 })
    (π : Equiv.Perm (Fin 3))
    (hlt : π q.1.1 < π q.1.2)
    (V : GaugeConfig N (fun _ => m)) :
    zeroSlicePlanarSpatialClover q (0 : Site4D (fun _ => m))
        (pullPermute N (fun _ => m) (spatialAxisPerm π) V) =
      zeroSlicePlanarSpatialClover (permOrientedAxes π q) (0 : Site4D (fun _ => m)) V := by
  have hsite_zero :
      permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) (0 : Site4D (fun _ => m)) =
        (0 : Site4D (fun _ => m)) := by
    ext α; rfl
  have hsite_upd0 : ∀ y : Site4D (fun _ => m),
      permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) (Function.update y 0 0) =
        Function.update (permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) y) 0 0 := by
    intro y
    ext α
    unfold permuteSiteEquiv
    change (Function.update y 0 0) ((spatialAxisPerm π).symm α) =
      Function.update (fun β => y ((spatialAxisPerm π).symm β)) 0 0 α
    refine Fin.cases ?_ (fun i => ?_) α
    · change (Function.update y 0 0) 0 =
        Function.update (fun β => y ((spatialAxisPerm π).symm β)) 0 0 0
      simp
    · change (Function.update y 0 0) (π.symm i).succ =
        Function.update (fun β => y ((spatialAxisPerm π).symm β)) 0 0 i.succ
      rw [Function.update_of_ne (Fin.succ_ne_zero _), Function.update_of_ne (Fin.succ_ne_zero i)]
      rfl
  have hsite_unshift : ∀ (y : Site4D (fun _ => m)) (i : Fin 3) (b : Bool),
      permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) (unshiftSiteIf y i.succ b) =
        unshiftSiteIf (permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) y) (π i).succ b := by
    intro y i b
    cases b with
    | false => rfl
    | true =>
        ext α
        unfold permuteSiteEquiv unshiftSiteIf
        simp only [↓reduceIte]
        change (Function.update y i.succ (y i.succ - 1)) ((spatialAxisPerm π).symm α) =
          Function.update (fun β => y ((spatialAxisPerm π).symm β)) (π i).succ
            (y ((spatialAxisPerm π).symm (π i).succ) - 1) α
        refine Fin.cases ?_ (fun j => ?_) α
        · change (Function.update y i.succ (y i.succ - 1)) 0 =
            Function.update (fun β => y ((spatialAxisPerm π).symm β)) (π i).succ
              (y ((spatialAxisPerm π).symm (π i).succ) - 1) 0
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,
            Function.update_of_ne (Fin.succ_ne_zero (π i)).symm]
          rfl
        · change (Function.update y i.succ (y i.succ - 1)) (π.symm j).succ =
            Function.update (fun β => y ((spatialAxisPerm π).symm β)) (π i).succ
              (y (π.symm (π i)).succ - 1) j.succ
          rw [π.symm_apply_apply]
          by_cases hji : j = π i
          · subst hji
            rw [π.symm_apply_apply, Function.update_self, Function.update_self]
          · have hsym_ne : π.symm j ≠ i := fun hc => hji (by rw [← hc, π.apply_symm_apply])
            rw [Function.update_of_ne (Fin.succ_inj.not.mpr hsym_ne),
              Function.update_of_ne (Fin.succ_inj.not.mpr hji)]
            rfl
  have hsite_shift : ∀ (y : Site4D (fun _ => m)) (i : Fin 3),
      permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) (shiftSite y i.succ) =
        shiftSite (permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) y) (π i).succ := by
    intro y i
    ext α
    unfold permuteSiteEquiv shiftSite
    change (Function.update y i.succ (y i.succ + 1)) ((spatialAxisPerm π).symm α) =
      Function.update (fun β => y ((spatialAxisPerm π).symm β)) (π i).succ
        (y ((spatialAxisPerm π).symm (π i).succ) + 1) α
    refine Fin.cases ?_ (fun j => ?_) α
    · change (Function.update y i.succ (y i.succ + 1)) 0 =
        Function.update (fun β => y ((spatialAxisPerm π).symm β)) (π i).succ
          (y ((spatialAxisPerm π).symm (π i).succ) + 1) 0
      rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero (π i)).symm]
      rfl
    · change (Function.update y i.succ (y i.succ + 1)) (π.symm j).succ =
        Function.update (fun β => y ((spatialAxisPerm π).symm β)) (π i).succ
          (y (π.symm (π i)).succ + 1) j.succ
      rw [π.symm_apply_apply]
      by_cases hji : j = π i
      · subst hji
        rw [π.symm_apply_apply, Function.update_self, Function.update_self]
      · have hsym_ne : π.symm j ≠ i := fun hc => hji (by rw [← hc, π.apply_symm_apply])
        rw [Function.update_of_ne (Fin.succ_inj.not.mpr hsym_ne),
          Function.update_of_ne (Fin.succ_inj.not.mpr hji)]
        rfl
  have h1 : ((permOrientedAxes π q).1.1).succ = (π q.1.1).succ :=
    congrArg Fin.succ (min_eq_left (le_of_lt hlt))
  have h2 : ((permOrientedAxes π q).1.2).succ = (π q.1.2).succ :=
    congrArg Fin.succ (max_eq_right (le_of_lt hlt))
  refine zeroSlicePlanarSpatialClover_congr_of_pull_m50
    (fun W : GaugeConfig N (fun _ => m) => pullPermute N (fun _ => m) (spatialAxisPerm π) W)
    q (permOrientedAxes π q) (0 : Site4D (fun _ => m)) (0 : Site4D (fun _ => m)) V fun b => ?_
  intro p₁ p₂
  have hbase : permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) p₁.1.1 = p₂.1.1 := by
    dsimp only [p₁, p₂, zeroSliceCloverPlaquette]
    rw [hsite_unshift, hsite_unshift, hsite_upd0, hsite_zero, h1, h2]
  have hdir1 : spatialAxisPerm π p₁.1.2.1 = p₂.1.2.1 := h1.symm
  have hdir2 : spatialAxisPerm π p₁.1.2.2 = p₂.1.2.2 := h2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pullPermute_apply, hbase, hdir1]
  · rw [pullPermute_apply, hdir2]
    change V (permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) (shiftSite p₁.1.1 q.1.1.succ),
      p₂.1.2.2) = _
    rw [hsite_shift, hbase, ← h1]
    rfl
  · rw [pullPermute_apply, hdir1]
    change V (permuteSiteEquiv (spatialAxisPerm π) (fun _ => m) (shiftSite p₁.1.1 q.1.2.succ),
      p₂.1.2.1) = _
    rw [hsite_shift, hbase, ← h2]
    rfl
  · rw [pullPermute_apply, hbase, hdir2]

private theorem zeroSlicePlanarSpatialClover_zero_spIsoPullPerm_m50
    {N L₀ L_s : ℕ}
    (q : { p : Fin 3 × Fin 3 // p.1 < p.2 })
    (π : Equiv.Perm (Fin 3))
    (hlt : π q.1.1 < π q.1.2)
    (V : GaugeConfig N (spIsoTorus L₀ L_s)) :
    zeroSlicePlanarSpatialClover q (0 : Site4D (spIsoTorus L₀ L_s)) (spIsoPullPerm N π V) =
      zeroSlicePlanarSpatialClover (permOrientedAxes π q)
        (0 : Site4D (spIsoTorus L₀ L_s)) V := by
  let M := spIsoTorus L₀ L_s
  have hsite_zero : spIsoPermSite π (0 : Site4D M) = 0 := by
    ext α
    refine Fin.cases rfl (fun i => ?_) α
    rw [spIsoPermSite_succ]
    rfl
  have hsite_upd0 : ∀ y : Site4D M,
      spIsoPermSite π (Function.update y 0 0) = Function.update (spIsoPermSite π y) 0 0 := by
    intro y
    ext α
    refine Fin.cases ?_ (fun i => ?_) α
    · simp
    · rw [spIsoPermSite_succ, Function.update_of_ne (Fin.succ_ne_zero _),
        Function.update_of_ne (Fin.succ_ne_zero i), spIsoPermSite_succ]
  have hsite_unshift : ∀ (y : Site4D M) (i : Fin 3) (b : Bool),
      spIsoPermSite π (unshiftSiteIf y i.succ b) =
        unshiftSiteIf (spIsoPermSite π y) (π i).succ b := by
    intro y i b
    cases b with
    | false => rfl
    | true =>
        ext α
        refine Fin.cases ?_ (fun j => ?_) α
        · simp [unshiftSiteIf, Function.update_of_ne (Fin.succ_ne_zero _).symm]
        · simp only [unshiftSiteIf, ↓reduceIte]
          by_cases hji : j = π i
          · subst hji
            rw [spIsoPermSite_succ, π.symm_apply_apply, Function.update_self,
              Function.update_self, spIsoPermSite_succ, π.symm_apply_apply]
          · have hsym_ne : π.symm j ≠ i := fun hc => hji (by rw [← hc, π.apply_symm_apply])
            rw [spIsoPermSite_succ,
              Function.update_of_ne (Fin.succ_inj.not.mpr hsym_ne),
              Function.update_of_ne (Fin.succ_inj.not.mpr hji),
              spIsoPermSite_succ]
  have hsite_shift : ∀ (y : Site4D M) (i : Fin 3),
      spIsoPermSite π (shiftSite y i.succ) =
        shiftSite (spIsoPermSite π y) (π i).succ := by
    intro y i
    ext α
    refine Fin.cases ?_ (fun j => ?_) α
    · simp [shiftSite, Function.update_of_ne (Fin.succ_ne_zero _).symm]
    · unfold shiftSite
      by_cases hji : j = π i
      · subst hji
        rw [spIsoPermSite_succ, π.symm_apply_apply, Function.update_self,
          Function.update_self, spIsoPermSite_succ, π.symm_apply_apply]
      · have hsym_ne : π.symm j ≠ i := fun hc => hji (by rw [← hc, π.apply_symm_apply])
        rw [spIsoPermSite_succ,
          Function.update_of_ne (Fin.succ_inj.not.mpr hsym_ne),
          Function.update_of_ne (Fin.succ_inj.not.mpr hji),
          spIsoPermSite_succ]
  have h1 : ((permOrientedAxes π q).1.1).succ = (π q.1.1).succ :=
    congrArg Fin.succ (min_eq_left (le_of_lt hlt))
  have h2 : ((permOrientedAxes π q).1.2).succ = (π q.1.2).succ :=
    congrArg Fin.succ (max_eq_right (le_of_lt hlt))
  unfold zeroSlicePlanarSpatialClover
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  let p₁ := zeroSliceCloverPlaquette (0 : Site4D M) (q, b.1, b.2)
  let p₂ := zeroSliceCloverPlaquette (0 : Site4D M) (permOrientedAxes π q, b.1, b.2)
  have hbase : spIsoPermSite π p₁.1.1 = p₂.1.1 := by
    dsimp only [p₁, p₂, zeroSliceCloverPlaquette]
    rw [hsite_unshift, hsite_unshift, hsite_upd0, hsite_zero, h1, h2]
  have hdir1 : spatialAxisPerm π p₁.1.2.1 = p₂.1.2.1 := h1.symm
  have hdir2 : spatialAxisPerm π p₁.1.2.2 = p₂.1.2.2 := h2.symm
  have hl1 : spIsoPullPerm N π V (p₁.1.1, p₁.1.2.1) = V (p₂.1.1, p₂.1.2.1) := by
    unfold spIsoPullPerm; dsimp only; rw [hbase, hdir1]
  have hl2 :
      spIsoPullPerm N π V (shiftSite p₁.1.1 p₁.1.2.1, p₁.1.2.2) =
        V (shiftSite p₂.1.1 p₂.1.2.1, p₂.1.2.2) := by
    unfold spIsoPullPerm; dsimp only
    rw [hdir2]
    change V (spIsoPermSite π (shiftSite p₁.1.1 q.1.1.succ), p₂.1.2.2) = _
    rw [hsite_shift, hbase, ← h1]
    rfl
  have hl3 :
      spIsoPullPerm N π V (shiftSite p₁.1.1 p₁.1.2.2, p₁.1.2.1) =
        V (shiftSite p₂.1.1 p₂.1.2.2, p₂.1.2.1) := by
    unfold spIsoPullPerm; dsimp only
    rw [hdir1]
    change V (spIsoPermSite π (shiftSite p₁.1.1 q.1.2.succ), p₂.1.2.1) = _
    rw [hsite_shift, hbase, ← h2]
    rfl
  have hl4 : spIsoPullPerm N π V (p₁.1.1, p₁.1.2.2) = V (p₂.1.1, p₂.1.2.2) := by
    unfold spIsoPullPerm; dsimp only; rw [hbase, hdir2]
  have hhol := plaquetteHolonomy_eq_of_four_links_m50
    (spIsoPullPerm N π V) V p₁ p₂ hl1 hl2 hl3 hl4
  change (plaquetteHolonomy (spIsoPullPerm N π V) p₁).1.trace.re =
    (plaquetteHolonomy V p₂).1.trace.re
  rw [hhol]

private theorem octahedral_correlator_le_q23_planar_on_spIso_m50
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {M₀ L_s : ℕ} [NeZero (2 * M₀)] [NeZero L_s]
    (hM₀ : 2 ≤ M₀) {β : ℝ} (hβ0 : 0 ≤ β) (τ : ℕ) :
    let M := spIsoTorus (2 * M₀) L_s
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let q23 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(1, 2), by decide⟩
    weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (0 : Site4D M)) τ ≤
      weightedConnectedCorrelator wk (zeroSlicePlanarSpatialClover q23 (0 : Site4D M)) τ := by
  intro M wk q23
  let q12 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 1), by decide⟩
  let q13 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 2), by decide⟩
  have hperm_corr :
      ∀ (q : { p : Fin 3 × Fin 3 // p.1 < p.2 })
        (π : Equiv.Perm (Fin 3)) (hlt : π q.1.1 < π q.1.2)
        (hq_eq : permOrientedAxes π q = q23),
        weightedConnectedCorrelator wk (zeroSlicePlanarSpatialClover q (0 : Site4D M)) τ =
          weightedConnectedCorrelator wk (zeroSlicePlanarSpatialClover q23 (0 : Site4D M)) τ := by
    intro q π hlt hq_eq
    let sEquiv : Site4D M ≃ Site4D M :=
      { toFun := spIsoPermSite π
        invFun := spIsoPermSite π.symm
        left_inv := fun x => by
          ext α
          refine Fin.cases rfl (fun i => ?_) α
          rw [spIsoPermSite_succ, spIsoPermSite_succ, Equiv.symm_symm, π.symm_apply_apply]
        right_inv := fun x => by
          ext α
          refine Fin.cases rfl (fun i => ?_) α
          rw [spIsoPermSite_succ, spIsoPermSite_succ, Equiv.symm_symm, π.apply_symm_apply] }
    let lEquiv : Link4D M ≃ Link4D M := Equiv.prodCongr sEquiv (spatialAxisPerm π)
    let ePerm : GaugeConfig N M ≃ᵐ GaugeConfig N M :=
      MeasurableEquiv.piCongrLeft (fun _ : Link4D M => SUN N) lEquiv.symm
    have hpull_eq :
        ∀ V : GaugeConfig N M, spIsoPullPerm N (L₀ := 2 * M₀) (L_s := L_s) π V = ePerm V := by
      intro V
      funext ⟨x, μ⟩
      simp only [spIsoPullPerm, ePerm, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply, Equiv.symm_symm, lEquiv, sEquiv, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]
    have he_mp : MeasurePreserving ePerm (configHaar N M) (configHaar N M) :=
      measurePreserving_piCongrLeft (fun _ : Link4D M => sunHaar N) lEquiv.symm
    let gc : OctahedralChargeGroup96 := ⟨⟨π, fun _ => false⟩, false⟩
    have hoct_eq : ∀ V : GaugeConfig N M, octahedralChargeActConfig gc V = spIsoPullPerm N π V := by
      intro V
      unfold octahedralChargeActConfig octahedralActConfig spatialSignReflectConfig
      rfl
    have hwk_inv : ∀ V : GaugeConfig N M, wk (spIsoPullPerm N π V) = wk V := by
      intro V
      rw [← hoct_eq V]
      exact ((multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry
        (N := N)).2.2 k (L₀ := 2 * M₀) (L_s := L_s) β).2.1 gc V
    have hexp_inv : ∀ (H : GaugeConfig N M → ℝ),
        weightedExpectation wk (fun V => H (spIsoPullPerm N π V)) =
          weightedExpectation wk H := by
      intro H
      unfold weightedExpectation
      congr 1
      calc (∫ V, H (spIsoPullPerm N π V) * wk V ∂(configHaar N M))
          = ∫ V, (fun W => H W * wk W) (ePerm V) ∂(configHaar N M) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
              dsimp only
              rw [← hpull_eq V, hwk_inv V]
        _ = ∫ W, H W * wk W ∂(configHaar N M) :=
              he_mp.integral_comp' (g := fun W => H W * wk W)
    have hts_comm : ∀ (t : ZMod (M 0)) (V : GaugeConfig N M),
        timeShiftConfig t (spIsoPullPerm N π V) = spIsoPullPerm N π (timeShiftConfig t V) := by
      intro t V
      funext ⟨x, μ⟩
      rw [timeShiftConfig_apply]
      unfold spIsoPullPerm
      dsimp only
      rw [timeShiftConfig_apply]
      have hs : timeShiftSite t (spIsoPermSite π x) = spIsoPermSite π (timeShiftSite t x) := by
        ext α
        refine Fin.cases ?_ (fun i => ?_) α
        · simp [timeShiftSite]
        · rw [spIsoPermSite_succ]
          unfold timeShiftSite
          rw [Function.update_of_ne (Fin.succ_ne_zero i),
            Function.update_of_ne (Fin.succ_ne_zero _), spIsoPermSite_succ]
      rw [hs]
    have hcl_pull : ∀ V : GaugeConfig N M,
        zeroSlicePlanarSpatialClover q (0 : Site4D M) (spIsoPullPerm N π V) =
          zeroSlicePlanarSpatialClover q23 (0 : Site4D M) V := by
      intro V
      rw [zeroSlicePlanarSpatialClover_zero_spIsoPullPerm_m50 q π hlt V, hq_eq]
    unfold weightedConnectedCorrelator
    have hm1 :
        weightedExpectation wk (zeroSlicePlanarSpatialClover q23 (0 : Site4D M)) =
          weightedExpectation wk (zeroSlicePlanarSpatialClover q (0 : Site4D M)) := by
      have h := hexp_inv (zeroSlicePlanarSpatialClover q (0 : Site4D M))
      have hfn :
          (fun V => zeroSlicePlanarSpatialClover q (0 : Site4D M) (spIsoPullPerm N π V)) =
            zeroSlicePlanarSpatialClover q23 (0 : Site4D M) := by
        funext V; exact hcl_pull V
      rwa [hfn] at h
    have hm2 :
        weightedExpectation wk
          (fun V => zeroSlicePlanarSpatialClover q23 (0 : Site4D M) V *
            zeroSlicePlanarSpatialClover q23 (0 : Site4D M)
              (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        weightedExpectation wk
          (fun V => zeroSlicePlanarSpatialClover q (0 : Site4D M) V *
            zeroSlicePlanarSpatialClover q (0 : Site4D M)
              (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
      have h := hexp_inv (fun V =>
        zeroSlicePlanarSpatialClover q (0 : Site4D M) V *
          zeroSlicePlanarSpatialClover q (0 : Site4D M)
            (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))
      have hfn :
          (fun V =>
            zeroSlicePlanarSpatialClover q (0 : Site4D M) (spIsoPullPerm N π V) *
              zeroSlicePlanarSpatialClover q (0 : Site4D M)
                (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) (spIsoPullPerm N π V))) =
          (fun V =>
            zeroSlicePlanarSpatialClover q23 (0 : Site4D M) V *
              zeroSlicePlanarSpatialClover q23 (0 : Site4D M)
                (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
        funext V
        rw [hts_comm, hcl_pull V, hcl_pull (timeShiftConfig _ V)]
      rwa [hfn] at h
    rw [hm1, hm2]
  let π₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hlt₁₂ : π₁₂ q12.1.1 < π₁₂ q12.1.2 := by decide
  have hq₁₂ : permOrientedAxes π₁₂ q12 = q23 := by decide
  let π₁₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hlt₁₃ : π₁₃ q13.1.1 < π₁₃ q13.1.2 := by decide
  have hq₁₃ : permOrientedAxes π₁₃ q13 = q23 := by decide
  have h12_eq := hperm_corr q12 π₁₂ hlt₁₂ hq₁₂
  have h13_eq := hperm_corr q13 π₁₃ hlt₁₃ hq₁₃
  have hb12 := zeroSlicePlanarSpatialClover_basic_m50 (N := N) (L := M) hN q12 0
  have hb13 := zeroSlicePlanarSpatialClover_basic_m50 (N := N) (L := M) hN q13 0
  have hb23 := zeroSlicePlanarSpatialClover_basic_m50 (N := N) (L := M) hN q23 0
  have hfn_oct :
      zeroSliceOctahedralScalarPlaquette (N := N) (0 : Site4D M) =
        fun V => (1 / 3 : ℝ) *
          (zeroSlicePlanarSpatialClover q12 (0 : Site4D M) V +
            zeroSlicePlanarSpatialClover q13 (0 : Site4D M) V +
            zeroSlicePlanarSpatialClover q23 (0 : Site4D M) V) := by
    funext V; exact zeroSliceOctahedral_eq_three_planes_m50 0 V
  rw [hfn_oct]
  exact avg3_correlator_le_of_equal_correlators_m50 k (rfl : M 0 = 2 * M₀) hM₀ hβ0
    hb12.2.2.1 hb13.2.2.1 hb23.2.2.1 hb12.2.1 hb13.2.1 hb23.2.1
    hb12.1 hb13.1 hb23.1 h12_eq h13_eq

private theorem q23_planarSpatialClover_pullPermute_swap01_m50
    {N m : ℕ} (V : GaugeConfig N (fun _ => m)) :
    zeroSlicePlanarSpatialClover (⟨(1, 2), by decide⟩ : { p : Fin 3 × Fin 3 // p.1 < p.2 })
        (0 : Site4D (fun _ => m))
        (pullPermute N (fun _ => m) (Equiv.swap (0 : Fin 4) (1 : Fin 4)) V) =
      zeroSlicePlanarSpatialClover (⟨(1, 2), by decide⟩ : { p : Fin 3 × Fin 3 // p.1 < p.2 })
        (0 : Site4D (fun _ => m)) V := by
  have hσ2 : (Equiv.swap (0 : Fin 4) (1 : Fin 4)) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hσ3 : (Equiv.swap (0 : Fin 4) (1 : Fin 4)) 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hperm_fix : ∀ y : Site4D (fun _ => m), y 0 = 0 → y 1 = 0 →
      permuteSiteEquiv (Equiv.swap (0 : Fin 4) (1 : Fin 4)) (fun _ => m) y = y := by
    intro y hy0 hy1
    ext α
    unfold permuteSiteEquiv
    change y ((Equiv.swap (0 : Fin 4) (1 : Fin 4)).symm α) = y α
    rw [Equiv.symm_swap]
    fin_cases α
    · change y (Equiv.swap (0 : Fin 4) (1 : Fin 4) 0) = y 0
      rw [Equiv.swap_apply_left, hy1, hy0]
    · change y (Equiv.swap (0 : Fin 4) (1 : Fin 4) 1) = y 1
      rw [Equiv.swap_apply_right, hy0, hy1]
    · change y (Equiv.swap (0 : Fin 4) (1 : Fin 4) 2) = y 2
      rw [hσ2]
    · change y (Equiv.swap (0 : Fin 4) (1 : Fin 4) 3) = y 3
      rw [hσ3]
  have hunshift_keep : ∀ (y : Site4D (fun _ => m)) (μ : Fin 4) (b : Bool) (α : Fin 4),
      α ≠ μ → unshiftSiteIf y μ b α = y α := by
    intro y μ b α hne
    unfold unshiftSiteIf
    cases b with
    | false => rfl
    | true => simp [Function.update_of_ne hne]
  refine zeroSlicePlanarSpatialClover_congr_of_pull_m50
    (fun W : GaugeConfig N (fun _ => m) =>
      pullPermute N (fun _ => m) (Equiv.swap (0 : Fin 4) (1 : Fin 4)) W)
    (⟨(1, 2), by decide⟩) (⟨(1, 2), by decide⟩)
    (0 : Site4D (fun _ => m)) (0 : Site4D (fun _ => m)) V fun b => ?_
  intro p _
  have hp_dir1 : p.1.2.1 = 2 := rfl
  have hp_dir2 : p.1.2.2 = 3 := rfl
  have hb0 : p.1.1 0 = 0 := by
    dsimp only [p, zeroSliceCloverPlaquette]
    rw [hunshift_keep _ _ _ 0 (by decide), hunshift_keep _ _ _ 0 (by decide)]
    simp
  have hb1 : p.1.1 1 = 0 := by
    dsimp only [p, zeroSliceCloverPlaquette]
    rw [hunshift_keep _ _ _ 1 (by decide), hunshift_keep _ _ _ 1 (by decide)]
    simp
  have hs2_0 : (shiftSite p.1.1 p.1.2.1) 0 = 0 := by
    rw [hp_dir1]; unfold shiftSite; rw [Function.update_of_ne (by decide), hb0]
  have hs2_1 : (shiftSite p.1.1 p.1.2.1) 1 = 0 := by
    rw [hp_dir1]; unfold shiftSite; rw [Function.update_of_ne (by decide), hb1]
  have hs3_0 : (shiftSite p.1.1 p.1.2.2) 0 = 0 := by
    rw [hp_dir2]; unfold shiftSite; rw [Function.update_of_ne (by decide), hb0]
  have hs3_1 : (shiftSite p.1.1 p.1.2.2) 1 = 0 := by
    rw [hp_dir2]; unfold shiftSite; rw [Function.update_of_ne (by decide), hb1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pullPermute_apply, hperm_fix p.1.1 hb0 hb1, hp_dir1, hσ2]
  · rw [pullPermute_apply, hperm_fix _ hs2_0 hs2_1, hp_dir2, hσ3]
  · rw [pullPermute_apply, hperm_fix _ hs3_0 hs3_1, hp_dir1, hσ2]
  · rw [pullPermute_apply, hperm_fix p.1.1 hb0 hb1, hp_dir2, hσ3]

private theorem q23_temporal_and_octahedral_dom_on_symmetric_m50
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {M₀ : ℕ} [NeZero (2 * M₀)]
    (hM₀ : 2 ≤ M₀) {β : ℝ} (hβ0 : 0 ≤ β) :
    let M : Fin 4 → ℕ := fun _ => 2 * M₀
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let q23 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(1, 2), by decide⟩
    let O23 := zeroSlicePlanarSpatialClover (N := N) q23 (0 : Site4D M)
    let O_oct := zeroSliceOctahedralScalarPlaquette (N := N) (0 : Site4D M)
    (∀ r : ℕ, weightedAxisConnectedCorrelator wk 1 O23 r = weightedConnectedCorrelator wk O23 r) ∧
    (∀ τ : ℕ, weightedConnectedCorrelator wk O_oct τ ≤ weightedAxisConnectedCorrelator wk 1 O23 τ) ∧
    (∀ μ_RG : ℝ,
      coarseMassTiltedSusceptibility wk μ_RG O_oct ≤
        ∑ r ∈ Finset.range (2 * M₀),
          Real.exp (μ_RG * (torusAxisDist ((r : ℕ) : ZMod (2 * M₀)) : ℝ)) *
            weightedAxisConnectedCorrelator wk 1 O23 r) := by
  intro M wk q23 O23 O_oct
  have hexp_perm : ∀ (σ : Equiv.Perm (Fin 4)) (H : GaugeConfig N M → ℝ),
      weightedExpectation wk (fun V => H (pullPermute N M σ V)) =
        weightedExpectation wk H := by
    intro σ H
    have hwk_perm : ∀ V' : GaugeConfig N M, wk (pullPermute N M σ V') = wk V' :=
      ((multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry
        (N := N)).2.1 k (M := M) β).2.2.2.2 σ
    have hp_mp : MeasurePreserving (pullPermute N M σ) (configHaar N M) (configHaar N M) :=
      measurePreserving_pullPermute N M σ
    unfold weightedExpectation
    congr 1
    calc (∫ V, H (pullPermute N M σ V) * wk V ∂(configHaar N M))
        = ∫ V, (fun W => H W * wk W) (pullPermute N M σ V) ∂(configHaar N M) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
            dsimp only
            rw [hwk_perm V]
      _ = ∫ W, H W * wk W ∂(configHaar N M) :=
            hp_mp.integral_comp' (g := fun W => H W * wk W)
  have hax_eq : ∀ r : ℕ,
      weightedAxisConnectedCorrelator wk 1 O23 r = weightedConnectedCorrelator wk O23 r := by
    intro r
    let σ01 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) (1 : Fin 4)
    have hO23_cont : Continuous O23 := (zeroSlicePlanarSpatialClover_basic_m50 hN q23 0).1
    have hO23_inv : ∀ V : GaugeConfig N M, O23 (pullPermute N M σ01 V) = O23 V :=
      q23_planarSpatialClover_pullPermute_swap01_m50
    have hpull_ts : ∀ V : GaugeConfig N M,
        pullPermute N M σ01 (timeShiftConfig ((r : ℕ) : ZMod (2 * M₀)) V) =
          axisShiftConfig 1 ((r : ℕ) : ZMod (2 * M₀)) (pullPermute N M σ01 V) := by
      intro V
      funext ⟨x, μ⟩
      rw [pullPermute_apply, timeShiftConfig_apply, axisShiftConfig_apply, pullPermute_apply]
      have hs :
          timeShiftSite ((r : ℕ) : ZMod (2 * M₀)) (permuteSiteEquiv σ01 M x) =
            permuteSiteEquiv σ01 M
              (axisShiftSite 1 ((r : ℕ) : ZMod (2 * M₀)) x) := by
        ext α
        dsimp only [M] at x
        unfold timeShiftSite permuteSiteEquiv axisShiftSite
        change Function.update (fun β => x (σ01.symm β)) 0
            (x (σ01.symm 0) + ((r : ℕ) : ZMod (2 * M₀))) α =
          (fun ν : Fin 4 => if h : ν = 1 then h ▸ (x 1 + ((r : ℕ) : ZMod (2 * M₀))) else x ν)
            (σ01.symm α)
        rw [Equiv.symm_swap]
        have hs0 : σ01 0 = 1 := Equiv.swap_apply_left 0 1
        have hs1 : σ01 1 = 0 := Equiv.swap_apply_right 0 1
        have hs2 : σ01 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs3 : σ01 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        fin_cases α
        · change Function.update (fun β => x (σ01 β)) 0 (x (σ01 0) + ((r : ℕ) : ZMod (2 * M₀))) 0 =
            (fun ν : Fin 4 => if h : ν = 1 then h ▸ (x 1 + ((r : ℕ) : ZMod (2 * M₀))) else x ν)
              (σ01 0)
          rw [Function.update_self, hs0]
          rfl
        · change Function.update (fun β => x (σ01 β)) 0 (x (σ01 0) + ((r : ℕ) : ZMod (2 * M₀))) 1 =
            (fun ν : Fin 4 => if h : ν = 1 then h ▸ (x 1 + ((r : ℕ) : ZMod (2 * M₀))) else x ν)
              (σ01 1)
          rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0), hs1]
          rfl
        · change Function.update (fun β => x (σ01 β)) 0 (x (σ01 0) + ((r : ℕ) : ZMod (2 * M₀))) 2 =
            (fun ν : Fin 4 => if h : ν = 1 then h ▸ (x 1 + ((r : ℕ) : ZMod (2 * M₀))) else x ν)
              (σ01 2)
          rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0), hs2]
          rfl
        · change Function.update (fun β => x (σ01 β)) 0 (x (σ01 0) + ((r : ℕ) : ZMod (2 * M₀))) 3 =
            (fun ν : Fin 4 => if h : ν = 1 then h ▸ (x 1 + ((r : ℕ) : ZMod (2 * M₀))) else x ν)
              (σ01 3)
          rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), hs3]
          rfl
      rw [hs]
    rw [weightedConnectedCorrelator_eq_cov_m50 k (M := M) β hO23_cont r]
    unfold weightedAxisConnectedCorrelator weightedCovariance
    have hmean1 :
        weightedExpectation wk (fun V => O23 (axisShiftConfig 1 ((r : ℕ) : ZMod (2 * M₀)) V)) =
          weightedExpectation wk (fun V => O23 (timeShiftConfig ((r : ℕ) : ZMod (2 * M₀)) V)) := by
      have h := hexp_perm σ01 (fun V => O23 (axisShiftConfig 1 ((r : ℕ) : ZMod (2 * M₀)) V))
      have hfn :
          (fun V => O23 (axisShiftConfig 1 ((r : ℕ) : ZMod (2 * M₀)) (pullPermute N M σ01 V))) =
            fun V => O23 (timeShiftConfig ((r : ℕ) : ZMod (2 * M₀)) V) := by
        funext V; rw [← hpull_ts V, hO23_inv]
      rw [hfn] at h
      exact h.symm
    rw [hmean1]
    set μT := weightedExpectation wk (fun V => O23 (timeShiftConfig ((r : ℕ) : ZMod (2 * M₀)) V))
    set μ0 := weightedExpectation wk O23
    have h := hexp_perm σ01
      (fun V => (O23 V - μ0) * (O23 (axisShiftConfig 1 ((r : ℕ) : ZMod (2 * M₀)) V) - μT))
    have hfn :
        (fun V =>
          (O23 (pullPermute N M σ01 V) - μ0) *
            (O23 (axisShiftConfig 1 ((r : ℕ) : ZMod (2 * M₀)) (pullPermute N M σ01 V)) - μT)) =
        fun V => (O23 V - μ0) * (O23 (timeShiftConfig ((r : ℕ) : ZMod (2 * M₀)) V) - μT) := by
      funext V
      rw [hO23_inv V, ← hpull_ts V, hO23_inv (timeShiftConfig _ V)]
    rw [hfn] at h
    exact h.symm
  let q12 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 1), by decide⟩
  let q13 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 2), by decide⟩
  have hsp_corr :
      ∀ (q : { p : Fin 3 × Fin 3 // p.1 < p.2 })
        (π : Equiv.Perm (Fin 3)) (hlt : π q.1.1 < π q.1.2)
        (hq_eq : permOrientedAxes π q = q23) (τ : ℕ),
        weightedConnectedCorrelator wk (zeroSlicePlanarSpatialClover q (0 : Site4D M)) τ =
          weightedConnectedCorrelator wk O23 τ := by
    intro q π hlt hq_eq τ
    let σ := spatialAxisPerm π
    have hts_comm : ∀ (t : ZMod (2 * M₀)) (V : GaugeConfig N M),
        timeShiftConfig t (pullPermute N M σ V) = pullPermute N M σ (timeShiftConfig t V) := by
      intro t V
      funext ⟨x, μ⟩
      rw [timeShiftConfig_apply, pullPermute_apply, pullPermute_apply, timeShiftConfig_apply]
      have hs :
          permuteSiteEquiv σ M (timeShiftSite t x) =
            timeShiftSite t (permuteSiteEquiv σ M x) := by
        ext α
        unfold permuteSiteEquiv timeShiftSite
        change (Function.update x 0 (x 0 + t)) (σ.symm α) =
          Function.update (fun β => x (σ.symm β)) 0 (x (σ.symm 0) + t) α
        refine Fin.cases ?_ (fun i => ?_) α
        · change (Function.update x 0 (x 0 + t)) 0 =
            Function.update (fun β => x (σ.symm β)) 0 (x 0 + t) 0
          simp
        · change (Function.update x 0 (x 0 + t)) (π.symm i).succ =
            Function.update (fun β => x (σ.symm β)) 0 (x 0 + t) i.succ
          rw [Function.update_of_ne (Fin.succ_ne_zero _),
            Function.update_of_ne (Fin.succ_ne_zero i)]
          rfl
      rw [hs]
    have hcl_pull : ∀ V : GaugeConfig N M,
        zeroSlicePlanarSpatialClover q (0 : Site4D M) (pullPermute N M σ V) = O23 V := by
      intro V
      have h := zeroSlicePlanarSpatialClover_zero_pullSpatialPerm_symmTorus_m50 q π hlt V
      dsimp only [O23]
      rwa [hq_eq] at h
    unfold weightedConnectedCorrelator
    have hm1 :
        weightedExpectation wk O23 =
          weightedExpectation wk (zeroSlicePlanarSpatialClover q (0 : Site4D M)) := by
      have h := hexp_perm σ (zeroSlicePlanarSpatialClover q (0 : Site4D M))
      have hfn :
          (fun V => zeroSlicePlanarSpatialClover q (0 : Site4D M) (pullPermute N M σ V)) = O23 := by
        funext V; exact hcl_pull V
      rwa [hfn] at h
    have hm2 :
        weightedExpectation wk
          (fun V => O23 V * O23 (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        weightedExpectation wk
          (fun V => zeroSlicePlanarSpatialClover q (0 : Site4D M) V *
            zeroSlicePlanarSpatialClover q (0 : Site4D M)
              (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
      have h := hexp_perm σ (fun V =>
        zeroSlicePlanarSpatialClover q (0 : Site4D M) V *
          zeroSlicePlanarSpatialClover q (0 : Site4D M)
            (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))
      have hfn :
          (fun V =>
            zeroSlicePlanarSpatialClover q (0 : Site4D M) (pullPermute N M σ V) *
              zeroSlicePlanarSpatialClover q (0 : Site4D M)
                (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) (pullPermute N M σ V))) =
          fun V => O23 V * O23 (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V) := by
        funext V
        rw [hts_comm, hcl_pull V, hcl_pull (timeShiftConfig _ V)]
      rwa [hfn] at h
    rw [hm1, hm2]
  have hdom : ∀ τ : ℕ,
      weightedConnectedCorrelator wk O_oct τ ≤ weightedAxisConnectedCorrelator wk 1 O23 τ := by
    intro τ
    rw [hax_eq τ]
    let π₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
    have hlt₁₂ : π₁₂ q12.1.1 < π₁₂ q12.1.2 := by decide
    have hq₁₂ : permOrientedAxes π₁₂ q12 = q23 := by decide
    let π₁₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hlt₁₃ : π₁₃ q13.1.1 < π₁₃ q13.1.2 := by decide
    have hq₁₃ : permOrientedAxes π₁₃ q13 = q23 := by decide
    have h12_eq := hsp_corr q12 π₁₂ hlt₁₂ hq₁₂ τ
    have h13_eq := hsp_corr q13 π₁₃ hlt₁₃ hq₁₃ τ
    have hb12 := zeroSlicePlanarSpatialClover_basic_m50 (N := N) (L := M) hN q12 0
    have hb13 := zeroSlicePlanarSpatialClover_basic_m50 (N := N) (L := M) hN q13 0
    have hb23 := zeroSlicePlanarSpatialClover_basic_m50 (N := N) (L := M) hN q23 0
    have hfn_oct :
        O_oct = fun V => (1 / 3 : ℝ) *
          (zeroSlicePlanarSpatialClover q12 (0 : Site4D M) V +
            zeroSlicePlanarSpatialClover q13 (0 : Site4D M) V + O23 V) := by
      funext V; exact zeroSliceOctahedral_eq_three_planes_m50 0 V
    rw [hfn_oct]
    exact avg3_correlator_le_of_equal_correlators_m50 k (rfl : M 0 = 2 * M₀) hM₀ hβ0
      hb12.2.2.1 hb13.2.2.1 hb23.2.2.1 hb12.2.1 hb13.2.1 hb23.2.1
      hb12.1 hb13.1 hb23.1 h12_eq h13_eq
  have hmass_dom : ∀ μ_RG : ℝ,
      coarseMassTiltedSusceptibility wk μ_RG O_oct ≤
        ∑ r ∈ Finset.range (2 * M₀),
          Real.exp (μ_RG * (torusAxisDist ((r : ℕ) : ZMod (2 * M₀)) : ℝ)) *
            weightedAxisConnectedCorrelator wk 1 O23 r := by
    intro μ_RG
    unfold coarseMassTiltedSusceptibility
    change (∑ r ∈ Finset.range (2 * M₀),
        Real.exp (μ_RG * ((min r (2 * M₀ - r) : ℕ) : ℝ)) *
          weightedConnectedCorrelator wk O_oct r) ≤ _
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : r < 2 * M₀ := Finset.mem_range.mp hr
    have hdist_eq : torusAxisDist ((r : ℕ) : ZMod (2 * M₀)) = min r (2 * M₀ - r) := by
      unfold torusAxisDist
      rw [ZMod.val_natCast_of_lt hr_lt]
    rw [hdist_eq]
    exact mul_le_mul_of_nonneg_left (hdom r) (le_of_lt (Real.exp_pos _))
  exact ⟨hax_eq, hdom, hmass_dom⟩

/-- **Flagship Theorem 2 (Physical-Block `2^k` 3D Spatial-Collar Contraction to Coarse &
Microscopic Exponential Clustering, Antipodal Coarse Collar Sufficiency, All-Lag Coarse OS
Bilinear Dominance, and 4D Spacetime-Isotropic Equal-Time Spatial Reduction)**:
1. **Physical-Block (`ℓ = 2^k`, `1 ≤ k`) 3D Spatial-Collar Contraction & Antipodal Coarse Collar
   Sufficiency**:
   - Under `∀ s < M₀, HasSpatialCollarConditionalVarianceFloor N Lk (2^k * M₀) (s * 2^k) (2^k) β q_RG`
     (`1 ≤ k`, `M 0 = 2 * M₀`, `2 ≤ M₀`, `0 < q_RG < 1`), establishes `HasBlockTransferContraction`
     at physical thickness `2^k`, step-by-step and `(0, m)` coarse spatial-collar covariance decay
     `HasCoarseSpatialBoundaryCovarianceDecay`, unit-prefactor coarse exponential clustering
     `0 ≤ C^{w_k}_O(τ) ≤ q_RG^τ Var_{w_k}(O)` (`∀ τ ≤ M₀`) and finite temporal & mass-tilted
     coarse RG susceptibilities across **every** zero-slice observable `O`, and simultaneous
     microscopic `1 × 1` fine-lattice even-time exponential decay on `Lk`;
   - Conversely, **single-pair antipodal `(0, M₀)` coarse collar covariance decay**
     `HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 M₀ wk (q_RG ^ M₀)` (`0 ≤ β`, `0 ≤ q_RG`)
     suffices by itself for all-time (`τ ≤ M₀`) coarse exponential clustering and both coarse
     susceptibility ceilings.
2. **All-Lag (`∀ k, τ : ℕ`) Coarse OS Positive-Semidefinite Bilinear Form & Unit-Prefactor Planar
   Dominance**:
   - Exact decomposition `zeroSliceOctahedralScalarPlaquette x U = (1 / 3) * ∑ q, zeroSlicePlanarSpatialClover q x U`;
   - Exact symmetry, `L¹` additive envelope, and Cauchy–Schwarz inequality for
     `weightedCovariance wk A (B ∘ timeShiftConfig τ)` across **all** `k : ℕ` and **all** `τ : ℕ`
     (both even and odd `τ`);
   - On `M = spIsoTorus (2 * M₀) L_s` (`1 ≤ N`, `2 ≤ M₀`, `0 ≤ β`), unit-prefactor dominance
     `weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette 0) τ ≤ weightedConnectedCorrelator wk (zeroSlicePlanarSpatialClover ⟨(1, 2), _⟩ 0) τ`
     across all `k, τ : ℕ`.
3. **4D Spacetime-Isotropic Equal-Time 3D Spatial Dominance (`M = fun _ => 2 * M₀`)**:
   On symmetric 4D coarse tori `M = fun _ => 2 * M₀` (`1 ≤ N`, `2 ≤ M₀`, `0 ≤ β`), `Equiv.swap 0 1`
   invariance of `O₂₃ = zeroSlicePlanarSpatialClover ⟨(1, 2), _⟩ 0` yields the exact identity
   `weightedAxisConnectedCorrelator wk 1 O₂₃ r = weightedConnectedCorrelator wk O₂₃ r` (`∀ r : ℕ`)
   and dominates both the 4D temporal correlator and `coarseMassTiltedSusceptibility` of
   `O_oct = zeroSliceOctahedralScalarPlaquette 0` with **unit prefactor (`1 ×`)** by the pure
   equal-time 3D spatial correlator `weightedAxisConnectedCorrelator wk 1 O₂₃`. -/
theorem coarseEffectiveRG_physicalBlockCollar_and_transverseIsotropy_reduction
    {N : ℕ} :
    ((∀ {k : ℕ}, 1 ≤ k →
        ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
          M 0 = 2 * M₀ → 2 ≤ M₀ →
          ∀ {β q_RG : ℝ}, 0 < q_RG → q_RG < 1 →
            (∀ s : ℕ, s < M₀ →
              HasSpatialCollarConditionalVarianceFloor N (rgScaleLattice k M)
                (2 ^ k * M₀) (s * 2 ^ k) (2 ^ k) β q_RG) →
            let Lk := rgScaleLattice k M
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
            (HasBlockTransferContraction N Lk (2 ^ k * M₀) (2 ^ k) β q_RG ∧
              (∀ s : ℕ, s < M₀ →
                HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s (s + 1) wk q_RG) ∧
              (∀ m : ℕ, 1 ≤ m → m ≤ M₀ →
                HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 m wk (q_RG ^ m))) ∧
            (∀ {O : GaugeConfig N M → ℝ},
              IsZeroSliceSpatialObservable O →
              Continuous O →
              (∀ {τ : ℕ}, τ ≤ M₀ →
                0 ≤ weightedConnectedCorrelator wk O τ ∧
                weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
              (0 ≤ β →
                (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
                coarseTemporalSusceptibility wk O ≤
                  ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
                ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
                  coarseMassTiltedSusceptibility wk μ_RG O ≤
                    ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
                      weightedVariance wk O)) ∧
            (∀ {F : GaugeConfig N Lk → ℝ},
              IsZeroSliceSpatialObservable F →
              Continuous F →
              ∀ {t : ℕ}, t ≤ 2 ^ (k - 1) * M₀ →
                0 ≤ sliceConnectedCorrelator N Lk β F (2 * t) ∧
                sliceConnectedCorrelator N Lk β F (2 * t) ≤
                  sliceConnectedCorrelator N Lk β F 0 *
                    Real.exp (-((-Real.log q_RG) / ((2 ^ k : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ)))) ∧
      (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β q_RG : ℝ}, 0 ≤ β → 0 ≤ q_RG →
        ∀ {O : GaugeConfig N M → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
          Continuous O →
          HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 M₀
            (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β))
            (q_RG ^ M₀) →
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
          (∀ {τ : ℕ}, τ ≤ M₀ →
            weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
          (q_RG < 1 →
            coarseTemporalSusceptibility wk O ≤
              ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O ∧
            (0 < q_RG → ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
              coarseMassTiltedSusceptibility wk μ_RG O ≤
                ((1 + Real.exp μ_RG * q_RG) / (1 - Real.exp μ_RG * q_RG)) *
                  weightedVariance wk O)))) ∧
    ((∀ {L : Fin 4 → ℕ} (x : Site4D L) (U : GaugeConfig N L),
        zeroSliceOctahedralScalarPlaquette x U =
          (1 / 3 : ℝ) *
            ∑ q : { p : Fin 3 × Fin 3 // p.1 < p.2 },
              zeroSlicePlanarSpatialClover q x U) ∧
      (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β : ℝ}, 0 ≤ β →
        ∀ {A B : GaugeConfig N M → ℝ},
          IsZeroSliceSpatialObservable A → IsZeroSliceSpatialObservable B →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), A (gaugeTransform γ V) = A V) →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), B (gaugeTransform γ V) = B V) →
          Continuous A → Continuous B →
          ∀ (τ : ℕ),
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
            weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
              weightedCovariance wk B (fun V => A (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ∧
            2 * |weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))| ≤
              weightedConnectedCorrelator wk A τ + weightedConnectedCorrelator wk B τ ∧
            (weightedCovariance wk A (fun V => B (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))) ^ 2 ≤
              weightedConnectedCorrelator wk A τ * weightedConnectedCorrelator wk B τ) ∧
      (1 ≤ N → ∀ (k : ℕ) {M₀ L_s : ℕ} [NeZero (2 * M₀)] [NeZero L_s],
        2 ≤ M₀ → ∀ {β : ℝ}, 0 ≤ β → ∀ (τ : ℕ),
          let M := spIsoTorus (2 * M₀) L_s
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
          let q23 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(1, 2), by decide⟩
          weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (0 : Site4D M)) τ ≤
            weightedConnectedCorrelator wk
              (zeroSlicePlanarSpatialClover q23 (0 : Site4D M)) τ)) ∧
    (1 ≤ N → ∀ (k : ℕ) {M₀ : ℕ} [NeZero (2 * M₀)],
      2 ≤ M₀ → ∀ {β : ℝ}, 0 ≤ β →
        let M : Fin 4 → ℕ := fun _ => 2 * M₀
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
        let q23 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(1, 2), by decide⟩
        let O23 := zeroSlicePlanarSpatialClover (N := N) q23 (0 : Site4D M)
        let O_oct := zeroSliceOctahedralScalarPlaquette (N := N) (0 : Site4D M)
        (∀ V : GaugeConfig N M,
          O23 (pullPermute N M (Equiv.swap (0 : Fin 4) (1 : Fin 4)) V) = O23 V) ∧
        (∀ r : ℕ,
          weightedAxisConnectedCorrelator wk 1 O23 r = weightedConnectedCorrelator wk O23 r) ∧
        (∀ τ : ℕ,
          weightedConnectedCorrelator wk O_oct τ ≤
            weightedAxisConnectedCorrelator wk 1 O23 τ) ∧
        (∀ μ_RG : ℝ,
          coarseMassTiltedSusceptibility wk μ_RG O_oct ≤
            ∑ r ∈ Finset.range (2 * M₀),
              Real.exp (μ_RG * (torusAxisDist ((r : ℕ) : ZMod (2 * M₀)) : ℝ)) *
                weightedAxisConnectedCorrelator wk 1 O23 r)) := by
  refine ⟨⟨fun hk _ _ _ hev hM₀ _ _ hqp hq1 hcol =>
        physicalBlockCollar_to_coarse_and_fine_clustering_m50 hk hev hM₀ hqp hq1 hcol,
      fun k _ _ _ hev hM₀ _ _ hβ hq _ hzs hg hc hant =>
        antipodal_coarseCollar_to_allTime_clustering_m50 k hev hM₀ hβ hq hzs hg hc hant⟩,
    ⟨fun x U => zeroSliceOctahedral_eq_avg_planarSpatialClover_m50 x U,
      fun k _ _ _ hev hM₀ _ hβ _ _ hAz hBz hAg hBg hAc hBc τ =>
        coarseOS_allLag_bilinear_psd_m50 k hev hM₀ hβ hAz hBz hAg hBg hAc hBc τ,
      fun hN k _ _ _ _ hM₀ _ hβ τ =>
        octahedral_correlator_le_q23_planar_on_spIso_m50 hN k hM₀ hβ τ⟩,
    fun hN k M₀ _ hM₀ β hβ0 => ?_⟩
  rcases q23_temporal_and_octahedral_dom_on_symmetric_m50 hN k (M₀ := M₀) hM₀ hβ0 with
    ⟨hax_eq, hdom, hmass_dom⟩
  exact ⟨q23_planarSpatialClover_pullPermute_swap01_m50, hax_eq, hdom, hmass_dom⟩

/-! ## Section 3: Single-Input (`c_RG`-Free & Per-Channel-Hypothesis-Free) Physical-Scale 3D Collar
Contraction to Multi-Channel `OSQuotientSpace` Continuum Mass-Gap Theorem & Exact `0^{++}`
Non-Triviality Equivalence (`↔`) -/

private theorem wilsonVariance_timeShiftConfig_m50
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (a : ZMod (L 0))
    (F : GaugeConfig N L → ℝ) :
    wilsonVariance N L β (fun U => F (timeShiftConfig a U)) = wilsonVariance N L β F := by
  unfold wilsonVariance
  rw [wilsonExpectation_timeShiftConfig β a F]
  exact wilsonExpectation_timeShiftConfig β a
    (fun U => (F U - wilsonExpectation N L β F) ^ 2)

private theorem chargeConjConfig_timeShiftConfig_m50
    {N : ℕ} {L : Fin 4 → ℕ} (a : ZMod (L 0)) (U : GaugeConfig N L) :
    chargeConjConfig (timeShiftConfig a U) = timeShiftConfig a (chargeConjConfig U) := by
  funext ⟨x, μ⟩
  simp [chargeConjConfig, timeShiftConfig_apply]

private theorem inv_sqrt_sq_mul_le_one_m50 {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ ^ 2 * x ≤ 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    rw [inv_pow, Real.sq_sqrt hx, inv_mul_cancel₀ (ne_of_gt hpos)]

private theorem inv_sqrt_sq_mul_eq_div_m50 {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (Real.sqrt x)⁻¹ ^ 2 * y = y / x := by
  rw [inv_pow, Real.sq_sqrt (le_of_lt hx), div_eq_inv_mul]

private theorem two_mul_two_pow_sub_one_m50 {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
  have hk_eq : (k - 1) + 1 = k := by omega
  calc 2 ^ (k - 1) + 2 ^ (k - 1)
      = 2 * 2 ^ (k - 1) := (two_mul _).symm
    _ = 2 ^ ((k - 1) + 1) := (pow_succ' 2 (k - 1)).symm
    _ = 2 ^ k := by rw [hk_eq]

private theorem two_pow_sub_one_lt_two_pow_two_mul_m50 (k M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    2 ^ (k - 1) < 2 ^ k * (2 * M₀) := by
  have h1 : 2 ^ (k - 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le k 1)
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h3 : 2 ≤ 2 * M₀ := by omega
  calc 2 ^ (k - 1)
      ≤ 2 ^ k := h1
    _ < 2 ^ k * 2 := by omega
    _ ≤ 2 ^ k * (2 * M₀) := Nat.mul_le_mul_left (2 ^ k) h3

private theorem half_window_le_fine_half_m50
    {k r M₀ : ℕ} (hk : 1 ≤ k) (hM₀ : 2 ≤ M₀) (hr : r + 1 ≤ M₀) :
    (r * 2 ^ k + 1) / 2 + max (2 ^ (k - 1)) (2 ^ (k - 1)) ≤ 2 ^ k * M₀ := by
  rw [max_self]
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hdiv2 : 2 * ((r * 2 ^ k + 1) / 2) ≤ r * 2 ^ k + 1 := Nat.mul_div_le _ 2
  have h2m : 2 * (2 ^ (k - 1)) = 2 ^ k := by
    rw [two_mul, two_mul_two_pow_sub_one_m50 hk]
  have hsum2 :
      2 * ((r * 2 ^ k + 1) / 2 + 2 ^ (k - 1)) ≤ 2 * (2 ^ k * M₀) := by
    have hr2 : r + 2 ≤ 2 * M₀ := by omega
    have hmul_le : (r + 2) * 2 ^ k ≤ (2 * M₀) * 2 ^ k := Nat.mul_le_mul_right _ hr2
    nlinarith
  omega

private theorem logConvex_pow_lower_bound_m50
    {g : ℕ → ℝ}
    (hnn : ∀ r : ℕ, 0 ≤ g r)
    (h01 : (g 0) ^ 2 ≤ g 1)
    (hlc : ∀ r : ℕ, (g (r + 1)) ^ 2 ≤ g r * g (r + 2)) :
    ∀ r : ℕ, (g 0) ^ (r + 1) ≤ g r := by
  by_cases hg0 : g 0 = 0
  · intro r
    rw [hg0, zero_pow (Nat.succ_ne_zero r)]
    exact hnn r
  · have hg0_pos : 0 < g 0 := lt_of_le_of_ne (hnn 0) (Ne.symm hg0)
    have hpair : ∀ r : ℕ, (g 0) ^ (r + 1) ≤ g r ∧ g 0 * g r ≤ g (r + 1) := by
      intro r
      induction r with
      | zero =>
          refine ⟨by rw [pow_one], ?_⟩
          simpa only [sq] using h01
      | succ r ih =>
          have hpow_next : (g 0) ^ (r + 2) ≤ g (r + 1) := by
            calc (g 0) ^ (r + 2)
                = g 0 * (g 0) ^ (r + 1) := pow_succ' (g 0) (r + 1)
              _ ≤ g 0 * g r := mul_le_mul_of_nonneg_left ih.1 (le_of_lt hg0_pos)
              _ ≤ g (r + 1) := ih.2
          have hgr_pos : 0 < g r := lt_of_lt_of_le (pow_pos hg0_pos (r + 1)) ih.1
          have hgr1_pos : 0 < g (r + 1) := lt_of_lt_of_le (pow_pos hg0_pos (r + 2)) hpow_next
          have hstep_next : g 0 * g (r + 1) ≤ g (r + 2) := by
            have hm1 : (g 0 * g r) * g (r + 1) ≤ (g (r + 1)) ^ 2 := by
              rw [sq]
              exact mul_le_mul_of_nonneg_right ih.2 (le_of_lt hgr1_pos)
            have hm2 : g r * (g 0 * g (r + 1)) ≤ g r * g (r + 2) := by
              calc g r * (g 0 * g (r + 1))
                  = (g 0 * g r) * g (r + 1) := by ring
                _ ≤ (g (r + 1)) ^ 2 := hm1
                _ ≤ g r * g (r + 2) := hlc r
            exact le_of_mul_le_mul_left hm2 hgr_pos
          exact ⟨hpow_next, hstep_next⟩
    exact fun r => (hpair r).1

private theorem varianceNormalized_collar_osQuotient_m50
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG q_RG : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG)
    (hq_pos : 0 < q_RG) (hq_lt1 : q_RG < 1)
    {ι : Type*} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
    (O_ch : ∀ n, ι → GaugeConfig N (spIsoTorus (2 * M0_seq n) (Ls_seq n)) → ℝ)
    (hOch_zs : ∀ n α, IsZeroSliceSpatialObservable (O_ch n α))
    (hOch_gauge : ∀ n α (γ : Site4D (spIsoTorus (2 * M0_seq n) (Ls_seq n)) → SUN N) V,
      O_ch n α (gaugeTransform γ V) = O_ch n α V)
    (hOch_cont : ∀ n α, Continuous (O_ch n α))
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              Ls_seq n : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hcollar_ev :
      ∀ᶠ n in atTop,
        let k := dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let Lk := rgScaleLattice k Mc
        ∀ s : ℕ, s < M0_seq n →
          HasSpatialCollarConditionalVarianceFloor N Lk
            (2 ^ k * M0_seq n) (s * 2 ^ k) (2 ^ k) (βseq n) q_RG) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
      fun n o => Option.elim o (O_oct n) (O_ch n)
    let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
      fun n o U =>
        O_ext n o
          (pureRGDecimate (kseq n)
            (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
    let Z_var : ℕ → Option ι → ℝ :=
      fun n o => (Real.sqrt (weightedVariance (wk_seq n) (O_ext n o)))⁻¹
    (∀ᶠ n in atTop,
      (∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
        IsZeroSliceSpatialObservable O →
        Continuous O →
        ∀ {τ : ℕ}, τ ≤ M0_seq n →
          0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
          weightedConnectedCorrelator (wk_seq n) O τ ≤
            q_RG ^ τ * weightedVariance (wk_seq n) O) ∧
      (∀ {F : GaugeConfig N (Lk_seq n) → ℝ},
        IsZeroSliceSpatialObservable F →
        Continuous F →
        ∀ {t : ℕ}, t ≤ 2 ^ (kseq n - 1) * M0_seq n →
          0 ≤ sliceConnectedCorrelator N (Lk_seq n) (βseq n) F (2 * t) ∧
          sliceConnectedCorrelator N (Lk_seq n) (βseq n) F (2 * t) ≤
            sliceConnectedCorrelator N (Lk_seq n) (βseq n) F 0 *
              Real.exp (-((-Real.log q_RG) / d_RG) * (((2 * t : ℕ) : ℝ) * aseq n)))) ∧
    ∃ (φ : ℕ → ℕ) (δ_RG : ℝ)
      (Γ : Option ι → Option ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
      StrictMono φ ∧
      d_RG / 2 ≤ δ_RG ∧
      δ_RG ≤ d_RG ∧
      Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        Tendsto
          (fun j =>
            (Z_var (φ j) o₁ * Z_var (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o₁ o₂ r))) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ q_RG ^ (r + 1)) ∧
      (∀ o : Option ι,
        IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
          IsContinuumOSCorrelator (Γ o o) ∧
          Antitone (Γ o o) ∧
          0 ≤ Γ o o 0 ∧
          Γ o o 0 ≤ q_RG ∧
          (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
          ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      (∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0) ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ o₁)
          (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
      (∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
      osQuotientShiftOpNorm hΓ hbd 1 ≤ q_RG ∧
      (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          Real.exp (-2 * ((-Real.log q_RG) / δ_RG) * ((r : ℝ) * δ_RG)) *
            osQuotientNormSq hΓ Ψ) ∧
      ((osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0) ∧
        (0 < Γ none none 0 ↔
          ∃ c_RG : ℝ, 0 < c_RG ∧
            ∀ᶠ j in atTop,
              c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
                weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1)) ∧
      (∀ o : Option ι,
        osChannelClass hΓ o ≠ 0 →
          Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
          (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
          (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
            osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
              Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                osQuotientNormSq hΓ Ψ) ∧
          0 < (-Real.log q_RG) / d_RG ∧
          (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
          (-Real.log q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
          osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG ∧
          (-Real.log (Γ o o 0)) / δ_RG ≤ (2 * (-Real.log (Γ o o 0))) / d_RG) := by
  intro aseq kseq Mseq_c Lk_seq wk_seq O_oct O_ext F_ext Z_var
  have hN1 : 1 ≤ N := by omega
  have hlnq_pos : 0 < -Real.log q_RG := by
    have hlt0 : Real.log q_RG < 0 := Real.log_neg hq_pos hq_lt1
    linarith
  -- Step 1: Divergence of `kseq`, `M0_seq`, `Ls_seq`, and physical RG block-spacing window:
  have hk_top : Tendsto kseq atTop atTop :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.1
      hN1 hΛ hd_RG hβ_top
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  have hwin_ev : ∀ᶠ n in atTop,
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
        ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
    (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
      fun _ ⟨hp, hle⟩ =>
        (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 hp hle
  have hM0_top : Tendsto M0_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hpt hwn
    have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
          (2 * (M0_seq n : ℝ)) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (by positivity)
    have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith)
  have hLs_top : Tendsto Ls_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_space.eventually_ge_atTop (((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hps hwn
    have hprod : ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n =
        (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤ (Ls_seq n : ℝ) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (Nat.cast_nonneg _)
    have h1 : (R : ℝ) + 1 ≤ (Ls_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (Ls_seq n : ℝ) by linarith)
  -- Step 2: Uniform finite-volume coarse & physical-unit microscopic exponential clustering:
  have hclust_ev :
      ∀ᶠ n in atTop,
        (∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
          IsZeroSliceSpatialObservable O →
          Continuous O →
          ∀ {τ : ℕ}, τ ≤ M0_seq n →
            0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
            weightedConnectedCorrelator (wk_seq n) O τ ≤
              q_RG ^ τ * weightedVariance (wk_seq n) O) ∧
        (∀ {F : GaugeConfig N (Lk_seq n) → ℝ},
          IsZeroSliceSpatialObservable F →
          Continuous F →
          ∀ {t : ℕ}, t ≤ 2 ^ (kseq n - 1) * M0_seq n →
            0 ≤ sliceConnectedCorrelator N (Lk_seq n) (βseq n) F (2 * t) ∧
            sliceConnectedCorrelator N (Lk_seq n) (βseq n) F (2 * t) ≤
              sliceConnectedCorrelator N (Lk_seq n) (βseq n) F 0 *
                Real.exp (-((-Real.log q_RG) / d_RG) * (((2 * t : ℕ) : ℝ) * aseq n))) := by
    filter_upwards [hk_top.eventually_ge_atTop 1, hM0_top.eventually_ge_atTop 2,
      ha_pos_ev, hwin_ev, hcollar_ev] with n hk1 hM02 ha_pos ⟨_, hblk_le_d⟩ hcol
    have hm50_c := physicalBlockCollar_to_coarse_and_fine_clustering_m50
      (N := N) (M := Mseq_c n) hk1 rfl hM02 hq_pos hq_lt1 hcol
    refine ⟨fun {O} hO_zs hO_cont {τ} hτ => (hm50_c.2.1 hO_zs hO_cont).1 hτ, ?_⟩
    intro F hF_zs hF_cont t ht_le
    rcases hm50_c.2.2 hF_zs hF_cont ht_le with ⟨hnn, hbd⟩
    refine ⟨hnn, hbd.trans ?_⟩
    have hF0_nn : 0 ≤ sliceConnectedCorrelator N (Lk_seq n) (βseq n) F 0 := by
      simpa using (hm50_c.2.2 hF_zs hF_cont (Nat.zero_le _)).1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF0_nn
    have h2k_pos : (0 : ℝ) < ((2 ^ (kseq n) : ℕ) : ℝ) := by positivity
    have hblk_pos : (0 : ℝ) < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n := mul_pos h2k_pos ha_pos
    have hrate_le :
        (-Real.log q_RG) / d_RG ≤
          (-Real.log q_RG) / (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) :=
      div_le_div_of_nonneg_left (le_of_lt hlnq_pos) hblk_pos hblk_le_d
    have ht_phys_nn : 0 ≤ ((2 * t : ℕ) : ℝ) * aseq n :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_pos)
    have hm_rate := mul_le_mul_of_nonneg_right hrate_le ht_phys_nn
    have hrew_rhs :
        ((-Real.log q_RG) / (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)) *
          (((2 * t : ℕ) : ℝ) * aseq n) =
        ((-Real.log q_RG) / ((2 ^ (kseq n) : ℕ) : ℝ)) * ((2 * t : ℕ) : ℝ) := by
      field_simp [ne_of_gt h2k_pos, ne_of_gt ha_pos]
    rw [hrew_rhs] at hm_rate
    linarith
  -- Step 3: Compactness extraction of `φ₁` with `(2^{k_{φ₁(j)}}) * a_{φ₁(j)} → δ_RG ∈ [d_RG / 2, d_RG]`:
  have hwin_Icc_ev :
      ∀ᶠ n in atTop, ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∈ Set.Icc (d_RG / 2) d_RG :=
    hwin_ev.mono fun _ ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hwin_Icc_ev
  obtain ⟨δ_RG, ⟨hδ_lo, hδ_hi⟩, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    isCompact_Icc.tendsto_subseq
      (x := fun m : ℕ => ((2 ^ (kseq (m + N₀)) : ℕ) : ℝ) * aseq (m + N₀))
      (fun m => hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  let φ₁ : ℕ → ℕ := fun j => φ₀ j + N₀
  have hφ₁_mono : StrictMono φ₁ := fun a b hab => Nat.add_lt_add_right (hφ₀_mono hab) N₀
  have hmesh_φ₁ :
      Tendsto (fun j => ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j)) atTop (nhds δ_RG) :=
    hφ₀_lim
  have hδ_pos : 0 < δ_RG := lt_of_lt_of_le (half_pos hd_RG) hδ_lo
  -- Step 4: Observables `O_ext`, `F_ext`, `Z_var` and `exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound`:
  have hOext_zs : ∀ n o, IsZeroSliceSpatialObservable (O_ext n o) := by
    intro n o; cases o with
    | none => exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _
    | some α => exact hOch_zs n α
  have hOext_gauge : ∀ n o (γ : Site4D (Mseq_c n) → SUN N) V,
      O_ext n o (gaugeTransform γ V) = O_ext n o V := by
    intro n o; cases o with
    | none => exact zeroSliceOctahedralScalarPlaquette_gaugeTransform _
    | some α => exact hOch_gauge n α
  have hOext_cont : ∀ n o, Continuous (O_ext n o) := by
    intro n o; cases o with
    | none => exact continuous_zeroSliceOctahedralScalarPlaquette _
    | some α => exact hOch_cont n α
  let F0_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
    fun n o => O_ext n o ∘ pureRGDecimate (kseq n)
  have hF0_zs : ∀ n o, IsZeroSliceSpatialObservable (F0_ext n o) := fun n o =>
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := Mseq_c n)).1 (kseq n)).1 (hOext_zs n o)
  have hF0_cont : ∀ n o, Continuous (F0_ext n o) := fun n o =>
    (hOext_cont n o).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).1.2.1
  have hF0_gauge : ∀ n o Γ U, F0_ext n o (gaugeTransform Γ U) = F0_ext n o U := by
    intro n o Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (kseq n) (M := Mseq_c n)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F0_ext, Function.comp_apply]
    rw [hγ, hOext_gauge n o]
  let rseq_all : ℕ → Option ι → ℕ := fun n _ => 2 ^ (kseq n - 1)
  have hFext_win : ∀ (n : ℕ) (o : Option ι),
      IsMultiTimePosWindowObservable (rseq_all n o) (F_ext n o) := by
    intro n o
    have h0 : IsMultiTimePosWindowObservable 0 (F0_ext n o) :=
      isMultiTimePosWindowObservable_of_zeroSlice (hF0_zs n o) (hF0_cont n o) (hF0_gauge n o)
    have hLk0 : Lk_seq n 0 = 2 ^ (kseq n) * (2 * M0_seq n) :=
      rgScaleLattice_apply_m50 (kseq n) (Mseq_c n) 0
    have hM0_ge1 : 1 ≤ M0_seq n := NeZero.pos (M0_seq n)
    have haL : 2 ^ (kseq n - 1) + 0 < Lk_seq n 0 := by
      rw [hLk0, Nat.add_zero]
      exact two_pow_sub_one_lt_two_pow_two_mul_m50 (kseq n) (M0_seq n) hM0_ge1
    have hts := h0.timeShift (2 ^ (kseq n - 1)) haL
    rw [Nat.add_zero] at hts
    exact hts
  have hFext_eval : ∀ {n : ℕ}, 1 ≤ kseq n → 2 ≤ M0_seq n → 0 ≤ βseq n →
      ∀ (o : Option ι),
        wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) =
          weightedVariance (wk_seq n) (O_ext n o) ∧
        ∀ (r : ℕ),
          osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) =
            weightedConnectedCorrelator (wk_seq n) (O_ext n o) (r + 1) := by
    intro n hk1 hM02 hβ0 o
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
    have hvar :
        wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) =
          weightedVariance (wk_seq n) (O_ext n o) := by
      change wilsonVariance N (Lk_seq n) (βseq n)
        (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U)) = _
      rw [wilsonVariance_timeShiftConfig_m50, ← hm45_os.1.2.1]
    refine ⟨hvar, fun r => ?_⟩
    have heven_fine : Lk_seq n 0 = 2 * (2 ^ (kseq n) * M0_seq n) := by
      dsimp only [Lk_seq]
      rw [rgScaleLattice_apply_m50 (kseq n) (Mseq_c n) 0]
      change 2 ^ (kseq n) * (2 * M0_seq n) = 2 * (2 ^ (kseq n) * M0_seq n)
      ring
    unfold osCorrelator
    change osCrossCorrelator N (Lk_seq n) (βseq n)
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (r * 2 ^ (kseq n)) = _
    rw [osCrossCorrelator_timeShift]
    change osCorrelator N (Lk_seq n) (βseq n) (F0_ext n o)
      (2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n)) = _
    have hlag : 2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n) =
        2 ^ (kseq n) * (r + 1) := by
      rw [two_mul_two_pow_sub_one_m50 hk1]; ring
    rw [hlag,
      osCorrelator_eq_sliceConnectedCorrelator heven_fine (βseq n) (hF0_zs n o) (hF0_cont n o),
      ← hm45_os.1.2.2 (r + 1)]
  let L_φ₁ : ℕ → Fin 4 → ℕ := fun j => Lk_seq (φ₁ j)
  let Mfine_φ₁ : ℕ → ℕ := fun j => 2 ^ (kseq (φ₁ j)) * M0_seq (φ₁ j)
  have heven_φ₁ : ∀ j, L_φ₁ j 0 = 2 * Mfine_φ₁ j := by
    intro j
    dsimp only [L_φ₁, Lk_seq, Mfine_φ₁]
    rw [rgScaleLattice_apply_m50 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) 0]
    change 2 ^ (kseq (φ₁ j)) * (2 * M0_seq (φ₁ j)) = 2 * (2 ^ (kseq (φ₁ j)) * M0_seq (φ₁ j))
    ring
  have hβ_φ₁ : Tendsto (fun j => βseq (φ₁ j)) atTop atTop :=
    hβ_top.comp hφ₁_mono.tendsto_atTop
  have hphys_vol_φ₁ : ∀ μ : Fin 4,
      Tendsto (fun j => (L_φ₁ j μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) atTop atTop := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have h0 : (fun j => (L_φ₁ j 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) =
          fun j => ((2 ^ (kseq (φ₁ j)) * (2 * M0_seq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j) := by
        funext j; dsimp only [L_φ₁, Lk_seq, aseq]
        rw [rgScaleLattice_apply_m50 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) 0]
      rw [h0]; exact hphys_time.comp hφ₁_mono.tendsto_atTop
    · have hMc : ∀ j, Mseq_c (φ₁ j) μ = Ls_seq (φ₁ j) := by
        intro j; dsimp only [Mseq_c]; fin_cases μ <;> first | contradiction | rfl
      have hs : (fun j => (L_φ₁ j μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) =
          fun j => ((2 ^ (kseq (φ₁ j)) * Ls_seq (φ₁ j) : ℕ) : ℝ) * aseq (φ₁ j) := by
        funext j; dsimp only [L_φ₁, Lk_seq, aseq]
        rw [rgScaleLattice_apply_m50 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) μ, hMc j]
      rw [hs]; exact hphys_space.comp hφ₁_mono.tendsto_atTop
  have hR_phys_φ₁ :
      ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ j in atTop,
        ∀ o : Option ι,
          (rseq_all (φ₁ j) o : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j)) ≤ R_phys := by
    refine ⟨d_RG, le_of_lt hd_RG, ?_⟩
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually (ha_pos_ev.and hwin_ev))]
      with j ⟨ha_pos, _, hle_d⟩ o
    dsimp only [rseq_all]
    have hpow_le :
        ((2 ^ (kseq (φ₁ j) - 1) : ℕ) : ℝ) ≤ ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le (kseq (φ₁ j)) 1)
    exact (mul_le_mul_of_nonneg_right hpow_le (le_of_lt ha_pos)).trans hle_d
  have hZvar_bds_ev :
      ∀ᶠ n in atTop,
        ∀ o : Option ι,
          (Z_var n o) ^ 2 * wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) ≤ 1 ∧
          ∀ {r : ℕ}, r + 1 ≤ M0_seq n →
            0 ≤ (Z_var n o) ^ 2 *
              osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) ∧
            (Z_var n o) ^ 2 *
              osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) ≤
              q_RG ^ (r + 1) := by
    filter_upwards [hk_top.eventually_ge_atTop 1, hM0_top.eventually_ge_atTop 2,
      hβ_top.eventually_ge_atTop 0, hclust_ev]
      with n hk1 hM02 hβ0 ⟨hcoarse_cl, _⟩ o
    rcases hFext_eval hk1 hM02 hβ0 o with ⟨hvar_eq, hos_eq⟩
    have hvar_nn : 0 ≤ weightedVariance (wk_seq n) (O_ext n o) := by
      have hm45_os :=
        (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
          (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
      have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_ext n o) 0 =
          weightedVariance (wk_seq n) (O_ext n o) := by
        rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      exact hCc0 ▸ hm45_os.2.1 0
    have hZ_var_le1 : (Z_var n o) ^ 2 * weightedVariance (wk_seq n) (O_ext n o) ≤ 1 :=
      inv_sqrt_sq_mul_le_one_m50 hvar_nn
    refine ⟨by rwa [hvar_eq], fun {r} hr_le => ?_⟩
    rw [hos_eq r]
    rcases hcoarse_cl (hOext_zs n o) (hOext_cont n o) hr_le with ⟨hC_nn, hC_le⟩
    refine ⟨mul_nonneg (sq_nonneg _) hC_nn, ?_⟩
    calc (Z_var n o) ^ 2 * weightedConnectedCorrelator (wk_seq n) (O_ext n o) (r + 1)
        ≤ (Z_var n o) ^ 2 * (q_RG ^ (r + 1) * weightedVariance (wk_seq n) (O_ext n o)) :=
          mul_le_mul_of_nonneg_left hC_le (sq_nonneg _)
      _ = q_RG ^ (r + 1) * ((Z_var n o) ^ 2 * weightedVariance (wk_seq n) (O_ext n o)) := by ring
      _ ≤ q_RG ^ (r + 1) * 1 :=
          mul_le_mul_of_nonneg_left hZ_var_le1 (pow_nonneg (le_of_lt hq_pos) _)
      _ = q_RG ^ (r + 1) := mul_one _
  have hos_bd_φ₁ :
      ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ j in atTop,
        ∀ o : Option ι,
          (Z_var (φ₁ j) o) ^ 2 *
            osCorrelator N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o) 0 ≤ B_os := by
    refine ⟨q_RG, le_of_lt hq_pos, ?_⟩
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually
      ((hM0_top.eventually_ge_atTop 2).and hZvar_bds_ev))] with j ⟨hM02, hj⟩ o
    have h0 := ((hj o).2 (by omega : 0 + 1 ≤ M0_seq (φ₁ j))).2
    simpa only [Nat.zero_mul, zero_add, pow_one] using h0
  have huv_os_φ₁ : ∀ o : Option ι,
      Tendsto
        (fun j =>
          (((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) *
            Real.log
              (max 1
                ((Z_var (φ₁ j) o) ^ 2 *
                  wilsonVariance N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o)))) /
            (Mfine_φ₁ j : ℝ))
        atTop (nhds 0) := by
    intro o
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually hZvar_bds_ev)] with j hj
    have hmax1 :
        max 1 ((Z_var (φ₁ j) o) ^ 2 *
          wilsonVariance N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o)) = 1 :=
      max_eq_left (hj o).1
    rw [hmax1, Real.log_one, mul_zero, zero_div]
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    hN1 hΛ hδ_pos L_φ₁ Mfine_φ₁ heven_φ₁ (fun j => βseq (φ₁ j)) hβ_φ₁ hphys_vol_φ₁
    (fun j => 2 ^ (kseq (φ₁ j))) hmesh_φ₁
    (fun j o => rseq_all (φ₁ j) o) hR_phys_φ₁
    (fun j o => F_ext (φ₁ j) o) (fun j o => hFext_win (φ₁ j) o)
    (fun j o => Z_var (φ₁ j) o) hos_bd_φ₁ huv_os_φ₁ with
    ⟨ψ, Γ, hΓ, hbd, hψ_mono, hΓ_conv, hΓ_diag, hnorm_pos, hT0, hTcomp, hTsa, hTch, _hTcs⟩
  let φ : ℕ → ℕ := fun j => φ₁ (ψ j)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  -- Step 5: Diagonal & cross-channel bounds `0 ≤ Γ o o r ≤ q_RG ^ (r + 1)` and `|Γ o₁ o₂ r| ≤ q_RG ^ (r + 1)`:
  have hΓ_diag_qr : ∀ (o : Option ι) (r : ℕ), 0 ≤ Γ o o r ∧ Γ o o r ≤ q_RG ^ (r + 1) := by
    intro o r
    have hconv_r :
        Tendsto
          (fun j =>
            (Z_var (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
                (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o o r)) := by
      simpa only [sq, osCorrelator] using hΓ_conv o o r
    have hev_r :
        ∀ᶠ j in atTop,
          0 ≤ (Z_var (φ j) o) ^ 2 *
            osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
              (r * 2 ^ (kseq (φ j))) ∧
          (Z_var (φ j) o) ^ 2 *
            osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
              (r * 2 ^ (kseq (φ j))) ≤ q_RG ^ (r + 1) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (r + 1))),
        (hφ_mono.tendsto_atTop.eventually hZvar_bds_ev)] with j hr_le hj
      exact (hj o).2 hr_le
    exact ⟨ge_of_tendsto hconv_r (hev_r.mono fun _ h => h.1),
      le_of_tendsto hconv_r (hev_r.mono fun _ h => h.2)⟩
  have hΓ_cross_qr : ∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ q_RG ^ (r + 1) := by
    intro o₁ o₂ r
    have hsq_lim : (Γ o₁ o₂ r) ^ 2 ≤ Γ o₁ o₁ r * Γ o₂ o₂ r := by
      have hlhs :
          Tendsto
            (fun j =>
              ((Z_var (φ j) o₁ * Z_var (φ j) o₂) *
                osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                  (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2)
            atTop (nhds ((Γ o₁ o₂ r) ^ 2)) :=
        (hΓ_conv o₁ o₂ r).pow 2
      have hrhs :
          Tendsto
            (fun j =>
              ((Z_var (φ j) o₁) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                  (r * 2 ^ (kseq (φ j)))) *
              ((Z_var (φ j) o₂) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))))
            atTop (nhds (Γ o₁ o₁ r * Γ o₂ o₂ r)) := by
        have h1 :
            Tendsto
              (fun j =>
                (Z_var (φ j) o₁) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₁ o₁ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₁ o₁ r
        have h2 :
            Tendsto
              (fun j =>
                (Z_var (φ j) o₂) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₂ o₂ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₂ o₂ r
        exact h1.mul h2
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (max 2 (r + 1)))),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
        with j hk1 hM0_max hβ0
      have hM02 : 2 ≤ M0_seq (φ j) := le_trans (le_max_left _ _) hM0_max
      have hr_le : r + 1 ≤ M0_seq (φ j) := le_trans (le_max_right _ _) hM0_max
      have hpow1 : 1 ≤ 2 ^ (kseq (φ j)) := Nat.one_le_pow _ 2 (by decide)
      have hMf2 : 2 ≤ 2 ^ (kseq (φ j)) * M0_seq (φ j) := by nlinarith
      have heven_fine : Lk_seq (φ j) 0 = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j)) := by
        dsimp only [Lk_seq]
        rw [rgScaleLattice_apply_m50 (kseq (φ j)) (Mseq_c (φ j)) 0]
        change 2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j))
        ring
      have hcs := osCrossCorrelator_sq_le_mul heven_fine hMf2 hβ0
        (hFext_win (φ j) o₁) (hFext_win (φ j) o₂)
        (half_window_le_fine_half_m50 hk1 hM02 hr_le)
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg (Z_var (φ j) o₁ * Z_var (φ j) o₂))
      calc ((Z_var (φ j) o₁ * Z_var (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2
          = (Z_var (φ j) o₁ * Z_var (φ j) o₂) ^ 2 *
              (osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2 := by ring
        _ ≤ (Z_var (φ j) o₁ * Z_var (φ j) o₂) ^ 2 *
              (osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁) (r * 2 ^ (kseq (φ j))) *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))) := hm
        _ = ((Z_var (φ j) o₁) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                (r * 2 ^ (kseq (φ j)))) *
            ((Z_var (φ j) o₂) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                (r * 2 ^ (kseq (φ j)))) := by ring
    have h1 := hΓ_diag_qr o₁ r
    have h2 := hΓ_diag_qr o₂ r
    have hB_nn : 0 ≤ q_RG ^ (r + 1) := pow_nonneg (le_of_lt hq_pos) _
    have hprod_le : Γ o₁ o₁ r * Γ o₂ o₂ r ≤ (q_RG ^ (r + 1)) ^ 2 := by
      calc Γ o₁ o₁ r * Γ o₂ o₂ r
          ≤ (q_RG ^ (r + 1)) * (q_RG ^ (r + 1)) := mul_le_mul h1.2 h2.2 h2.1 hB_nn
        _ = (q_RG ^ (r + 1)) ^ 2 := by ring
    have habs_sq : |Γ o₁ o₂ r| ^ 2 ≤ (q_RG ^ (r + 1)) ^ 2 := by
      rw [sq_abs]; exact hsq_lim.trans hprod_le
    nlinarith [abs_nonneg (Γ o₁ o₂ r)]
  -- Step 6: Continuum log-convexity `(Γ o o 0)^2 ≤ Γ o o 1` and `(Γ o o 0)^(r + 1) ≤ Γ o o r`:
  have hΓ_sq_le_1 : ∀ o : Option ι, (Γ o o 0) ^ 2 ≤ Γ o o 1 := by
    intro o
    have hlhs :
        Tendsto
          (fun j =>
            ((Z_var (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0) ^ 2)
          atTop (nhds ((Γ o o 0) ^ 2)) := by
      have h0 :
          Tendsto
            (fun j =>
              (Z_var (φ j) o) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0)
            atTop (nhds (Γ o o 0)) := by
        simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv o o 0
      exact h0.pow 2
    have hrhs :
        Tendsto
          (fun j =>
            (Z_var (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) (2 ^ (kseq (φ j))))
          atTop (nhds (Γ o o 1)) := by
      simpa only [sq, osCorrelator, Nat.one_mul] using hΓ_conv o o 1
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
      (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
      (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
      with j hk1 hM02 hβ0
    rcases hFext_eval hk1 hM02 hβ0 o with ⟨_, hos_eq⟩
    have hos0 : osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0 =
        weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1 := by
      simpa using hos_eq 0
    have hos1 : osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) (2 ^ (kseq (φ j))) =
        weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 := by
      simpa using hos_eq 1
    rw [hos0, hos1]
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
        (hOext_zs (φ j) o) (hOext_gauge (φ j) o) (hOext_cont (φ j) o)
    have hCc0 : weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 0 =
        weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hvar_nn : 0 ≤ weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) :=
      hCc0 ▸ hm45_os.2.1 0
    have hC2_nn : 0 ≤ weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 :=
      hm45_os.2.1 2
    have hlc1 :
        (weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2 ≤
          weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 := by
      have h :
          (weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2 ≤
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) (1 - 1) *
              weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) (1 + 1) :=
        hm45_os.2.2.2.1 (by decide : 1 ≤ 1) (by omega : 1 ≤ M0_seq (φ j))
      simpa only [Nat.sub_self, Nat.reduceAdd, hCc0] using h
    have hZ_var_le1 :
        (Z_var (φ j) o) ^ 2 * weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) ≤ 1 :=
      inv_sqrt_sq_mul_le_one_m50 hvar_nn
    calc ((Z_var (φ j) o) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2
        = ((Z_var (φ j) o) ^ 2) ^ 2 *
            (weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2 := by ring
      _ ≤ ((Z_var (φ j) o) ^ 2) ^ 2 *
            (weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) *
              weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2) :=
          mul_le_mul_of_nonneg_left hlc1 (sq_nonneg _)
      _ = ((Z_var (φ j) o) ^ 2 * weightedVariance (wk_seq (φ j)) (O_ext (φ j) o)) *
            ((Z_var (φ j) o) ^ 2 *
              weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2) := by ring
      _ ≤ 1 * ((Z_var (φ j) o) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2) :=
          mul_le_mul_of_nonneg_right hZ_var_le1 (mul_nonneg (sq_nonneg _) hC2_nn)
      _ = (Z_var (φ j) o) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 := one_mul _
  have hΓ_pow_lb : ∀ (o : Option ι) (r : ℕ), (Γ o o 0) ^ (r + 1) ≤ Γ o o r := by
    intro o
    refine logConvex_pow_lower_bound_m50 (fun r => (hΓ_diag_qr o r).1) (hΓ_sq_le_1 o) fun r => ?_
    have h := (hΓ_diag o).2.1.logConvex (r + 1) (Nat.le_add_left 1 r)
    simpa only [Nat.add_sub_cancel] using h
  have hΓ_diag_full : ∀ o : Option ι,
      IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
        IsContinuumOSCorrelator (Γ o o) ∧
        Antitone (Γ o o) ∧
        0 ≤ Γ o o 0 ∧
        Γ o o 0 ≤ q_RG ∧
        (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
        ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r := by
    intro o
    refine ⟨(hΓ_diag o).1, (hΓ_diag o).2.1, (hΓ_diag o).2.2,
      (hΓ_diag_qr o 0).1, ?_, hΓ_sq_le_1 o, hΓ_pow_lb o⟩
    simpa only [zero_add, pow_one] using (hΓ_diag_qr o 0).2
  -- Step 7: Channel norms, `C = +1` vs. `C = -1` superselection, and universal `‖T_1‖_op ≤ q_RG < 1`:
  have hch_norm_eq : ∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0 := by
    intro o
    have h0 := hTch o o 0
    rw [hT0] at h0
    unfold osQuotientNormSq
    rw [h0, Complex.ofReal_re]
  have hsuper_orth :
      ∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0 := by
    intro α hodd_ev r
    have hzero_ev :
        (fun j =>
          (Z_var (φ j) none * Z_var (φ j) (some α)) *
            osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
              (F_ext (φ j) none) (F_ext (φ j) (some α)) (r * 2 ^ (kseq (φ j))))
        =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually hodd_ev)] with j hodd
      have hpure_cc := (multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry
        (N := N)).1 (kseq (φ j)) (M := Mseq_c (φ j))
      have heven_F : ∀ U : GaugeConfig N (Lk_seq (φ j)),
          F_ext (φ j) none (chargeConjConfig U) = F_ext (φ j) none U := by
        intro U
        dsimp only [F_ext, O_ext, Option.elim, O_oct]
        rw [← chargeConjConfig_timeShiftConfig_m50, hpure_cc.1,
          zeroSliceOctahedralScalarPlaquette_chargeConjConfig]
      have hodd_F : ∀ U : GaugeConfig N (Lk_seq (φ j)),
          F_ext (φ j) (some α) (chargeConjConfig U) = -F_ext (φ j) (some α) U := by
        intro U
        dsimp only [F_ext, O_ext, Option.elim]
        rw [← chargeConjConfig_timeShiftConfig_m50, hpure_cc.1, hodd]
      have hos0 := (osCrossCorrelator_eq_zero_of_chargeConj_even_odd
        (βseq (φ j)) heven_F hodd_F (r * 2 ^ (kseq (φ j)))).2
      rw [hos0, mul_zero]
    have hΓ0 : Γ none (some α) r = 0 :=
      tendsto_nhds_unique ((hΓ_conv none (some α) r).congr' hzero_ev) tendsto_const_nhds
    refine ⟨hΓ0, ?_⟩
    rw [hTch none (some α) r, hΓ0, Complex.ofReal_zero]
  have hdec_q : ∀ o₁ o₂ : Option ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℕ,
      |Γ o₁ o₂ r| ≤ C₀ * Real.exp (-(-Real.log q_RG) * (r : ℝ)) := by
    intro o₁ o₂
    refine ⟨q_RG, le_of_lt hq_pos, fun r => ?_⟩
    have hexp_eq : q_RG * Real.exp (-(-Real.log q_RG) * (r : ℝ)) = q_RG ^ (r + 1) := by
      have hmul : -(-Real.log q_RG) * (r : ℝ) = (r : ℝ) * Real.log q_RG := by ring
      rw [hmul, Real.exp_nat_mul, Real.exp_log hq_pos, pow_succ']
    rw [hexp_eq]
    exact hΓ_cross_qr o₁ o₂ r
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd (le_of_lt hlnq_pos) hdec_q with
    ⟨_, _, _, _, _, hTnorm_q⟩
  have hTnorm_phys : ∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
        Real.exp (-2 * ((-Real.log q_RG) / δ_RG) * ((r : ℝ) * δ_RG)) *
          osQuotientNormSq hΓ Ψ := by
    intro r Ψ
    have h := hTnorm_q r Ψ
    have harg : -2 * ((-Real.log q_RG) / δ_RG) * ((r : ℝ) * δ_RG) =
        -2 * (-Real.log q_RG) * (r : ℝ) := by
      field_simp [ne_of_gt hδ_pos]
    rw [harg, mul_comm]
    exact h
  have hT1_le_q : osQuotientShiftOpNorm hΓ hbd 1 ≤ q_RG := by
    refine ((osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.2 (le_of_lt hq_pos)).mpr
      fun Ψ => ?_
    have h := hTnorm_q 1 Ψ
    have hexp_q2 : Real.exp (-2 * (-Real.log q_RG) * ((1 : ℕ) : ℝ)) = q_RG ^ 2 := by
      have harg : -2 * (-Real.log q_RG) * ((1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * Real.log q_RG := by
        push_cast; ring
      rw [harg, Real.exp_nat_mul, Real.exp_log hq_pos]
    rw [hexp_q2, mul_comm] at h
    exact h
  -- Step 8: Unconditional 3-way `0^{++}` non-triviality `↔` equivalence on `o = none`:
  have hvar_oct_pos_ev :
      ∀ᶠ n in atTop, 0 < weightedVariance (wk_seq n) (O_oct n) := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hLs_top.eventually_ge_atTop 2,
      hβ_top.eventually_ge_atTop 2] with n hM02 hLs2 hβ2
    have hMc2 : ∀ α : Fin 4, 2 ≤ Mseq_c n α := by
      intro α; dsimp only [Mseq_c]; fin_cases α
      · change 2 ≤ 2 * M0_seq n; omega
      · exact hLs2
      · exact hLs2
      · exact hLs2
    have hβ0 : 0 ≤ βseq n := by linarith
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
        (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
    have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_oct n) 0 =
        weightedVariance (wk_seq n) (O_oct n) := by
      dsimp only [wk_seq, Lk_seq, O_oct]
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    rw [← hCc0]
    exact ((coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival
      hN (kseq n)).1.1 (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hMc2 hβ2
      (rfl : (0 : Site4D (Mseq_c n)) 0 = 0)).2.2.2 0
  have hiff_ne0 : osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0 := by
    constructor
    · intro hne
      have hne_norm : osQuotientNormSq hΓ (osChannelClass hΓ none) ≠ 0 :=
        fun hz => hne ((hnorm_pos (osChannelClass hΓ none)).2.mp hz)
      rw [hch_norm_eq none] at hne_norm
      exact lt_of_le_of_ne (hΓ_diag_qr none 0).1 (Ne.symm hne_norm)
    · intro hpos hz
      have h0 : osQuotientNormSq hΓ (osChannelClass hΓ none) = 0 :=
        (hnorm_pos (osChannelClass hΓ none)).2.mpr hz
      rw [hch_norm_eq none] at h0
      linarith
  have hratio_oct_conv :
      Tendsto
        (fun j =>
          weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 /
            weightedVariance (wk_seq (φ j)) (O_oct (φ j)))
        atTop (nhds (Γ none none 0)) := by
    have h0 :
        Tendsto
          (fun j =>
            (Z_var (φ j) none) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none) 0)
          atTop (nhds (Γ none none 0)) := by
      simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv none none 0
    refine h0.congr' ?_
    filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
      (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
      (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
      (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev)]
      with j hk1 hM02 hβ0 hvar_pos
    rcases hFext_eval hk1 hM02 hβ0 none with ⟨_, hos_eq⟩
    have hos0 : osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none) 0 =
        weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 := by
      have h := hos_eq 0
      dsimp only [O_ext, Option.elim] at h
      simpa using h
    rw [hos0]
    dsimp only [Z_var, O_ext, Option.elim]
    exact inv_sqrt_sq_mul_eq_div_m50 hvar_pos _
  have hiff_surv :
      0 < Γ none none 0 ↔
        ∃ c_RG : ℝ, 0 < c_RG ∧
          ∀ᶠ j in atTop,
            c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
              weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 := by
    constructor
    · intro hΓ_pos
      refine ⟨Γ none none 0 / 2, half_pos hΓ_pos, ?_⟩
      filter_upwards [hratio_oct_conv.eventually (Ioi_mem_nhds (half_lt_self hΓ_pos)),
        (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev)]
        with j hlt hvar_pos
      exact le_of_lt ((lt_div_iff₀ hvar_pos).mp hlt)
    · rintro ⟨c_RG, hc_pos, hsurv_φ⟩
      have hle_ev :
          ∀ᶠ j in atTop,
            c_RG ≤
              weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 /
                weightedVariance (wk_seq (φ j)) (O_oct (φ j)) := by
        filter_upwards [hsurv_φ, (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev)]
          with j hj hvar_pos
        exact (le_div_iff₀ hvar_pos).mpr hj
      exact lt_of_lt_of_le hc_pos (ge_of_tendsto hratio_oct_conv hle_ev)
  -- Step 9: Automatic spectral-gap sandwich whenever ANY channel `o : Option ι` satisfies `osChannelClass hΓ o ≠ 0`:
  have hch_sandwich :
      ∀ o : Option ι,
        osChannelClass hΓ o ≠ 0 →
          Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
          (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
          (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
            osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
              Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                osQuotientNormSq hΓ Ψ) ∧
          0 < (-Real.log q_RG) / d_RG ∧
          (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
          (-Real.log q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
          osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG ∧
          (-Real.log (Γ o o 0)) / δ_RG ≤ (2 * (-Real.log (Γ o o 0))) / d_RG := by
    intro o ho_ne
    have hne_norm : osQuotientNormSq hΓ (osChannelClass hΓ o) ≠ 0 :=
      fun hz => ho_ne ((hnorm_pos (osChannelClass hΓ o)).2.mp hz)
    rw [hch_norm_eq o] at hne_norm
    have hΓ0_pos : 0 < Γ o o 0 := lt_of_le_of_ne (hΓ_diag_qr o 0).1 (Ne.symm hne_norm)
    have hnorm_T1 :
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd 1 (osChannelClass hΓ o)) = Γ o o 2 := by
      unfold osQuotientNormSq
      rw [hTsa 1, hTcomp 1 1, show 1 + 1 = 2 by decide, hTch o o 2, Complex.ofReal_re]
    have hpt1 := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.1 (osChannelClass hΓ o)
    rw [hnorm_T1, hch_norm_eq o] at hpt1
    have hpow2 : (Γ o o 0) ^ 3 ≤ Γ o o 2 := hΓ_pow_lb o 2
    have hsq_le : (Γ o o 0) ^ 2 ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 := by
      have hm : (Γ o o 0) ^ 2 * Γ o o 0 ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 * Γ o o 0 := by
        calc (Γ o o 0) ^ 2 * Γ o o 0
            = (Γ o o 0) ^ 3 := by ring
          _ ≤ Γ o o 2 := hpow2
          _ ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 * Γ o o 0 := hpt1
      exact le_of_mul_le_mul_right hm hΓ0_pos
    have hT1_nn : 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 :=
      (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).1
    have hΓ0_le_T1 : Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 := by
      calc Γ o o 0
          = Real.sqrt ((Γ o o 0) ^ 2) := (Real.sqrt_sq (le_of_lt hΓ0_pos)).symm
        _ ≤ Real.sqrt ((osQuotientShiftOpNorm hΓ hbd 1) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = osQuotientShiftOpNorm hΓ hbd 1 := Real.sqrt_sq hT1_nn
    have hT1_pos : 0 < osQuotientShiftOpNorm hΓ hbd 1 := lt_of_lt_of_le hΓ0_pos hΓ0_le_T1
    have hTn_pow : ∀ r : ℕ,
        osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r :=
      osQuotientShiftOpNorm_eq_pow hΓ hbd ⟨osChannelClass hΓ o, ho_ne⟩
    have hT_gap_dec : ∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
            osQuotientNormSq hΓ Ψ := by
      intro r Ψ
      have hpt := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd r).2.2.1 Ψ
      rw [hTn_pow r] at hpt
      have hpow_eq :
          ((osQuotientShiftOpNorm hΓ hbd 1) ^ r) ^ 2 =
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) := by
        conv_lhs => rw [← Real.exp_log hT1_pos]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        unfold osQuotientSpectralGap
        congr 1; push_cast; field_simp [ne_of_gt hδ_pos]
      rwa [hpow_eq] at hpt
    have hΓ0_lt1 : Γ o o 0 < 1 := lt_of_le_of_lt (hΓ_diag_full o).2.2.2.2.1 hq_lt1
    have hlnΓ0_pos : 0 < -Real.log (Γ o o 0) := by
      have hlt0 : Real.log (Γ o o 0) < 0 := Real.log_neg hΓ0_pos hΓ0_lt1
      linarith
    have hlo_d : (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG :=
      div_le_div_of_nonneg_left (le_of_lt hlnq_pos) hδ_pos hδ_hi
    have hq_le_gap : (-Real.log q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG := by
      unfold osQuotientSpectralGap
      have hlog := Real.log_le_log hT1_pos hT1_le_q
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
    have hgap_le_Γ0 : osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG := by
      unfold osQuotientSpectralGap
      have hlog := Real.log_le_log hΓ0_pos hΓ0_le_T1
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
    have hhi_d : (-Real.log (Γ o o 0)) / δ_RG ≤ (2 * (-Real.log (Γ o o 0))) / d_RG := by
      rw [div_le_div_iff₀ hδ_pos hd_RG]
      nlinarith
    exact ⟨hΓ0_le_T1, hTn_pow, hT_gap_dec, div_pos hlnq_pos hd_RG,
      hlo_d, hq_le_gap, hgap_le_Γ0, hhi_d⟩
  exact ⟨hclust_ev,
    ⟨φ, δ_RG, Γ, hΓ, hbd,
      hφ_mono, hδ_lo, hδ_hi, hmesh_φ₁.comp hψ_mono.tendsto_atTop,
      hΓ_conv, hΓ_cross_qr, hΓ_diag_full,
      hnorm_pos, hch_norm_eq, hT0, hTcomp, hTsa, hTch, hsuper_orth,
      hT1_le_q, hTnorm_phys,
      ⟨hiff_ne0, hiff_surv⟩, hch_sandwich⟩⟩

/-- **Section 3 Public Theorem — Single-Input (`c_RG`-Free & Per-Channel-Hypothesis-Free)
Physical-Scale 3D Collar Contraction to Multi-Channel `OSQuotientSpace` Continuum Mass-Gap Theorem
& Exact `0^{++}` Non-Triviality Equivalence (`↔`)**:
1. **Single-Input Variance-Normalized Multi-Channel `OSQuotientSpace` Construction & Exact 3-Way
   `0^{++}` Non-Triviality `↔` Equivalence**:
   Along any weak-coupling continuum scaling sequence `βseq → +∞` (`2 ≤ N`) with macroscopic 4D
   physical torus volume `(2^{k_n} · 2 M_{0,n}) a_n → +∞`, `(2^{k_n} · L_{s,n}) a_n → +∞` at
   `k_n = dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (β_n))`, given **solely**
   physical-block (`2^{k_n}`) 3D spatial-collar conditional-variance contraction (`0 < q_RG < 1`)
   — with **zero `c_RG` assumption** and **zero per-channel decay assumptions** on any finite
   auxiliary zero-slice gauge-invariant channel family `O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ`:
   - Establishes eventual all-channel coarse exponential clustering
     `C^{w_{k_n}}_O(τ) ≤ q_RG^τ · Var_{w_{k_n}}(O)` (`∀ τ ≤ M_{0,n}`) together with **simultaneous
     microscopic `1 × 1` fine-lattice physical-unit exponential clustering**
     `C_F(2 t) ≤ C_F(0) · exp(-((-ln q_RG) / d_RG) · (2 t · a_n))` at uniform physical mass rate
     `(-ln q_RG) / d_RG > 0`;
   - Under uniform equal-time coarse-variance normalization
     `Z_var n o = (Var_{w_{k_n}}(O_ext n o))^{-1/2}`, extracts a single subsequence `φ`, physical
     RG block spacing `δ_RG ∈ [d_RG / 2, d_RG]`, and continuum multi-channel OS Gram family `Γ`
     (`hΓ : IsJointMultiChannelOSGramFamily Γ`, `hbd`) with `|Γ o₁ o₂ r| ≤ q_RG^(r + 1)`,
     `(Γ o o 0)^(r + 1) ≤ Γ o o r`, `osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0`, exact
     `C = +1` vs. `C = -1` Hilbert-space superselection orthogonality, universal contraction
     `osQuotientShiftOpNorm hΓ hbd 1 ≤ q_RG < 1`, **exact 3-way `0^{++}` non-triviality
     equivalence**
     `osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0 ↔ ∃ c_RG > 0, ∀ᶠ j, c_RG · Var_{w_{k_{φ(j)}}}(O_oct) ≤ C^{w_{k_{φ(j)}}}_{O_oct}(1)`,
     and automatic two-sided all-sector spectral-gap sandwich
     `0 < (-ln q_RG) / d_RG ≤ (-ln q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ (-ln (Γ o o 0)) / δ_RG ≤ (2 (-ln (Γ o o 0))) / d_RG`
     whenever **any** channel `o : Option ι` survives (`osChannelClass hΓ o ≠ 0`).
2. **Per-Channel-Hypothesis-Free Continuous-Time `H_cont` + `OSQuotientSpace` Corollary**:
   Combining physical-block 3D spatial-collar contraction (`0 < q_RG < 1`) with unit-step coarse
   `0^{++}` survival `c_RG · Var_{w_{k_n}}(O_oct) ≤ C^{w_{k_n}}_{O_oct}(1)` (`0 < c_RG < 1`)
   yields the complete 96-element `O_h × ℤ_2^C` continuous-time `H_cont` + multi-channel
   `OSQuotientSpace hΓ` unification (`Γ none none r = H_cont (r · δ_RG)`, `c_RG ≤ ‖T_1‖_op ≤ q_RG < 1`,
   `0 < (-ln q_RG) / d_RG ≤ (-ln q_RG) / δ_RG ≤ Δ_OS(δ_RG) ≤ m_gap ≤ (-ln c_RG) / δ_RG ≤ (2 (-ln c_RG)) / d_RG`)
   with **zero per-channel decay hypotheses** on `O_ch`. -/
theorem physicalScaleCollar_varianceNormalized_osQuotient_and_nontriviality_iff
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ {Λ_L d_RG q_RG : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < q_RG → q_RG < 1 →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)],
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            ∀ s : ℕ, s < M0_seq n →
              HasSpatialCollarConditionalVarianceFloor N (Lk_seq n)
                (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (kseq n)) (2 ^ (kseq n)) (βseq n) q_RG) →
          let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
            fun n o => Option.elim o (O_oct n) (O_ch n)
          let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
            fun n o U =>
              O_ext n o
                (pureRGDecimate (kseq n)
                  (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
          let Z_var : ℕ → Option ι → ℝ :=
            fun n o => (Real.sqrt (weightedVariance (wk_seq n) (O_ext n o)))⁻¹
          (∀ᶠ n in atTop,
            (∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
              IsZeroSliceSpatialObservable O →
              Continuous O →
              ∀ {τ : ℕ}, τ ≤ M0_seq n →
                0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
                weightedConnectedCorrelator (wk_seq n) O τ ≤
                  q_RG ^ τ * weightedVariance (wk_seq n) O) ∧
            (∀ {F : GaugeConfig N (Lk_seq n) → ℝ},
              IsZeroSliceSpatialObservable F →
              Continuous F →
              ∀ {t : ℕ}, t ≤ 2 ^ (kseq n - 1) * M0_seq n →
                0 ≤ sliceConnectedCorrelator N (Lk_seq n) (βseq n) F (2 * t) ∧
                sliceConnectedCorrelator N (Lk_seq n) (βseq n) F (2 * t) ≤
                  sliceConnectedCorrelator N (Lk_seq n) (βseq n) F 0 *
                    Real.exp (-((-Real.log q_RG) / d_RG) * (((2 * t : ℕ) : ℝ) * aseq n)))) ∧
          ∃ (φ : ℕ → ℕ) (δ_RG : ℝ)
            (Γ : Option ι → Option ι → ℕ → ℝ)
            (hΓ : IsJointMultiChannelOSGramFamily Γ)
            (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
            StrictMono φ ∧
            d_RG / 2 ≤ δ_RG ∧
            δ_RG ≤ d_RG ∧
            Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              Tendsto
                (fun j =>
                  (Z_var (φ j) o₁ * Z_var (φ j) o₂) *
                    osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                      (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                atTop (nhds (Γ o₁ o₂ r))) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ q_RG ^ (r + 1)) ∧
            (∀ o : Option ι,
              IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
                IsContinuumOSCorrelator (Γ o o) ∧
                Antitone (Γ o o) ∧
                0 ≤ Γ o o 0 ∧
                Γ o o 0 ≤ q_RG ∧
                (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
                ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r) ∧
            (∀ Ψ : OSQuotientSpace hΓ,
              0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
            (∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0) ∧
            (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
            (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
            (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
              osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              osQuotientInner hΓ (osChannelClass hΓ o₁)
                (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
            (∀ α : ι,
              (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                O_ch n α (chargeConjConfig V) = -O_ch n α V) →
              ∀ r : ℕ,
                Γ none (some α) r = 0 ∧
                osQuotientInner hΓ (osChannelClass hΓ none)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ q_RG ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * ((-Real.log q_RG) / δ_RG) * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            ((osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0) ∧
              (0 < Γ none none 0 ↔
                ∃ c_RG : ℝ, 0 < c_RG ∧
                  ∀ᶠ j in atTop,
                    c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
                      weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1)) ∧
            (∀ o : Option ι,
              osChannelClass hΓ o ≠ 0 →
                Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
                (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
                (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
                  osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                    Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                      osQuotientNormSq hΓ Ψ) ∧
                0 < (-Real.log q_RG) / d_RG ∧
                (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
                (-Real.log q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
                osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG ∧
                (-Real.log (Γ o o 0)) / δ_RG ≤ (2 * (-Real.log (Γ o o 0))) / d_RG)) ∧
    (∀ {Λ_L d_RG q_RG c_RG : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < q_RG → q_RG < 1 → 0 < c_RG → c_RG < 1 →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)],
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let Lseq : ℕ → Fin 4 → ℕ := fun n =>
          spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * Ls_seq n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
          O_oct n ∘ spIsoPureRGDecimate (kseq n)
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            c_RG * weightedVariance (wk_seq n) (O_oct n) ≤
              weightedConnectedCorrelator (wk_seq n) (O_oct n) 1) →
          (∀ᶠ n in atTop,
            ∀ s : ℕ, s < M0_seq n →
              HasSpatialCollarConditionalVarianceFloor N (Lk_seq n)
                (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (kseq n)) (2 ^ (kseq n)) (βseq n) q_RG) →
          let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
            fun n o => Option.elim o (O_oct n) (O_ch n)
          let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
            fun n o U =>
              O_ext n o
                (pureRGDecimate (kseq n)
                  (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
          let Z_ext : ℕ → Option ι → ℝ :=
            fun n o =>
              Option.elim o
                ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
                (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
          Fintype.card OctahedralGroup48 = 48 ∧
          Fintype.card OctahedralChargeGroup96 = 96 ∧
          (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
            F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
          ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
            (Γ : Option ι → Option ι → ℕ → ℝ)
            (hΓ : IsJointMultiChannelOSGramFamily Γ)
            (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
            StrictMono φ ∧
            d_RG / 2 ≤ δ_RG ∧
            δ_RG ≤ d_RG ∧
            Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              Tendsto
                (fun j =>
                  (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                    osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                      (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                atTop (nhds (Γ o₁ o₂ r))) ∧
            (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
            Γ none none 0 = 1 ∧
            c_RG ≤ Γ none none 1 ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ q_RG ^ r) ∧
            Continuous H_cont ∧
            (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
            (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
              0 ≤ H_cont s - H_cont t ∧
                H_cont s - H_cont t ≤ ((-Real.log c_RG) / δ_RG) * (t - s)) ∧
            (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                  (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
            (∀ t : ℝ, 0 ≤ t →
              0 < H_cont t ∧
                Real.exp (-((-Real.log c_RG) / δ_RG) * t) ≤ H_cont t ∧
                H_cont t ≤ Real.exp (-((-Real.log q_RG) / δ_RG) * t)) ∧
            (∀ Ψ : OSQuotientSpace hΓ,
              0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
            osChannelClass hΓ none ≠ 0 ∧
            osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
            (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
            (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
            (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
              osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              osQuotientInner hΓ (osChannelClass hΓ o₁)
                (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
            (∀ α : ι,
              (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                O_ch n α (chargeConjConfig V) = -O_ch n α V) →
              ∀ r : ℕ,
                Γ none (some α) r = 0 ∧
                osQuotientInner hΓ (osChannelClass hΓ none)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
            c_RG ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ q_RG ∧
            (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            (∃ m_gap : ℝ,
              0 < (-Real.log q_RG) / d_RG ∧
              (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
              (-Real.log q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
              osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
              m_gap ≤ (-Real.log c_RG) / δ_RG ∧
              (-Real.log c_RG) / δ_RG ≤ (2 * (-Real.log c_RG)) / d_RG ∧
              Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
              (∀ Δt : ℝ, 0 < Δt →
                Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                  atTop (nhds m_gap)) ∧
              Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap))) := by
  refine ⟨?_, ?_⟩
  · intro Λ_L d_RG q_RG hΛ hd_RG hq_pos hq_lt1
      ι _ βseq hβ_top M0_seq Ls_seq _ _
      aseq kseq Mseq_c Lk_seq wk_seq O_oct
      O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcollar_ev
    exact varianceNormalized_collar_osQuotient_m50 hN hΛ hd_RG hq_pos hq_lt1
      βseq hβ_top M0_seq Ls_seq O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcollar_ev
  · intro Λ_L d_RG q_RG c_RG hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1
      ι _ βseq hβ_top M0_seq Ls_seq _ _
      aseq kseq Mseq_c Lk_seq Lseq wk_seq O_oct F_phys
      O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcoarse_surv hcollar_ev
    have hclust_ev := (varianceNormalized_collar_osQuotient_m50 hN hΛ hd_RG hq_pos hq_lt1
      βseq hβ_top M0_seq Ls_seq O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcollar_ev).1
    have hmid_oct : ∀ᶠ n in atTop,
        weightedConnectedCorrelator (wk_seq n) (O_oct n) (M0_seq n) ≤
          q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (O_oct n) :=
      hclust_ev.mono fun n hn =>
        (hn.1 (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _)
          (continuous_zeroSliceOctahedralScalarPlaquette _) le_rfl).2
    have hmid_ch : ∀ α : ι, ∀ᶠ n in atTop,
        weightedConnectedCorrelator (wk_seq n) (O_ch n α) (M0_seq n) ≤
          q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (O_ch n α) :=
      fun α => hclust_ev.mono fun n hn =>
        (hn.1 (hOch_zs n α) (hOch_cont n α) le_rfl).2
    exact (dyadicPhysicalRGScale_susceptibility_and_osQuotient_continuum_massGap_bridge.{_, 0} hN).1
      hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1 βseq hβ_top M0_seq Ls_seq
      O_ch hOch_zs hOch_gauge hOch_cont hphys_time hphys_space
      hcoarse_surv hmid_oct hmid_ch

end TruthMines.YangMills4DMassGap
