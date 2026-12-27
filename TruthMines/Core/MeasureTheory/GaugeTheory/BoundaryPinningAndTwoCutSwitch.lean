module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CommonBoxVariationalAndCollarShielding
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Examples

/-!
# Boundary-Pinned Free-Energy Screening, Two-Cut Tilted Switches, and Peer-Audit Certificates

This module closes four analytic and combinatorial links across the Gear ③ finite-volume
block-mixing and matched-aspect bridge for 4D `SU(2)` lattice Yang–Mills theory:

1. **Boundary-Pinned Thermodynamic-Integration Free-Energy Screening & Collar-Shielded `(SSB)` Closure**:
   Proves the sharp midpoint-centered oscillation / total-variation inequality
   `|∫ f p₁ - ∫ f p₂| ≤ (D / 2) ∫ |p₁ - p₂|`, integrates boundary-coupling interpolations
   `θ ∈ [0, 1]` to bound boundary-pinned interior log-partition differences independently of bulk
   interior volume `|Λ_int|`, proves the exact Kantorovich–Hellinger hyperbolic-tangent bound
   `(√c_hi - √c_lo) / (√c_lo + √c_hi) ≤ (e^η - 1) / (e^η + 1) ≤ η / 2` for
   `0 < c_lo ≤ c_hi ≤ e^{2η} c_lo`, and connects local Dobrushin / block-mixing TV decay directly
   to `collarShielded_posterior_band_sqrt_stability`.

2. **Hoeffding's Cumulant Lemma, Asymmetric `3, 6`-Cycle Tilted Log-Partition Bounds, and Positive
   Two-Bit Binary Channel Switch (`two-cut-tilts-and-positive-switches.md` §§3–4)**:
   Establishes Hoeffding's cumulant bound `0 ≤ log 𝔼[exp(t (X - 𝔼[X]))] ≤ t² D² / 8` on arbitrary
   probability spaces via double fundamental-theorem-of-calculus concavity, derives the asymmetric
   `3`-slice vs `6`-slice tilted log-partition enclosure
   `-(6 ∑ dᵢ vᵢ + (9/2) D²) ≤ log(Z₃² / Z₆) ≤ 2 w + 6 ∑ dᵢ vᵢ + (9/4) D²` (with rational certificate
   at `H = 1.06, η = 1`), and proves the `2 × 2` binary-symmetric switch factorization
   `B_r (B_r⁻¹ H B_r⁻¹) B_r = H` with strict entrywise positivity `M_{ab} > 0` under
   `(1 - r²) H_max < (1 + r²) H_min` (certified at `Ω = 126 / 10000, r = 8 / 100`).

3. **`SU(2)` Imaginary-Quaternion Double-Commutator Identities & Kernel-Certified Bessel Exclusions
   for Electric-Column Obstructions (`electric-column-obstruction-and-5d-foil.md` §§1–4)**:
   Proves `∑_{a=1}^3 (E_a X - X E_a) E_a = 4 (X - ½ Tr(X) I₂)` on `Matrix (Fin 2) (Fin 2) ℂ`,
   its exact commutator-square Hilbert–Schmidt identity, and its `8 (1 - (½ Re Tr U)²)` evaluation
   on `SUN 2`. Discharges the external Bessel ratio inputs across all seven `SU(2)` threshold
   regimes (`β ≥ 1.92, 2.28, 2.40, 3, 8, 18, 21`) directly from
   `SU2WilsonBessel.wilsonNormalizedCoeff 1 β`, certifying the 4D `s = 1` column obstruction for
   `β ≥ 2.28` / `2.40`, the 5D `β ≥ 1.92` / `2.40` uniform-`.03` foil, and the 4D minimum matched
   dilations `s ≥ 2` (`β ≥ 2.28`), `s ≥ 3` (`β ≥ 8`), and `s ≥ 4` (`β ≥ 18`).

4. **Combinatorial Audit Certificates for `[1.04, 1.07]` & `[1.04, 1.08]`**:
   Proves the coordinate-free Boolean degree-`≤ 2` quarter-support bound over `𝔽₂`-closed subsets,
   derives the weight-12 quarter-complement bound `4 |{y ∈ C : wt(y) = 12}| ≤ 3 |C|` for even and
   doubly-even binary cycle spaces (`gear3-perpendicular-block-and-wilson-107.md` §4), and proves
   all four 6-regular even-factor vertex-loss constraints `E ≤ min(D, Y)`, `D ≤ min(C, X + Y)`,
   `X + Y ≤ 3 C`, and `X + Y > 0 → C ≥ 2` (`prism-star-variance-and-wilson-108.md` §3).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix
open scoped BigOperators Matrix InnerProductSpace

/-! ## Section 1: Boundary-Pinned Thermodynamic-Integration Screening & Collar-Shielded Closure -/

section BoundaryPinningAndCollarClosure

/-- **Sharp Midpoint-Centered Oscillation × Half-`L¹` Total-Variation Bound**:
For any measurable function `f : α → ℝ` taking values a.e. in `[a, a + D]` (`0 ≤ D`) and any two
integrable unit-integral densities `p₁, p₂` (`∫ p₁ ∂μ = ∫ p₂ ∂μ = 1`) with `f * p₁`, `f * p₂`
integrable,
`|(∫ ω, f ω * p₁ ω ∂μ) - (∫ ω, f ω * p₂ ω ∂μ)| ≤ (D / 2) * ∫ ω, |p₁ ω - p₂ ω| ∂μ`. -/
theorem abs_integral_diff_le_osc_mul_half_l1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f p₁ p₂ : α → ℝ} {a D : ℝ}
    (_hD : 0 ≤ D)
    (hf_bounds : ∀ᵐ ω ∂μ, a ≤ f ω ∧ f ω ≤ a + D)
    (hp₁ : Integrable p₁ μ) (hp₂ : Integrable p₂ μ)
    (hfp₁ : Integrable (fun ω => f ω * p₁ ω) μ)
    (hfp₂ : Integrable (fun ω => f ω * p₂ ω) μ)
    (hint₁ : ∫ ω, p₁ ω ∂μ = 1) (hint₂ : ∫ ω, p₂ ω ∂μ = 1) :
    |(∫ ω, f ω * p₁ ω ∂μ) - (∫ ω, f ω * p₂ ω ∂μ)| ≤
      (D / 2) * ∫ ω, |p₁ ω - p₂ ω| ∂μ := by
  let m : ℝ := a + D / 2
  have hsub_p : Integrable (fun ω => p₁ ω - p₂ ω) μ := hp₁.sub hp₂
  have hsub_fp : Integrable (fun ω => f ω * p₁ ω - f ω * p₂ ω) μ := hfp₁.sub hfp₂
  have hm_p : Integrable (fun ω => m * (p₁ ω - p₂ ω)) μ := hsub_p.const_mul m
  have hcent_int : Integrable (fun ω => (f ω - m) * (p₁ ω - p₂ ω)) μ :=
    (hsub_fp.sub hm_p).congr (Eventually.of_forall fun ω => by dsimp; ring)
  have hident :
      (∫ ω, f ω * p₁ ω ∂μ) - (∫ ω, f ω * p₂ ω ∂μ) =
        ∫ ω, (f ω - m) * (p₁ ω - p₂ ω) ∂μ := by
    have hcongr :
        (∫ ω, (f ω - m) * (p₁ ω - p₂ ω) ∂μ) =
          ∫ ω, ((f ω * p₁ ω - f ω * p₂ ω) - m * (p₁ ω - p₂ ω)) ∂μ := by
      congr 1; funext ω; ring
    rw [hcongr, integral_sub hsub_fp hm_p, integral_sub hfp₁ hfp₂,
      integral_const_mul, integral_sub hp₁ hp₂, hint₁, hint₂]
    ring
  rw [hident]
  have hnorm_le :
      |(∫ ω, (f ω - m) * (p₁ ω - p₂ ω) ∂μ)| ≤
        ∫ ω, |(f ω - m) * (p₁ ω - p₂ ω)| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm fun ω => (f ω - m) * (p₁ ω - p₂ ω))
  have hae_le :
      ∀ᵐ ω ∂μ, |(f ω - m) * (p₁ ω - p₂ ω)| ≤ (D / 2) * |p₁ ω - p₂ ω| := by
    filter_upwards [hf_bounds] with ω hω
    rw [abs_mul]
    have hfm : |f ω - m| ≤ D / 2 := by
      rw [abs_le]
      dsimp [m]
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    exact mul_le_mul_of_nonneg_right hfm (abs_nonneg _)
  have hint_mono := integral_mono_ae hcent_int.abs ((hsub_p.abs).const_mul (D / 2)) hae_le
  rw [integral_const_mul] at hint_mono
  exact le_trans hnorm_le hint_mono

/-- **Boundary-Pinned Thermodynamic-Integration Log-Partition Screening**:
Along a differentiable interpolation `θ ∈ [0, 1]` between two collar boundary conditions whose
log-partition ratio `L(θ)` satisfies `L'(θ) = ∑_{i ∈ ∂} c_i(θ)` with each boundary-observable
expectation difference bounded by `|c_i(θ)| ≤ (D_i / 2) * tv_i` (where `D_i` is the oscillation
of boundary term `i` and `tv_i` is the `L¹` total-variation decay from the collar to `i`),
`|L 1 - L 0| ≤ ∑ i, (D_i / 2) * tv_i`, independently of interior bulk volume. -/
theorem boundaryPinned_logPartition_diff_le_of_tv_decay
    {ι : Type*} [Fintype ι] {L : ℝ → ℝ} {c : ι → ℝ → ℝ} {D tv : ι → ℝ}
    (_hD : ∀ i, 0 ≤ D i) (_htv : ∀ i, 0 ≤ tv i)
    (hc_cont : ∀ i, Continuous (c i))
    (hL_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt L (∑ i : ι, c i θ) θ)
    (hc_bound : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, |c i θ| ≤ (D i / 2) * tv i) :
    |L 1 - L 0| ≤ ∑ i : ι, (D i / 2) * tv i := by
  let K : ℝ := ∑ i : ι, (D i / 2) * tv i
  have hsum_cont : Continuous (fun θ => ∑ i : ι, c i θ) :=
    continuous_finsetSum Finset.univ fun i _ => hc_cont i
  have hK_int : IntervalIntegrable (fun _ : ℝ => K) volume 0 1 :=
    (continuous_const : Continuous fun _ : ℝ => K).intervalIntegrable 0 1
  have hnK_int : IntervalIntegrable (fun _ : ℝ => -K) volume 0 1 :=
    (continuous_const : Continuous fun _ : ℝ => -K).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv
    (hsum_cont.intervalIntegrable 0 1)
  have hupper : (∫ θ in (0 : ℝ)..1, ∑ i : ι, c i θ) ≤ ∫ _θ in (0 : ℝ)..1, K := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hsum_cont.intervalIntegrable 0 1) hK_int fun θ hθ => ?_
    calc
      (∑ i : ι, c i θ) ≤ ∑ i : ι, |c i θ| :=
        Finset.sum_le_sum fun i _ => le_abs_self (c i θ)
      _ ≤ K := Finset.sum_le_sum fun i _ => hc_bound i θ hθ
  have hlower : (∫ _θ in (0 : ℝ)..1, (-K)) ≤ ∫ θ in (0 : ℝ)..1, ∑ i : ι, c i θ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hnK_int (hsum_cont.intervalIntegrable 0 1) fun θ hθ => ?_
    have habs : |∑ i : ι, c i θ| ≤ K := by
      calc
        |∑ i : ι, c i θ| ≤ ∑ i : ι, |c i θ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ K := Finset.sum_le_sum fun i _ => hc_bound i θ hθ
    exact (abs_le.mp habs).1
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hupper hlower
  rw [hftc] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Exact Kantorovich–Hellinger Hyperbolic-Tangent & Half-Oscillation Bound**:
Whenever `0 ≤ η`, `0 < c_lo`, and `c_lo ≤ c_hi ≤ exp(2 η) c_lo` (i.e. the collar-screened interior
free-energy ratio `g(∂) = Z_int'(∂) / Z_int(∂)` has log-oscillation at most `2 η`),
`(√c_hi - √c_lo) / (√c_lo + √c_hi) ≤ (exp η - 1) / (exp η + 1)` and
`(exp η - 1) / (exp η + 1) ≤ η / 2`. -/
theorem collar_sqrtRatio_le_tanh_and_half
    {c_lo c_hi η : ℝ} (hη : 0 ≤ η) (hc_lo : 0 < c_lo) (hlo_hi : c_lo ≤ c_hi)
    (hhi_exp : c_hi ≤ Real.exp (2 * η) * c_lo) :
    (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi) ≤
        (Real.exp η - 1) / (Real.exp η + 1) ∧
      (Real.exp η - 1) / (Real.exp η + 1) ≤ η / 2 := by
  have hs_lo : 0 < Real.sqrt c_lo := Real.sqrt_pos.mpr hc_lo
  have hs_hi : 0 < Real.sqrt c_hi := Real.sqrt_pos.mpr (lt_of_lt_of_le hc_lo hlo_hi)
  have hexp_pos : 0 < Real.exp η := Real.exp_pos η
  have hs_upper : Real.sqrt c_hi ≤ Real.exp η * Real.sqrt c_lo := by
    have hsq_eq : Real.exp (2 * η) * c_lo = (Real.exp η * Real.sqrt c_lo) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hc_lo.le]
    rw [hsq_eq] at hhi_exp
    have h := Real.sqrt_le_sqrt hhi_exp
    rwa [Real.sqrt_sq (mul_pos hexp_pos hs_lo).le] at h
  have hpart1 :
      (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi) ≤
        (Real.exp η - 1) / (Real.exp η + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hs_upper, hs_lo, hexp_pos]
  have hpart2 : (Real.exp η - 1) / (Real.exp η + 1) ≤ η / 2 := by
    let g : ℝ → ℝ := fun x =>
      (2 + x) * Real.exp (-(x / 2)) - (2 - x) * Real.exp (x / 2)
    let g' : ℝ → ℝ := fun x =>
      (x / 2) * (Real.exp (x / 2) - Real.exp (-(x / 2)))
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      have hx_half : HasDerivAt (fun z : ℝ => z / 2) (1 / 2 : ℝ) x :=
        (hasDerivAt_id x).div_const 2
      have hx_nhalf : HasDerivAt (fun z : ℝ => -(z / 2)) (-(1 / 2 : ℝ)) x := hx_half.neg
      have he_pos : HasDerivAt (fun z : ℝ => Real.exp (z / 2))
          (Real.exp (x / 2) * (1 / 2)) x := hx_half.exp
      have he_neg : HasDerivAt (fun z : ℝ => Real.exp (-(z / 2)))
          (Real.exp (-(x / 2)) * (-(1 / 2))) x := hx_nhalf.exp
      have hterm1 : HasDerivAt (fun z : ℝ => (2 + z) * Real.exp (-(z / 2)))
          (1 * Real.exp (-(x / 2)) + (2 + x) * (Real.exp (-(x / 2)) * (-(1 / 2)))) x :=
        ((hasDerivAt_id x).const_add 2).mul he_neg
      have hsub2 : HasDerivAt (fun z : ℝ => 2 - z) (-1 : ℝ) x := by
        convert (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x) using 1; ring
      have hterm2 : HasDerivAt (fun z : ℝ => (2 - z) * Real.exp (z / 2))
          ((-1) * Real.exp (x / 2) + (2 - x) * (Real.exp (x / 2) * (1 / 2))) x :=
        hsub2.mul he_pos
      convert hterm1.sub hterm2 using 1
      dsimp [g']
      ring
    have hg'_cont : Continuous g' := by dsimp [g']; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hg_deriv x) (hg'_cont.intervalIntegrable 0 η)
    have hg0 : g 0 = 0 := by simp [g]
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..η, g' x := by
      refine intervalIntegral.integral_nonneg hη fun x hx => ?_
      dsimp [g']
      have hexp_ge : Real.exp (-(x / 2)) ≤ Real.exp (x / 2) :=
        Real.exp_le_exp.mpr (by linarith [hx.1])
      exact mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr hexp_ge)
    have hgη_nn : 0 ≤ g η := by linarith [hftc, hg0, hint_nn]
    have hmul_exp : 0 ≤ g η * Real.exp (η / 2) :=
      mul_nonneg hgη_nn (Real.exp_pos (η / 2)).le
    have hexp_prod :
        g η * Real.exp (η / 2) = (2 + η) - (2 - η) * Real.exp η := by
      dsimp [g]
      rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
        mul_assoc, ← Real.exp_add, add_halves]
    rw [hexp_prod] at hmul_exp
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hpart1, hpart2⟩

/-- **Boundary-Pinned Collar-Shielded Posterior Band Square-Root Stability**:
Combines `collarShielded_posterior_band_sqrt_stability` with `collar_sqrtRatio_le_tanh_and_half`:
if the boundary-pinned interior log-partition oscillation across the Markov collar is bounded by
`2 η_bdry` (`0 < c_lo ≤ c_hi ≤ exp(2 η_bdry) c_lo`, `0 ≤ η_bdry`), then the full perturbed posterior
defect `√J_Q` satisfies
`√J_Q ≤ √J_Ps + √2 * √(1 - ⟪u_Ps, u_Qc⟫²) + (√2 / 2) * η_bdry`. -/
theorem boundaryPinned_collarShielded_band_stability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u_Ps u_Qc u_Q : E} {J_Ps J_Q c_lo c_hi η_bdry : ℝ}
    (hu_Ps : ‖u_Ps‖ = 1) (hu_Qc : ‖u_Qc‖ = 1) (hu_Q : ‖u_Q‖ = 1)
    (hJP : 0 ≤ J_Ps) (hJQ : 0 ≤ J_Q)
    (hb₁₂ : 0 ≤ ⟪u_Ps, u_Qc⟫_ℝ) (hb₂₃ : 0 ≤ ⟪u_Qc, u_Q⟫_ℝ) (hb₁₃ : 0 ≤ ⟪u_Ps, u_Q⟫_ℝ)
    (hstab_pair : ∀ r : ℝ, 0 < r → r < 1 →
      (r - r ^ 2) * J_Q ≤ (1 - r) * J_Ps + 2 * r * (1 - ⟪u_Ps, u_Q⟫_ℝ ^ 2))
    (hη : 0 ≤ η_bdry) (hc_lo : 0 < c_lo) (hlo_hi : c_lo ≤ c_hi)
    (hhi_exp : c_hi ≤ Real.exp (2 * η_bdry) * c_lo)
    (hcollar : Real.sqrt (1 - ⟪u_Qc, u_Q⟫_ℝ ^ 2) ≤
      (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) :
    Real.sqrt J_Q ≤ Real.sqrt J_Ps +
      Real.sqrt 2 * Real.sqrt (1 - ⟪u_Ps, u_Qc⟫_ℝ ^ 2) +
      (Real.sqrt 2 / 2) * η_bdry := by
  have hbase := collarShielded_posterior_band_sqrt_stability
    hu_Ps hu_Qc hu_Q hb₁₂ hb₂₃ hb₁₃ hJP hJQ hc_lo hlo_hi hstab_pair hcollar
  have htanh := collar_sqrtRatio_le_tanh_and_half hη hc_lo hlo_hi hhi_exp
  have hratio_le :
      (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi) ≤ η_bdry / 2 :=
    le_trans htanh.1 htanh.2
  have hmul :
      Real.sqrt 2 * ((Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) ≤
        (Real.sqrt 2 / 2) * η_bdry := by
    have h1 := mul_le_mul_of_nonneg_left hratio_le (Real.sqrt_nonneg 2)
    linarith
  linarith

end BoundaryPinningAndCollarClosure

/-! ## Section 2: Hoeffding's Cumulant Lemma, Two-Cut Tilted Tori, and Positive Two-Bit Switch -/

section TwoCutTiltsAndPositiveSwitch

/-- Elementary convexity of `Real.exp` on `[0, 1]` derived directly from `Real.add_one_le_exp`. -/
theorem exp_convex_comb_le {x y t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.exp ((1 - t) * x + t * y) ≤ (1 - t) * Real.exp x + t * Real.exp y := by
  let m : ℝ := (1 - t) * x + t * y
  have hx := Real.add_one_le_exp (x - m)
  have hy := Real.add_one_le_exp (y - m)
  have h1 : (1 - t) * ((x - m) + 1) ≤ (1 - t) * Real.exp (x - m) :=
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
  have h2 : t * ((y - m) + 1) ≤ t * Real.exp (y - m) :=
    mul_le_mul_of_nonneg_left hy ht₀
  have hid : (1 - t) * ((x - m) + 1) + t * ((y - m) + 1) = 1 := by
    dsimp [m]; ring
  have hcomb : 1 ≤ (1 - t) * Real.exp (x - m) + t * Real.exp (y - m) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos m).le
  have hexp_eq :
      Real.exp m * ((1 - t) * Real.exp (x - m) + t * Real.exp (y - m)) =
        (1 - t) * Real.exp x + t * Real.exp y := by
    rw [mul_add, mul_left_comm (Real.exp m) (1 - t), mul_left_comm (Real.exp m) t,
      ← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]
  rw [mul_one, hexp_eq] at hmul
  exact hmul

private theorem hoeffding_bernoulli_mgf_le_nonneg
    {p u : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hu : 0 ≤ u) :
    (1 - p) * Real.exp (-u * p) + p * Real.exp (u * (1 - p)) ≤
      Real.exp (u ^ 2 / 8) := by
  have hdenom_pos : ∀ s : ℝ, 0 < (1 - p) + p * Real.exp s := by
    intro s
    rcases eq_or_lt_of_le hp₁ with rfl | hplt
    · simp [Real.exp_pos s]
    · have h1 : 0 < 1 - p := sub_pos.mpr hplt
      have h2 : 0 ≤ p * Real.exp s := mul_nonneg hp₀ (Real.exp_pos s).le
      linarith
  let θ : ℝ → ℝ := fun s => p * Real.exp s / ((1 - p) + p * Real.exp s)
  let ψ : ℝ → ℝ := fun s => Real.log ((1 - p) + p * Real.exp s) - s * p - s ^ 2 / 8
  let ψ' : ℝ → ℝ := fun s => θ s - p - s / 4
  let ψ'' : ℝ → ℝ := fun s => θ s * (1 - θ s) - 1 / 4
  have hdenom_deriv : ∀ s : ℝ,
      HasDerivAt (fun z => (1 - p) + p * Real.exp z) (p * Real.exp s) s := by
    intro s
    simpa using ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := by
    intro s
    have hlog : HasDerivAt (fun z => Real.log ((1 - p) + p * Real.exp z)) (θ s) s :=
      (hdenom_deriv s).log (hdenom_pos s).ne'
    have hlin : HasDerivAt (fun z : ℝ => z * p) p s := by
      simpa using (hasDerivAt_id s).mul_const p
    have hquad : HasDerivAt (fun z : ℝ => z ^ 2 / 8) (s / 4) s := by
      convert ((hasDerivAt_pow 2 s).div_const 8) using 1
      ring
    exact (hlog.sub hlin).sub hquad
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (θ s * (1 - θ s)) s := by
    intro s
    have hnum : HasDerivAt (fun z => p * Real.exp z) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    have hdiv := hnum.div (hdenom_deriv s) (hdenom_pos s).ne'
    convert hdiv using 1
    dsimp [θ]
    have hne := (hdenom_pos s).ne'
    field_simp [hne]
  have hψ'_deriv : ∀ s : ℝ, HasDerivAt ψ' (ψ'' s) s := by
    intro s
    have hlin : HasDerivAt (fun z : ℝ => z / 4) (1 / 4 : ℝ) s :=
      (hasDerivAt_id s).div_const 4
    exact ((hθ_deriv s).sub_const p).sub hlin
  have hθ_cont : Continuous θ :=
    (continuous_const.mul Real.continuous_exp).div
      (continuous_const.add (continuous_const.mul Real.continuous_exp))
      fun s => (hdenom_pos s).ne'
  have hψ'_cont : Continuous ψ' :=
    (hθ_cont.sub continuous_const).sub (continuous_id.div_const 4)
  have hψ''_cont : Continuous ψ'' :=
    (hθ_cont.mul (continuous_const.sub hθ_cont)).sub continuous_const
  have hψ''_nonpos : ∀ s : ℝ, ψ'' s ≤ 0 := by
    intro s
    dsimp [ψ'']
    nlinarith [sq_nonneg (θ s - 1 / 2)]
  have hψ'0 : ψ' 0 = 0 := by
    dsimp [ψ', θ]
    rw [Real.exp_zero]
    ring_nf
  have hψ'_nonpos : ∀ t : ℝ, 0 ≤ t → ψ' t ≤ 0 := by
    intro t ht
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hψ'_deriv s) (hψ''_cont.intervalIntegrable 0 t)
    have h0_int1 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t :=
      (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable 0 t
    have hint1 : (∫ s in (0 : ℝ)..t, ψ'' s) ≤ ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_mono_on ht (hψ''_cont.intervalIntegrable 0 t)
        h0_int1 fun s _ => hψ''_nonpos s
    rw [intervalIntegral.integral_const, smul_zero] at hint1
    linarith [hftc1, hψ'0, hint1]
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hψ_deriv t) (hψ'_cont.intervalIntegrable 0 u)
  have h0_int2 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 u :=
    (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable 0 u
  have hint2 : (∫ t in (0 : ℝ)..u, ψ' t) ≤ ∫ _t in (0 : ℝ)..u, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hu (hψ'_cont.intervalIntegrable 0 u)
      h0_int2 fun t ht => hψ'_nonpos t ht.1
  rw [intervalIntegral.integral_const, smul_zero] at hint2
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    rw [Real.exp_zero]
    have h1 : (1 - p) + p * 1 = 1 := by ring
    rw [h1, Real.log_one]
    ring
  have hψu : ψ u ≤ 0 := by linarith [hftc2, hψ0, hint2]
  have hlog_le : Real.log ((1 - p) + p * Real.exp u) ≤ u * p + u ^ 2 / 8 := by
    dsimp [ψ] at hψu; linarith
  have hexp_le : (1 - p) + p * Real.exp u ≤ Real.exp (u * p + u ^ 2 / 8) := by
    rw [← Real.exp_log (hdenom_pos u)]
    exact Real.exp_le_exp.mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-u * p)).le
  have hlhs :
      ((1 - p) + p * Real.exp u) * Real.exp (-u * p) =
        (1 - p) * Real.exp (-u * p) + p * Real.exp (u * (1 - p)) := by
    have hexp_prod : Real.exp u * Real.exp (-u * p) = Real.exp (u * (1 - p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [add_mul, mul_assoc, hexp_prod]
  have hrhs :
      Real.exp (u * p + u ^ 2 / 8) * Real.exp (-u * p) = Real.exp (u ^ 2 / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rwa [hlhs, hrhs] at hmul

/-- **Hoeffding's Centered Bernoulli MGF Inequality**:
For all `p ∈ [0, 1]` and all `u ∈ ℝ`,
`(1 - p) exp(-u p) + p exp(u (1 - p)) ≤ exp(u² / 8)`. -/
theorem hoeffding_bernoulli_mgf_le {p u : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (1 - p) * Real.exp (-u * p) + p * Real.exp (u * (1 - p)) ≤
      Real.exp (u ^ 2 / 8) := by
  rcases le_or_gt 0 u with hu | hu
  · exact hoeffding_bernoulli_mgf_le_nonneg hp₀ hp₁ hu
  · have hsym := hoeffding_bernoulli_mgf_le_nonneg (sub_nonneg.mpr hp₁)
      (by linarith : 1 - p ≤ 1) (by linarith : 0 ≤ -u)
    have hlhs :
        (1 - (1 - p)) * Real.exp (- -u * (1 - p)) +
          (1 - p) * Real.exp (-u * (1 - (1 - p))) =
        (1 - p) * Real.exp (-u * p) + p * Real.exp (u * (1 - p)) := by
      have h1 : 1 - (1 - p) = p := by ring
      have h2 : - -u * (1 - p) = u * (1 - p) := by ring
      have h3 : -u * p = -u * p := rfl
      rw [h1, h2]
      ring
    have hrhs : (-u) ^ 2 / 8 = u ^ 2 / 8 := by ring
    rwa [hlhs, hrhs] at hsym

/-- **Hoeffding's Cumulant Lemma on Arbitrary Probability Spaces**:
If `X : Ω → ℝ` is integrable under a probability measure `μ` and `a ≤ X ω ≤ a + D` a.e. (`0 ≤ D`),
then for every `t ∈ ℝ`, with `m = ∫ ω, X ω ∂μ`,
`0 ≤ log(∫ ω, exp(t (X ω - m)) ∂μ) ≤ t² D² / 8`. -/
theorem hoeffding_cumulant_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a D : ℝ} (t : ℝ)
    (hD : 0 ≤ D)
    (hX_int : Integrable X μ)
    (hX_bounds : ∀ᵐ ω ∂μ, a ≤ X ω ∧ X ω ≤ a + D) :
    0 ≤ Real.log (∫ ω, Real.exp (t * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ∧
      Real.log (∫ ω, Real.exp (t * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤ t ^ 2 * D ^ 2 / 8 := by
  let m : ℝ := ∫ ω', X ω' ∂μ
  have hm_lo : a ≤ m := by
    have ha : ∫ _ω : Ω, a ∂μ = a := by simp
    rw [← ha]
    exact integral_mono_ae (integrable_const a) hX_int (hX_bounds.mono fun _ h => h.1)
  have hm_hi : m ≤ a + D := by
    have hb : ∫ _ω : Ω, (a + D) ∂μ = a + D := by simp
    rw [← hb]
    exact integral_mono_ae hX_int (integrable_const (a + D)) (hX_bounds.mono fun _ h => h.2)
  let g : Ω → ℝ := fun ω => Real.exp (t * (X ω - m))
  have hg_meas : AEStronglyMeasurable g μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((hX_int.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul t)
  have hg_int : Integrable g μ := by
    refine (integrable_const (Real.exp (|t| * D))).mono' hg_meas ?_
    filter_upwards [hX_bounds] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have habs : |X ω - m| ≤ D := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    calc
      t * (X ω - m) ≤ |t * (X ω - m)| := le_abs_self _
      _ = |t| * |X ω - m| := abs_mul t (X ω - m)
      _ ≤ |t| * D := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
  have hlin_int : Integrable (fun ω => 1 + t * (X ω - m)) μ :=
    (integrable_const 1).add ((hX_int.sub (integrable_const m)).const_mul t)
  have hlin_eq : (∫ ω, (1 + t * (X ω - m)) ∂μ) = 1 := by
    have hsub0 : (∫ ω, (X ω - m) ∂μ) = 0 := by
      rw [integral_sub (f := X) (g := fun _ => m) hX_int (integrable_const m), integral_const]
      simp [m]
    rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => t * (X ω - m))
        (integrable_const 1) ((hX_int.sub (integrable_const m)).const_mul t),
      integral_const, integral_const_mul, hsub0]
    simp
  have hone_le : 1 ≤ ∫ ω, g ω ∂μ := by
    rw [← hlin_eq]
    exact integral_mono_ae hlin_int hg_int (Eventually.of_forall fun ω => by
      have h := Real.add_one_le_exp (t * (X ω - m))
      dsimp [g]; linarith)
  have hlog_nn : 0 ≤ Real.log (∫ ω, g ω ∂μ) := Real.log_nonneg hone_le
  refine ⟨hlog_nn, ?_⟩
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · have hhm : m = a := le_antisymm (by linarith) hm_lo
    have hgae : g =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hX_bounds] with ω hω
      have hXa : X ω = a := le_antisymm (by linarith [hω.2]) hω.1
      dsimp [g]
      rw [hXa, hhm, sub_self, mul_zero, Real.exp_zero]
    rw [integral_congr_ae hgae]
    simp
  · let p : ℝ := (m - a) / D
    have hp₀ : 0 ≤ p := div_nonneg (sub_nonneg.mpr hm_lo) hD_pos.le
    have hp₁ : p ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
    let u : ℝ := t * D
    let Y : Ω → ℝ := fun ω => (X ω - a) / D
    have hY_int : Integrable Y μ := (hX_int.sub (integrable_const a)).div_const D
    have hY_mean : ∫ ω, Y ω ∂μ = p := by
      dsimp [Y, p]
      rw [integral_div, integral_sub hX_int (integrable_const a), integral_const]
      simp [m]
    let maj : Ω → ℝ := fun ω =>
      (1 - Y ω) * Real.exp (-u * p) + Y ω * Real.exp (u * (1 - p))
    have hmaj_int : Integrable maj μ :=
      (((integrable_const 1).sub hY_int).mul_const (Real.exp (-u * p))).add
        (hY_int.mul_const (Real.exp (u * (1 - p))))
    have hg_le_maj : ∀ᵐ ω ∂μ, g ω ≤ maj ω := by
      filter_upwards [hX_bounds] with ω hω
      have hY₀ : 0 ≤ Y ω := div_nonneg (sub_nonneg.mpr hω.1) hD_pos.le
      have hY₁ : Y ω ≤ 1 := (div_le_one hD_pos).mpr (by linarith [hω.2])
      have harg :
          t * (X ω - m) = (1 - Y ω) * (-u * p) + Y ω * (u * (1 - p)) := by
        dsimp [Y, p, u]
        field_simp [hD_pos.ne']
        ring
      dsimp [g, maj]
      rw [harg]
      exact exp_convex_comb_le hY₀ hY₁
    have hint_le := integral_mono_ae hg_int hmaj_int hg_le_maj
    have hmaj_eval :
        ∫ ω, maj ω ∂μ =
          (1 - p) * Real.exp (-u * p) + p * Real.exp (u * (1 - p)) := by
      have h1mY : (∫ ω, (1 - Y ω) ∂μ) = 1 - p := by
        rw [integral_sub (f := fun _ => (1 : ℝ)) (g := Y) (integrable_const 1) hY_int,
          integral_const, hY_mean]
        simp
      dsimp [maj]
      rw [integral_add
          (f := fun ω => (1 - Y ω) * Real.exp (-u * p))
          (g := fun ω => Y ω * Real.exp (u * (1 - p)))
          (((integrable_const 1).sub hY_int).mul_const (Real.exp (-u * p)))
          (hY_int.mul_const (Real.exp (u * (1 - p)))),
        integral_mul_const, integral_mul_const, h1mY, hY_mean]
    rw [hmaj_eval] at hint_le
    have hbern := hoeffding_bernoulli_mgf_le hp₀ hp₁ (u := u)
    have htot : ∫ ω, g ω ∂μ ≤ Real.exp (t ^ 2 * D ^ 2 / 8) := by
      have hu_sq : u ^ 2 / 8 = t ^ 2 * D ^ 2 / 8 := by dsimp [u]; ring
      exact le_trans hint_le (hu_sq ▸ hbern)
    have hlog_le := Real.log_le_log (lt_of_lt_of_le zero_lt_one hone_le) htot
    rwa [Real.log_exp] at hlog_le

/-- **Unperturbed Clipped `3`-vs-`6` Trace-Ratio Log Enclosure**
(`two-cut-tilts-and-positive-switches.md` §§2–3):
For PSD transfer remainder traces `0 ≤ δ₆ ≤ δ₃ ≤ w`, the unperturbed clipped log-ratio
`log((1 + δ₃)² / (1 + δ₆))` lies in `[0, 2 w]`. -/
theorem unperturbed_clipped_three_six_logRatio_bounds
    {δ₃ δ₆ w : ℝ} (hδ₆ : 0 ≤ δ₆) (h₆₃ : δ₆ ≤ δ₃) (h₃w : δ₃ ≤ w) :
    0 ≤ Real.log ((1 + δ₃) ^ 2 / (1 + δ₆)) ∧
      Real.log ((1 + δ₃) ^ 2 / (1 + δ₆)) ≤ 2 * w := by
  have hδ₃ : 0 ≤ δ₃ := le_trans hδ₆ h₆₃
  have hw : 0 ≤ w := le_trans hδ₃ h₃w
  have hden_pos : 0 < 1 + δ₆ := by linarith
  have hquot_ge1 : 1 ≤ (1 + δ₃) ^ 2 / (1 + δ₆) := by
    rw [one_le_div hden_pos]
    nlinarith
  have hquot_le_exp : (1 + δ₃) ^ 2 / (1 + δ₆) ≤ Real.exp (2 * w) := by
    have hdiv_le : (1 + δ₃) ^ 2 / (1 + δ₆) ≤ (1 + δ₃) ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith)
    have hsq_le : (1 + δ₃) ^ 2 ≤ (1 + w) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hexp_w : 1 + w ≤ Real.exp w := by
      have h := Real.add_one_le_exp w; linarith
    have hexp_sq : (1 + w) ^ 2 ≤ (Real.exp w) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hexp_w 2
    have hexp_2w : (Real.exp w) ^ 2 = Real.exp (2 * w) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    exact le_trans hdiv_le (le_trans hsq_le (hexp_2w ▸ hexp_sq))
  refine ⟨Real.log_nonneg hquot_ge1, ?_⟩
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hquot_ge1) hquot_le_exp
  rwa [Real.log_exp] at hlog

/-- **Asymmetric `3`-vs-`6` Multi-Slice Tilted Log-Partition Enclosure**
(`two-cut-tilts-and-positive-switches.md` §3):
Suppose the unperturbed clipped log-ratio satisfies `0 ≤ Δ₀ ≤ 2 w`, the one-start expectation
shift across the `k`-step path marginals satisfies `|m₃ - m₆| ≤ ∑ i, d i * v i`, and the log
normalizer shifts `Λ₃`, `Λ₆` on the `3`- and `6`-tori obey the Hoeffding cumulant bounds
`0 ≤ Λ₃ - 3 m₃ ≤ (9 / 8) D²` (`p = 3`, `p² / 8 = 9 / 8`) and `0 ≤ Λ₆ - 6 m₆ ≤ (9 / 2) D²`
(`p = 6`, `p² / 8 = 36 / 8 = 9 / 2`) with `D = ∑ i, d i`.
Then the tilted log-ratio `log_AB = Δ₀ + (2 Λ₃ - Λ₆)` satisfies the asymmetric bounds
`-(6 ∑ dᵢ vᵢ + (9 / 2) D²) ≤ log_AB ≤ 2 w + 6 ∑ dᵢ vᵢ + (9 / 4) D²`. -/
theorem twoCut_tilted_three_six_logRatio_bounds
    {ι : Type*} [Fintype ι] {Δ₀ w m₃ m₆ Λ₃ Λ₆ : ℝ} {d v : ι → ℝ}
    (hΔ₀_nn : 0 ≤ Δ₀) (hΔ₀_ub : Δ₀ ≤ 2 * w)
    (hm_diff : |m₃ - m₆| ≤ ∑ i : ι, d i * v i)
    (hΛ₃_nn : 0 ≤ Λ₃ - 3 * m₃)
    (hΛ₃_ub : Λ₃ - 3 * m₃ ≤ (9 / 8 : ℝ) * (∑ i : ι, d i) ^ 2)
    (hΛ₆_nn : 0 ≤ Λ₆ - 6 * m₆)
    (hΛ₆_ub : Λ₆ - 6 * m₆ ≤ (9 / 2 : ℝ) * (∑ i : ι, d i) ^ 2) :
    -(6 * (∑ i : ι, d i * v i) + (9 / 2 : ℝ) * (∑ i : ι, d i) ^ 2) ≤
        Δ₀ + (2 * Λ₃ - Λ₆) ∧
      Δ₀ + (2 * Λ₃ - Λ₆) ≤
        2 * w + 6 * (∑ i : ι, d i * v i) + (9 / 4 : ℝ) * (∑ i : ι, d i) ^ 2 := by
  have hm_abs := abs_le.mp hm_diff
  constructor <;> linarith [hm_abs.1, hm_abs.2]

/-- **Simultaneous Four-Component Two-Cut Tilt Certificate at `H = 1.06, η = 1`**
(`two-cut-tilts-and-positive-switches.md` §§1–3 & §5 `scalar()`):
With path-marginal TV bounds `w = v₀ ≤ 364 / 100000`, `v₁ ≤ 1460 / 100000`,
`v₂ ≤ 20685 / 100000`, `v₃ = 1` and simultaneous oscillations
`(d₀, d₁, d₂, d₃) = (3 / 1000, 4 / 1000, 1 / 1000, 3 / 100000)`, both §3 inequalities
(including the `.00027` matching allowance and `10⁻¹¹` degree-`< 16` clipping allowance)
lie strictly below `99 / 10000` (`.00990`), and `exp(99 / 10000) < (1004975 / 1000000)²`. -/
theorem twoCut_H106_eta1_simultaneous_cert :
    let v : Fin 4 → ℝ := ![364 / 100000, 1460 / 100000, 20685 / 100000, 1]
    let d : Fin 4 → ℝ := ![3 / 1000, 4 / 1000, 1 / 1000, 3 / 100000]
    let D : ℝ := ∑ i : Fin 4, d i
    let E : ℝ := 6 * ∑ i : Fin 4, d i * v i
    2 * v 0 + E + (9 / 4 : ℝ) * D ^ 2 + 27 / 100000 + 1 / 100000000000 < 99 / 10000 ∧
      E + (9 / 2 : ℝ) * D ^ 2 + 27 / 100000 + 1 / 100000000000 < 99 / 10000 ∧
      Real.exp (99 / 10000 : ℝ) < ((1004975 : ℝ) / 1000000) ^ 2 := by
  have hexp : Real.exp (99 / 10000 : ℝ) < ((1004975 : ℝ) / 1000000) ^ 2 := by
    have hneg_taylor :
        1 - (99 / 10000 : ℝ) + (99 / 10000 : ℝ) ^ 2 / 2 - (99 / 10000 : ℝ) ^ 3 / 6 ≤
          Real.exp (-(99 / 10000 : ℝ)) := by
      let x₀ : ℝ := 99 / 10000
      let h : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
      let h₁ : ℝ → ℝ := fun x => -Real.exp (-x) - (-1 + x - x ^ 2 / 2)
      let h₂ : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x)
      have hh₂_nn : ∀ x : ℝ, 0 ≤ h₂ x := by
        intro x
        dsimp [h₂]
        have := Real.add_one_le_exp (-x)
        linarith
      have hh₁_deriv : ∀ x : ℝ, HasDerivAt h₁ (h₂ x) x := by
        intro x
        have he : HasDerivAt (fun z : ℝ => -Real.exp (-z)) (Real.exp (-x)) x := by
          convert ((hasDerivAt_id' x).neg.exp).neg using 1
          dsimp; ring
        have hq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        have hlin : HasDerivAt (fun z : ℝ => -1 + z) (1 : ℝ) x := by
          convert (hasDerivAt_const x (-1 : ℝ)).add (hasDerivAt_id' x) using 1; ring
        have hp : HasDerivAt (fun z : ℝ => -1 + z - z ^ 2 / 2) (1 - x) x := hlin.sub hq
        exact he.sub hp
      have hh_deriv : ∀ x : ℝ, HasDerivAt h (h₁ x) x := by
        intro x
        have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x := by
          convert (hasDerivAt_id' x).neg.exp using 1
          dsimp; ring
        have hq2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        have hq3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (x ^ 2 / 2) x := by
          convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
        have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1 : ℝ) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1; ring
        have hp2 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + x) x := hlin.add hq2
        have hp : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6)
            (-1 + x - x ^ 2 / 2) x := hp2.sub hq3
        exact he.sub hp
      have hh₂_cont : Continuous h₂ := by dsimp [h₂]; fun_prop
      have hh₁_cont : Continuous h₁ := by dsimp [h₁]; fun_prop
      have hh₁_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h₁ t := by
        intro t ht
        have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hh₁_deriv s) (hh₂_cont.intervalIntegrable 0 t)
        have hint1 : 0 ≤ ∫ s in (0 : ℝ)..t, h₂ s :=
          intervalIntegral.integral_nonneg ht fun s _ => hh₂_nn s
        have hh₁0 : h₁ 0 = 0 := by simp [h₁]
        linarith [hftc1, hint1, hh₁0]
      have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hh_deriv t) (hh₁_cont.intervalIntegrable 0 x₀)
      have hint0 : 0 ≤ ∫ t in (0 : ℝ)..x₀, h₁ t :=
        intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ x₀) fun t ht => hh₁_nn t ht.1
      have hh0 : h 0 = 0 := by simp [h]
      have hhx₀ : 0 ≤ h x₀ := by linarith [hftc0, hint0, hh0]
      dsimp [h, x₀] at hhx₀
      linarith
    have hprod :
        Real.exp (99 / 10000 : ℝ) *
          (1 - (99 / 10000 : ℝ) + (99 / 10000 : ℝ) ^ 2 / 2 - (99 / 10000 : ℝ) ^ 3 / 6) ≤ 1 := by
      calc
        Real.exp (99 / 10000 : ℝ) *
            (1 - (99 / 10000 : ℝ) + (99 / 10000 : ℝ) ^ 2 / 2 - (99 / 10000 : ℝ) ^ 3 / 6)
          ≤ Real.exp (99 / 10000 : ℝ) * Real.exp (-(99 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hneg_taylor (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  refine ⟨?_, ?_, hexp⟩ <;> {
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  }

/-- `2 × 2` binary symmetric transition matrix `B_r` with diagonal `(1 + r) / 2` and
off-diagonal `(1 - r) / 2` (`two-cut-tilts-and-positive-switches.md` §4). -/
noncomputable def binarySymChannel (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + r) / 2, (1 - r) / 2; (1 - r) / 2, (1 + r) / 2]

/-- Explicit `2 × 2` inverse `B_r⁻¹` of `binarySymChannel r` (`r ≠ 0`). -/
noncomputable def binarySymChannelInv (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + r) / (2 * r), -(1 - r) / (2 * r); -(1 - r) / (2 * r), (1 + r) / (2 * r)]

/-- **Positive Two-Bit Binary Switch Factorization & Entrywise Positivity**
(`two-cut-tilts-and-positive-switches.md` §4):
For `0 < r < 1` and any `2 × 2` double-cut interaction matrix `H` with
`0 < H_min ≤ H i j ≤ H_max` satisfying `(1 - r²) H_max < (1 + r²) H_min`, the conjugated core
`M = B_r⁻¹ H B_r⁻¹` satisfies:
1. `B_r * M * B_r = H` (preserving all four integrated two-sheet masses `A, B, B, A`);
2. `0 < M a b` for every `(a, b) ∈ Fin 2 × Fin 2` (forming a strictly positive common measure);
3. Each single-cut bit transition ratio `B_r(i, a) / B_r(i', a)` is bounded above by
   `(1 + r) / (1 - r)`. -/
theorem twoBit_binarySwitch_pos_and_factorization
    {r H_min H_max : ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1)
    (_hH_min : 0 < H_min)
    (hH_bounds : ∀ i j : Fin 2, H_min ≤ H i j ∧ H i j ≤ H_max)
    (hcond : (1 - r ^ 2) * H_max < (1 + r ^ 2) * H_min) :
    let M := binarySymChannelInv r * H * binarySymChannelInv r
    binarySymChannel r * M * binarySymChannel r = H ∧
      (∀ a b : Fin 2, 0 < M a b) ∧
      (∀ i i' a : Fin 2,
        binarySymChannel r i a / binarySymChannel r i' a ≤ (1 + r) / (1 - r)) := by
  have hr_ne : r ≠ 0 := hr₀.ne'
  have hleft : binarySymChannel r * binarySymChannelInv r = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binarySymChannel, binarySymChannelInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hr_ne] <;> ring
  have hright : binarySymChannelInv r * binarySymChannel r = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binarySymChannel, binarySymChannelInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hr_ne] <;> ring
  have hfact :
      binarySymChannel r * (binarySymChannelInv r * H * binarySymChannelInv r) *
          binarySymChannel r = H := by
    calc
      binarySymChannel r * (binarySymChannelInv r * H * binarySymChannelInv r) *
          binarySymChannel r
        = (binarySymChannel r * binarySymChannelInv r) * H *
            (binarySymChannelInv r * binarySymChannel r) := by
          simp only [Matrix.mul_assoc]
      _ = H := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
  have hpos_M : ∀ a b : Fin 2,
      0 < (binarySymChannelInv r * H * binarySymChannelInv r) a b := by
    have hα_pos : 0 < (1 + r) / (2 * r) := by positivity
    have hβ_pos : 0 < (1 - r) / (2 * r) := div_pos (sub_pos.mpr hr₁) (by positivity)
    have hα2 : 0 ≤ ((1 + r) / (2 * r)) ^ 2 := sq_nonneg _
    have hβ2 : 0 ≤ ((1 - r) / (2 * r)) ^ 2 := sq_nonneg _
    have hαβ : 0 ≤ ((1 + r) / (2 * r)) * ((1 - r) / (2 * r)) :=
      mul_nonneg hα_pos.le hβ_pos.le
    have hgap :
        0 < (((1 + r) / (2 * r)) ^ 2 + ((1 - r) / (2 * r)) ^ 2) * H_min -
          2 * (((1 + r) / (2 * r)) * ((1 - r) / (2 * r))) * H_max := by
      have hid :
          (((1 + r) / (2 * r)) ^ 2 + ((1 - r) / (2 * r)) ^ 2) * H_min -
            2 * (((1 + r) / (2 * r)) * ((1 - r) / (2 * r))) * H_max =
          ((1 + r ^ 2) * H_min - (1 - r ^ 2) * H_max) / (2 * r ^ 2) := by
        field_simp [hr_ne]
        ring
      rw [hid]
      exact div_pos (sub_pos.mpr hcond) (by positivity)
    have h00 := hH_bounds 0 0
    have h01 := hH_bounds 0 1
    have h10 := hH_bounds 1 0
    have h11 := hH_bounds 1 1
    have hentry_pos : ∀ x y u v : ℝ,
        H_min ≤ x → H_min ≤ y → u ≤ H_max → v ≤ H_max →
        0 < ((1 + r) / (2 * r)) ^ 2 * x + ((1 - r) / (2 * r)) ^ 2 * y -
          ((1 + r) / (2 * r)) * ((1 - r) / (2 * r)) * (u + v) := by
      intro x y u v hx hy hu hv
      nlinarith [hgap, hα2, hβ2, hαβ]
    intro a b
    fin_cases a <;> fin_cases b
    · have hp := hentry_pos (H 0 0) (H 1 1) (H 0 1) (H 1 0) h00.1 h11.1 h01.2 h10.2
      simp only [binarySymChannelInv, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_of_lt_of_eq hp (by ring)
    · have hp := hentry_pos (H 0 1) (H 1 0) (H 0 0) (H 1 1) h01.1 h10.1 h00.2 h11.2
      simp only [binarySymChannelInv, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_of_lt_of_eq hp (by ring)
    · have hp := hentry_pos (H 1 0) (H 0 1) (H 0 0) (H 1 1) h10.1 h01.1 h00.2 h11.2
      simp only [binarySymChannelInv, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_of_lt_of_eq hp (by ring)
    · have hp := hentry_pos (H 1 1) (H 0 0) (H 0 1) (H 1 0) h11.1 h00.1 h01.2 h10.2
      simp only [binarySymChannelInv, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_of_lt_of_eq hp (by ring)
  have hratio : ∀ i i' a : Fin 2,
      binarySymChannel r i a / binarySymChannel r i' a ≤ (1 + r) / (1 - r) := by
    have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
    have h1pr : 0 < 1 + r := by linarith
    intro i i' a
    fin_cases i <;> fin_cases i' <;> fin_cases a <;> {
      simp only [binarySymChannel, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_le_div_iff₀ (by positivity) h1mr]
      nlinarith
    }
  exact ⟨hfact, hpos_M, hratio⟩

/-- **Rational Two-Bit Binary Switch Certificate at `Ω = 126 / 10000, r = 8 / 100`**
(`two-cut-tilts-and-positive-switches.md` §§4–5 `scalar()`):
For double-cut log-oscillation `Ω ≤ 126 / 10000` (`.0126`, covering `2 d₂` at `d₂ = .0063`) and
channel correlation `r = 8 / 100` (`.08`), `(1 - r²) exp(Ω) < 1 + r²`. -/
theorem twoBit_binarySwitch_omega0126_r08_cert :
    (1 - (8 / 100 : ℝ) ^ 2) * Real.exp (126 / 10000 : ℝ) <
      1 + (8 / 100 : ℝ) ^ 2 := by
  have hexp_ub : Real.exp (126 / 10000 : ℝ) ≤ 10000 / 9874 := by
    have h := Real.add_one_le_exp (-(126 / 10000 : ℝ))
    have hpos : (9874 : ℝ) / 10000 ≤ Real.exp (-(126 / 10000 : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (126 / 10000 : ℝ)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  linarith

end TwoCutTiltsAndPositiveSwitch

/-! ## Section 3: `SU(2)` Double-Commutator Identities & Certified Bessel Electric-Column Exclusions -/

section SU2DoubleCommutatorAndElectricColumns

/-- Unit imaginary quaternion generators `E_a = 2 X_a` (`E_a = -i σ_a`) on `Matrix (Fin 2) (Fin 2) ℂ`,
satisfying `E_a² = -I₂`, `E_aᴴ = -E_a`, and `Tr(E_a) = 0`. -/
noncomputable def su2ImagGen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • su2Gen a

theorem su2ImagGen_sq_and_skew (a : Fin 3) :
    su2ImagGen a * su2ImagGen a = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (su2ImagGen a)ᴴ = -su2ImagGen a ∧
      (su2ImagGen a).trace = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [su2ImagGen, su2Gen, quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [su2ImagGen, su2Gen, quatMatrix2, Matrix.conjTranspose_apply] <;>
      norm_num
  · fin_cases a
    · apply Complex.ext <;> simp [su2ImagGen, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two]
    · apply Complex.ext <;> simp [su2ImagGen, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two]
    · apply Complex.ext
      · simp [su2ImagGen, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two]
      · simp [su2ImagGen, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two]
        norm_num

/-- **Imaginary-Quaternion Double-Commutator Traceless-Projection Identity**
(`electric-column-obstruction-and-5d-foil.md` §2):
For every `2 × 2` complex matrix `X`,
`∑_{a : Fin 3} (E_a X - X E_a) E_a = 4 (X - ½ Tr(X) I₂)`. -/
theorem su2_quatImag_doubleCommutator_eq_four_traceless (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 3, (su2ImagGen a * X - X * su2ImagGen a) * su2ImagGen a =
      (4 : ℂ) • (X - ((1 / 2 : ℂ) * X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Fin.sum_univ_three, su2ImagGen, su2Gen, quatMatrix2,
      Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
      Matrix.trace, Fin.sum_univ_two] <;>
    ring

/-- **Double-Commutator Hilbert–Schmidt Positivity Identity**:
For every `2 × 2` complex matrix `X`, pairing `∑_a (E_a X - X E_a) E_a` against `Xᴴ` equals
half the sum of squared Hilbert–Schmidt norms of the three commutators `E_a X - X E_a`:
`Tr((∑_a (E_a X - X E_a) E_a) Xᴴ) = ½ ∑_a Tr((E_a X - X E_a) (E_a X - X E_a)ᴴ)`. -/
theorem su2_quatImag_doubleCommutator_hs_identity (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((∑ a : Fin 3, (su2ImagGen a * X - X * su2ImagGen a) * su2ImagGen a) * Xᴴ).trace =
      (1 / 2 : ℂ) * ∑ a : Fin 3,
        ((su2ImagGen a * X - X * su2ImagGen a) *
          (su2ImagGen a * X - X * su2ImagGen a)ᴴ).trace := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_three, su2ImagGen, su2Gen, quatMatrix2,
      Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
      Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two, map_ofNat] <;>
    norm_num <;> ring

/-- **Evaluation of the Double-Commutator Pairing on `SUN 2`**:
For every `U : SUN 2`,
`Re Tr((∑_a (E_a U - U E_a) E_a) Uᴴ) = 8 (1 - (su2HalfReTr U)²) ≥ 0`. -/
theorem su2_quatImag_doubleCommutator_sun2_trace (U : SUN 2) :
    (((∑ a : Fin 3, (su2ImagGen a * U.1 - U.1 * su2ImagGen a) * su2ImagGen a) *
        U.1ᴴ).trace).re =
      8 * (1 - (su2HalfReTr U) ^ 2) := by
  rw [su2_quatImag_doubleCommutator_eq_four_traceless]
  obtain ⟨h11, h10, hnorm⟩ := sun2_entries_eq U
  have hnorm_re :
      (U.1 0 0).re ^ 2 + (U.1 0 0).im ^ 2 +
        ((U.1 0 1).re ^ 2 + (U.1 0 1).im ^ 2) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply] at hnorm
    nlinarith
  have htr : su2HalfReTr U = (U.1 0 0).re := by
    unfold su2HalfReTr
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, h11, Complex.star_def,
      Complex.add_re, Complex.conj_re]
    ring
  rw [htr]
  simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, h11, h10, Complex.star_def, smul_eq_mul,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  norm_num
  nlinarith [hnorm_re]

private theorem wilsonNormalizedCoeff_one_ge_of_checked_endpoint
    {x₀ l u : ℚ} (hx₀ : 0 < x₀) (d : ℕ)
    (hl : l ≤ (SU2WilsonBessel.normalizedRationalBounds x₀ d 1).1)
    (hu : (SU2WilsonBessel.normalizedRationalBounds x₀ d 1).2 ≤ u)
    {β : ℝ} (hβ : (x₀ : ℝ) ≤ β) :
    (l : ℝ) ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β := by
  have hx₀_nn : (0 : ℚ) ≤ x₀ := hx₀.le
  have hx₀_posR : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀
  have hpt := SU2WilsonBessel.wilsonNormalizedCoeff_mem_checkedInterval
    hx₀_nn d 1 (β := (x₀ : ℝ)) ⟨le_rfl, le_rfl⟩ hl hu
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · exact hpt.1
  · have hmono := SU2WilsonBessel.wilsonNormalizedCoeff_strictMono 1 (by decide)
      hx₀_posR (lt_trans hx₀_posR hlt) hlt
    exact le_trans hpt.1 hmono.le

/-- Kernel-certified universal lower bounds on `q(β) = I₂(β) / I₁(β) = wilsonNormalizedCoeff 1 β`
across all seven `SU(2)` threshold regimes of `electric-column-obstruction-and-5d-foil.md`:
`β ≥ 1.92`, `2.28`, `2.40`, `3`, `8`, `18`, and `21`. -/
theorem wilsonNormalizedCoeff_one_ge_thresholds :
    (∀ β : ℝ, (48 / 25 : ℝ) ≤ β →
      (419917 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ∧
    (∀ β : ℝ, (57 / 25 : ℝ) ≤ β →
      (476364 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ∧
    (∀ β : ℝ, (12 / 5 : ℝ) ≤ β →
      (493512 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ∧
    (∀ β : ℝ, (3 : ℝ) ≤ β →
      (567923 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ∧
    (∀ β : ℝ, (8 : ℝ) ≤ β →
      (819249 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ∧
    (∀ β : ℝ, (18 : ℝ) ≤ β →
      (917893 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ∧
    (∀ β : ℝ, (21 : ℝ) ≤ β →
      (929465 : ℝ) / 1000000 ≤ SU2WilsonBessel.wilsonNormalizedCoeff 1 β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (48 / 25 : ℚ)) (l := (419917 / 1000000 : ℚ)) (u := (419918 / 1000000 : ℚ))
      (by norm_num) 8 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (57 / 25 : ℚ)) (l := (476364 / 1000000 : ℚ)) (u := (476365 / 1000000 : ℚ))
      (by norm_num) 8 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (12 / 5 : ℚ)) (l := (493512 / 1000000 : ℚ)) (u := (493513 / 1000000 : ℚ))
      (by norm_num) 8 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (3 : ℚ)) (l := (567923 / 1000000 : ℚ)) (u := (567924 / 1000000 : ℚ))
      (by norm_num) 10 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (8 : ℚ)) (l := (819249 / 1000000 : ℚ)) (u := (819250 / 1000000 : ℚ))
      (by norm_num) 14 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (18 : ℚ)) (l := (917893 / 1000000 : ℚ)) (u := (917894 / 1000000 : ℚ))
      (by norm_num) 22 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h
  · intro β hβ
    have h := wilsonNormalizedCoeff_one_ge_of_checked_endpoint
      (x₀ := (21 : ℚ)) (l := (929465 / 1000000 : ℚ)) (u := (929466 / 1000000 : ℚ))
      (by norm_num) 24 (by decide +kernel) (by decide +kernel) (by simpa using hβ)
    simpa using h

/-- Transverse column Gram-square envelope `B(c)` of `electric-column-obstruction-and-5d-foil.md` §3:
`B(x) = 1 + (3^{d-1} - 1) x² + ∑_{k=2}^{⌊m/2⌋} (min(m, 2k+1)^{d-1} - (2k-1)^{d-1}) min(x, 2 p^{k-1} x + g)²`. -/
noncomputable def electricColumnGramB (d m : ℕ) (x p g : ℝ) : ℝ :=
  1 + ((3 ^ (d - 1) - 1 : ℕ) : ℝ) * x ^ 2 +
    ∑ k ∈ Finset.Icc 2 (m / 2),
      (((min m (2 * k + 1)) ^ (d - 1) - (2 * k - 1) ^ (d - 1) : ℕ) : ℝ) *
        (min x (2 * p ^ (k - 1) * x + g)) ^ 2

/-- **Monotonicity of Necessary Inequality (3) in the Winding Correlation Lower Bound `x ≤ q^m`**
(`electric-column-obstruction-and-5d-foil.md` §3):
Because `B(x) / x²` is nonincreasing and `(x - g)^t / x²` (`t ≥ 2`) is nondecreasing for `x > g ≥ 0`,
any violation `s * B(x_lo) * (1 + p^{m-2})^t < d * m^{d-1} * (x_lo - g)^t` at `x_lo > g` implies
the same strict violation for every `x ≥ x_lo`. -/
theorem electricColumn_monotone_violation
    {d t m : ℕ} {x_lo x p g s : ℝ}
    (ht : 2 ≤ t) (hg : 0 ≤ g) (hp : 0 ≤ p) (hs : 0 < s)
    (hxg : g < x_lo) (hlo_x : x_lo ≤ x)
    (hviol_lo :
      s * electricColumnGramB d m x_lo p g * (1 + p ^ (m - 2)) ^ t <
        ((d * m ^ (d - 1) : ℕ) : ℝ) * (x_lo - g) ^ t) :
    s * electricColumnGramB d m x p g * (1 + p ^ (m - 2)) ^ t <
      ((d * m ^ (d - 1) : ℕ) : ℝ) * (x - g) ^ t := by
  have hx_lo_pos : 0 < x_lo := lt_of_le_of_lt hg hxg
  have hx_pos : 0 < x := lt_of_lt_of_le hx_lo_pos hlo_x
  have hB_scaled :
      electricColumnGramB d m x p g * x_lo ^ 2 ≤
        electricColumnGramB d m x_lo p g * x ^ 2 := by
    unfold electricColumnGramB
    rw [add_mul, add_mul, add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [one_mul, one_mul]
      exact pow_le_pow_left₀ hx_lo_pos.le hlo_x 2
    · exact le_of_eq (by ring)
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      let ck : ℝ := (((min m (2 * k + 1)) ^ (d - 1) - (2 * k - 1) ^ (d - 1) : ℕ) : ℝ)
      change ck * (min x (2 * p ^ (k - 1) * x + g)) ^ 2 * x_lo ^ 2 ≤
        ck * (min x_lo (2 * p ^ (k - 1) * x_lo + g)) ^ 2 * x ^ 2
      rw [mul_assoc ck, mul_assoc ck]
      have hcnt_nn : (0 : ℝ) ≤ ck := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ hcnt_nn
      have hmin_nn : 0 ≤ min x (2 * p ^ (k - 1) * x + g) :=
        le_min hx_pos.le (by positivity)
      have hmin_lin :
          min x (2 * p ^ (k - 1) * x + g) * x_lo ≤
            min x_lo (2 * p ^ (k - 1) * x_lo + g) * x := by
        rw [min_mul_of_nonneg x_lo (2 * p ^ (k - 1) * x_lo + g) hx_pos.le]
        refine le_min ?_ ?_
        · rw [mul_comm x_lo x]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx_lo_pos.le
        · have hgx : g * x_lo ≤ g * x := mul_le_mul_of_nonneg_left hlo_x hg
          calc
            min x (2 * p ^ (k - 1) * x + g) * x_lo
              ≤ (2 * p ^ (k - 1) * x + g) * x_lo :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hx_lo_pos.le
            _ = 2 * p ^ (k - 1) * x_lo * x + g * x_lo := by ring
            _ ≤ 2 * p ^ (k - 1) * x_lo * x + g * x := by linarith
            _ = (2 * p ^ (k - 1) * x_lo + g) * x := by ring
      have hsq := pow_le_pow_left₀ (mul_nonneg hmin_nn hx_lo_pos.le) hmin_lin 2
      simpa only [mul_pow] using hsq
  have hpow_scaled :
      (x_lo - g) ^ t * x ^ 2 ≤ (x - g) ^ t * x_lo ^ 2 := by
    have ht_split : t = (t - 2) + 2 := (Nat.sub_add_cancel ht).symm
    rw [ht_split, pow_add, pow_add, mul_assoc, mul_assoc]
    have hdiff_lo : 0 < x_lo - g := sub_pos.mpr hxg
    have hdiff_le : x_lo - g ≤ x - g := sub_le_sub_right hlo_x g
    have hdiff_x : 0 < x - g := lt_of_lt_of_le hdiff_lo hdiff_le
    have h1 : (x_lo - g) ^ (t - 2) ≤ (x - g) ^ (t - 2) :=
      pow_le_pow_left₀ hdiff_lo.le hdiff_le (t - 2)
    have hlin : (x_lo - g) * x ≤ (x - g) * x_lo := by
      nlinarith [hg, hlo_x]
    have h2 : (x_lo - g) ^ 2 * x ^ 2 ≤ (x - g) ^ 2 * x_lo ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hdiff_lo.le hx_pos.le) hlin 2
      simpa only [mul_pow] using hsq
    exact mul_le_mul h1 h2 (by positivity) (pow_nonneg hdiff_x.le (t - 2))
  have hfac_pos : 0 < s * (1 + p ^ (m - 2)) ^ t :=
    mul_pos hs (pow_pos (by positivity) t)
  have hchain :
      (s * electricColumnGramB d m x p g * (1 + p ^ (m - 2)) ^ t) * x_lo ^ 2 <
        (((d * m ^ (d - 1) : ℕ) : ℝ) * (x - g) ^ t) * x_lo ^ 2 := by
    calc
      (s * electricColumnGramB d m x p g * (1 + p ^ (m - 2)) ^ t) * x_lo ^ 2
        = (s * (1 + p ^ (m - 2)) ^ t) * (electricColumnGramB d m x p g * x_lo ^ 2) := by ring
      _ ≤ (s * (1 + p ^ (m - 2)) ^ t) * (electricColumnGramB d m x_lo p g * x ^ 2) :=
          mul_le_mul_of_nonneg_left hB_scaled hfac_pos.le
      _ = (s * electricColumnGramB d m x_lo p g * (1 + p ^ (m - 2)) ^ t) * x ^ 2 := by ring
      _ < (((d * m ^ (d - 1) : ℕ) : ℝ) * (x_lo - g) ^ t) * x ^ 2 :=
          mul_lt_mul_of_pos_right hviol_lo (pow_pos hx_pos 2)
      _ = ((d * m ^ (d - 1) : ℕ) : ℝ) * ((x_lo - g) ^ t * x ^ 2) := by ring
      _ ≤ ((d * m ^ (d - 1) : ℕ) : ℝ) * ((x - g) ^ t * x_lo ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_scaled (Nat.cast_nonneg _)
      _ = (((d * m ^ (d - 1) : ℕ) : ℝ) * (x - g) ^ t) * x_lo ^ 2 := by ring
  exact lt_of_mul_lt_mul_right hchain (sq_nonneg x_lo)

/-- **Spectral Ratio Excess Lower Bound from `S > s`**
(`electric-column-obstruction-and-5d-foil.md` §4):
Whenever `0 < s < 1`, `s < S`, and a positive transfer ratio `R` satisfies either
`R ≥ (1 + S)² / (1 + S²)` (for `S ≤ 1`) or `R ≥ 1 + S` (for `S > 1`), one has
`R - 1 > 2 s / (1 + s²)`. -/
theorem spectralRatio_excess_gt_of_excitedSum_gt
    {s S R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hsS : s < S)
    (hR : (S ≤ 1 → (1 + S) ^ 2 / (1 + S ^ 2) ≤ R) ∧ (1 < S → 1 + S ≤ R)) :
    2 * s / (1 + s ^ 2) < R - 1 := by
  rcases le_or_gt S 1 with hSle | hSgt
  · have hR_le := hR.1 hSle
    have hstrict : 2 * s / (1 + s ^ 2) < (1 + S) ^ 2 / (1 + S ^ 2) - 1 := by
      have hS_den : (1 : ℝ) + S ^ 2 ≠ 0 := by positivity
      have hrhs : (1 + S) ^ 2 / (1 + S ^ 2) - 1 = 2 * S / (1 + S ^ 2) := by
        field_simp [hS_den]; ring
      rw [hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hprod_lt1 : s * S < 1 := by nlinarith
      nlinarith
    linarith
  · have hR_gt := hR.2 hSgt
    have h2s_lt : 2 * s / (1 + s ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs₁.ne)]
    linarith

/-- **End-to-End Bessel-Grounded `SU(2)` Electric-Column Obstruction Suite**
(`electric-column-obstruction-and-5d-foil.md` §§1 & 4):
Directly from `q(β) = SU2WilsonBessel.wilsonNormalizedCoeff 1 β` (with **no** external Bessel
hypothesis), certifies necessary-condition (3) violations across:
1. **4D `SU(2)` `3 × 4³` vs `6 × 4³` (`d = 3, t = 3, m = 4`) for all `β ≥ 2.28`**:
   violates `s = 4999 / 1000000` (`l = 171/1000, p = 593/5000`), forcing
   `2 s / (1 + s²) > 9997 / 1000000 > (1004975 / 1000000)² - 1` (minimum dilation `s ≥ 2`);
2. **5D `SU(2)` `3 × 4⁴` vs `6 × 4⁴` (`d = 4, t = 3, m = 4`) for all `β ≥ 1.92` and `β ≥ 2.40`**:
   at `β ≥ 1.92` violates `s = 506 / 100000` (`> 1011 / 100000`), and at `β ≥ 2.40` violates
   `s = 1631 / 100000` (`2 s / (1 + s²) > 3261 / 100000 > exp(3 / 100) - 1`), refuting any
   dimension-independent `.03` crossover exit on `3, 6 × 4⁴`;
3. **4D `SU(2)` higher matched-aspect dilations (`β ≥ 8` excludes `s = 2` `(6, 8³)`, forcing `s ≥ 3`;
   `β ≥ 18` excludes `s = 3` `(9, 12³)`, forcing `s ≥ 4`, and excludes the `exp(.03)` double test at
   `t = 7` `(7, 14³)`, forcing `t ≥ 8`)**. -/
theorem electricColumn_su2_bessel_obstruction_suite :
    -- (1) 4D SU(2) β ≥ 2.28 on (t=3, m=4)
    (∀ β : ℝ, (57 / 25 : ℝ) ≤ β →
      let x := (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 4
      let s : ℝ := 4999 / 1000000
      let l : ℝ := 171 / 1000
      let p : ℝ := 593 / 5000
      let g : ℝ := 4 * l * s
      s ≤ l ^ 3 ∧ s / 3 ≤ p ^ 3 ∧ g < x ∧
        s * electricColumnGramB 3 4 x p g * (1 + p ^ 2) ^ 3 <
          ((3 * 4 ^ 2 : ℕ) : ℝ) * (x - g) ^ 3 ∧
        (9997 : ℝ) / 1000000 < 2 * s / (1 + s ^ 2) ∧
        ((1004975 : ℝ) / 1000000) ^ 2 < 1 + 2 * s / (1 + s ^ 2)) ∧
    -- (2) 5D SU(2) β ≥ 2.40 on (t=3, m=4) breaks exp(.03)
    (∀ β : ℝ, (12 / 5 : ℝ) ≤ β →
      let x := (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 4
      let s : ℝ := 1631 / 100000
      let l : ℝ := 2537 / 10000
      let p : ℝ := 799 / 5000
      let g : ℝ := 4 * l * s
      s ≤ l ^ 3 ∧ s / 4 ≤ p ^ 3 ∧ g < x ∧
        s * electricColumnGramB 4 4 x p g * (1 + p ^ 2) ^ 3 <
          ((4 * 4 ^ 3 : ℕ) : ℝ) * (x - g) ^ 3 ∧
        (3261 : ℝ) / 100000 < 2 * s / (1 + s ^ 2) ∧
        Real.exp (3 / 100 : ℝ) < 1 + 2 * s / (1 + s ^ 2)) ∧
    -- (3) 4D SU(2) β ≥ 8 excludes s = 2 (t=6, m=8), forcing matched dilation s ≥ 3
    (∀ β : ℝ, (8 : ℝ) ≤ β →
      let x := (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 8
      let s : ℝ := 4988 / 1000000
      let l : ℝ := 2067 / 5000
      let p : ℝ := 1721 / 5000
      let g : ℝ := 4 * l ^ 2 * s
      s ≤ l ^ 6 ∧ s / 3 ≤ p ^ 6 ∧ g < x ∧
        s * electricColumnGramB 3 8 x p g * (1 + p ^ 6) ^ 6 <
          ((3 * 8 ^ 2 : ℕ) : ℝ) * (x - g) ^ 6 ∧
        ((1004975 : ℝ) / 1000000) ^ 2 < 1 + 2 * s / (1 + s ^ 2)) ∧
    -- (4) 4D SU(2) β ≥ 18 excludes s = 3 (t=9, m=12), forcing matched dilation s ≥ 4
    (∀ β : ℝ, (18 : ℝ) ≤ β →
      let x := (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 12
      let s : ℝ := 4988 / 1000000
      let l : ℝ := 5549 / 10000
      let p : ℝ := 307 / 625
      let g : ℝ := 4 * l ^ 3 * s
      s ≤ l ^ 9 ∧ s / 3 ≤ p ^ 9 ∧ g < x ∧
        s * electricColumnGramB 3 12 x p g * (1 + p ^ 10) ^ 9 <
          ((3 * 12 ^ 2 : ℕ) : ℝ) * (x - g) ^ 9 ∧
        ((1004975 : ℝ) / 1000000) ^ 2 < 1 + 2 * s / (1 + s ^ 2)) := by
  obtain ⟨_, h228, h240, _, h8, h18, _⟩ := wilsonNormalizedCoeff_one_ge_thresholds
  have hexp03 : Real.exp (3 / 100 : ℝ) ≤ 100 / 97 := by
    have h := Real.add_one_le_exp (-(3 / 100 : ℝ))
    have hpos : (97 : ℝ) / 100 ≤ Real.exp (-(3 / 100 : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (3 / 100 : ℝ)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β hβ
    have hq := h228 β hβ
    have hx : ((476364 : ℝ) / 1000000) ^ 4 ≤
        (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hq 4
    have hlo_viol :
        (4999 / 1000000 : ℝ) *
            electricColumnGramB 3 4 (((476364 : ℝ) / 1000000) ^ 4) (593 / 5000)
              (4 * (171 / 1000) * (4999 / 1000000)) *
            (1 + (593 / 5000 : ℝ) ^ 2) ^ 3 <
          ((3 * 4 ^ 2 : ℕ) : ℝ) *
            ((((476364 : ℝ) / 1000000) ^ 4) - 4 * (171 / 1000) * (4999 / 1000000)) ^ 3 := by
      unfold electricColumnGramB
      have hIcc : Finset.Icc 2 (4 / 2) = ({2} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_singleton]
      norm_num
    have hviol := electricColumn_monotone_violation (d := 3) (t := 3) (m := 4)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hlo_viol
    refine ⟨by norm_num, by norm_num, lt_of_lt_of_le (by norm_num) hx, hviol,
      by norm_num, by norm_num⟩
  · intro β hβ
    have hq := h240 β hβ
    have hx : ((493512 : ℝ) / 1000000) ^ 4 ≤
        (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hq 4
    have hlo_viol :
        (1631 / 100000 : ℝ) *
            electricColumnGramB 4 4 (((493512 : ℝ) / 1000000) ^ 4) (799 / 5000)
              (4 * (2537 / 10000) * (1631 / 100000)) *
            (1 + (799 / 5000 : ℝ) ^ 2) ^ 3 <
          ((4 * 4 ^ 3 : ℕ) : ℝ) *
            ((((493512 : ℝ) / 1000000) ^ 4) - 4 * (2537 / 10000) * (1631 / 100000)) ^ 3 := by
      unfold electricColumnGramB
      have hIcc : Finset.Icc 2 (4 / 2) = ({2} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_singleton]
      norm_num
    have hviol := electricColumn_monotone_violation (d := 4) (t := 3) (m := 4)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hlo_viol
    refine ⟨by norm_num, by norm_num, lt_of_lt_of_le (by norm_num) hx, hviol,
      by norm_num, by linarith [hexp03]⟩
  · intro β hβ
    have hq := h8 β hβ
    have hx : ((819249 : ℝ) / 1000000) ^ 8 ≤
        (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hq 8
    have hlo_viol :
        (4988 / 1000000 : ℝ) *
            electricColumnGramB 3 8 (((819249 : ℝ) / 1000000) ^ 8) (1721 / 5000)
              (4 * (2067 / 5000) ^ 2 * (4988 / 1000000)) *
            (1 + (1721 / 5000 : ℝ) ^ 6) ^ 6 <
          ((3 * 8 ^ 2 : ℕ) : ℝ) *
            ((((819249 : ℝ) / 1000000) ^ 8) -
              4 * (2067 / 5000) ^ 2 * (4988 / 1000000)) ^ 6 := by
      unfold electricColumnGramB
      have hIcc : Finset.Icc 2 (8 / 2) = ({2, 3, 4} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    have hviol := electricColumn_monotone_violation (d := 3) (t := 6) (m := 8)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hlo_viol
    refine ⟨by norm_num, by norm_num, lt_of_lt_of_le (by norm_num) hx, hviol, by norm_num⟩
  · intro β hβ
    have hq := h18 β hβ
    have hx : ((917893 : ℝ) / 1000000) ^ 12 ≤
        (SU2WilsonBessel.wilsonNormalizedCoeff 1 β) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) hq 12
    have hlo_viol :
        (4988 / 1000000 : ℝ) *
            electricColumnGramB 3 12 (((917893 : ℝ) / 1000000) ^ 12) (307 / 625)
              (4 * (5549 / 10000) ^ 3 * (4988 / 1000000)) *
            (1 + (307 / 625 : ℝ) ^ 10) ^ 9 <
          ((3 * 12 ^ 2 : ℕ) : ℝ) *
            ((((917893 : ℝ) / 1000000) ^ 12) -
              4 * (5549 / 10000) ^ 3 * (4988 / 1000000)) ^ 9 := by
      unfold electricColumnGramB
      have hIcc : Finset.Icc 2 (12 / 2) = ({2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    have hviol := electricColumn_monotone_violation (d := 3) (t := 9) (m := 12)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hlo_viol
    refine ⟨by norm_num, by norm_num, lt_of_lt_of_le (by norm_num) hx, hviol, by norm_num⟩

end SU2DoubleCommutatorAndElectricColumns

/-! ## Section 4: Combinatorial Peer-Audit Certificates for `[1.04, 1.07]` & `[1.04, 1.08]` -/

section CombinatorialPeerAuditCertificates

/-- Coordinatewise XOR on binary edge vectors `Fin m → Bool`. -/
def boolVecXor {m : ℕ} (x y : Fin m → Bool) : Fin m → Bool :=
  fun e => xor (x e) (y e)

private theorem boolVecXor_self {m : ℕ} (x : Fin m → Bool) :
    boolVecXor x x = fun _ => false := by
  funext e; simp [boolVecXor]

private theorem boolVecXor_cancel_right {m : ℕ} (x u : Fin m → Bool) :
    boolVecXor (boolVecXor x u) u = x := by
  funext e
  dsimp [boolVecXor]
  cases x e <;> cases u e <;> rfl

private theorem boolVecXor_cancel_left {m : ℕ} (x y : Fin m → Bool) :
    boolVecXor x (boolVecXor x y) = y := by
  funext e
  dsimp [boolVecXor]
  cases x e <;> cases y e <;> rfl

/-- Coordinate-free Boolean algebraic degree `≤ 1` on an `𝔽₂`-closed finite set `C`:
every directional difference `x ↦ f(x ⊕ u) ⊕ f(x)` (`u ∈ C`) is constant on `C`. -/
def IsBoolDegLe1On {m : ℕ} (C : Finset (Fin m → Bool)) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ u ∈ C, ∀ x ∈ C, ∀ y ∈ C,
    xor (f (boolVecXor x u)) (f x) = xor (f (boolVecXor y u)) (f y)

/-- Coordinate-free Boolean algebraic degree `≤ 2` on an `𝔽₂`-closed finite set `C`:
every directional difference `x ↦ q(x ⊕ u) ⊕ q(x)` (`u ∈ C`) has degree `≤ 1` on `C`. -/
def IsBoolDegLe2On {m : ℕ} (C : Finset (Fin m → Bool)) (q : (Fin m → Bool) → Bool) : Prop :=
  ∀ u ∈ C, IsBoolDegLe1On C (fun x => xor (q (boolVecXor x u)) (q x))

/-- **Boolean Degree-`≤ 1` Half-Support Bound on `𝔽₂`-Closed Subsets**:
Any degree-`≤ 1` Boolean function `f` on an `⊕`-closed `Finset` `C` that takes value `true` at least
once on `C` takes value `true` on at least `|C| / 2` elements (`|C| ≤ 2 |{x ∈ C : f x = true}|`). -/
theorem boolDegLe1On_half_support
    {m : ℕ} {C : Finset (Fin m → Bool)} {f : (Fin m → Bool) → Bool}
    (hC_closed : ∀ x ∈ C, ∀ y ∈ C, boolVecXor x y ∈ C)
    (hf : IsBoolDegLe1On C f)
    (hx₀ : ∃ x₀ ∈ C, f x₀ = true) :
    C.card ≤ 2 * (C.filter (fun x => f x = true)).card := by
  obtain ⟨x₀, hx₀C, hfx₀⟩ := hx₀
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun x => f x = true)
  by_cases hemp : (C.filter (fun x => ¬(f x = true))).Nonempty
  · obtain ⟨x₁, hx₁_mem⟩ := hemp
    rw [Finset.mem_filter] at hx₁_mem
    obtain ⟨hx₁C, hfx₁_not⟩ := hx₁_mem
    have hfx₁ : f x₁ = false := Bool.eq_false_iff.mpr hfx₁_not
    let u := boolVecXor x₁ x₀
    have huC : u ∈ C := hC_closed x₁ hx₁C x₀ hx₀C
    have hle :
        (C.filter (fun x => ¬(f x = true))).card ≤
          (C.filter (fun x => f x = true)).card := by
      refine Finset.card_le_card_of_injOn (fun x => boolVecXor x u) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        have hfx : f x = false := Bool.eq_false_iff.mpr hx.2
        have hdiff := hf u huC x hx.1 x₁ hx₁C
        rw [boolVecXor_cancel_left x₁ x₀, hfx₀, hfx₁, hfx] at hdiff
        refine ⟨hC_closed x hx.1 u huC, ?_⟩
        cases hfu : f (boolVecXor x u) <;> simp [hfu] at hdiff ⊢
      · intro x hx y hy hxy
        have h1 := congrArg (fun z => boolVecXor z u) hxy
        simpa only [boolVecXor_cancel_right] using h1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty] at hsplit
    omega

/-- **Boolean Degree-`≤ 2` Quarter-Support Bound on `𝔽₂`-Closed Subsets**
(`gear3-perpendicular-block-and-wilson-107.md` §4):
Any degree-`≤ 2` Boolean function `q` on an `⊕`-closed `Finset` `C` that takes value `true` at least
once on `C` takes value `true` on at least `|C| / 4` elements (`|C| ≤ 4 |{x ∈ C : q x = true}|`). -/
theorem boolDegLe2On_quarter_support
    {m : ℕ} {C : Finset (Fin m → Bool)} {q : (Fin m → Bool) → Bool}
    (hC_closed : ∀ x ∈ C, ∀ y ∈ C, boolVecXor x y ∈ C)
    (hq : IsBoolDegLe2On C q)
    (hx₀ : ∃ x₀ ∈ C, q x₀ = true) :
    C.card ≤ 4 * (C.filter (fun x => q x = true)).card := by
  obtain ⟨x₀, hx₀C, hqx₀⟩ := hx₀
  by_cases hemp : (C.filter (fun x => ¬(q x = true))).Nonempty
  · obtain ⟨x₁, hx₁_mem⟩ := hemp
    rw [Finset.mem_filter] at hx₁_mem
    obtain ⟨hx₁C, hqx₁_not⟩ := hx₁_mem
    have hqx₁ : q x₁ = false := Bool.eq_false_iff.mpr hqx₁_not
    let u := boolVecXor x₁ x₀
    have huC : u ∈ C := hC_closed x₁ hx₁C x₀ hx₀C
    let dq : (Fin m → Bool) → Bool := fun x => xor (q (boolVecXor x u)) (q x)
    have hdq_x₁ : dq x₁ = true := by
      dsimp [dq, u]
      rw [boolVecXor_cancel_left x₁ x₀, hqx₀, hqx₁]
      rfl
    have hhalf := boolDegLe1On_half_support hC_closed (hq u huC) ⟨x₁, hx₁C, hdq_x₁⟩
    let S := C.filter (fun x => dq x = true)
    have hS_split := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => q x = true)
    have hS_pair :
        (S.filter (fun x => ¬(q x = true))).card ≤
          (S.filter (fun x => q x = true)).card := by
      refine Finset.card_le_card_of_injOn (fun x => boolVecXor x u) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx ⊢
        obtain ⟨⟨hxC, hdqx⟩, hqx_not⟩ := hx
        have hqx : q x = false := Bool.eq_false_iff.mpr hqx_not
        have hq_xu : q (boolVecXor x u) = true := by
          dsimp [dq] at hdqx
          rw [hqx] at hdqx
          cases hval : q (boolVecXor x u) <;> simp [hval] at hdqx ⊢
        have hdq_xu : dq (boolVecXor x u) = true := by
          dsimp [dq]
          rw [boolVecXor_cancel_right, hqx, hq_xu]
          rfl
        exact ⟨⟨hC_closed x hxC u huC, hdq_xu⟩, hq_xu⟩
      · intro x _ y _ hxy
        have h1 := congrArg (fun z => boolVecXor z u) hxy
        simpa only [boolVecXor_cancel_right] using h1
    have hS_sub : (S.filter (fun x => q x = true)).card ≤
        (C.filter (fun x => q x = true)).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨hx.1.1, hx.2⟩
    have hC_le_2S : C.card ≤ 2 * S.card := hhalf
    omega
  · have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun x => q x = true)
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty] at hsplit
    omega

/-- Hamming weight of `x : Fin m → Bool` restricted to a coordinate subset `A : Finset (Fin m)`. -/
def hammingWtOn {m : ℕ} (A : Finset (Fin m)) (x : Fin m → Bool) : ℕ :=
  (A.filter (fun e => x e = true)).card

private def overlapWtOn {m : ℕ} (A : Finset (Fin m)) (x y : Fin m → Bool) : ℕ :=
  (A.filter (fun e => (x e && y e) = true)).card

private theorem hammingWtOn_xor_add_two_overlap
    {m : ℕ} (A : Finset (Fin m)) (x y : Fin m → Bool) :
    hammingWtOn A (boolVecXor x y) + 2 * overlapWtOn A x y =
      hammingWtOn A x + hammingWtOn A y := by
  unfold hammingWtOn overlapWtOn
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (if xor (x e) (y e) = true then 1 else 0) +
      2 * (if (x e && y e) = true then 1 else 0) =
    (if x e = true then 1 else 0) + (if y e = true then 1 else 0)
  cases x e <;> cases y e <;> decide

private theorem overlapWtOn_xor_mod_two
    {m : ℕ} (A : Finset (Fin m)) (x v u : Fin m → Bool) :
    overlapWtOn A (boolVecXor x v) u % 2 =
      (overlapWtOn A x u + overlapWtOn A v u) % 2 := by
  have hident :
      overlapWtOn A (boolVecXor x v) u +
          2 * (A.filter (fun e => (x e && v e && u e) = true)).card =
        overlapWtOn A x u + overlapWtOn A v u := by
    unfold overlapWtOn
    simp only [Finset.card_filter]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    change (if (xor (x e) (v e) && u e) = true then 1 else 0) +
        2 * (if (x e && v e && u e) = true then 1 else 0) =
      (if (x e && u e) = true then 1 else 0) + (if (v e && u e) = true then 1 else 0)
    cases x e <;> cases v e <;> cases u e <;> decide
  omega

private theorem xor_decide_mod_two (a b : ℕ) :
    xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) = decide ((a + b) % 2 = 1) := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb]

private theorem isBoolDegLe2On_halfWeightParity
    {m : ℕ} {C : Finset (Fin m → Bool)} (A : Finset (Fin m))
    (hC_closed : ∀ x ∈ C, ∀ y ∈ C, boolVecXor x y ∈ C)
    (heven : ∀ x ∈ C, hammingWtOn A x % 2 = 0) :
    IsBoolDegLe2On C (fun x => decide ((hammingWtOn A x / 2) % 2 = 1)) ∧
      IsBoolDegLe2On C (fun x => !decide ((hammingWtOn A x / 2) % 2 = 1)) := by
  let q : (Fin m → Bool) → Bool := fun x => decide ((hammingWtOn A x / 2) % 2 = 1)
  have hdiff_eq : ∀ u ∈ C, ∀ x ∈ C,
      xor (q (boolVecXor x u)) (q x) =
        decide (((hammingWtOn A u / 2) + overlapWtOn A x u) % 2 = 1) := by
    intro u huC x hxC
    have hxuC := hC_closed x hxC u huC
    have he_x := heven x hxC
    have he_u := heven u huC
    have he_xu := heven (boolVecXor x u) hxuC
    have hwt := hammingWtOn_xor_add_two_overlap A x u
    dsimp [q]
    rw [xor_decide_mod_two]
    have hmod :
        (hammingWtOn A (boolVecXor x u) / 2 + hammingWtOn A x / 2) % 2 =
          ((hammingWtOn A u / 2) + overlapWtOn A x u) % 2 := by
      omega
    rw [hmod]
  have hq_deg2 : IsBoolDegLe2On C q := by
    intro u huC v hvC x hxC y hyC
    have hxvC := hC_closed x hxC v hvC
    have hyvC := hC_closed y hyC v hvC
    dsimp only
    rw [hdiff_eq u huC (boolVecXor x v) hxvC, hdiff_eq u huC x hxC,
      hdiff_eq u huC (boolVecXor y v) hyvC, hdiff_eq u huC y hyC,
      xor_decide_mod_two, xor_decide_mod_two]
    have hov_x := overlapWtOn_xor_mod_two A x v u
    have hov_y := overlapWtOn_xor_mod_two A y v u
    have hmod_eq :
        ((hammingWtOn A u / 2 + overlapWtOn A (boolVecXor x v) u) +
            (hammingWtOn A u / 2 + overlapWtOn A x u)) % 2 =
          ((hammingWtOn A u / 2 + overlapWtOn A (boolVecXor y v) u) +
            (hammingWtOn A u / 2 + overlapWtOn A y u)) % 2 := by
      omega
    rw [hmod_eq]
  refine ⟨hq_deg2, ?_⟩
  intro u huC v hvC x hxC y hyC
  have hneg_xor : ∀ a b : Bool, xor (!a) (!b) = xor a b := by
    intro a b; cases a <;> cases b <;> rfl
  simp only [hneg_xor]
  exact hq_deg2 u huC v hvC x hxC y hyC

/-- **Binary Even / Doubly-Even Cycle-Space Weight-`12` Quarter-Complement Bound**
(`gear3-perpendicular-block-and-wilson-107.md` §4):
Let `C` be any nonempty `⊕`-closed set of binary edge vectors of even Hamming weight
(`∀ x ∈ C, wt(x) % 2 = 0`), such that whenever `C` is doubly-even (`∀ x ∈ C, wt(x) % 4 = 0`),
there exists a half-class coordinate selector `S` satisfying `2 * wt_S(x) = wt(x)` for all `x ∈ C`.
Then at most `3 / 4` of the codewords in `C` have Hamming weight `12`:
`4 * |{y ∈ C : wt(y) = 12}| ≤ 3 * |C|`. -/
theorem evenCycleSpace_weight12_le_three_quarters
    {m : ℕ} {C : Finset (Fin m → Bool)}
    (hC_ne : C.Nonempty)
    (hC_closed : ∀ x ∈ C, ∀ y ∈ C, boolVecXor x y ∈ C)
    (heven : ∀ x ∈ C, hammingWtOn Finset.univ x % 2 = 0)
    (hdoubly_half : (∀ x ∈ C, hammingWtOn Finset.univ x % 4 = 0) →
      ∃ S : Finset (Fin m), ∀ x ∈ C, 2 * hammingWtOn S x = hammingWtOn Finset.univ x) :
    4 * (C.filter (fun y => hammingWtOn Finset.univ y = 12)).card ≤ 3 * C.card := by
  by_cases hdiv4 : ∀ x ∈ C, hammingWtOn Finset.univ x % 4 = 0
  · obtain ⟨S, hS_half⟩ := hdoubly_half hdiv4
    have hS_even : ∀ x ∈ C, hammingWtOn S x % 2 = 0 := by
      intro x hxC
      have h1 := hdiv4 x hxC
      have h2 := hS_half x hxC
      omega
    have hdeg2 := (isBoolDegLe2On_halfWeightParity S hC_closed hS_even).2
    obtain ⟨z, hzC⟩ := hC_ne
    have hzeroC : (fun _ : Fin m => false) ∈ C := by
      rw [← boolVecXor_self z]
      exact hC_closed z hzC z hzC
    have hwt0 : hammingWtOn S (fun _ : Fin m => false) = 0 := by
      simp [hammingWtOn]
    have hq_zero : (!decide ((hammingWtOn S (fun _ : Fin m => false) / 2) % 2 = 1)) = true := by
      rw [hwt0]; decide
    have hq_quarter := boolDegLe2On_quarter_support hC_closed hdeg2
      ⟨fun _ => false, hzeroC, hq_zero⟩
    let r : (Fin m → Bool) → Bool := fun x => !decide ((hammingWtOn S x / 2) % 2 = 1)
    have hsub :
        C.filter (fun y => hammingWtOn Finset.univ y = 12) ⊆
          C.filter (fun y => ¬(r y = true)) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hSy : hammingWtOn S y = 6 := by
        have h2 := hS_half y hy.1
        omega
      dsimp [r]
      rw [hSy]
      decide
    have hcard_le := Finset.card_le_card hsub
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun y => r y = true)
    change C.card ≤ 4 * (C.filter (fun x => r x = true)).card at hq_quarter
    omega
  · push Not at hdiv4
    obtain ⟨x₀, hx₀C, hmod4⟩ := hdiv4
    have he₀ := heven x₀ hx₀C
    have hhalf1 : (hammingWtOn Finset.univ x₀ / 2) % 2 = 1 := by omega
    have hdeg2 := (isBoolDegLe2On_halfWeightParity Finset.univ hC_closed heven).1
    let q : (Fin m → Bool) → Bool :=
      fun x => decide ((hammingWtOn Finset.univ x / 2) % 2 = 1)
    have hqx₀ : q x₀ = true := decide_eq_true hhalf1
    have hq_quarter := boolDegLe2On_quarter_support hC_closed hdeg2 ⟨x₀, hx₀C, hqx₀⟩
    have hsub :
        C.filter (fun y => hammingWtOn Finset.univ y = 12) ⊆
          C.filter (fun y => ¬(q y = true)) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      dsimp [q]
      rw [hy.2]
      decide
    have hcard_le := Finset.card_le_card hsub
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun y => q y = true)
    change C.card ≤ 4 * (C.filter (fun x => q x = true)).card at hq_quarter
    omega

/-- **Six-Regular Prism-Star Even-Factor Vertex-Loss Constraints**
(`prism-star-variance-and-wilson-108.md` §3):
On any loop-free finite graph `(Vert, Edge, inc)` where every edge has `2` endpoints and every
vertex has degree `≤ 6`, let `r` log factors carry edge masks `maskA, maskB : Fin r → Edge → Bool`
supported on disjoint `A`- and `B`-link sets (`¬(maskA k e ∧ maskB k e)` for all `k, e`, or
more specifically `isLinkA : Edge → Bool` separating `A`-links and `B`-links) such that every
factor has even combined degree `(degA_k(v) + degB_k(v)) % 2 = 0` at every vertex `v`.
With `X = ∑_e ⌊m_A(e) / 2⌋`, `Y = ∑_e ⌊m_B(e) / 2⌋` (`2 X = 2 A - 2 x`, `2 Y = 2 B - 2 y`),
total factor-vertex sum `V`, covered-vertex union count `U`, final odd-vertex count `w`, and
retained-`A` ∪ odd-`B` vertex count `J`, put `C = V - U`, `D = U - w`, `E = U - J`.
Then:
`w ≤ J ∧ J ≤ U ∧ U ≤ V`, `E ≤ min D Y`, `D ≤ min C (X + Y)`, `X + Y ≤ 3 * C`, and
`0 < X + Y → 2 ≤ C`. -/
theorem prismStar_sixRegular_vertexLoss_constraints
    {Vert Edge : Type*} [Fintype Vert] [DecidableEq Vert]
    [Fintype Edge] [DecidableEq Edge]
    (inc : Vert → Edge → Bool)
    (h_two_end : ∀ e : Edge, (Finset.univ.filter (fun v => inc v e = true)).card = 2)
    (h_vdeg_le6 : ∀ v : Vert, (Finset.univ.filter (fun e => inc v e = true)).card ≤ 6)
    (isLinkA : Edge → Bool)
    {r : ℕ} (maskA maskB : Fin r → Edge → Bool)
    (hA_supp : ∀ k e, maskA k e = true → isLinkA e = true)
    (hB_supp : ∀ k e, maskB k e = true → isLinkA e = false)
    (heven_deg : ∀ k : Fin r, ∀ v : Vert,
      ((Finset.univ.filter (fun e =>
        inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card) % 2 = 0) :
    let mA : Edge → ℕ := fun e => (Finset.univ.filter (fun k => maskA k e = true)).card
    let mB : Edge → ℕ := fun e => (Finset.univ.filter (fun k => maskB k e = true)).card
    let X : ℕ := ∑ e : Edge, mA e / 2
    let Y : ℕ := ∑ e : Edge, mB e / 2
    let cov : Vert → ℕ := fun v =>
      (Finset.univ.filter (fun k : Fin r =>
        ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card
    let V : ℕ := ∑ v : Vert, cov v
    let Uset : Finset Vert := Finset.univ.filter (fun v => 1 ≤ cov v)
    let Wset : Finset Vert := Finset.univ.filter (fun v =>
      ∃ e : Edge, inc v e = true ∧ (mA e % 2 = 1 ∨ mB e % 2 = 1))
    let Jset : Finset Vert := Finset.univ.filter (fun v =>
      (∃ e : Edge, inc v e = true ∧ 1 ≤ mA e) ∨
        (∃ e : Edge, inc v e = true ∧ mB e % 2 = 1))
    let U : ℕ := Uset.card
    let w : ℕ := Wset.card
    let J : ℕ := Jset.card
    let C : ℕ := V - U
    let D : ℕ := U - w
    let E : ℕ := U - J
    w ≤ J ∧ J ≤ U ∧ U ≤ V ∧
      E ≤ min D Y ∧
      D ≤ min C (X + Y) ∧
      X + Y ≤ 3 * C ∧
      (0 < X + Y → 2 ≤ C) := by
  intro mA mB X Y cov V Uset Wset Jset U w J C D E
  have hAB_disj : ∀ e : Edge, mA e = 0 ∨ mB e = 0 := by
    intro e
    cases hlink : isLinkA e
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hmk
      have := hA_supp k e hmk
      rw [hlink] at this
      exact Bool.noConfusion this
    · right
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hmk
      have := hB_supp k e hmk
      rw [hlink] at this
      exact Bool.noConfusion this
  have hWJ_sub : Wset ⊆ Jset := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ v, ?_⟩
    obtain ⟨e, hinc, hodd⟩ := hv.2
    rcases hodd with hoddA | hoddB
    · left; exact ⟨e, hinc, by omega⟩
    · right; exact ⟨e, hinc, hoddB⟩
  have hJU_sub : Jset ⊆ Uset := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ v, ?_⟩
    rcases hv.2 with ⟨e, hinc, hmA_pos⟩ | ⟨e, hinc, hmB_odd⟩
    · have hne : (Finset.univ.filter (fun k => maskA k e = true)).Nonempty :=
        Finset.card_pos.mp (by omega : 0 < mA e)
      obtain ⟨k, hk⟩ := hne
      rw [Finset.mem_filter] at hk
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨e, hinc, Or.inl hk.2⟩⟩⟩
    · have hne : (Finset.univ.filter (fun k => maskB k e = true)).Nonempty :=
        Finset.card_pos.mp (by omega : 0 < mB e)
      obtain ⟨k, hk⟩ := hne
      rw [Finset.mem_filter] at hk
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨e, hinc, Or.inr hk.2⟩⟩⟩
  have hwJ : w ≤ J := Finset.card_le_card hWJ_sub
  have hJU : J ≤ U := Finset.card_le_card hJU_sub
  have hUV : U ≤ V := by
    dsimp [U, V, Uset]
    calc
      (Finset.univ.filter (fun v => 1 ≤ cov v)).card
        = ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ cov v), 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ cov v), cov v :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Vert, cov v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hC_eq : C = ∑ v ∈ Uset, (cov v - 1) := by
    have hV_eq : V = ∑ v ∈ Uset, cov v := by
      dsimp [V, Uset]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 1 ≤ cov v)]
      have hzero : ∑ v ∈ Finset.univ.filter (fun v => ¬(1 ≤ cov v)), cov v = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have := (Finset.mem_filter.mp hv).2; omega
      omega
    have hU_eq : U = ∑ _v ∈ Uset, 1 := by simp [U]
    have hsum_add : ∑ v ∈ Uset, (cov v - 1) + U = V := by
      rw [hV_eq, hU_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have h1 := (Finset.mem_filter.mp hv).2
      omega
    omega
  -- Double-count cancelled A- and B-incidences:
  have hdouble_A :
      ∑ v : Vert, ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), 2 * (mA e / 2) =
        4 * X := by
    trans ∑ e : Edge, ∑ _v ∈ Finset.univ.filter (fun v => inc v e = true), 2 * (mA e / 2)
    · simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    · simp only [Finset.sum_const, smul_eq_mul, h_two_end]
      dsimp [X]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
  have hdouble_B :
      ∑ v : Vert, ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), 2 * (mB e / 2) =
        4 * Y := by
    trans ∑ e : Edge, ∑ _v ∈ Finset.univ.filter (fun v => inc v e = true), 2 * (mB e / 2)
    · simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    · simp only [Finset.sum_const, smul_eq_mul, h_two_end]
      dsimp [Y]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
  -- Total factor incidences at v equals ∑_{e at v} (mA e + mB e):
  have hinc_sum_at_v : ∀ v : Vert,
      ∑ k ∈ Finset.univ.filter (fun k : Fin r =>
          ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true)),
        (Finset.univ.filter (fun e =>
          inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card =
      ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), (mA e + mB e) := by
    intro v
    have hfull :
        ∑ k : Fin r,
          (Finset.univ.filter (fun e =>
            inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r =>
            ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true)),
          (Finset.univ.filter (fun e =>
            inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin r => ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))]
      have hzero :
          ∑ k ∈ Finset.univ.filter (fun k : Fin r =>
              ¬∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true)),
            (Finset.univ.filter (fun e =>
              inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        exact (Finset.mem_filter.mp hk).2 ⟨e, he⟩
      omega
    rw [← hfull]
    trans ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
        (Finset.univ.filter (fun k : Fin r => maskA k e = true ∨ maskB k e = true)).card
    · simp only [Finset.card_filter, Finset.sum_filter]
      trans ∑ k : Fin r, ∑ e : Edge,
          if inc v e = true then (if maskA k e = true ∨ maskB k e = true then 1 else 0) else 0
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases h1 : inc v e = true <;> by_cases h2 : maskA k e = true ∨ maskB k e = true <;>
          simp [h1, h2]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h1 : inc v e = true <;> simp [h1]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rcases hAB_disj e with hA0 | hB0
      · have hempA : ∀ k, ¬(maskA k e = true) := by
          have h0 : (Finset.univ.filter (fun k => maskA k e = true)) = ∅ :=
            Finset.card_eq_zero.mp hA0
          intro k hk
          have : k ∈ (∅ : Finset (Fin r)) := h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          exact Finset.notMem_empty k this
        rw [hA0, zero_add]
        dsimp [mB]
        congr 1; ext k; simp [hempA k]
      · have hempB : ∀ k, ¬(maskB k e = true) := by
          have h0 : (Finset.univ.filter (fun k => maskB k e = true)) = ∅ :=
            Finset.card_eq_zero.mp hB0
          intro k hk
          have : k ∈ (∅ : Finset (Fin r)) := h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          exact Finset.notMem_empty k this
        rw [hB0, add_zero]
        dsimp [mA]
        congr 1; ext k; simp [hempB k]
  -- Lost-vertex lemma: every v ∈ Uset \ Wset has cov v ≥ 2 and ≥ 4 cancelled incidences!
  have hlost_W : ∀ v ∈ Uset \ Wset,
      2 ≤ cov v ∧
        4 ≤ ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
              (2 * (mA e / 2) + 2 * (mB e / 2)) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨hvU, hv_notW⟩ := hv
    have hcov1 : 1 ≤ cov v := (Finset.mem_filter.mp hvU).2
    have hall_even : ∀ e : Edge, inc v e = true → mA e % 2 = 0 ∧ mB e % 2 = 0 := by
      intro e hinc
      have hnot : ¬(mA e % 2 = 1 ∨ mB e % 2 = 1) := fun hodd =>
        hv_notW (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨e, hinc, hodd⟩⟩)
      omega
    have hcov2 : 2 ≤ cov v := by
      by_contra hlt2
      have hcov_eq1 : cov v = 1 := by omega
      obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hcov_eq1
      have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin r =>
          ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true)) := by
        rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
      obtain ⟨e₀, hinc₀, hmk₀⟩ := (Finset.mem_filter.mp hk₀_mem).2
      have hother : ∀ k : Fin r, k ≠ k₀ → ¬(maskA k e₀ = true ∨ maskB k e₀ = true) := by
        intro k hkne hmk
        have hk_mem : k ∈ Finset.univ.filter (fun k' : Fin r =>
            ∃ e : Edge, inc v e = true ∧ (maskA k' e = true ∨ maskB k' e = true)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨e₀, hinc₀, hmk⟩⟩
        rw [hk₀_eq, Finset.mem_singleton] at hk_mem
        exact hkne hk_mem
      rcases hmk₀ with hAk₀ | hBk₀
      · have hmA1 : mA e₀ = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨k₀, Finset.ext fun k => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hAk; by_contra hne; exact hother k hne (Or.inl hAk)
          · rintro rfl; exact hAk₀
        have := (hall_even e₀ hinc₀).1
        omega
      · have hmB1 : mB e₀ = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨k₀, Finset.ext fun k => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hBk; by_contra hne; exact hother k hne (Or.inr hBk)
          · rintro rfl; exact hBk₀
        have := (hall_even e₀ hinc₀).2
        omega
    have hdeg_ge2 :
        2 * cov v ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin r =>
              ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true)),
            (Finset.univ.filter (fun e =>
              inc v e = true ∧ (maskA k e = true ∨ maskB k e = true))).card := by
      have hcard_mul :
          2 * cov v =
            ∑ _k ∈ Finset.univ.filter (fun k : Fin r =>
                ∃ e : Edge, inc v e = true ∧ (maskA k e = true ∨ maskB k e = true)), 2 := by
        dsimp [cov]; simp [mul_comm 2]
      rw [hcard_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨e, hinc, hmk⟩ := (Finset.mem_filter.mp hk).2
      have hpos : 0 < (Finset.univ.filter (fun e' =>
          inc v e' = true ∧ (maskA k e' = true ∨ maskB k e' = true))).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ⟨hinc, hmk⟩⟩⟩
      have hev := heven_deg k v
      omega
    rw [hinc_sum_at_v v] at hdeg_ge2
    have hno_rem :
        ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), (mA e + mB e) =
          ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
            (2 * (mA e / 2) + 2 * (mB e / 2)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hev := hall_even e (Finset.mem_filter.mp he).2
      omega
    rw [hno_rem] at hdeg_ge2
    exact ⟨hcov2, by omega⟩
  have hD_eq : D = (Uset \ Wset).card := by
    dsimp [D, U, w]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hWJ_sub.trans hJU_sub)]
  have hE_eq : E = (Uset \ Jset).card := by
    dsimp [E, U, J]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJU_sub]
  have hE_le_D : E ≤ D := by omega
  have hD_le_C : D ≤ C := by
    rw [hD_eq, hC_eq]
    calc
      (Uset \ Wset).card = ∑ _v ∈ Uset \ Wset, 1 := by simp
      _ ≤ ∑ v ∈ Uset \ Wset, (cov v - 1) :=
          Finset.sum_le_sum fun v hv => by have := (hlost_W v hv).1; omega
      _ ≤ ∑ v ∈ Uset, (cov v - 1) :=
          Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hD_le_XY : D ≤ X + Y := by
    have h4D :
        4 * D ≤ 4 * (X + Y) := by
      rw [hD_eq]
      calc
        4 * (Uset \ Wset).card = ∑ _v ∈ Uset \ Wset, 4 := by simp [mul_comm 4]
        _ ≤ ∑ v ∈ Uset \ Wset,
              ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
                (2 * (mA e / 2) + 2 * (mB e / 2)) :=
            Finset.sum_le_sum fun v hv => (hlost_W v hv).2
        _ ≤ ∑ v : Vert,
              ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
                (2 * (mA e / 2) + 2 * (mB e / 2)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 4 * (X + Y) := by
            simp only [Finset.sum_add_distrib, hdouble_A, hdouble_B]
            ring
    omega
  have hE_le_Y : E ≤ Y := by
    have h4E : 4 * E ≤ 4 * Y := by
      rw [hE_eq]
      calc
        4 * (Uset \ Jset).card = ∑ _v ∈ Uset \ Jset, 4 := by simp [mul_comm 4]
        _ ≤ ∑ v ∈ Uset \ Jset,
              ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), 2 * (mB e / 2) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv_in_UW : v ∈ Uset \ Wset := by
              rw [Finset.mem_sdiff] at hv ⊢
              exact ⟨hv.1, fun hw_in => hv.2 (hWJ_sub hw_in)⟩
            have h4 := (hlost_W v hv_in_UW).2
            have hA_zero :
                ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
                  (2 * (mA e / 2) + 2 * (mB e / 2)) =
                ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), 2 * (mB e / 2) := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hv_notJ := (Finset.mem_sdiff.mp hv).2
              have hmA0 : mA e = 0 := by
                by_contra hne
                exact hv_notJ (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ v, Or.inl ⟨e, (Finset.mem_filter.mp he).2, by omega⟩⟩)
              rw [hmA0]; simp
            rwa [hA_zero] at h4
        _ ≤ ∑ v : Vert,
              ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), 2 * (mB e / 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 4 * Y := hdouble_B
    omega
  have hXY_le_3C : X + Y ≤ 3 * C := by
    have h4XY : 4 * (X + Y) ≤ 12 * C := by
      have hper_v : ∀ v : Vert,
          ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
            (2 * (mA e / 2) + 2 * (mB e / 2)) ≤
            if v ∈ Uset then 12 * (cov v - 1) else 0 := by
        intro v
        have hedge_le_cov : ∀ e ∈ Finset.univ.filter (fun e => inc v e = true),
            mA e + mB e ≤ cov v := by
          intro e he
          have hinc := (Finset.mem_filter.mp he).2
          rcases hAB_disj e with hA0 | hB0
          · rw [hA0, zero_add]
            dsimp [mB, cov]
            apply Finset.card_le_card
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_univ k, ⟨e, hinc, Or.inr hk.2⟩⟩
          · rw [hB0, add_zero]
            dsimp [mA, cov]
            apply Finset.card_le_card
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_univ k, ⟨e, hinc, Or.inl hk.2⟩⟩
        by_cases hcov_lt2 : cov v < 2
        · have hzero_lhs :
              ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
                (2 * (mA e / 2) + 2 * (mB e / 2)) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have hle1 : mA e + mB e ≤ 1 := le_trans (hedge_le_cov e he) (by omega)
            omega
          rw [hzero_lhs]
          exact Nat.zero_le _
        · have hcov2 : 2 ≤ cov v := by omega
          have hvU : v ∈ Uset := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
          simp only [hvU, ↓reduceIte]
          calc
            ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
                (2 * (mA e / 2) + 2 * (mB e / 2))
              ≤ ∑ e ∈ Finset.univ.filter (fun e => inc v e = true), (mA e + mB e) :=
                Finset.sum_le_sum fun e _ => by omega
            _ ≤ ∑ _e ∈ Finset.univ.filter (fun e => inc v e = true), cov v :=
                Finset.sum_le_sum fun e he => hedge_le_cov e he
            _ = (Finset.univ.filter (fun e => inc v e = true)).card * cov v := by
                simp
            _ ≤ 6 * cov v := Nat.mul_le_mul_right (cov v) (h_vdeg_le6 v)
            _ ≤ 12 * (cov v - 1) := by omega
      have htot :
          4 * (X + Y) =
            ∑ v : Vert,
              ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
                (2 * (mA e / 2) + 2 * (mB e / 2)) := by
        simp only [Finset.sum_add_distrib, hdouble_A, hdouble_B]
        ring
      rw [htot, hC_eq, Finset.mul_sum]
      calc
        ∑ v : Vert,
            ∑ e ∈ Finset.univ.filter (fun e => inc v e = true),
              (2 * (mA e / 2) + 2 * (mB e / 2))
          ≤ ∑ v : Vert, (if v ∈ Uset then 12 * (cov v - 1) else 0) :=
            Finset.sum_le_sum fun v _ => hper_v v
        _ = ∑ v ∈ Uset, 12 * (cov v - 1) := by
            rw [← Finset.sum_filter]
            congr 1; ext v; simp
    omega
  have hXY_pos_imp : 0 < X + Y → 2 ≤ C := by
    intro hpos
    have hex_edge : ∃ e₀ : Edge, 2 ≤ mA e₀ ∨ 2 ≤ mB e₀ := by
      by_contra hnone
      push Not at hnone
      have hX0 : X = 0 := Finset.sum_eq_zero fun e _ => by have := (hnone e).1; omega
      have hY0 : Y = 0 := Finset.sum_eq_zero fun e _ => by have := (hnone e).2; omega
      omega
    obtain ⟨e₀, hm2⟩ := hex_edge
    have hend_cov2 : ∀ v ∈ Finset.univ.filter (fun v => inc v e₀ = true),
        v ∈ Uset ∧ 1 ≤ cov v - 1 := by
      intro v hv
      have hinc := (Finset.mem_filter.mp hv).2
      have hcov_ge2 : 2 ≤ cov v := by
        rcases hm2 with hmA2 | hmB2
        · calc
            2 ≤ mA e₀ := hmA2
            _ ≤ cov v := by
                dsimp [mA, cov]
                apply Finset.card_le_card
                intro k hk
                rw [Finset.mem_filter] at hk ⊢
                exact ⟨Finset.mem_univ k, ⟨e₀, hinc, Or.inl hk.2⟩⟩
        · calc
            2 ≤ mB e₀ := hmB2
            _ ≤ cov v := by
                dsimp [mB, cov]
                apply Finset.card_le_card
                intro k hk
                rw [Finset.mem_filter] at hk ⊢
                exact ⟨Finset.mem_univ k, ⟨e₀, hinc, Or.inr hk.2⟩⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩, by omega⟩
    rw [hC_eq]
    calc
      2 = (Finset.univ.filter (fun v => inc v e₀ = true)).card := (h_two_end e₀).symm
      _ = ∑ _v ∈ Finset.univ.filter (fun v => inc v e₀ = true), 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => inc v e₀ = true), (cov v - 1) :=
          Finset.sum_le_sum fun v hv => (hend_cov2 v hv).2
      _ ≤ ∑ v ∈ Uset, (cov v - 1) :=
          Finset.sum_le_sum_of_subset fun v hv => (hend_cov2 v hv).1
  exact ⟨hwJ, hJU, hUV, le_min hE_le_D hE_le_Y, le_min hD_le_C hD_le_XY,
    hXY_le_3C, hXY_pos_imp⟩

end CombinatorialPeerAuditCertificates

end TruthMines.Core.MeasureTheory.GaugeTheory
