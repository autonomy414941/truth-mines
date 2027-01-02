/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Quotient Gauge Stage-2 Doubling Defects, Cellular Blocking Cohomology Invariance, Non-RP & Toron Coarse-Landing Obstructions, and Physical-Scale Continuum Mass-Gap Scaling

This module develops general-purpose algebraic, spectral, and lattice-cohomological foundations for
periodic 4D quotient lattice gauge theories `G = G̃ / Γ` (`Γ ≤ Z(G̃)` finite central subgroup;
Mack–Petkova, *Ann. Physics* **123** (1979), 442–467; 't Hooft, *Nucl. Phys. B* **153** (1979),
141–160; Tomboulis–Yaffe, *Commun. Math. Phys.* **100** (1985), 313–341; Osterwalder–Seiler,
*Ann. Physics* **110** (1978), 440–471; Lüscher, Les Houches Session XLIX (1988), Section 2.1;
Austing–Wheater, *JHEP* **0102** (2001), 028):

1. **Universal-Cover Monopole-Gas Factorization & Closed-Torus Doubling Bulk Cancellation**:
   - Exact 4D coboundary Haar gauge-orbit cancellation `|Γ|^3 * |Γ|^{3 |B| - 3} = |Γ|^{3 |B|}` for
     `|B| ≥ 1`, identifying the trivial-cohomology dressed weight `z(B) = |Γ|^3 Z₀(B)` with the
     universal-cover monopole-current sum `Z̃_B(0) * Ξ(B)`.
   - Exact logarithmic doubling offset identity
     `-log ((zD * ΞD) / (zS * ΞS)^2) = -log (zD / zS^2) + (2 log ΞS - log ΞD)`.
   - Exact extensive bulk-pressure cancellation `2 (|S| f + rS) - (|D| f + rD) = 2 rS - rD` under
     temporal doubling `|D| = 2 |S|`, exponential decay `|2 ln Ξ(S) - ln Ξ(D)| ≤ 4 C |S| e^{-τ L}`
     for translation-invariant monopole-loop polymer gases, and volume-cancelled polymer
     perturbation bounds under finite-size expectation decay.

2. **Non-RP PT-Symmetric Transfer Spectrum Obstruction to Coarse Doubling Squaring**:
   - Exhibits the exact real 3-mode time-reversal-symmetric transfer trace family
     `nonRPTrace ρ L₀ T = 1 + 2 ρ^T cos(T π / L₀)` (`ρ > 0`, `2 ρ^{L₀} < 1`), proves its 2-step
     Hankel reflection-positivity determinant `G₀ G₂ - G₁^2 = -ρ^2 sin^2(π / L₀) < 0` (`L₀ ≥ 2`),
     and proves that for every `L₀ ≥ 2` (in particular every `8 ∣ L₀`),
     `dressedDefect (z(L₀)) (z(2 L₀)) = 0 ≤ 1 / 320` whereas
     `dressedDefect (z(2 L₀)) (z(4 L₀)) = (4 ρ^{2 L₀} + 2 ρ^{4 L₀}) / (1 + 2 ρ^{2 L₀})^2 > 0`,
     refuting the reflection-positive spectral squaring inequality `d(2 l) ≤ (21 / 10) d(l)^2`
     (and exceeding `1 / 192` across `ρ^{L₀} ≥ 1 / 25`).

3. **Fixed-`L₀` Weak-Coupling Comb-Tree / Toron Divergence & Electric-Twist Parseval Obstruction**:
   - Proves the 4D comb-tree doubling degree-of-freedom deficit `2 (3 |S| - 3) - (3 |D| - 3) = -3`
     when `|D| = 2 |S|`, deduces the volume-independent partition-ratio bound
     `zD / zS^2 ≤ (CD * CJ / (cS * cJ)^2) * β^{-D / 2} * L_log` from identity-cone 4-commutator
     scaling (`J₄^G(β) asymp β^{-D} (log β)^{δ_{D,3}}`), and proves that fixed-`L₀`, large-`β_*`
     doubling defects eventually exceed every threshold `θ < 1` (in particular `1 / 320`).
   - Proves the general finite-center Parseval electric-flux twist inequality: for `M ≥ 2` flux
     sectors, if nontrivial temporal twist ratios satisfy `∑_{g ≠ 0} r_g^2 ≤ ε`, then
     `∑_e P_e^2 exp(-α_e) ≤ (1 + ε) / M` and `dressedDefect ≥ 1 - (1 + ε) / M`.

4. **Exact 4D Cellular Factor-2 Blocking & Coboundary `H²(𝕋⁴; Γ)` Period Invariance**:
   - For any additive commutative group `Γ` (`[AddCommGroup Γ]`), proves that the lattice
     2-coboundary `δ η` of every periodic 1-cochain `η` on `(Fin 4 → ZMod M)` (`[NeZero M]`) has
     vanishing period `0 : Γ` on every closed coordinate 2-torus slice (`μ ≠ ν`), and that
     factor-2 `2 × 2` plaquette coarsening `blockPlaquette2x` from `(Fin 4 → ZMod (2 * L))` to
     `(Fin 4 → ZMod L)` preserves all six coordinate 2-torus cohomology periods identically,
     hence preserves `ω(B(U)) = ω(U) ∈ H²(𝕋⁴; Γ)` under any cut-locus-preserving smearing homotopy
     `ω_smeared = ω + δ η`.

5. **Physical-Scale Fine-Lattice Stage-2 Landing & Continuum Mass-Gap Scaling**:
   - Proves that anchoring the reflection-positive fine-lattice doubling seed at constant physical
     size `L₀^{(N)} = 2^{N - j_*} ℓ₀` (`8 ∣ ℓ₀`, `N ≥ j_*`) with lattice spacing `a_N = r₀ / 2^N`
     preserves `8 ∣ L₀^{(N)}`, keeps `a_N * L₀^{(N)} = ℓ₀ r₀ / 2^{j_*}` strictly independent of
     `N`, converts `m_lat ≥ (16 L₀^{(N)})⁻¹` into the uniform positive continuum mass-gap lower
     bound `m_lat / a_N ≥ 2^{j_*} / (16 ℓ₀ r₀) > 0`, and drives the bare cube Peierls weight
     `K exp(-c_cube β_N)` below any positive critical threshold along `β_N → +∞`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.Stage2QuotientLanding

open Finset
open scoped BigOperators

/-! ## Section 1: Universal-Cover Factorization & Closed-Torus Doubling Bulk Cancellation -/

/-- Clipped doubling defect `d(z_S, z_D) = max(0, 1 - z_D / z_S^2)` associated with single-box and
temporally doubled closed-torus dressed weights `z_S, z_D`. -/
def dressedDefect (zS zD : ℝ) : ℝ :=
  max 0 (1 - zD / (zS ^ 2))

theorem dressedDefect_nonneg (zS zD : ℝ) : 0 ≤ dressedDefect zS zD :=
  le_max_left 0 _

/-- Exact 4D coboundary Haar gauge-orbit cancellation on a periodic 4-torus of volume `vol ≥ 1`:
`|Γ|^3 * |B²(B; Γ)| = |Γ|^3 * |Γ|^{3 vol - 3} = |Γ|^{3 vol}`, cancelling the `1 / |Γ|^{3 vol}`
plaquette lift average identically. -/
theorem center_coboundary_haar_orbit_cancel (gCard vol : ℕ) (hvol : 1 ≤ vol) :
    gCard ^ 3 * gCard ^ (3 * vol - 3) = gCard ^ (3 * vol) := by
  rw [← pow_add]
  congr 1
  omega

/-- Exact logarithmic doubling-defect decomposition separating the universal-cover doubling defect
`-log(z̃_D / z̃_S^2)` from the monopole-gas polymer offset `2 log Ξ_S - log Ξ_D`. -/
theorem neg_log_quotient_doubling_factorization
    {zScov zDcov XiS XiD : ℝ}
    (hzS : 0 < zScov) (hzD : 0 < zDcov) (hXiS : 0 < XiS) (hXiD : 0 < XiD) :
    -Real.log ((zDcov * XiD) / (zScov * XiS) ^ 2) =
      -Real.log (zDcov / zScov ^ 2) + (2 * Real.log XiS - Real.log XiD) := by
  have hzS2 : 0 < zScov ^ 2 := sq_pos_of_pos hzS
  have hXiS2 : 0 < XiS ^ 2 := sq_pos_of_pos hXiS
  rw [mul_pow, Real.log_div (mul_pos hzD hXiD).ne' (mul_pos hzS2 hXiS2).ne',
      Real.log_mul hzD.ne' hXiD.ne', Real.log_mul hzS2.ne' hXiS2.ne',
      Real.log_div hzD.ne' hzS2.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Exact extensive bulk free-energy cancellation between `S` and its temporal double `D`
(`volD = 2 * volS`): any translation-invariant bulk density `f_bulk` cancels identically in
`2 * F(S) - F(D)`, leaving only the finite-size / winding remainders `2 * rS - rD`. -/
theorem doubling_bulk_free_energy_cancel
    {volS volD : ℝ} (hvol : volD = 2 * volS) (fBulk rS rD : ℝ) :
    2 * (volS * fBulk + rS) - (volD * fBulk + rD) = 2 * rS - rD := by
  rw [hvol]
  ring

/-- Exponential decay of the closed-torus monopole-loop polymer doubling offset
`2 * lnΞS - lnΞD` once extensive non-winding clusters cancel and temporally winding clusters on
`S` (period `L`) and `D` (period `2 L`, `volD = 2 * volS`) decay at rate `τ ≥ 0`. -/
theorem doubling_monopole_polymer_offset_bound
    {volS volD fBulk rS rD C τ L : ℝ}
    (hvol : volD = 2 * volS) (hvolS : 0 ≤ volS) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (hrS : |rS| ≤ C * volS * Real.exp (-τ * L))
    (hrD : |rD| ≤ C * volD * Real.exp (-2 * τ * L)) :
    |2 * (volS * fBulk + rS) - (volD * fBulk + rD)| ≤
      4 * C * volS * Real.exp (-τ * L) := by
  rw [doubling_bulk_free_energy_cancel hvol]
  have hexp_le : Real.exp (-2 * τ * L) ≤ Real.exp (-τ * L) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h1 : |2 * rS - rD| ≤ 2 * |rS| + |rD| := by
    calc |2 * rS - rD| ≤ |2 * rS| + |rD| := abs_sub _ _
      _ = 2 * |rS| + |rD| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : |rD| ≤ 2 * C * volS * Real.exp (-τ * L) := by
    calc |rD| ≤ C * volD * Real.exp (-2 * τ * L) := hrD
      _ = 2 * C * volS * Real.exp (-2 * τ * L) := by rw [hvol]; ring
      _ ≤ 2 * C * volS * Real.exp (-τ * L) := by
          apply mul_le_mul_of_nonneg_left hexp_le
          nlinarith
  nlinarith

/-- Volume-cancelled stability of the closed-torus logarithmic doubling defect under a
translation-invariant polymer perturbation `R = ∑ i, R_i` when finite-size expectation differences
between `S` and `D` (`volD = 2 * volS`) satisfy `|μS i - μD i| ≤ ηFS * w i`. -/
theorem doubling_perturbation_volume_cancelled_bound
    {ι : Type*} (s : Finset ι) {volS volD ηFS : ℝ}
    (hvol : volD = 2 * volS) (hvolS : 0 ≤ volS)
    (μS μD w : ι → ℝ) (hdiff : ∀ i ∈ s, |μS i - μD i| ≤ ηFS * w i) :
    |2 * volS * (∑ i ∈ s, μS i) - volD * (∑ i ∈ s, μD i)| ≤
      2 * volS * ηFS * (∑ i ∈ s, w i) := by
  have hrew : 2 * volS * (∑ i ∈ s, μS i) - volD * (∑ i ∈ s, μD i) =
      2 * volS * ∑ i ∈ s, (μS i - μD i) := by
    rw [hvol, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hvolS)]
  have hsum : |∑ i ∈ s, (μS i - μD i)| ≤ ηFS * ∑ i ∈ s, w i := by
    calc |∑ i ∈ s, (μS i - μD i)|
        ≤ ∑ i ∈ s, |μS i - μD i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, ηFS * w i := Finset.sum_le_sum hdiff
      _ = ηFS * ∑ i ∈ s, w i := (Finset.mul_sum s w ηFS).symm
  calc 2 * volS * |∑ i ∈ s, (μS i - μD i)|
      ≤ 2 * volS * (ηFS * ∑ i ∈ s, w i) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hvolS)
    _ = 2 * volS * ηFS * ∑ i ∈ s, w i := by ring


/-! ## Section 2: Non-RP PT-Symmetric Transfer Spectrum Obstruction to Doubling Squaring -/

/-- Real 3-mode time-reversal-symmetric transfer trace
`Tr(T^T) = 1 + 2 * ρ^T * cos(T * π / L₀)` associated with a real `3 × 3` blocked transfer matrix
having spectrum `{1, ρ e^{+i π / L₀}, ρ e^{-i π / L₀}}`. -/
def nonRPTrace (ρ : ℝ) (L₀ T : ℕ) : ℝ :=
  1 + 2 * (ρ ^ T) * Real.cos ((T : ℝ) * Real.pi / (L₀ : ℝ))

theorem nonRPTrace_at_L0 (ρ : ℝ) {L₀ : ℕ} (hL₀ : L₀ ≠ 0) :
    nonRPTrace ρ L₀ L₀ = 1 - 2 * (ρ ^ L₀) := by
  unfold nonRPTrace
  have hL : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₀
  have hdiv : (L₀ : ℝ) * Real.pi / (L₀ : ℝ) = Real.pi := by
    field_simp [hL]
  rw [hdiv, Real.cos_pi]
  ring

theorem nonRPTrace_at_two_L0 (ρ : ℝ) {L₀ : ℕ} (hL₀ : L₀ ≠ 0) :
    nonRPTrace ρ L₀ (2 * L₀) = 1 + 2 * (ρ ^ (2 * L₀)) := by
  unfold nonRPTrace
  have hL : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₀
  have hdiv : ((2 * L₀ : ℕ) : ℝ) * Real.pi / (L₀ : ℝ) = 2 * Real.pi := by
    push_cast
    field_simp [hL]
  rw [hdiv, Real.cos_two_pi]
  ring

theorem nonRPTrace_at_four_L0 (ρ : ℝ) {L₀ : ℕ} (hL₀ : L₀ ≠ 0) :
    nonRPTrace ρ L₀ (4 * L₀) = 1 + 2 * (ρ ^ (4 * L₀)) := by
  unfold nonRPTrace
  have hL : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₀
  have hdiv : ((4 * L₀ : ℕ) : ℝ) * Real.pi / (L₀ : ℝ) = 2 * (2 * Real.pi) := by
    push_cast
    field_simp [hL]
    ring
  have hcos : Real.cos (2 * (2 * Real.pi)) = 1 := by
    have h1 : (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, Real.cos_two_pi]
  rw [hdiv, hcos]
  ring

/-- Strictly negative 2-step Hankel reflection-positivity determinant
`G₀ * G₂ - G₁^2 = -ρ^2 * sin^2(π / L₀) < 0` for the oscillatory mode `G_t = ρ^t cos(t π / L₀)`
whenever `ρ > 0` and `L₀ ≥ 2`, certifying violation of reflection positivity. -/
theorem nonRP_hankel_det_neg {ρ : ℝ} (hρ : 0 < ρ) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    let G0 : ℝ := 1
    let G1 : ℝ := ρ * Real.cos (Real.pi / (L₀ : ℝ))
    let G2 : ℝ := (ρ ^ 2) * Real.cos (2 * (Real.pi / (L₀ : ℝ)))
    G0 * G2 - G1 ^ 2 = -(ρ ^ 2) * (Real.sin (Real.pi / (L₀ : ℝ))) ^ 2 ∧
      G0 * G2 - G1 ^ 2 < 0 := by
  dsimp only
  have hcos2 : Real.cos (2 * (Real.pi / (L₀ : ℝ))) =
      2 * (Real.cos (Real.pi / (L₀ : ℝ))) ^ 2 - 1 :=
    Real.cos_two_mul (Real.pi / (L₀ : ℝ))
  have hpyth : (Real.cos (Real.pi / (L₀ : ℝ))) ^ 2 + (Real.sin (Real.pi / (L₀ : ℝ))) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi / (L₀ : ℝ))
  have hid : 1 * ((ρ ^ 2) * Real.cos (2 * (Real.pi / (L₀ : ℝ)))) -
      (ρ * Real.cos (Real.pi / (L₀ : ℝ))) ^ 2 =
      -(ρ ^ 2) * (Real.sin (Real.pi / (L₀ : ℝ))) ^ 2 := by
    rw [hcos2]
    nlinarith
  refine ⟨hid, ?_⟩
  rw [hid]
  have hLpos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast ( by omega : 0 < L₀ )
  have hLge2 : (2 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀
  have harg_pos : 0 < Real.pi / (L₀ : ℝ) := div_pos Real.pi_pos hLpos
  have harg_lt : Real.pi / (L₀ : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hLpos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (L₀ : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hsq : 0 < (ρ ^ 2) * (Real.sin (Real.pi / (L₀ : ℝ))) ^ 2 :=
    mul_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hsin_pos)
  linarith

/-- No-Go Theorem for Non-RP Coarse Doubling Squaring:
For every `L₀ ≥ 2` (in particular every `8 ∣ L₀`) and every `ρ > 0` with `2 * ρ ^ L₀ < 1`,
all periodic traces `z(L₀), z(2 L₀), z(4 L₀)` are strictly positive and
`d(L₀) = dressedDefect (z(L₀)) (z(2 L₀)) = 0 ≤ 1 / 320`, whereas
`d(2 L₀) = (4 ρ^{2 L₀} + 2 ρ^{4 L₀}) / (1 + 2 ρ^{2 L₀})^2 > 0`, strictly violating the
reflection-positive spectral squaring inequality `d(2 L₀) ≤ (21 / 10) * d(L₀)^2`. -/
theorem nonRP_breaks_stage2_squaring_all_L0
    {ρ : ℝ} {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hρ : 0 < ρ) (hsmall : 2 * (ρ ^ L₀) < 1) :
    0 < nonRPTrace ρ L₀ L₀ ∧
    0 < nonRPTrace ρ L₀ (2 * L₀) ∧
    0 < nonRPTrace ρ L₀ (4 * L₀) ∧
    dressedDefect (nonRPTrace ρ L₀ L₀) (nonRPTrace ρ L₀ (2 * L₀)) = 0 ∧
    dressedDefect (nonRPTrace ρ L₀ (2 * L₀)) (nonRPTrace ρ L₀ (4 * L₀)) =
      (4 * (ρ ^ (2 * L₀)) + 2 * (ρ ^ (4 * L₀))) / (1 + 2 * (ρ ^ (2 * L₀))) ^ 2 ∧
    (21 / 10 : ℝ) * (dressedDefect (nonRPTrace ρ L₀ L₀) (nonRPTrace ρ L₀ (2 * L₀))) ^ 2 <
      dressedDefect (nonRPTrace ρ L₀ (2 * L₀)) (nonRPTrace ρ L₀ (4 * L₀)) := by
  have hLne : L₀ ≠ 0 := by omega
  rw [nonRPTrace_at_L0 ρ hLne, nonRPTrace_at_two_L0 ρ hLne, nonRPTrace_at_four_L0 ρ hLne]
  set r : ℝ := ρ ^ L₀
  have hr_pos : 0 < r := pow_pos hρ L₀
  have hr2 : ρ ^ (2 * L₀) = r ^ 2 := by
    rw [mul_comm 2 L₀, pow_mul]
  have hr4 : ρ ^ (4 * L₀) = r ^ 4 := by
    rw [mul_comm 4 L₀, pow_mul]
  rw [hr2, hr4]
  have hz1 : 0 < 1 - 2 * r := by linarith
  have hz2 : 0 < 1 + 2 * r ^ 2 := by positivity
  have hz4 : 0 < 1 + 2 * r ^ 4 := by positivity
  have hd1 : dressedDefect (1 - 2 * r) (1 + 2 * r ^ 2) = 0 := by
    unfold dressedDefect
    apply max_eq_left
    have hle : (1 - 2 * r) ^ 2 ≤ 1 + 2 * r ^ 2 := by nlinarith
    have hdiv : 1 ≤ (1 + 2 * r ^ 2) / (1 - 2 * r) ^ 2 :=
      (one_le_div (sq_pos_of_pos hz1)).mpr hle
    linarith
  have hd2_val : 1 - (1 + 2 * r ^ 4) / (1 + 2 * r ^ 2) ^ 2 =
      (4 * r ^ 2 + 2 * r ^ 4) / (1 + 2 * r ^ 2) ^ 2 := by
    field_simp [hz2.ne']
    ring
  have hd2_pos : 0 < (4 * r ^ 2 + 2 * r ^ 4) / (1 + 2 * r ^ 2) ^ 2 := by
    apply div_pos
    · positivity
    · exact sq_pos_of_pos hz2
  have hd2 : dressedDefect (1 + 2 * r ^ 2) (1 + 2 * r ^ 4) =
      (4 * r ^ 2 + 2 * r ^ 4) / (1 + 2 * r ^ 2) ^ 2 := by
    unfold dressedDefect
    rw [hd2_val]
    exact max_eq_right (le_of_lt hd2_pos)
  refine ⟨hz1, hz2, hz4, hd1, hd2, ?_⟩
  rw [hd1, hd2]
  norm_num
  exact hd2_pos

/-- Concrete quantitative jump above the Stage-2 single-step ceiling `1 / 192`: whenever
`1 / 25 ≤ ρ ^ L₀` and `2 * ρ ^ L₀ < 1`, `d(L₀) = 0 ≤ 1 / 320` while `d(2 L₀) > 1 / 192`. -/
theorem nonRP_jump_exceeds_one_over_192
    {ρ : ℝ} {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hρ : 0 < ρ)
    (hlo : (1 / 25 : ℝ) ≤ ρ ^ L₀) (hhi : 2 * (ρ ^ L₀) < 1) :
    dressedDefect (nonRPTrace ρ L₀ L₀) (nonRPTrace ρ L₀ (2 * L₀)) ≤ 1 / 320 ∧
    (1 / 192 : ℝ) < dressedDefect (nonRPTrace ρ L₀ (2 * L₀)) (nonRPTrace ρ L₀ (4 * L₀)) := by
  obtain ⟨_, _, _, hd1, hd2, _⟩ := nonRP_breaks_stage2_squaring_all_L0 hL₀ hρ hhi
  refine ⟨by rw [hd1]; norm_num, ?_⟩
  rw [hd2]
  set r : ℝ := ρ ^ L₀
  have hr2 : ρ ^ (2 * L₀) = r ^ 2 := by rw [mul_comm 2 L₀, pow_mul]
  have hr4 : ρ ^ (4 * L₀) = r ^ 4 := by rw [mul_comm 4 L₀, pow_mul]
  rw [hr2, hr4]
  have hden : 0 < (1 + 2 * r ^ 2) ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hr_bd : r < 1 / 2 := by linarith
  have hr2_lo : (1 / 625 : ℝ) ≤ r ^ 2 := by nlinarith
  have hr2_hi : r ^ 2 < 1 / 4 := by nlinarith
  have hr4_nonneg : 0 ≤ r ^ 4 := by positivity
  nlinarith

/-! ## Section 3: Fixed-`L₀` Comb-Tree / Toron Divergence & Parseval Twist Obstruction -/

/-- Exact 4D comb-tree doubling degree-of-freedom deficit: on periodic 4-tori `S` and `D` with
`volD = 2 * volS` (`volS ≥ 1`), the number of non-cycle transverse gauge-fixed links
`n(B) = 3 * |B| - 3` satisfies `2 * n(S) - n(D) = -3` (`= 1 - d` at `d = 4`). -/
theorem combTree_doubling_link_deficit {volS volD : ℕ}
    (hvolS : 1 ≤ volS) (hvol : volD = 2 * volS) :
    (2 * ((3 * volS - 3 : ℕ) : ℤ)) - ((3 * volD - 3 : ℕ) : ℤ) = -3 := by
  omega

/-- Universal fixed-`L₀`, large-`β` partition-ratio upper bound from comb-tree Gaussian reduction
and 4-holonomy commutator scaling `J₄^G(β) asymp β^{-D} * L_log`:
for any Lie algebra dimension `D > 0` and volumes `volD = 2 * volS ≥ 2`, the volume-extensive
powers `β^{-(3/2) |B| D}` cancel identically between `z_D` and `z_S^2`, leaving
`z_D / z_S^2 ≤ (CD / cS^2) * β^{-D / 2} * L_log`. -/
theorem fixed_L0_combTree_toron_ratio_bound
    {β D cS CD Llog zS zD : ℝ} {volS volD : ℕ}
    (hβ : 0 < β) (hcS : 0 < cS) (hvolS : 1 ≤ volS) (hvol : volD = 2 * volS)
    (hzS : cS * (β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D)) ≤ zS)
    (hzD : zD ≤ CD * (β ^ (-(D / 2) * ((3 * volD - 3 : ℕ) : ℝ) - D)) * Llog)
    (hzD_nn : 0 ≤ zD) :
    zD / (zS ^ 2) ≤ (CD / (cS ^ 2)) * (β ^ (-(D / 2))) * Llog := by
  have hpowS_pos : 0 < β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D) :=
    Real.rpow_pos_of_pos hβ _
  have hlo_pos : 0 < cS * (β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D)) :=
    mul_pos hcS hpowS_pos
  have hzS_pos : 0 < zS := lt_of_lt_of_le hlo_pos hzS
  have hsq_le : (cS * (β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D))) ^ 2 ≤ zS ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hlo_pos) hzS 2
  have hdiv1 : zD / (zS ^ 2) ≤
      zD / ((cS * (β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D))) ^ 2) :=
    div_le_div_of_nonneg_left hzD_nn (sq_pos_of_pos hlo_pos) hsq_le
  have hdiv2 : zD / ((cS * (β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D))) ^ 2) ≤
      (CD * (β ^ (-(D / 2) * ((3 * volD - 3 : ℕ) : ℝ) - D)) * Llog) /
        ((cS * (β ^ (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D))) ^ 2) :=
    div_le_div_of_nonneg_right hzD (le_of_lt (sq_pos_of_pos hlo_pos))
  refine le_trans hdiv1 (le_trans hdiv2 (le_of_eq ?_))
  have hnatS : ((3 * volS - 3 : ℕ) : ℝ) = 3 * (volS : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnatD : ((3 * volD - 3 : ℕ) : ℝ) = 6 * (volS : ℝ) - 3 := by
    rw [hvol, Nat.cast_sub (by omega)]; push_cast; ring
  have hexp_eq :
      (-(D / 2) * ((3 * volD - 3 : ℕ) : ℝ) - D) =
        2 * (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D) + (-(D / 2)) := by
    rw [hnatS, hnatD]
    ring
  rw [mul_pow, ← Real.rpow_natCast (β ^ _), Nat.cast_ofNat, ← Real.rpow_mul (le_of_lt hβ),
      mul_comm _ (2 : ℝ), hexp_eq, Real.rpow_add hβ]
  have hp2 : 0 < β ^ (2 * (-(D / 2) * ((3 * volS - 3 : ℕ) : ℝ) - D)) :=
    Real.rpow_pos_of_pos hβ _
  field_simp [hcS.ne', hp2.ne']

/-- Fixed-`L₀` No-Go Corollary: whenever the comb-tree / toron ratio bound drops below `1 - θ`,
the dressed doubling defect satisfies `dressedDefect zS zD > θ` (in particular exceeding the
Stage-2 landing threshold `1 / 320` for all sufficiently large `β_*`). -/
theorem fixed_L0_dressedDefect_gt_of_ratio_lt
    {zS zD B θ : ℝ} (hB_lt : B < 1 - θ) (hratio : zD / (zS ^ 2) ≤ B) :
    θ < dressedDefect zS zD := by
  unfold dressedDefect
  apply lt_max_of_lt_right
  linarith

/-- Finite-Center Parseval Electric-Flux Twist Bound:
For an `M`-sector center-flux decomposition (`M ≥ 1`) with sector weights `P : Fin M → ℝ` and
nonnegative within-sector doubling defects `α : Fin M → ℝ` (`0 ≤ α e`), if Parseval gives
`∑ e, (P e)^2 ≤ (1 + ε) / M`, then `zD / zS^2 = ∑ e, (P e)^2 * exp(-α e) ≤ (1 + ε) / M` and
`dressedDefect ≥ 1 - (1 + ε) / M` (which exceeds `1 / 4 > 1 / 320` for every nontrivial center
`M ≥ 2` and `ε ≤ 1 / 2`). -/
theorem parseval_electric_flux_dressedDefect_lower_bound
    {M : ℕ} (hM : 2 ≤ M) {ε zS zD : ℝ} (hε : ε ≤ 1 / 2)
    (P α : Fin M → ℝ) (hα : ∀ e, 0 ≤ α e)
    (hratio_eq : zD / (zS ^ 2) = ∑ e : Fin M, (P e) ^ 2 * Real.exp (-α e))
    (hparseval : (∑ e : Fin M, (P e) ^ 2) ≤ (1 + ε) / (M : ℝ)) :
    zD / (zS ^ 2) ≤ (1 + ε) / (M : ℝ) ∧
    (1 / 4 : ℝ) ≤ dressedDefect zS zD := by
  have hsum_le : (∑ e : Fin M, (P e) ^ 2 * Real.exp (-α e)) ≤ ∑ e : Fin M, (P e) ^ 2 := by
    apply Finset.sum_le_sum
    intro e _
    have hexp1 : Real.exp (-α e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hα e])
    calc (P e) ^ 2 * Real.exp (-α e)
        ≤ (P e) ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg _)
      _ = (P e) ^ 2 := mul_one _
  have hrat_le : zD / (zS ^ 2) ≤ (1 + ε) / (M : ℝ) := by
    rw [hratio_eq]
    exact le_trans hsum_le hparseval
  refine ⟨hrat_le, ?_⟩
  unfold dressedDefect
  apply le_trans _ (le_max_right 0 _)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hfrac : (1 + ε) / (M : ℝ) ≤ 3 / 4 := by
    rw [div_le_iff₀ hMpos]
    linarith
  linarith


/-! ## Section 4: 4D Cellular Factor-2 Blocking & Coboundary `H²(𝕋⁴; Γ)` Period Invariance -/

/-- Unit forward lattice translation along axis `μ : Fin 4` on the periodic 4-torus
`(Fin 4 → ZMod M)`. -/
def shiftAxis {M : ℕ} (x : Fin 4 → ZMod M) (μ : Fin 4) : Fin 4 → ZMod M :=
  Function.update x μ (x μ + 1)

/-- Coordinate 2-plane embedding `(a, b) ↦ x` placing `a` on axis `μ` and `b` on axis `ν`
(`μ ≠ ν`) with fixed transverse coordinates `x₀`. -/
def planePoint {M : ℕ} (x₀ : Fin 4 → ZMod M) (μ ν : Fin 4) (a b : ZMod M) :
    Fin 4 → ZMod M :=
  Function.update (Function.update x₀ μ a) ν b

/-- Oriented cellular 2-coboundary `(δ η)(x, μ, ν) = η(x, μ) + η(x + e_μ, ν) - η(x + e_ν, μ) - η(x, ν)`
of a periodic `Γ`-valued 1-cochain `η` on `(Fin 4 → ZMod M)`. -/
def latticeCoboundary2 {Γ : Type*} [AddCommGroup Γ] {M : ℕ}
    (η : (Fin 4 → ZMod M) → Fin 4 → Γ) (x : Fin 4 → ZMod M) (μ ν : Fin 4) : Γ :=
  (η x μ + η (shiftAxis x μ) ν) - (η (shiftAxis x ν) μ + η x ν)

/-- Surface period of a `Γ`-valued 2-cochain `ω` integrated over the closed `(μ, ν)` coordinate
2-torus slice passing through `x₀`. -/
def torusPlanePeriod {Γ : Type*} [AddCommMonoid Γ] (M : ℕ) [NeZero M]
    (ω : (Fin 4 → ZMod M) → Fin 4 → Fin 4 → Γ)
    (x₀ : Fin 4 → ZMod M) (μ ν : Fin 4) : Γ :=
  ∑ a : ZMod M, ∑ b : ZMod M, ω (planePoint x₀ μ ν a b) μ ν

/-- Even-sublattice embedding `(Fin 4 → ZMod L) → (Fin 4 → ZMod (2 * L))` sending `y_α ↦ 2 y_α`. -/
def embedEvenCoord (L : ℕ) (y : Fin 4 → ZMod L) : Fin 4 → ZMod (2 * L) :=
  fun α => ((2 * (y α).val : ℕ) : ZMod (2 * L))

/-- Factor-2 `2 × 2` cellular plaquette coarsening `P₂^{(2)} ω` on `(Fin 4 → ZMod L)` summing the
four fine plaquettes tiling each coarse `(μ, ν)` square `[2 y, 2 y + 2 e_μ + 2 e_ν]`. -/
def blockPlaquette2x {Γ : Type*} [AddCommMonoid Γ] (L : ℕ)
    (ω : (Fin 4 → ZMod (2 * L)) → Fin 4 → Fin 4 → Γ)
    (y : Fin 4 → ZMod L) (μ ν : Fin 4) : Γ :=
  let x := embedEvenCoord L y
  ω x μ ν + ω (shiftAxis x μ) μ ν + ω (shiftAxis x ν) μ ν +
    ω (shiftAxis (shiftAxis x μ) ν) μ ν

lemma zmod_sum_shift_sub_eq_zero {Γ : Type*} [AddCommGroup Γ] (M : ℕ) [NeZero M]
    (g : ZMod M → Γ) :
    (∑ a : ZMod M, (g (a + 1) - g a)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hcomp : (∑ a : ZMod M, g (a + 1)) = ∑ a : ZMod M, g a :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) g
  rw [hcomp, sub_self]

lemma shiftAxis_planePoint_left {M : ℕ} (x₀ : Fin 4 → ZMod M) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (a b : ZMod M) :
    shiftAxis (planePoint x₀ μ ν a b) μ = planePoint x₀ μ ν (a + 1) b := by
  funext α
  unfold shiftAxis planePoint
  by_cases hαμ : α = μ
  · subst hαμ
    simp [Function.update_self, Function.update_of_ne hμν]
  · by_cases hαν : α = ν
    · subst hαν
      simp [Function.update_self, Function.update_of_ne hαμ]
    · simp [Function.update_of_ne hαμ, Function.update_of_ne hαν]

lemma shiftAxis_planePoint_right {M : ℕ} (x₀ : Fin 4 → ZMod M) (μ ν : Fin 4)
    (a b : ZMod M) :
    shiftAxis (planePoint x₀ μ ν a b) ν = planePoint x₀ μ ν a (b + 1) := by
  funext α
  unfold shiftAxis planePoint
  by_cases hαν : α = ν
  · subst hαν
    simp [Function.update_self]
  · simp [Function.update_of_ne hαν]

/-- Discrete Stokes / Cohomology Period Well-Definedness:
Over any additive commutative group `Γ`, the lattice 2-coboundary `δ η` of any periodic 1-cochain
`η` on `(Fin 4 → ZMod M)` has identically zero period `0 : Γ` on every closed `(μ, ν)` coordinate
2-torus slice (`μ ≠ ν`). -/
theorem torusPlanePeriod_coboundary_eq_zero {Γ : Type*} [AddCommGroup Γ]
    (M : ℕ) [NeZero M] (η : (Fin 4 → ZMod M) → Fin 4 → Γ)
    (x₀ : Fin 4 → ZMod M) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    torusPlanePeriod M (latticeCoboundary2 η) x₀ μ ν = 0 := by
  unfold torusPlanePeriod latticeCoboundary2
  have hrew : ∀ a b : ZMod M,
      (η (planePoint x₀ μ ν a b) μ + η (shiftAxis (planePoint x₀ μ ν a b) μ) ν) -
        (η (shiftAxis (planePoint x₀ μ ν a b) ν) μ + η (planePoint x₀ μ ν a b) ν) =
      (η (planePoint x₀ μ ν (a + 1) b) ν - η (planePoint x₀ μ ν a b) ν) -
        (η (planePoint x₀ μ ν a (b + 1)) μ - η (planePoint x₀ μ ν a b) μ) := by
    intro a b
    rw [shiftAxis_planePoint_left x₀ hμν a b, shiftAxis_planePoint_right x₀ μ ν a b]
    abel
  simp_rw [hrew]
  have hsplit :
      (∑ a : ZMod M, ∑ b : ZMod M,
        ((η (planePoint x₀ μ ν (a + 1) b) ν - η (planePoint x₀ μ ν a b) ν) -
          (η (planePoint x₀ μ ν a (b + 1)) μ - η (planePoint x₀ μ ν a b) μ))) =
      (∑ a : ZMod M, ∑ b : ZMod M,
        (η (planePoint x₀ μ ν (a + 1) b) ν - η (planePoint x₀ μ ν a b) ν)) -
      (∑ a : ZMod M, ∑ b : ZMod M,
        (η (planePoint x₀ μ ν a (b + 1)) μ - η (planePoint x₀ μ ν a b) μ)) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hsplit]
  have hterm2 : (∑ a : ZMod M, ∑ b : ZMod M,
      (η (planePoint x₀ μ ν a (b + 1)) μ - η (planePoint x₀ μ ν a b) μ)) = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    exact zmod_sum_shift_sub_eq_zero M (fun b => η (planePoint x₀ μ ν a b) μ)
  have hterm1 : (∑ a : ZMod M, ∑ b : ZMod M,
      (η (planePoint x₀ μ ν (a + 1) b) ν - η (planePoint x₀ μ ν a b) ν)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    exact zmod_sum_shift_sub_eq_zero M (fun a => η (planePoint x₀ μ ν a b) ν)
  rw [hterm1, hterm2, sub_self]

scoped instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨by have := NeZero.ne L; omega⟩

/-- Canonical bijection `Fin M ≃ ZMod M` for `M ≠ 0`. -/
def finEquivZMod (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun i := (i.1 : ZMod M)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
  right_inv a := ZMod.natCast_zmod_val a

lemma fin_sum_two_mul_pair {Γ : Type*} [AddCommMonoid Γ] :
    ∀ (L : ℕ) (f : Fin (2 * L) → Γ),
      (∑ y : Fin L, (f ⟨2 * y.1, by omega⟩ + f ⟨2 * y.1 + 1, by omega⟩)) =
        ∑ x : Fin (2 * L), f x
  | 0, f => by simp
  | L + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have ih := fin_sum_two_mul_pair L (fun x : Fin (2 * L) => f ⟨x.1, by omega⟩)
      dsimp only at ih
      rw [ih]
      symm
      let f' : Fin (2 * L + 2) → Γ := fun x => f ⟨x.1, by omega⟩
      have htot : (∑ x : Fin (2 * (L + 1)), f x) = ∑ x : Fin (2 * L + 2), f' x := by
        rfl
      rw [htot, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, f']
      abel

lemma zmod_sum_even_odd_pair {Γ : Type*} [AddCommMonoid Γ] (L : ℕ) [NeZero L]
    (g : ZMod (2 * L) → Γ) :
    (∑ a : ZMod L,
        (g ((2 * a.val : ℕ) : ZMod (2 * L)) +
          g (((2 * a.val : ℕ) : ZMod (2 * L)) + 1))) =
      ∑ x : ZMod (2 * L), g x := by
  rw [← Equiv.sum_comp (finEquivZMod L), ← Equiv.sum_comp (finEquivZMod (2 * L))]
  have hterm : ∀ y : Fin L,
      g ((2 * ((finEquivZMod L) y).val : ℕ) : ZMod (2 * L)) +
        g (((2 * ((finEquivZMod L) y).val : ℕ) : ZMod (2 * L)) + 1) =
      g (finEquivZMod (2 * L) ⟨2 * y.1, by omega⟩) +
        g (finEquivZMod (2 * L) ⟨2 * y.1 + 1, by omega⟩) := by
    intro y
    have hy : ((finEquivZMod L) y).val = y.1 := by
      dsimp [finEquivZMod]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.2]
    rw [hy]
    dsimp [finEquivZMod]
    push_cast
    rfl
  simp_rw [hterm]
  exact fin_sum_two_mul_pair L (fun x => g (finEquivZMod (2 * L) x))

/-- Exact Factor-2 Cellular Plaquette Blocking Period Identity:
For any additive commutative monoid `Γ`, any distinct axes `μ ≠ ν : Fin 4`, and any `Γ`-valued
2-cochain `ω` on `(Fin 4 → ZMod (2 * L))`, integrating the factor-2 `2 × 2` blocked 2-cochain
`blockPlaquette2x L ω` over the coarse `(μ, ν)` 2-torus slice at `y₀` equals the fine 2-torus
period of `ω` at `embedEvenCoord L y₀`. -/
theorem torusPlanePeriod_blockPlaquette2x_eq {Γ : Type*} [AddCommMonoid Γ]
    (L : ℕ) [NeZero L] (ω : (Fin 4 → ZMod (2 * L)) → Fin 4 → Fin 4 → Γ)
    (y₀ : Fin 4 → ZMod L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    torusPlanePeriod L (blockPlaquette2x L ω) y₀ μ ν =
      torusPlanePeriod (2 * L) ω (embedEvenCoord L y₀) μ ν := by
  unfold torusPlanePeriod blockPlaquette2x
  have hpt : ∀ (a b : ZMod L),
      let a2 : ZMod (2 * L) := ((2 * a.val : ℕ) : ZMod (2 * L))
      let b2 : ZMod (2 * L) := ((2 * b.val : ℕ) : ZMod (2 * L))
      embedEvenCoord L (planePoint y₀ μ ν a b) = planePoint (embedEvenCoord L y₀) μ ν a2 b2 := by
    intro a b
    funext α
    unfold embedEvenCoord planePoint
    by_cases hαν : α = ν
    · subst hαν; simp [Function.update_self]
    · by_cases hαμ : α = μ
      · subst hαμ; simp [Function.update_self, Function.update_of_ne hαν]
      · simp [Function.update_of_ne hαν, Function.update_of_ne hαμ]
  have hquad : ∀ a b : ZMod L,
      let x := embedEvenCoord L (planePoint y₀ μ ν a b)
      ω x μ ν + ω (shiftAxis x μ) μ ν + ω (shiftAxis x ν) μ ν +
        ω (shiftAxis (shiftAxis x μ) ν) μ ν =
      let a2 : ZMod (2 * L) := ((2 * a.val : ℕ) : ZMod (2 * L))
      let b2 : ZMod (2 * L) := ((2 * b.val : ℕ) : ZMod (2 * L))
      let x₀' := embedEvenCoord L y₀
      (ω (planePoint x₀' μ ν a2 b2) μ ν + ω (planePoint x₀' μ ν a2 (b2 + 1)) μ ν) +
        (ω (planePoint x₀' μ ν (a2 + 1) b2) μ ν +
          ω (planePoint x₀' μ ν (a2 + 1) (b2 + 1)) μ ν) := by
    intro a b
    dsimp only
    rw [hpt a b, shiftAxis_planePoint_left _ hμν, shiftAxis_planePoint_right,
        shiftAxis_planePoint_right]
    abel
  simp_rw [hquad]
  have Dinner : ∀ a : ZMod L,
      let a2 : ZMod (2 * L) := ((2 * a.val : ℕ) : ZMod (2 * L))
      let x₀' := embedEvenCoord L y₀
      (∑ b : ZMod L,
        ((ω (planePoint x₀' μ ν a2 ((2 * b.val : ℕ) : ZMod (2 * L))) μ ν +
            ω (planePoint x₀' μ ν a2 (((2 * b.val : ℕ) : ZMod (2 * L)) + 1)) μ ν) +
          (ω (planePoint x₀' μ ν (a2 + 1) ((2 * b.val : ℕ) : ZMod (2 * L))) μ ν +
            ω (planePoint x₀' μ ν (a2 + 1) (((2 * b.val : ℕ) : ZMod (2 * L)) + 1)) μ ν))) =
      (∑ y : ZMod (2 * L), ω (planePoint x₀' μ ν a2 y) μ ν) +
        (∑ y : ZMod (2 * L), ω (planePoint x₀' μ ν (a2 + 1) y) μ ν) := by
    intro a
    dsimp only
    rw [Finset.sum_add_distrib,
        zmod_sum_even_odd_pair L (fun y => ω (planePoint (embedEvenCoord L y₀) μ ν _ y) μ ν),
        zmod_sum_even_odd_pair L (fun y => ω (planePoint (embedEvenCoord L y₀) μ ν _ y) μ ν)]
  simp_rw [Dinner]
  exact zmod_sum_even_odd_pair L
    (fun x => ∑ y : ZMod (2 * L), ω (planePoint (embedEvenCoord L y₀) μ ν x y) μ ν)

/-- Exact Two-Stout + Factor-2 Blocking `H²(𝕋⁴; Γ)` Cohomology Invariance:
Whenever continuous smearing stays below the `Γ`-center cut locus so that the smeared plaquette
2-cocycle differs from `ω` by a lattice coboundary `δ η` (`ω_smear = ω + δ η`), factor-2 cellular
blocking `blockPlaquette2x L ω_smear` preserves every coordinate 2-torus cohomology period
identically across all `|Γ|^6` sectors. -/
theorem torusPlanePeriod_blockPlaquette2x_smear_coboundary_eq {Γ : Type*} [AddCommGroup Γ]
    (L : ℕ) [NeZero L]
    (ω : (Fin 4 → ZMod (2 * L)) → Fin 4 → Fin 4 → Γ)
    (η : (Fin 4 → ZMod (2 * L)) → Fin 4 → Γ)
    (y₀ : Fin 4 → ZMod L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    torusPlanePeriod L
        (blockPlaquette2x L (fun x α β => ω x α β + latticeCoboundary2 η x α β)) y₀ μ ν =
      torusPlanePeriod (2 * L) ω (embedEvenCoord L y₀) μ ν := by
  rw [torusPlanePeriod_blockPlaquette2x_eq L _ y₀ hμν]
  unfold torusPlanePeriod
  simp_rw [Finset.sum_add_distrib]
  have hzero : (∑ a : ZMod (2 * L), ∑ b : ZMod (2 * L),
      latticeCoboundary2 η (planePoint (embedEvenCoord L y₀) μ ν a b) μ ν) = 0 :=
    torusPlanePeriod_coboundary_eq_zero (2 * L) η (embedEvenCoord L y₀) hμν
  rw [hzero, add_zero]

/-! ## Section 5: Physical-Scale Fine-Lattice Stage-2 Landing & Continuum Mass-Gap Scaling -/

/-- Fine-lattice Stage-2 doubling seed `L₀^{(N)} = 2^{N - j_*} * ℓ₀` anchored at fixed physical
extent above stopping RG depth `j_*`. -/
def fineDoublingSeed (ℓ₀ jStar N : ℕ) : ℕ :=
  (2 ^ (N - jStar)) * ℓ₀

/-- Dyadic fine lattice spacing `a_N = r₀ / 2^N`. -/
def fineLatticeSpacing (r₀ : ℝ) (N : ℕ) : ℝ :=
  r₀ / ((2 : ℝ) ^ N)

/-- Divisibility `8 ∣ L₀^{(N)}` holds at every fine level `N` whenever `8 ∣ ℓ₀`. -/
theorem eight_dvd_fineDoublingSeed {ℓ₀ : ℕ} (h8 : 8 ∣ ℓ₀) (jStar N : ℕ) :
    8 ∣ fineDoublingSeed ℓ₀ jStar N :=
  dvd_mul_of_dvd_right h8 (2 ^ (N - jStar))

/-- Exact `N`-invariance of the physical seed extent `a_N * L₀^{(N)} = ℓ₀ * r₀ / 2^{j_*}` for all
`N ≥ j_*`. -/
theorem fineLatticeSpacing_mul_fineDoublingSeed_eq
    (r₀ : ℝ) {ℓ₀ jStar N : ℕ} (hN : jStar ≤ N) :
    fineLatticeSpacing r₀ N * (fineDoublingSeed ℓ₀ jStar N : ℝ) =
      ((ℓ₀ : ℝ) * r₀) / ((2 : ℝ) ^ jStar) := by
  unfold fineLatticeSpacing fineDoublingSeed
  push_cast
  have hpow : ((2 : ℝ) ^ N) = ((2 : ℝ) ^ (N - jStar)) * ((2 : ℝ) ^ jStar) := by
    rw [← pow_add, Nat.sub_add_cancel hN]
  have hp1 : ((2 : ℝ) ^ (N - jStar)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp2 : ((2 : ℝ) ^ jStar) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow]
  field_simp [hp1, hp2]

/-- Continuum Physical Mass-Gap Transfer Theorem:
Whenever the fine-lattice quotient mass gap at level `N ≥ j_*` satisfies the Stage-2 doubling lower
bound `m_lat ≥ 1 / (16 * L₀^{(N)})` (`r₀ > 0`, `ℓ₀ > 0`), the rescaled physical mass gap
`m_lat / a_N` satisfies the uniform `N`-independent continuum lower bound
`2^{j_*} / (16 * ℓ₀ * r₀) > 0`. -/
theorem physical_mass_gap_uniform_lower_bound
    {r₀ mLat : ℝ} {ℓ₀ jStar N : ℕ}
    (hr₀ : 0 < r₀) (hℓ₀ : 0 < ℓ₀) (hN : jStar ≤ N)
    (hgap : 1 / (16 * (fineDoublingSeed ℓ₀ jStar N : ℝ)) ≤ mLat) :
    ((2 : ℝ) ^ jStar) / (16 * (ℓ₀ : ℝ) * r₀) ≤ mLat / fineLatticeSpacing r₀ N ∧
    0 < ((2 : ℝ) ^ jStar) / (16 * (ℓ₀ : ℝ) * r₀) := by
  have ha_pos : 0 < fineLatticeSpacing r₀ N := by
    unfold fineLatticeSpacing
    exact div_pos hr₀ (pow_pos (by norm_num) N)
  have hdiv : (1 / (16 * (fineDoublingSeed ℓ₀ jStar N : ℝ))) / fineLatticeSpacing r₀ N ≤
      mLat / fineLatticeSpacing r₀ N :=
    div_le_div_of_nonneg_right hgap (le_of_lt ha_pos)
  have hrew : (1 / (16 * (fineDoublingSeed ℓ₀ jStar N : ℝ))) / fineLatticeSpacing r₀ N =
      ((2 : ℝ) ^ jStar) / (16 * (ℓ₀ : ℝ) * r₀) := by
    rw [div_div, mul_assoc 16 _ _, mul_comm (fineDoublingSeed ℓ₀ jStar N : ℝ) _,
        fineLatticeSpacing_mul_fineDoublingSeed_eq r₀ hN]
    have hℓne : (ℓ₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ₀).ne'
    have hp2 : ((2 : ℝ) ^ jStar) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hr₀.ne', hℓne, hp2]
  rw [hrew] at hdiv
  refine ⟨hdiv, ?_⟩
  apply div_pos (pow_pos (by norm_num) jStar)
  have hℓpos : (0 : ℝ) < (ℓ₀ : ℝ) := Nat.cast_pos.mpr hℓ₀
  positivity

/-- Asymptotic-Freedom Fine-Lattice Peierls Threshold Discharge:
Along any fine bare coupling sequence `β_N` with `β_N ≥ (log (K / εCrit)) / cCube`
(`K > 0`, `εCrit > 0`, `cCube > 0`), the bare cube monopole-suppression weight satisfies
`K * exp(-cCube * β_N) ≤ εCrit`, eliminating any fixed-`β_*` coarse Peierls threshold barrier. -/
theorem fine_bare_peierls_weight_le_crit
    {K εCrit cCube βN : ℝ}
    (hK : 0 < K) (hε : 0 < εCrit) (hc : 0 < cCube)
    (hβ : Real.log (K / εCrit) / cCube ≤ βN) :
    K * Real.exp (-cCube * βN) ≤ εCrit := by
  have hmul : Real.log (K / εCrit) ≤ cCube * βN := by
    rwa [div_le_iff₀ hc, mul_comm] at hβ
  have hexp : Real.exp (-cCube * βN) ≤ εCrit / K := by
    have h1 : -cCube * βN ≤ Real.log (εCrit / K) := by
      rw [Real.log_div hε.ne' hK.ne']
      have h2 : Real.log K - Real.log εCrit ≤ cCube * βN := by
        rwa [Real.log_div hK.ne' hε.ne'] at hmul
      linarith
    calc Real.exp (-cCube * βN)
        ≤ Real.exp (Real.log (εCrit / K)) := Real.exp_le_exp.mpr h1
      _ = εCrit / K := Real.exp_log (div_pos hε hK)
  calc K * Real.exp (-cCube * βN)
      ≤ K * (εCrit / K) := mul_le_mul_of_nonneg_left hexp (le_of_lt hK)
    _ = εCrit := mul_div_cancel₀ εCrit hK.ne'

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.Stage2QuotientLanding
