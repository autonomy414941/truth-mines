module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.StaticQuark
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Periodic Wilson Three-Period Doubling `χ²` Bound, Excited Cubic Gap, and Packing Ceilings

Machine-checked soundness proofs for core finite-volume spectral and projection inequalities on the
unmodified 4D `SU(N)` Wilson partition function and electric-flux sector bridge:

1. **Three-Period Spectral Moment Domination (`partitionFunction_update_three_mul_sq_le_two_mul_cube`)**
   and **Half-Slab `χ²` Density-Ratio Bound (`partitionFunction_halfSlabChiSq_le_exp_doublingDefect`)**:
   - `Z_N(L[μ := 3b]; β)^2 ≤ Z_N(L[μ := 2b]; β)^3` for every `b ≥ 1` and `β ≥ 0`;
   - Putting `doublingDefect N L μ b β = log Z_N(L[μ := b]; β) - (1/2) log Z_N(L[μ := 2b]; β)`,
     `0 ≤ doublingDefect N L μ b β` and
     `Z_N(L[μ := b]; β) * Z_N(L[μ := 3b]; β) / Z_N(L[μ := 2b]; β)^2 - 1 ≤ exp(doublingDefect) - 1`.
2. **Sharp Excited Cubic Probability Inequality (`acv1a_excited_cubic_sub_sq_lt_half`)**:
   - For nonnegative summable weights with `0 < Σ₂ < 1` (`Σ_m = ∑' j, c_j^m`),
     `Σ₃ - Σ₂^2 ≤ Σ₂ * √Σ₂ - Σ₂^2 < (1 / 2) * Σ₂ * (1 - Σ₂)`.
3. **Electric-Flux Threshold Activation (`four_mul_lt_0061_of_flux_quadratic`,
   `polyakov_static_quark_of_flux_quadratic_le_015`)**:
   - `0 ≤ F ≤ 1/2` and `F * (1 - F) ≤ 3 / 200` imply `4 * F < 61 / 1000`, activating
     `CenterFlux.tomboulisYaffe_static_quark` at rate `61 / 1000`.
4. **All-Pairs Translate-Packing Inequality and `Ω(1/K)` Lower Ceiling
   (`translatePacking_allPairs_bound`, `translatePacking_lower_ceiling`)**:
   - In any real inner product space, `K` projections `r_k` satisfying `⟪R₀, r_k⟫_ℝ = ‖r_k‖^2 = I_B`
     obey `K^2 * I_B^2 ≤ ‖R₀‖^2 * ∑ j, ∑ k, ⟪r_j, r_k⟫_ℝ`, while any nonnegative off-diagonal
     correlation sum forces this packing upper bound to be at least `‖R₀‖^2 / K`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Filter Topology InnerProductSpace
open WilsonTransfer
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: Finite and Infinite Nonnegative Cubic-Square Moment Inequality -/

/-- For nonnegative reals `c j ≥ 0` on a finite set `F`, `(∑ j ∈ F, c j ^ 3)^2 ≤ (∑ j ∈ F, c j ^ 2)^3`. -/
theorem sum_cube_sq_le_sum_sq_cube {ι : Type*} (F : Finset ι) (c : ι → ℝ)
    (hc : ∀ j ∈ F, 0 ≤ c j) :
    (∑ j ∈ F, (c j) ^ 3) ^ 2 ≤ (∑ j ∈ F, (c j) ^ 2) ^ 3 := by
  set S2 : ℝ := ∑ j ∈ F, (c j) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun j hj => sq_nonneg (c j)
  have hterm : ∀ j ∈ F, (c j) ^ 3 ≤ (c j) ^ 2 * Real.sqrt S2 := by
    intro j hj
    have hcj_sq : (c j) ^ 2 ≤ S2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (c i)) hj
    have hcj_le : c j ≤ Real.sqrt S2 := by
      rw [← Real.sqrt_sq (hc j hj)]
      exact Real.sqrt_le_sqrt hcj_sq
    calc (c j) ^ 3 = (c j) ^ 2 * c j := by ring
      _ ≤ (c j) ^ 2 * Real.sqrt S2 :=
          mul_le_mul_of_nonneg_left hcj_le (sq_nonneg (c j))
  have hS3_le : (∑ j ∈ F, (c j) ^ 3) ≤ S2 * Real.sqrt S2 := by
    calc (∑ j ∈ F, (c j) ^ 3)
        ≤ ∑ j ∈ F, (c j) ^ 2 * Real.sqrt S2 := Finset.sum_le_sum hterm
      _ = S2 * Real.sqrt S2 := by rw [← Finset.sum_mul]
  have hS3_nn : 0 ≤ ∑ j ∈ F, (c j) ^ 3 :=
    Finset.sum_nonneg fun j hj => pow_nonneg (hc j hj) 3
  calc (∑ j ∈ F, (c j) ^ 3) ^ 2
      ≤ (S2 * Real.sqrt S2) ^ 2 := pow_le_pow_left₀ hS3_nn hS3_le 2
    _ = S2 ^ 2 * (Real.sqrt S2) ^ 2 := by ring
    _ = S2 ^ 3 := by rw [Real.sq_sqrt hS2_nn]; ring

/-- Infinite `HasSum` version of `(∑' j, c j ^ 3)^2 ≤ (∑' j, c j ^ 2)^3` for `c j ≥ 0`. -/
theorem hasSum_cube_sq_le_sq_cube {ι : Type*} {c : ι → ℝ} {S2 S3 : ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (h2 : HasSum (fun j => (c j) ^ 2) S2)
    (h3 : HasSum (fun j => (c j) ^ 3) S3) :
    S3 ^ 2 ≤ S2 ^ 3 := by
  have hfin : ∀ F : Finset ι, (∑ j ∈ F, (c j) ^ 3) ^ 2 ≤ (∑ j ∈ F, (c j) ^ 2) ^ 3 :=
    fun F => sum_cube_sq_le_sum_sq_cube F c fun j _ => hc j
  exact le_of_tendsto_of_tendsto (h3.pow 2) (h2.pow 3) (Eventually.of_forall hfin)

/-! ## Section 2: Three-Period Partition Domination and Half-Slab `χ²` Doubling Bound -/

/-- Universal periodic three-period vs. two-period partition inequality
`Z_N(L[μ := 3 * b]; β)^2 ≤ Z_N(L[μ := 2 * b]; β)^3` for every spacetime axis `μ : Fin 4`,
period `b ≥ 1`, and coupling `β ≥ 0`. -/
theorem partitionFunction_update_three_mul_sq_le_two_mul_cube
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    (partitionFunction N (Function.update L μ (3 * b)) β) ^ 2 ≤
      (partitionFunction N (Function.update L μ (2 * b)) β) ^ 3 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let S : Fin 3 → ℕ := fun j => (L ∘ σ) j.succ
  obtain ⟨ι, _, lam, hlam_nn, _, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  have hZ_eq : ∀ (m : ℕ) [NeZero m],
      partitionFunction N (Fin.cons m S) β =
        partitionFunction N (Function.update L μ m) β := by
    intro m _
    have hdim : Fin.cons m S = (Function.update L μ m) ∘ σ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change m = Function.update L μ m (Equiv.swap 0 μ 0)
        rw [Equiv.swap_apply_left, Function.update_self]
      · change L (Equiv.swap 0 μ j.succ) = Function.update L μ m (Equiv.swap 0 μ j.succ)
        have hne0 : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
        have hswap_ne : Equiv.swap 0 μ j.succ ≠ μ := by
          intro heq
          exact hne0 ((Equiv.swap 0 μ).injective (heq.trans (Equiv.swap_apply_left 0 μ).symm))
        rw [Function.update_of_ne hswap_ne]
    exact (partitionFunction_congr hdim β).trans
      (partitionFunction_comp_perm N σ (Function.update L μ m) β)
  let c : ι → ℝ := fun j => (lam j) ^ b
  have hc_nn : ∀ j, 0 ≤ c j := fun j => pow_nonneg (hlam_nn j) b
  have h2 : HasSum (fun j => (c j) ^ 2)
      (partitionFunction N (Function.update L μ (2 * b)) β) := by
    have hraw := hsum (2 * b)
    rw [hZ_eq (2 * b)] at hraw
    convert hraw using 1
    funext j; dsimp only [c]; rw [← pow_mul, mul_comm]
  have h3 : HasSum (fun j => (c j) ^ 3)
      (partitionFunction N (Function.update L μ (3 * b)) β) := by
    have hraw := hsum (3 * b)
    rw [hZ_eq (3 * b)] at hraw
    convert hraw using 1
    funext j; dsimp only [c]; rw [← pow_mul, mul_comm]
  exact hasSum_cube_sq_le_sq_cube hc_nn h2 h3

/-- The one-shape partition-doubling defect `A_L = log Z(b) - (1/2) log Z(2b)` along axis `μ`. -/
noncomputable def doublingDefect
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (Function.update L μ b) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (2 * b)) β)

/-- Nonnegativity `0 ≤ A_L` of the partition-doubling defect for `β ≥ 0`. -/
theorem doublingDefect_nonneg
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ doublingDefect N L μ b β := by
  have hZ2_pos := partitionFunction_pos N (Function.update L μ (2 * b)) β
  have hle := partitionFunction_update_two_mul_le_sq N L μ b hβ
  have hlog := Real.log_le_log hZ2_pos hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  unfold doublingDefect
  linarith

/-- Exact identity `exp(A_L) = Z(b) / √Z(2b)`. -/
theorem exp_doublingDefect
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] (β : ℝ) :
    Real.exp (doublingDefect N L μ b β) =
      partitionFunction N (Function.update L μ b) β /
        Real.sqrt (partitionFunction N (Function.update L μ (2 * b)) β) := by
  have hZ1_pos := partitionFunction_pos N (Function.update L μ b) β
  have hZ2_pos := partitionFunction_pos N (Function.update L μ (2 * b)) β
  unfold doublingDefect
  rw [Real.exp_sub, Real.exp_log hZ1_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hZ2_pos]
  ring_nf

/-- Half-slab `χ²` density-ratio inequality `Z(b) Z(3b) / Z(2b)^2 - 1 ≤ exp(A_L) - 1`
(`‖Q‖_HS² ≤ exp(A_L) - 1`) for the unmodified 4D `SU(N)` Wilson partition function. -/
theorem partitionFunction_halfSlabChiSq_le_exp_doublingDefect
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction N (Function.update L μ b) β *
        partitionFunction N (Function.update L μ (3 * b)) β /
        (partitionFunction N (Function.update L μ (2 * b)) β) ^ 2 - 1 ≤
      Real.exp (doublingDefect N L μ b β) - 1 := by
  set Z1 := partitionFunction N (Function.update L μ b) β
  set Z2 := partitionFunction N (Function.update L μ (2 * b)) β
  set Z3 := partitionFunction N (Function.update L μ (3 * b)) β
  have hZ1 : 0 < Z1 := partitionFunction_pos N (Function.update L μ b) β
  have hZ2 : 0 < Z2 := partitionFunction_pos N (Function.update L μ (2 * b)) β
  have hZ3 : 0 < Z3 := partitionFunction_pos N (Function.update L μ (3 * b)) β
  have h32 : Z3 ^ 2 ≤ Z2 ^ 3 :=
    partitionFunction_update_three_mul_sq_le_two_mul_cube N L μ b hβ
  have hZ3_le : Z3 ≤ Z2 * Real.sqrt Z2 := by
    have hsq : Z3 ^ 2 ≤ (Z2 * Real.sqrt Z2) ^ 2 := by
      calc Z3 ^ 2 ≤ Z2 ^ 3 := h32
        _ = Z2 ^ 2 * (Real.sqrt Z2) ^ 2 := by rw [Real.sq_sqrt hZ2.le]; ring
        _ = (Z2 * Real.sqrt Z2) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg hZ2.le (Real.sqrt_nonneg Z2))
  rw [exp_doublingDefect]
  have hdiv : Z1 * Z3 / Z2 ^ 2 ≤ Z1 / Real.sqrt Z2 := by
    have hsqrt_pos : 0 < Real.sqrt Z2 := Real.sqrt_pos.mpr hZ2
    rw [div_le_div_iff₀ (pow_pos hZ2 2) hsqrt_pos]
    calc Z1 * Z3 * Real.sqrt Z2
        ≤ Z1 * (Z2 * Real.sqrt Z2) * Real.sqrt Z2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hZ3_le hZ1.le) hsqrt_pos.le
      _ = Z1 * Z2 * (Real.sqrt Z2) ^ 2 := by ring
      _ = Z1 * Z2 ^ 2 := by rw [Real.sq_sqrt hZ2.le]; ring
  linarith

/-! ## Section 3: Sharp Excited Cubic Probability Inequality (`ACV-1(a)`) -/

/-- Sharp excited-eigenvalue cubic deficit inequality (`ACV-1(a)`): for nonnegative summable
excited weights `c j ≥ 0` with `0 < Σ₂ < 1`,
`Σ₃ - Σ₂^2 ≤ Σ₂ * √Σ₂ - Σ₂^2` and `Σ₂ * √Σ₂ - Σ₂^2 < (1 / 2) * Σ₂ * (1 - Σ₂)`. -/
theorem acv1a_excited_cubic_sub_sq_lt_half {ι : Type*} {c : ι → ℝ} {S2 S3 : ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (h2 : HasSum (fun j => (c j) ^ 2) S2)
    (h3 : HasSum (fun j => (c j) ^ 3) S3)
    (hS2_pos : 0 < S2) (hS2_lt : S2 < 1) :
    S3 - S2 ^ 2 ≤ S2 * Real.sqrt S2 - S2 ^ 2 ∧
      S2 * Real.sqrt S2 - S2 ^ 2 < (1 / 2 : ℝ) * S2 * (1 - S2) := by
  have hsq : S3 ^ 2 ≤ S2 ^ 3 := hasSum_cube_sq_le_sq_cube hc h2 h3
  have hS3_le : S3 ≤ S2 * Real.sqrt S2 := by
    have h1 : S3 ^ 2 ≤ (S2 * Real.sqrt S2) ^ 2 := by
      calc S3 ^ 2 ≤ S2 ^ 3 := hsq
        _ = S2 ^ 2 * (Real.sqrt S2) ^ 2 := by rw [Real.sq_sqrt hS2_pos.le]; ring
        _ = (S2 * Real.sqrt S2) ^ 2 := by ring
    exact le_of_sq_le_sq h1 (mul_nonneg hS2_pos.le (Real.sqrt_nonneg S2))
  refine ⟨by linarith, ?_⟩
  set u : ℝ := Real.sqrt S2
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hS2_pos
  have hu_sq : u ^ 2 = S2 := Real.sq_sqrt hS2_pos.le
  have hu_lt : u < 1 := by
    nlinarith [Real.sqrt_nonneg S2]
  have hdiff : (1 / 2 : ℝ) * S2 * (1 - S2) - (S2 * u - S2 ^ 2) =
      (1 / 2 : ℝ) * u ^ 2 * (1 - u) ^ 2 := by
    rw [← hu_sq]; ring
  have hpos_rhs : 0 < (1 / 2 : ℝ) * u ^ 2 * (1 - u) ^ 2 := by
    have h1mu : 0 < 1 - u := by linarith
    positivity
  linarith

/-! ## Section 4: Electric-Flux Sector Bridge to Tomboulis–Yaffe Polyakov Decay (`EFS-1`) -/

/-- If `F ≤ 1 / 2` satisfies `F * (1 - F) ≤ 3 / 200`, then `4 * F < 61 / 1000`. -/
theorem four_mul_lt_0061_of_flux_quadratic {F : ℝ}
    (hF_le : F ≤ 1 / 2) (hquad : F * (1 - F) ≤ 3 / 200) :
    4 * F < 61 / 1000 := by
  by_contra hge
  have hlo : (61 / 4000 : ℝ) ≤ F := by linarith
  have hprod : (61 / 4000 : ℝ) * (1 - 61 / 4000) ≤ F * (1 - F) := by
    nlinarith
  norm_num at hprod hquad
  linarith

/-- Combining `electricFlux ≤ 1 / 2` and `F * (1 - F) ≤ 3 / 200` with
`CenterFlux.tomboulisYaffe_static_quark` yields exponential Polyakov-loop decay at base `< 0.061`. -/
theorem polyakov_static_quark_of_flux_quadratic_le_015
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (he : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 ≤ β) (d : Fin 4) (hd : d ≠ 0) (x : Site4D L)
    (hF_le : CenterFlux.electricFlux (L := L) β d 0 ≤ 1 / 2)
    (hquad : CenterFlux.electricFlux (L := L) β d 0 *
      (1 - CenterFlux.electricFlux (L := L) β d 0) ≤ 3 / 200)
    (r : ℕ) (hr : r ≤ M) :
    |CenterFlux.correlation β d x (r : ZMod (L 0))| ^ (2 * M) ≤ (61 / 1000 : ℝ) ^ r := by
  have h4F : 4 * CenterFlux.electricFlux (L := L) β d 0 ≤ 61 / 1000 :=
    (four_mul_lt_0061_of_flux_quadratic hF_le hquad).le
  have hTY := CenterFlux.tomboulisYaffe_static_quark (L := L) he hβ d hd x r hr
  by_cases hr0 : r = 0
  · subst hr0
    simpa using hTY
  · have hM_pos : 1 ≤ M := by
      have hL0 := NeZero.pos (L 0)
      omega
    have hTY1 := CenterFlux.tomboulisYaffe_static_quark (L := L) he hβ d hd x 1 hM_pos
    rw [pow_one] at hTY1
    have h4F_nn : 0 ≤ 4 * CenterFlux.electricFlux (L := L) β d 0 :=
      (pow_nonneg (abs_nonneg _) _).trans hTY1
    exact hTY.trans (pow_le_pow_left₀ h4F_nn h4F r)

/-! ## Section 5: All-Pairs Translate-Packing Bound and `Ω(1/K)` Lower Ceiling (`QSD-4`) -/

/-- All-`K²`-pairs translate-packing inequality: in any real inner product space `E`, if
`r : Fin K → E` satisfies the projection pairing `⟪R₀, r k⟫_ℝ = I_B` for all `k`, then
`K^2 * I_B^2 ≤ ‖R₀‖^2 * ∑ j, ∑ k, ⟪r j, r k⟫_ℝ`. -/
theorem translatePacking_allPairs_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℕ) (R₀ : E) (r : Fin K → E) (I_B : ℝ)
    (hproj : ∀ k : Fin K, ⟪R₀, r k⟫_ℝ = I_B) :
    (K : ℝ) ^ 2 * I_B ^ 2 ≤ ‖R₀‖ ^ 2 * ∑ j : Fin K, ∑ k : Fin K, ⟪r j, r k⟫_ℝ := by
  have hsum_inner : ⟪R₀, ∑ k : Fin K, r k⟫_ℝ = (K : ℝ) * I_B := by
    rw [inner_sum]
    simp [hproj]
  have hcs : |⟪R₀, ∑ k : Fin K, r k⟫_ℝ| ≤ ‖R₀‖ * ‖∑ k : Fin K, r k‖ :=
    abs_real_inner_le_norm R₀ (∑ k : Fin K, r k)
  have hsq : ⟪R₀, ∑ k : Fin K, r k⟫_ℝ ^ 2 ≤ ‖R₀‖ ^ 2 * ‖∑ k : Fin K, r k‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa [sq_abs, mul_pow] using h1
  have hnorm_sum : ‖∑ k : Fin K, r k‖ ^ 2 = ∑ j : Fin K, ∑ k : Fin K, ⟪r j, r k⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
  rw [hsum_inner, hnorm_sum] at hsq
  nlinarith

/-- Hard `Ω(1/K)` lower ceiling of the all-pairs translate-packing upper bound:
if `‖r k‖^2 = I_B > 0` for all `k : Fin K` (`K ≥ 1`) and the off-diagonal correlation sum is
nonnegative (`0 ≤ ∑ j, ∑ k ≠ j, ⟪r j, r k⟫_ℝ`), then the packing upper bound on `I_B` satisfies
`‖R₀‖^2 / K ≤ (‖R₀‖^2 / (K^2 * I_B)) * ∑ j, ∑ k, ⟪r j, r k⟫_ℝ`. -/
theorem translatePacking_lower_ceiling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (hK : 0 < K) (R₀ : E) (r : Fin K → E) {I_B : ℝ} (hIB : 0 < I_B)
    (hnorm : ∀ k : Fin K, ‖r k‖ ^ 2 = I_B)
    (hoff : 0 ≤ ∑ j : Fin K, ∑ k ∈ Finset.univ.erase j, ⟪r j, r k⟫_ℝ) :
    ‖R₀‖ ^ 2 / (K : ℝ) ≤
      (‖R₀‖ ^ 2 / ((K : ℝ) ^ 2 * I_B)) * ∑ j : Fin K, ∑ k : Fin K, ⟪r j, r k⟫_ℝ := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsplit : (∑ j : Fin K, ∑ k : Fin K, ⟪r j, r k⟫_ℝ) =
      (K : ℝ) * I_B + ∑ j : Fin K, ∑ k ∈ Finset.univ.erase j, ⟪r j, r k⟫_ℝ := by
    have hrow : ∀ j : Fin K,
        (∑ k : Fin K, ⟪r j, r k⟫_ℝ) =
          I_B + ∑ k ∈ Finset.univ.erase j, ⟪r j, r k⟫_ℝ := by
      intro j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        real_inner_self_eq_norm_sq, hnorm j]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    simp
  have hsum_ge : (K : ℝ) * I_B ≤ ∑ j : Fin K, ∑ k : Fin K, ⟪r j, r k⟫_ℝ := by
    linarith
  have hcoef_nn : 0 ≤ ‖R₀‖ ^ 2 / ((K : ℝ) ^ 2 * I_B) := by positivity
  calc ‖R₀‖ ^ 2 / (K : ℝ)
      = (‖R₀‖ ^ 2 / ((K : ℝ) ^ 2 * I_B)) * ((K : ℝ) * I_B) := by
          field_simp
    _ ≤ (‖R₀‖ ^ 2 / ((K : ℝ) ^ 2 * I_B)) * ∑ j : Fin K, ∑ k : Fin K, ⟪r j, r k⟫_ℝ :=
          mul_le_mul_of_nonneg_left hsum_ge hcoef_nn

/-! ## Section 6: Separate Two-Slice `𝒢_{3D} × 𝒢_{3D}` Gauge Invariance of the 1-Slab Integral -/

/-- Second-slot 3D spatial gauge invariance of `gaussKernel K`. -/
theorem gaussKernel_secondGauge {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (K : C(SliceSpace S N × SliceSpace S N, ℂ))
    (U V : SliceSpace S N) (g : SliceGaugeGroup (S := S) (N := N)) :
    gaussKernel K (U, sliceGauge g V) = gaussKernel K (U, V) := by
  let e := leftRightMulPiEquiv (fun _ : Site4D (sliceLengths S) => (1 : SUN N)) g
  have he : MeasurePreserving e (vertexHaar S N) (vertexHaar S N) :=
    measurePreserving_leftRightMulPiEquiv _ _
  have heq (h : SliceGaugeGroup (S := S) (N := N)) : e h = h * g := by
    funext i
    change 1 * h i * g i = h i * g i
    rw [one_mul]
  let eP := (MeasurableEquiv.refl (SliceGaugeGroup (S := S) (N := N))).prodCongr e
  have hp : MeasurePreserving eP
      (Measure.prod (vertexHaar S N) (vertexHaar S N))
      (Measure.prod (vertexHaar S N) (vertexHaar S N)) :=
    (MeasurePreserving.id (vertexHaar S N)).prod he
  have hInt := hp.integral_comp'
    (fun z : SliceGaugeGroup (S := S) (N := N) × SliceGaugeGroup (S := S) (N := N) =>
      K (sliceGauge z.1 U, sliceGauge z.2 V))
  rw [gaussKernel_apply, gaussKernel_apply, ← hInt]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change K (sliceGauge z.1 U, sliceGauge z.2 (sliceGauge g V)) =
      K (sliceGauge z.1 U, sliceGauge (e z.2) V)
    rw [heq, sliceGauge_mul]

/-- Separate `𝒢_{3D} × 𝒢_{3D}` invariance of `gaussKernel K` under two independent spatial
gauge transformations `g₀` and `g₁` on the two boundary slices. -/
theorem gaussKernel_independentGauges {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (K : C(SliceSpace S N × SliceSpace S N, ℂ))
    (U V : SliceSpace S N) (g₀ g₁ : SliceGaugeGroup (S := S) (N := N)) :
    gaussKernel K (sliceGauge g₀ U, sliceGauge g₁ V) = gaussKernel K (U, V) := by
  rw [gaussKernel_firstGauge, gaussKernel_secondGauge]

/-- Separate `𝒢_{3D} × 𝒢_{3D}` invariance of the real 1-slab temporal partition integral
`∫ W, slabWilsonWeight β U V W ∂(vertexHaar S N)` (`QSD-1(1)` / `DF-2(1)`): transforming the two
spatial slices by two completely independent 3D gauge fields `g₀` and `g₁` leaves the integrated
slab weight identically unchanged. -/
theorem slabTemporalIntegral_independentGauges {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
    (β : ℝ) (U V : SliceSpace S N) (g₀ g₁ : SliceGaugeGroup (S := S) (N := N)) :
    (∫ W : SliceGaugeGroup (S := S) (N := N),
        slabWilsonWeight β (sliceGauge g₀ U) (sliceGauge g₁ V) W ∂(vertexHaar S N)) =
      ∫ W : SliceGaugeGroup (S := S) (N := N),
        slabWilsonWeight β U V W ∂(vertexHaar S N) := by
  have hRe : ∀ A B : SliceSpace S N,
      (∫ W : SliceGaugeGroup (S := S) (N := N),
          slabWilsonWeight β A B W ∂(vertexHaar S N)) =
        (gaussKernel (rawWilsonSlabKernel β) (A, B)).re := by
    intro A B
    rw [gaussKernel_eq_temporal_integral _ (rawWilsonSlabKernel_gaugeBoth β)]
    have hcont : Continuous (fun W : SliceGaugeGroup (S := S) (N := N) =>
        rawWilsonSlabKernel β (A, sliceGauge W B)) :=
      (rawWilsonSlabKernel β).continuous.comp
        (continuous_const.prodMk
          ((continuous_sliceGauge_pair (S := S) (N := N)).comp
            (continuous_id.prodMk continuous_const)))
    have hi : Integrable (fun W : SliceGaugeGroup (S := S) (N := N) =>
        rawWilsonSlabKernel β (A, sliceGauge W B)) (vertexHaar S N) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ W, slabWilsonWeight β A B W ∂(vertexHaar S N)) =
      Complex.reCLM (∫ W, rawWilsonSlabKernel β (A, sliceGauge W B) ∂(vertexHaar S N))
    rw [← Complex.reCLM.integral_comp_comm hi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun W => by
      change slabWilsonWeight β A B W = (rawWilsonSlabKernel β (A, sliceGauge W B)).re
      rw [rawWilsonSlabKernel_withLinks, Complex.ofReal_re]
  rw [hRe, hRe, gaussKernel_independentGauges]

end TruthMines.Core.MeasureTheory.GaugeTheory
