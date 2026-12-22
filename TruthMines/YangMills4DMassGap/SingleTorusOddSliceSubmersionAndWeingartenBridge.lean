module

public import TruthMines.YangMills4DMassGap.SingleTorusAnisoTransferAndFourAxisBootstrap

/-!
# Non-Abelian `SU(N)` (`N ≥ 2`) Weingarten `1 / N²` Color Suppression, Bipartite Checkerboard Macroscopic Cascade, and Boundary-Pin-Free Periodic Odd-Slice Fubini–Haar Submersion

Unconditional (`0 sorry`) representation-theoretic and multi-scale Fubini–Haar bridge on 4D
periodic `SU(N)` Wilson tori (`N ≥ 2`), separating non-Abelian `SU(N)` from `N = 1` / Abelian `U(1)`
and reducing UV-to-IR single-torus scale bridging `a_N(L; β) ≤ 0.01` to a fixed-volume coarse
re-entry estimate with exact bulk free-energy cancellation:

1. **Exact `SU(N)` Weingarten Matrix-Coefficient Orthonormality & `1 / N²` Sub-Gaussian Haar MGF**:
   - `integral_sunHaar_entry_mul_conj_eq`: proves `∫ g_{ij} conj(g_{kl}) dμ_Haar(g) = δ_{ik} δ_{jl} / N`
     for all `N ≥ 1` directly from Schur's lemma (`integral_sunHaar_conj_entry_eq_zero`).
   - `integral_sunHaar_trace_mul_eq_zero`: proves `∫ Re Tr(g J) dμ_Haar(g) = 0` for all `N ≥ 2`
     via `ℤ_N` center symmetry (`sum_centerScalar_eq_zero`, failing at `N = 1`).
   - `integral_sunHaar_exp_re_trace_sum_bounds`: proves the two-sided non-Abelian Haar MGF sandwich
     `1 ≤ ∫ exp(∑_r c_r Re Tr(g M_r) / N) dμ_Haar(g) ≤ exp(2 e^B B² / N²)` (`B = ∑_r |c_r|`) for
     all `N ≥ 2` without differential-geometric Bakry–Émery machinery.
2. **Magnetic-Weight Cancellation, Bipartite Checkerboard Conditioning, & Unconditional `1 / N²`
   All-Scale Macroscopic Cascade**:
   - `symmetricKernel_partitionDefect_le_of_sandwiched_factor`: proves that any symmetric rank-1
     factor `φ(u₀) φ(u₁)` (in particular `exp(-(1 / 2) S_mag(u₀) - (1 / 2) S_mag(u₁))` at
     arbitrarily strong magnetic coupling) cancels identically from `log T₂ - (1 / 2) log T₄`.
   - `anisoDoublingDefect_two_evenSpatial_le_weingarten` &
     `singleTorusPartitionDefect_two_le_weingarten`: conditions on the odd-parity sublattice of
     `AnisoSite3D (2 b₀, 2 b₁, 2 b₂)` to factorize all `4 b₀ b₁ b₂` even-parity temporal links,
     proving for all `N ≥ 2` and all `β ∈ ℝ`:
     `singleTorusPartitionDefect N 2 β ≤ 4608 * exp(6 |β|) * β² / N²`.
   - `singleTorusPartitionDefect_pow_two_le_of_weingarten`: chains directly with the 4-axis
     exterior-square bootstrap `singleTorusPartitionDefect_pow_two_mul_even_le` to establish
     unconditionally that for **any** `β ∈ ℝ` and any `N ≥ 2` with
     `4608 * exp(6 |β|) * β² ≤ N² / 100`,
     `singleTorusPartitionDefect N (2 ^ (n + 1)) β ≤ (1 / 88) * (22 / 25) ^ (2 ^ n)` for all `n : ℕ`.
3. **Boundary-Pin-Free Periodic 2-Step Odd-Slice Fubini–Haar Submersion, Elitzur Antipodal
   Cancellation, & Bulk-Free-Energy Cancellation Bridge**:
   - `anisoIterSliceKernel_two_eq_coarseTemp_oddSlicePartition`: exact Fubini–Haar reduction of
     `T^{(2)}_{s, β}(u₀, u₂)` integrating out the relative temporal gauge `v₀` identically and
     exposing the two-sidedly pinned 3D odd slice `anisoOddSlicePartition` with zero boundary pins.
   - `anisoOddSlicePinTerm_antipodal_cancel`: proves exact vanishing of the odd-slice electric
     pinning term whenever a coarse `2 × 1` electric holonomy hits the antipodal cut locus
     `(u₂_tilde q).1 = -(u₀ q).1`, restoring local 3D `SU(N)` Elitzur invariance and eliminating
     antipodal Griffiths–Pearce singularities on periodic 4-tori.
   - `singleTorusPartitionDefect_macroscopic_cascade_of_coarseEffectiveAction`: proves exact
     cancellation `8 b₀⁴ f_bulk - (1 / 2)(16 b₀⁴ f_bulk) = 0` of extensive UV bulk free-energy
     constants across `k`-step 4-axis periodic coarsening `(2^k • L_coarse) → L_coarse`, triggering
     the full macroscopic cascade `a_N(2^{n+k} (2 m₀); β) ≤ (1 / 88) (22 / 25)^{2^n}` from a
     single fixed-volume coarse re-entry bound.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Exact `SU(N)` Weingarten Matrix-Coefficient Orthonormality & `1 / N²` Haar MGF -/

/-- Elementary matrix unit `E_{j, l}` with `1` at `(j, l)` and `0` elsewhere. -/
def sunMatrixUnit {N : ℕ} (j l : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  fun r c => if r = j ∧ c = l then 1 else 0

theorem trace_sunMatrixUnit {N : ℕ} (j l : Fin N) :
    (sunMatrixUnit j l).trace = if j = l then (1 : ℂ) else 0 := by
  change (∑ r : Fin N, if r = j ∧ r = l then (1 : ℂ) else 0) = _
  by_cases hjl : j = l
  · subst hjl; simp
  · simp only [hjl, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot : ¬(r = j ∧ r = l) := fun ⟨h1, h2⟩ => hjl (h1.symm.trans h2)
    simp [hnot]

theorem sunAdjoint_sunMatrixUnit_apply {N : ℕ} (g : SUN N) (i j k l : Fin N) :
    sunAdjoint g (sunMatrixUnit j l) i k = g.1 i j * star (g.1 k l) := by
  have hinv_eq : (g⁻¹).1 = (g.1)ᴴ := by
    change (star g).1 = (g.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  unfold sunAdjoint
  rw [hinv_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sunMatrixUnit]
  have hinner : ∀ m : Fin N,
      (∑ n : Fin N, g.1 i n * (if n = j ∧ m = l then (1 : ℂ) else 0)) =
        if m = l then g.1 i j else 0 := by
    intro m
    by_cases hml : m = l
    · subst hml; simp
    · simp [hml]
  simp_rw [hinner]
  simp

/-- **Exact `SU(N)` Weingarten Fundamental Matrix-Coefficient Orthonormality**:
For every `N ≥ 1` and `i, j, k, l : Fin N`,
`∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N) = if i = k ∧ j = l then 1 / N else 0`. -/
theorem integral_sunHaar_entry_mul_conj_eq
    (N : ℕ) [NeZero N] (i j k l : Fin N) :
    (∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)) =
      if i = k ∧ j = l then (1 : ℂ) / (N : ℂ) else 0 := by
  let c : ℂ := (if j = l then (1 : ℂ) else 0) / (N : ℂ)
  let X : Matrix (Fin N) (Fin N) ℂ := sunMatrixUnit j l - c • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hXtr : X.trace = 0 := by
    dsimp only [X, c]
    rw [Matrix.trace_sub, trace_sunMatrixUnit, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hN_ne, sub_self]
  have hzero := integral_sunHaar_conj_entry_eq_zero (N := N) hXtr i k
  have hpt : ∀ g : SUN N,
      sunAdjoint g X i k =
        g.1 i j * star (g.1 k l) - (if i = k ∧ j = l then (1 : ℂ) / (N : ℂ) else 0) := by
    intro g
    have hsub : sunAdjoint g X =
        sunAdjoint g (sunMatrixUnit j l) - c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      unfold sunAdjoint
      dsimp only [X]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
      have hgg : g.1 * (g⁻¹).1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      rw [hgg]
    have happly := congrFun (congrFun hsub i) k
    change sunAdjoint g X i k =
      sunAdjoint g (sunMatrixUnit j l) i k - c * (1 : Matrix (Fin N) (Fin N) ℂ) i k at happly
    rw [happly, sunAdjoint_sunMatrixUnit_apply]
    congr 1
    dsimp only [c]
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.one_apply_eq, mul_one, true_and]
      split_ifs with hjl
      · rfl
      · simp
    · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) i k = 0 := Matrix.one_apply_ne hik
      rw [h1, mul_zero]
      simp [hik]
  have hint1 : Integrable (fun g : SUN N => g.1 i j * star (g.1 k l)) (sunHaar N) := by
    have hc := continuous_sunAdjoint_entry (sunMatrixUnit j l) i k
    simpa only [sunAdjoint_sunMatrixUnit_apply] using
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt] at hzero
  rw [integral_sub hint1 (integrable_const _), integral_const] at hzero
  have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [huniv, one_smul] at hzero
  exact sub_eq_zero.mp hzero

private lemma continuous_sun_matrix_entry {N : ℕ} (a b : Fin N) :
    Continuous (fun g : SUN N => g.1 a b) := by
  have hm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a b)
    exact (continuous_apply b).comp (continuous_apply a)
  exact hm.comp continuous_subtype_val

/-- **Non-Abelian Center-Neutral First-Moment Vanishing (`N ≥ 2`)**:
For any `N ≥ 2` and any `N × N` complex matrix `J`, `∫ g : SUN N, (g.1 * J).trace.re ∂(sunHaar N) = 0`.
(Fails on `SU(1)` where `g = 1`!) -/
theorem integral_sunHaar_trace_mul_eq_zero
    {N : ℕ} (hN : 2 ≤ N) (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, ((g.1 * J).trace.re) ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let I_c : ℂ := ∫ g : SUN N, (g.1 * J).trace ∂(sunHaar N)
  have hcont_tr : Continuous (fun g : SUN N => (g.1 * J).trace) := by
    have hpt : (fun g : SUN N => (g.1 * J).trace) =
        fun g => ∑ a : Fin N, ∑ b : Fin N, g.1 a b * J b a := by
      funext g; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hpt]
    exact continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => (continuous_sun_matrix_entry a b).mul continuous_const
  have hshift : ∀ k : ZMod N, centerScalar N k * I_c = I_c := by
    intro k
    have hmul_eq : ∀ g : SUN N,
        (((centerPhase N k * g).1) * J).trace = centerScalar N k * (g.1 * J).trace := by
      intro g
      have hcp : (centerPhase N k).1 = centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
      change ((centerPhase N k).1 * g.1 * J).trace = _
      rw [hcp, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    calc centerScalar N k * I_c
        = ∫ g : SUN N, centerScalar N k * (g.1 * J).trace ∂(sunHaar N) :=
            (integral_const_mul _ _).symm
      _ = ∫ g : SUN N, (((centerPhase N k * g).1) * J).trace ∂(sunHaar N) := by
            simp_rw [hmul_eq]
      _ = I_c :=
            integral_mul_left_eq_self (μ := sunHaar N) (fun g : SUN N => (g.1 * J).trace)
              (centerPhase N k)
  have hsum : (∑ k : ZMod N, centerScalar N k) * I_c = (N : ℂ) * I_c := by
    rw [Finset.sum_mul]
    simp_rw [hshift]
    simp [ZMod.card N]
  rw [sum_centerScalar_eq_zero hN, zero_mul] at hsum
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIc0 : I_c = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hN_ne
  have hre : (∫ g : SUN N, ((g.1 * J).trace.re) ∂(sunHaar N)) = I_c.re := by
    have hint : Integrable (fun g : SUN N => (g.1 * J).trace) (sunHaar N) :=
      hcont_tr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
  rw [hre, hIc0, Complex.zero_re]

/-- **Exact `SU(N)` Weingarten Fundamental Trace Second-Moment Identity**:
For every `N ≥ 1` and `J : Matrix (Fin N) (Fin N) ℂ`,
`∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N) = (1 / N) * ∑ a, ∑ b, Complex.normSq (J a b)`. -/
theorem integral_sunHaar_normSq_trace_mul_eq
    (N : ℕ) [NeZero N] (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N)) =
      (1 / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N, Complex.normSq (J a b) := by
  let F : SUN N → ℂ := fun g => ((g.1 * J).trace) * star ((g.1 * J).trace)
  have hF_re : ∀ g : SUN N, (F g).re = Complex.normSq ((g.1 * J).trace) := by
    intro g
    dsimp only [F]
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_re _
  have hF_expand : ∀ g : SUN N,
      F g = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (J j i * star (J l k)) * (g.1 i j * star (g.1 k l)) := by
    intro g
    dsimp only [F]
    have htr : (g.1 * J).trace = ∑ i : Fin N, ∑ j : Fin N, g.1 i j * J j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, star_sum]
    simp_rw [star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hint_term : ∀ i j k l : Fin N,
      Integrable (fun g : SUN N => (J j i * star (J l k)) * (g.1 i j * star (g.1 k l)))
        (sunHaar N) := by
    intro i j k l
    have hc : Continuous (fun g : SUN N =>
        (J j i * star (J l k)) * (g.1 i j * star (g.1 k l))) :=
      continuous_const.mul ((continuous_sun_matrix_entry i j).mul
        (continuous_star.comp (continuous_sun_matrix_entry k l)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable F (sunHaar N) := by
    have hF_eq : F = fun g => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (J j i * star (J l k)) * (g.1 i j * star (g.1 k l)) := funext hF_expand
    rw [hF_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l
  have hint_C : (∫ g : SUN N, F g ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * ∑ i : Fin N, ∑ j : Fin N, (J j i * star (J j i)) := by
    simp_rw [hF_expand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
    have h1 : ∀ i : Fin N,
        (∫ g : SUN N, (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (J j i * star (J l k)) * (g.1 i j * star (g.1 k l))) ∂(sunHaar N)) =
        ∑ j : Fin N, (J j i * star (J j i)) * ((1 : ℂ) / (N : ℂ)) := by
      intro i
      rw [integral_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
      have hk_sum : (∑ k : Fin N, ∫ g : SUN N, (∑ l : Fin N,
          (J j i * star (J l k)) * (g.1 i j * star (g.1 k l))) ∂(sunHaar N)) =
          ∑ k : Fin N, if i = k then (J j i * star (J j k)) * ((1 : ℂ) / (N : ℂ)) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => hint_term i j k l]
        have hl_sum : (∑ l : Fin N, ∫ g : SUN N,
            (J j i * star (J l k)) * (g.1 i j * star (g.1 k l)) ∂(sunHaar N)) =
            ∑ l : Fin N, if i = k ∧ j = l then
              (J j i * star (J l k)) * ((1 : ℂ) / (N : ℂ)) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_const_mul, integral_sunHaar_entry_mul_conj_eq N i j k l]
          split_ifs <;> ring
        rw [hl_sum]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      rw [hk_sum]
      simp
    simp_rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hre_comm : (∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N)) =
      (∫ g : SUN N, F g ∂(sunHaar N)).re := by
    simp_rw [← hF_re]
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_F
  rw [hre_comm, hint_C]
  have hsum_real : (∑ i : Fin N, ∑ j : Fin N, (J j i * star (J j i))) =
      (((∑ a : Fin N, ∑ b : Fin N, Complex.normSq (J a b)) : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hsum_real]
  have hdiv_real : ((1 : ℂ) / (N : ℂ)) = (((1 / (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv_real, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Frobenius / Hilbert–Schmidt norm identity on `SUN N`:
`∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b) = N`. -/
theorem sum_normSq_sun_eq (N : ℕ) (M : SUN N) :
    (∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b)) = (N : ℝ) := by
  have hunit : (M.1)ᴴ * M.1 = 1 := by
    have hinv : (M⁻¹).1 = (M.1)ᴴ := by
      change (star M).1 = (M.1)ᴴ; simp [Matrix.star_eq_conjTranspose]
    rw [← hinv]
    change (M⁻¹ * M).1 = 1
    rw [inv_mul_cancel]; rfl
  have hcol : ∀ b : Fin N, (∑ a : Fin N, Complex.normSq (M.1 a b)) = 1 := by
    intro b
    have hbb := congrArg Complex.re (congrFun (congrFun hunit b) b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re] at hbb
    have hre : (∑ a : Fin N, star (M.1 a b) * M.1 a b).re =
        ∑ a : Fin N, Complex.normSq (M.1 a b) := by
      have hterm : ∀ a : Fin N,
          (star (M.1 a b) * M.1 a b) = ((Complex.normSq (M.1 a b) : ℝ) : ℂ) := fun a => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [← hre, hbb]
  rw [Finset.sum_comm]
  simp_rw [hcol]
  simp

/-- Pointwise trace bound `|(M.1).trace.re| ≤ N` for any `M : SUN N`. -/
theorem abs_trace_re_sun_le {N : ℕ} (M : SUN N) :
    |M.1.trace.re| ≤ (N : ℝ) := by
  have hunit : (M.1)ᴴ * M.1 = 1 := by
    have hinv : (M⁻¹).1 = (M.1)ᴴ := by
      change (star M).1 = (M.1)ᴴ; simp [Matrix.star_eq_conjTranspose]
    rw [← hinv]
    change (M⁻¹ * M).1 = 1
    rw [inv_mul_cancel]; rfl
  have hentry_le : ∀ i : Fin N, |(M.1 i i).re| ≤ 1 := by
    intro i
    have hii := congrArg Complex.re (congrFun (congrFun hunit i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re] at hii
    have hcol : (∑ a : Fin N, star (M.1 a i) * M.1 a i).re =
        ∑ a : Fin N, Complex.normSq (M.1 a i) := by
      have hterm : ∀ a : Fin N,
          (star (M.1 a i) * M.1 a i) = ((Complex.normSq (M.1 a i) : ℝ) : ℂ) := fun a => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hcol] at hii
    have hns_le : Complex.normSq (M.1 i i) ≤ 1 := by
      rw [← hii]
      exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (M.1 a i)) (Finset.mem_univ i)
    have hre_sq : ((M.1 i i).re) ^ 2 ≤ 1 := by
      have hns_eq : Complex.normSq (M.1 i i) = ((M.1 i i).re) ^ 2 + ((M.1 i i).im) ^ 2 := by
        rw [Complex.normSq_apply]; ring
      linarith [sq_nonneg ((M.1 i i).im)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have htr : M.1.trace.re = ∑ i : Fin N, (M.1 i i).re := by
    change Complex.reAddGroupHom (∑ i : Fin N, M.1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [htr]
  calc |∑ i : Fin N, (M.1 i i).re|
      ≤ ∑ i : Fin N, |(M.1 i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hentry_le i
    _ = (N : ℝ) := by simp

/-- Calculus-free global quadratic exponential upper bound:
for all `t, B : ℝ` with `|t| ≤ B`, `Real.exp t ≤ 1 + t + 2 * Real.exp B * t ^ 2`. -/
theorem exp_le_one_add_add_two_exp_mul_sq {t B : ℝ} (htB : |t| ≤ B) :
    Real.exp t ≤ 1 + t + 2 * Real.exp B * t ^ 2 := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg t) htB
  have hexpB_ge1 : 1 ≤ Real.exp B := Real.one_le_exp hB_nn
  have ht_le_B : t ≤ B := (abs_le.mp htB).2
  by_cases ht0 : t ≤ 0
  · have h1 := Real.add_one_le_exp (-t)
    have hprod : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt he_pos)
    have hquad : 1 ≤ (-t + 1) * (1 + t + t ^ 2) := by
      have hcube : 0 ≤ (-t) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
      nlinarith
    have hle1 : Real.exp t ≤ 1 + t + t ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  · have ht0' : 0 < t := lt_of_not_ge ht0; clear ht0
    by_cases ht1 : t ≤ 1
    · have h1 := Real.add_one_le_exp (-(t / 2))
      have hprod : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
      have he_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt he_pos)
      have hquad : 1 ≤ (-(t / 2) + 1) * (1 + t / 2 + t ^ 2 / 2) := by
        have hrem : 0 ≤ (1 - t) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        nlinarith
      have hhalf : Real.exp (t / 2) ≤ 1 + t / 2 + t ^ 2 / 2 := by nlinarith
      have hsq : (Real.exp (t / 2)) ^ 2 ≤ (1 + t / 2 + t ^ 2 / 2) ^ 2 := by nlinarith
      have hexp_sq : Real.exp t = (Real.exp (t / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hpoly : (1 + t / 2 + t ^ 2 / 2) ^ 2 ≤ 1 + t + 2 * t ^ 2 := by
        have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        nlinarith
      nlinarith [sq_nonneg t]
    · have ht1' : 1 < t := lt_of_not_ge ht1; clear ht1
      have hexp_le : Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr ht_le_B
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith [Real.exp_pos B]

/-- **Two-Sided Non-Abelian `SU(N)` (`N ≥ 2`) `1 / N²` Weingarten Haar MGF Sandwich**:
For any `N ≥ 2`, finite index type `I`, matrices `M : I → SUN N`, and real couplings `c : I → ℝ`
with `∑ r, |c r| ≤ B`,
`1 ≤ ∫ g : SUN N, exp(∑ r, c r * ((g * M r).1.trace.re / N)) dμ_Haar(g) ≤ exp(2 e^B B² / N²)`. -/
theorem integral_sunHaar_exp_re_trace_sum_bounds
    {N : ℕ} (hN : 2 ≤ N) {I : Type*} [Fintype I]
    (M : I → SUN N) (c : I → ℝ) {B : ℝ} (hB : (∑ r : I, |c r|) ≤ B) :
    let t : SUN N → ℝ := fun g => ∑ r : I, c r * (((g * M r).1.trace.re) / (N : ℝ))
    1 ≤ ∫ g : SUN N, Real.exp (t g) ∂(sunHaar N) ∧
    (∫ g : SUN N, Real.exp (t g) ∂(sunHaar N)) ≤
      Real.exp (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) := by
  intro t
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_nn : 0 ≤ B := le_trans (Finset.sum_nonneg fun r _ => abs_nonneg (c r)) hB
  let X : I → SUN N → ℝ := fun r g => ((g * M r).1.trace.re) / (N : ℝ)
  have hX_cont : ∀ r : I, Continuous (X r) := by
    intro r
    dsimp only [X]
    refine Continuous.div_const ?_ _
    have hpt : (fun g : SUN N => (g * M r).1.trace.re) =
        fun g => ∑ a : Fin N, ∑ b : Fin N, (g.1 a b * (M r).1 b a).re := by
      funext g
      change Complex.reAddGroupHom (∑ a : Fin N, (g.1 * (M r).1) a a) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (∑ b : Fin N, g.1 a b * (M r).1 b a).re = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [hpt]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      Complex.continuous_re.comp (((continuous_sun_matrix_entry a b).mul continuous_const))
  have ht_cont : Continuous t :=
    continuous_finsetSum _ fun r _ => continuous_const.mul (hX_cont r)
  have ht_int : Integrable t (sunHaar N) :=
    ht_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_int : Integrable (fun g => Real.exp (t g)) (sunHaar N) :=
    (Real.continuous_exp.comp ht_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht_mean : (∫ g : SUN N, t g ∂(sunHaar N)) = 0 := by
    dsimp only [t]
    rw [integral_finsetSum _ fun r _ => ((hX_cont r).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_const_mul]
    have hz : (∫ g : SUN N, X r g ∂(sunHaar N)) = 0 := by
      dsimp only [X]
      rw [integral_div]
      have h0 := integral_sunHaar_trace_mul_eq_zero hN (M r).1
      change (∫ g : SUN N, ((g.1 * (M r).1).trace.re) ∂(sunHaar N)) / (N : ℝ) = 0
      rw [h0, zero_div]
    rw [hz, mul_zero]
  -- Lower bound `1 ≤ ∫ exp(t g)` from `1 + t g ≤ exp(t g)`
  have hlower : 1 ≤ ∫ g : SUN N, Real.exp (t g) ∂(sunHaar N) := by
    have hc1_int : Integrable (fun _ : SUN N => (1 : ℝ)) (sunHaar N) := integrable_const (1 : ℝ)
    have hle : (∫ g : SUN N, (t g + 1) ∂(sunHaar N)) ≤
        ∫ g : SUN N, Real.exp (t g) ∂(sunHaar N) :=
      integral_mono (ht_int.add hc1_int) hexp_int
        fun g => Real.add_one_le_exp (t g)
    rw [integral_add ht_int hc1_int, ht_mean, zero_add, integral_const] at hle
    have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [huniv, one_smul] at hle
    exact hle
  -- Pointwise bound `|t g| ≤ B`
  have ht_abs : ∀ g : SUN N, |t g| ≤ B := by
    intro g
    have hXr_abs : ∀ r : I, |X r g| ≤ 1 := fun r => by
      dsimp only [X]
      rw [abs_div, abs_of_pos hN_pos]
      exact (div_le_one hN_pos).mpr (abs_trace_re_sun_le (g * M r))
    calc |t g| ≤ ∑ r : I, |c r * X r g| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : I, |c r| * |X r g| := by simp_rw [abs_mul]
      _ ≤ ∑ r : I, |c r| * 1 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hXr_abs r) (abs_nonneg _)
      _ = ∑ r : I, |c r| := by simp
      _ ≤ B := hB
  -- Second-moment bound `∫ (t g)² ≤ B² / N²`
  have hX_sq : ∀ r : I, (∫ g : SUN N, (X r g) ^ 2 ∂(sunHaar N)) ≤ 1 / (N : ℝ) ^ 2 := by
    intro r
    have hpt_le : ∀ g : SUN N,
        (X r g) ^ 2 ≤ Complex.normSq ((g.1 * (M r).1).trace) / (N : ℝ) ^ 2 := by
      intro g
      dsimp only [X]
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hns : Complex.normSq ((g.1 * (M r).1).trace) =
          ((g.1 * (M r).1).trace.re) ^ 2 + ((g.1 * (M r).1).trace.im) ^ 2 := by
        rw [Complex.normSq_apply]; ring
      change ((g.1 * (M r).1).trace.re) ^ 2 ≤ _
      linarith [sq_nonneg ((g.1 * (M r).1).trace.im)]
    have hcont_ns : Continuous (fun g : SUN N =>
        Complex.normSq ((g.1 * (M r).1).trace) / (N : ℝ) ^ 2) := by
      have htr_c : Continuous (fun g : SUN N => (g.1 * (M r).1).trace) := by
        have hpt : (fun g : SUN N => (g.1 * (M r).1).trace) =
            fun g => ∑ a : Fin N, ∑ b : Fin N, g.1 a b * (M r).1 b a := by
          funext g; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [hpt]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_sun_matrix_entry a b).mul continuous_const
      exact (Complex.continuous_normSq.comp htr_c).div_const _
    have hXr2_c : Continuous (fun g : SUN N => (X r g) ^ 2) := (hX_cont r).pow 2
    have hmono := integral_mono (μ := sunHaar N)
      (hXr2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_ns.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hpt_le
    rw [integral_div, integral_sunHaar_normSq_trace_mul_eq N (M r).1,
      sum_normSq_sun_eq N (M r)] at hmono
    have hsimpl : (1 / (N : ℝ)) * (N : ℝ) / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 := by
      field_simp [ne_of_gt hN_pos]
    rwa [hsimpl] at hmono
  let S_abs : ℝ := ∑ r : I, |c r|
  have hcs_pt : ∀ g : SUN N, (t g) ^ 2 ≤ S_abs * ∑ r : I, |c r| * (X r g) ^ 2 := by
    intro g
    have h1 : |t g| ≤ ∑ r : I, |c r| * |X r g| := by
      calc |t g| ≤ ∑ r : I, |c r * X r g| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : I, |c r| * |X r g| := by simp_rw [abs_mul]
    have hsq1 : (t g) ^ 2 ≤ (∑ r : I, |c r| * |X r g|) ^ 2 := by
      rw [← sq_abs (t g)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hdiff : 0 ≤ S_abs * (∑ r : I, |c r| * (X r g) ^ 2) -
        (∑ r : I, |c r| * |X r g|) ^ 2 := by
      have hid : 2 * (S_abs * (∑ r : I, |c r| * (X r g) ^ 2) -
          (∑ r : I, |c r| * |X r g|) ^ 2) =
          ∑ r : I, ∑ s : I, |c r| * |c s| * (|X r g| - |X s g|) ^ 2 := by
        dsimp only [S_abs]
        have hterm : ∀ r s : I,
            |c r| * |c s| * (|X r g| - |X s g|) ^ 2 =
              |c r| * (|c s| * (X s g) ^ 2) + (|c r| * (X r g) ^ 2) * |c s| -
                2 * ((|c r| * |X r g|) * (|c s| * |X s g|)) := fun r s => by
          have hr2 : |X r g| ^ 2 = (X r g) ^ 2 := sq_abs _
          have hs2 : |X s g| ^ 2 = (X s g) ^ 2 := sq_abs _
          calc |c r| * |c s| * (|X r g| - |X s g|) ^ 2
              = |c r| * |c s| * (|X r g| ^ 2 + |X s g| ^ 2 - 2 * |X r g| * |X s g|) := by ring
            _ = _ := by rw [hr2, hs2]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sq]
        ring
      have hsum_nn : 0 ≤ ∑ r : I, ∑ s : I, |c r| * |c s| * (|X r g| - |X s g|) ^ 2 :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by positivity
      linarith
    linarith
  have ht2_c : Continuous (fun g : SUN N => (t g) ^ 2) := ht_cont.pow 2
  have ht2_int : Integrable (fun g : SUN N => (t g) ^ 2) (sunHaar N) :=
    ht2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht_sq_le : (∫ g : SUN N, (t g) ^ 2 ∂(sunHaar N)) ≤ B ^ 2 / (N : ℝ) ^ 2 := by
    have hXr2_int : ∀ r : I, Integrable (fun g : SUN N => |c r| * (X r g) ^ 2) (sunHaar N) :=
      fun r => (continuous_const.mul ((hX_cont r).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun g : SUN N => S_abs * ∑ r : I, |c r| * (X r g) ^ 2)
        (sunHaar N) := (integrable_finsetSum _ fun r _ => hXr2_int r).const_mul S_abs
    have hm1 := integral_mono ht2_int hint_rhs hcs_pt
    rw [integral_const_mul, integral_finsetSum _ fun r _ => hXr2_int r] at hm1
    have hsum_le : (∑ r : I, ∫ g : SUN N, |c r| * (X r g) ^ 2 ∂(sunHaar N)) ≤
        S_abs * (1 / (N : ℝ) ^ 2) := by
      calc (∑ r : I, ∫ g : SUN N, |c r| * (X r g) ^ 2 ∂(sunHaar N))
          = ∑ r : I, |c r| * ∫ g : SUN N, (X r g) ^ 2 ∂(sunHaar N) :=
              Finset.sum_congr rfl fun r _ => integral_const_mul _ _
        _ ≤ ∑ r : I, |c r| * (1 / (N : ℝ) ^ 2) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hX_sq r) (abs_nonneg _)
        _ = S_abs * (1 / (N : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
    have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg fun r _ => abs_nonneg _
    have hSB : S_abs ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hS_nn hB 2
    calc (∫ g : SUN N, (t g) ^ 2 ∂(sunHaar N))
        ≤ S_abs * (S_abs * (1 / (N : ℝ) ^ 2)) :=
            le_trans hm1 (mul_le_mul_of_nonneg_left hsum_le hS_nn)
      _ = S_abs ^ 2 / (N : ℝ) ^ 2 := by ring
      _ ≤ B ^ 2 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hSB (sq_nonneg _)
  -- Combine with `exp_le_one_add_add_two_exp_mul_sq`
  have hupper : (∫ g : SUN N, Real.exp (t g) ∂(sunHaar N)) ≤
      Real.exp (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) := by
    have h1t_int : Integrable (fun g : SUN N => (1 : ℝ) + t g) (sunHaar N) :=
      (integrable_const (1 : ℝ)).add ht_int
    have hq2_int : Integrable (fun g : SUN N => 2 * Real.exp B * (t g) ^ 2) (sunHaar N) :=
      ht2_int.const_mul (2 * Real.exp B)
    have hint_quad : Integrable (fun g : SUN N => (1 + t g) + 2 * Real.exp B * (t g) ^ 2)
        (sunHaar N) := h1t_int.add hq2_int
    have hm := integral_mono hexp_int hint_quad
      fun g => exp_le_one_add_add_two_exp_mul_sq (ht_abs g)
    rw [integral_add h1t_int hq2_int,
      integral_add (integrable_const (1 : ℝ)) ht_int,
      integral_const, ht_mean, add_zero, integral_const_mul] at hm
    have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [huniv, one_smul] at hm
    have h1 : 1 + 2 * Real.exp B * (∫ g : SUN N, (t g) ^ 2 ∂(sunHaar N)) ≤
        1 + 2 * Real.exp B * (B ^ 2 / (N : ℝ) ^ 2) := by
      have hexp_pos : 0 ≤ 2 * Real.exp B := by positivity
      linarith [mul_le_mul_of_nonneg_left ht_sq_le hexp_pos]
    have h2 : 1 + 2 * Real.exp B * (B ^ 2 / (N : ℝ) ^ 2) ≤
        Real.exp (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) := by
      have hrew : 1 + 2 * Real.exp B * (B ^ 2 / (N : ℝ) ^ 2) =
          (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) + 1 := by ring
      rw [hrew]
      exact Real.add_one_le_exp _
    exact le_trans hm (le_trans h1 h2)
  exact ⟨hlower, hupper⟩


/-! ## Section 2: Rank-1 Magnetic-Weight Cancellation, Bipartite Checkerboard Conditioning, & Unconditional `1 / N²` Macroscopic Cascade -/

/-- **Rank-1 Positive Multiplier Cancellation for `log T₂ - (1 / 2) log T₄`**:
If `K(x, y) = φ(x) * E(x, y) * φ(y)` with `φ > 0` continuous and `c_- ≤ E(x, y) ≤ c_+` (`0 < c_-`),
then `φ` cancels identically and `log(∫∫ K²) - (1 / 2) log(∫∫ (K ⋆ K)²) ≤ 2 log(c_+ / c_-)`. -/
theorem symmetricKernel_partitionDefect_le_of_sandwiched_factor
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (φ : S → ℝ) (hφ_c : Continuous φ) (hφ_pos : ∀ x, 0 < φ x)
    (E : S → S → ℝ) (hE_c : Continuous (Function.uncurry E))
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hE_lo : ∀ x y, c_lo ≤ E x y) (hE_hi : ∀ x y, E x y ≤ c_hi) :
    let K : S → S → ℝ := fun x y => φ x * E x y * φ y
    Real.log (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) -
      (1 / 2 : ℝ) * Real.log (∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) ≤
    2 * Real.log (c_hi / c_lo) := by
  intro K
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo (hE_lo (Classical.arbitrary S) (Classical.arbitrary S)
    |>.trans (hE_hi _ _))
  let M₂ : ℝ := ∫ x : S, (φ x) ^ 2 ∂μ
  have hM₂_pos : 0 < M₂ := by
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) (hφ_c.pow 2).continuousOn
    have hle : (∫ _x : S, (φ xm) ^ 2 ∂μ) ≤ M₂ :=
      integral_mono (integrable_const ((φ xm) ^ 2) : Integrable _ μ)
        ((hφ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun x => hxm (Set.mem_univ x)
    have hc : (∫ _x : S, (φ xm) ^ 2 ∂μ) = (φ xm) ^ 2 := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hφ_pos xm)) (hc ▸ hle)
  have hK_c : Continuous (Function.uncurry K) := by
    have c1 : Continuous (fun p : S × S => φ p.1) := hφ_c.comp continuous_fst
    have c2 : Continuous (fun p : S × S => φ p.2) := hφ_c.comp continuous_snd
    exact ((c1.mul hE_c).mul c2).congr fun ⟨_, _⟩ => rfl
  have hK_pos : ∀ x y, 0 < K x y := fun x y =>
    mul_pos (mul_pos (hφ_pos x) (lt_of_lt_of_le hc_lo (hE_lo x y))) (hφ_pos y)
  have hT₂_pos : 0 < ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ := by
    let dK := squaredKernelDegree μ K
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty)
      (continuous_squaredKernelDegree μ hK_c).continuousOn
    have hle : (∫ _x : S, dK xm ∂μ) ≤ ∫ x, dK x ∂μ :=
      integral_mono (integrable_const (dK xm) : Integrable _ μ)
        ((continuous_squaredKernelDegree μ hK_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun x => hxm (Set.mem_univ x)
    have hc : (∫ _x : S, dK xm ∂μ) = dK xm := by simp [Measure.real, measure_univ]
    rw [hc] at hle
    exact lt_of_lt_of_le (squaredKernelDegree_pos μ hK_c hK_pos xm) hle
  have hφ2_int : Integrable (fun x : S => (φ x) ^ 2) μ :=
    ((hφ_c.pow 2).congr fun _ => rfl).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT₂_ub : (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) ≤ c_hi ^ 2 * M₂ ^ 2 := by
    have hinner : ∀ x : S, (∫ y : S, (K x y) ^ 2 ∂μ) ≤ (c_hi ^ 2 * M₂) * (φ x) ^ 2 := by
      intro x
      have hKx_c : Continuous (fun y : S => (K x y) ^ 2) := by
        have hc_arg : Continuous (fun y : S => (x, y)) := continuous_const.prodMk continuous_id
        exact ((hK_c.comp hc_arg).pow 2).congr fun _ => rfl
      have hpt : ∀ y : S, (K x y) ^ 2 ≤ (c_hi ^ 2 * (φ x) ^ 2) * (φ y) ^ 2 := by
        intro y
        dsimp only [K]
        have hEy_nn : 0 ≤ E x y := le_trans (le_of_lt hc_lo) (hE_lo x y)
        have hEy_sq : (E x y) ^ 2 ≤ c_hi ^ 2 := pow_le_pow_left₀ hEy_nn (hE_hi x y) 2
        have hφ_nn : 0 ≤ (φ x) ^ 2 * (φ y) ^ 2 := by positivity
        nlinarith
      have hm := integral_mono (μ := μ)
        (hKx_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hφ2_int.const_mul _) hpt
      rw [integral_const_mul] at hm
      dsimp only [M₂] at hm ⊢
      linarith
    have hm_outer := integral_mono (μ := μ)
      ((continuous_squaredKernelDegree μ hK_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hφ2_int.const_mul (c_hi ^ 2 * M₂)) hinner
    rw [integral_const_mul] at hm_outer
    unfold squaredKernelDegree at hm_outer
    dsimp only [M₂] at hm_outer ⊢
    linarith
  have hK₂_lb_pt : ∀ x z : S, c_lo ^ 2 * M₂ * φ x * φ z ≤ kernelCompose μ K K x z := by
    intro x z
    unfold kernelCompose
    have hKz_c : Continuous (fun y : S => K x y * K y z) := by
      have hc1 : Continuous (fun y : S => (x, y)) := continuous_const.prodMk continuous_id
      have hc2 : Continuous (fun y : S => (y, z)) := continuous_id.prodMk continuous_const
      exact ((hK_c.comp hc1).mul (hK_c.comp hc2)).congr fun _ => rfl
    have hpt : ∀ y : S, (c_lo ^ 2 * φ x * φ z) * (φ y) ^ 2 ≤ K x y * K y z := by
      intro y
      dsimp only [K]
      have hprod_E : c_lo ^ 2 ≤ E x y * E y z := by
        rw [sq]
        exact mul_le_mul (hE_lo x y) (hE_lo y z) (le_of_lt hc_lo)
          (le_trans (le_of_lt hc_lo) (hE_lo x y))
      have hφ_nn : 0 ≤ φ x * φ z * (φ y) ^ 2 :=
        mul_nonneg (mul_nonneg (le_of_lt (hφ_pos x)) (le_of_lt (hφ_pos z))) (sq_nonneg _)
      nlinarith
    have hm := integral_mono (μ := μ) (hφ2_int.const_mul _)
      (hKz_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpt
    rw [integral_const_mul] at hm
    dsimp only [M₂] at hm ⊢
    linarith
  have hT₄_lb : c_lo ^ 4 * M₂ ^ 4 ≤ ∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ := by
    have hK₂_c : Continuous (Function.uncurry (kernelCompose μ K K)) :=
      continuous_kernelCompose μ hK_c hK_c
    have hinner : ∀ x : S,
        (c_lo ^ 4 * M₂ ^ 3) * (φ x) ^ 2 ≤ ∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ := by
      intro x
      have hK₂x_c : Continuous (fun z : S => (kernelCompose μ K K x z) ^ 2) := by
        have hc_arg : Continuous (fun z : S => (x, z)) := continuous_const.prodMk continuous_id
        exact ((hK₂_c.comp hc_arg).pow 2).congr fun _ => rfl
      have hpt : ∀ z : S,
          (c_lo ^ 4 * M₂ ^ 2 * (φ x) ^ 2) * (φ z) ^ 2 ≤ (kernelCompose μ K K x z) ^ 2 := by
        intro z
        have hlb_nn : 0 ≤ c_lo ^ 2 * M₂ * φ x * φ z :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hM₂_pos))
            (le_of_lt (hφ_pos x))) (le_of_lt (hφ_pos z))
        have hsq := pow_le_pow_left₀ hlb_nn (hK₂_lb_pt x z) 2
        linarith
      have hm := integral_mono (μ := μ) (hφ2_int.const_mul _)
        (hK₂x_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpt
      rw [integral_const_mul] at hm
      dsimp only [M₂] at hm ⊢
      linarith
    have hm_outer := integral_mono (μ := μ)
      (hφ2_int.const_mul (c_lo ^ 4 * M₂ ^ 3))
      ((continuous_squaredKernelDegree μ hK₂_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hinner
    rw [integral_const_mul] at hm_outer
    unfold squaredKernelDegree at hm_outer
    dsimp only [M₂] at hm_outer ⊢
    linarith
  have hlo4_pos : 0 < c_lo ^ 4 * M₂ ^ 4 := by positivity
  have hlog2 : Real.log (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) ≤
      2 * Real.log c_hi + 2 * Real.log M₂ := by
    calc Real.log (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ)
        ≤ Real.log (c_hi ^ 2 * M₂ ^ 2) := Real.log_le_log hT₂_pos hT₂_ub
      _ = Real.log (c_hi ^ 2) + Real.log (M₂ ^ 2) :=
          Real.log_mul (ne_of_gt (sq_pos_of_pos hc_hi)) (ne_of_gt (sq_pos_of_pos hM₂_pos))
      _ = 2 * Real.log c_hi + 2 * Real.log M₂ := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog4 : 4 * Real.log c_lo + 4 * Real.log M₂ ≤
      Real.log (∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) := by
    calc 4 * Real.log c_lo + 4 * Real.log M₂
        = Real.log (c_lo ^ 4) + Real.log (M₂ ^ 4) := by
            rw [Real.log_pow, Real.log_pow]; push_cast; ring
      _ = Real.log (c_lo ^ 4 * M₂ ^ 4) :=
            (Real.log_mul (ne_of_gt (pow_pos hc_lo 4)) (ne_of_gt (pow_pos hM₂_pos 4))).symm
      _ ≤ Real.log (∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) :=
            Real.log_le_log hlo4_pos hT₄_lb
  have hlog_div : Real.log (c_hi / c_lo) = Real.log c_hi - Real.log c_lo :=
    Real.log_div (ne_of_gt hc_hi) (ne_of_gt hc_lo)
  linarith

/-- Factorized product integral over `(I → V, Measure.pi fun _ => ν)` for any `[Fintype I]`. -/
theorem integral_fintype_pi_prod_eq
    {I V : Type*} [Fintype I]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (F : I → V → ℝ) (hF : ∀ i, Continuous (F i)) :
    (∫ v : I → V, (∏ i : I, F i (v i)) ∂(Measure.pi fun _ : I => ν)) =
      ∏ i : I, ∫ w : V, F i w ∂ν := by
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let em := MeasurableEquiv.piCongrLeft (fun _ : I => V) e
  have hmp : MeasurePreserving em (Measure.pi fun _ : Fin m => ν) (Measure.pi fun _ : I => ν) :=
    measurePreserving_piCongrLeft (fun _ : I => ν) e
  rw [← hmp.integral_comp' (fun v : I → V => ∏ i : I, F i (v i))]
  have hpt : (fun u : Fin m → V => ∏ i : I, F i (em u i)) =
      fun u => ∏ k : Fin m, F (e k) (u k) := by
    funext u
    rw [← Equiv.prod_comp e (fun i => F i (em u i))]
    refine Finset.prod_congr rfl fun k _ => ?_
    change F (e k) (Equiv.piCongrLeft (fun _ : I => V) e u (e k)) = F (e k) (u k)
    rw [Equiv.piCongrLeft_apply_apply]
  rw [hpt, integral_pi_fin_prod_eq ν m (fun k => F (e k)) (fun k => hF (e k)),
    ← Equiv.prod_comp e (fun i => ∫ w : V, F i w ∂ν)]

/-- Even-sided 3D spatial box `(2 b₀, 2 b₁, 2 b₂)`. -/
def evenSpatialSides (b : Fin 3 → ℕ) : Fin 3 → ℕ :=
  fun i => 2 * b i

instance instNeZeroEvenSpatialSides (b : Fin 3 → ℕ) [hb : ∀ i, NeZero (b i)] (i : Fin 3) :
    NeZero (evenSpatialSides b i) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne (b i))⟩

/-- Checkerboard site parity on `AnisoSite3D (evenSpatialSides b)`. -/
def anisoSiteEven {b : Fin 3 → ℕ} (x : AnisoSite3D (evenSpatialSides b)) : Prop :=
  (∑ i : Fin 3, (x i).val) % 2 = 0

instance instDecidablePredAnisoSiteEven {b : Fin 3 → ℕ} :
    DecidablePred (anisoSiteEven (b := b)) := by
  intro x; unfold anisoSiteEven; infer_instance

/-- Unit backward shift along spatial direction `i : Fin 3` on `AnisoSite3D s`. -/
def unshiftAnisoSite3D {s : Fin 3 → ℕ} (x : AnisoSite3D s) (i : Fin 3) : AnisoSite3D s :=
  Function.update x i (x i - 1)

theorem shift_unshiftAnisoSite3D {s : Fin 3 → ℕ} (x : AnisoSite3D s) (i : Fin 3) :
    shiftAnisoSite3D (unshiftAnisoSite3D x i) i = x := by
  funext j
  unfold shiftAnisoSite3D unshiftAnisoSite3D
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem unshift_shiftAnisoSite3D {s : Fin 3 → ℕ} (x : AnisoSite3D s) (i : Fin 3) :
    unshiftAnisoSite3D (shiftAnisoSite3D x i) i = x := by
  funext j
  unfold shiftAnisoSite3D unshiftAnisoSite3D
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private lemma zmod_two_mul_val_add_one_mod_two {k : ℕ} [NeZero k] (z : ZMod (2 * k)) :
    (z + 1).val % 2 = (z.val + 1) % 2 := by
  have hz_lt : z.val < 2 * k := ZMod.val_lt z
  have hcast : z + 1 = ((z.val + 1 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast]
  by_cases h : z.val + 1 < 2 * k
  · rw [ZMod.val_natCast_of_lt h]
  · have heq : z.val + 1 = 2 * k := by omega
    rw [heq, ZMod.natCast_self, ZMod.val_zero]
    omega

theorem anisoSiteEven_shift_iff {b : Fin 3 → ℕ} [∀ i, NeZero (b i)]
    (x : AnisoSite3D (evenSpatialSides b)) (i : Fin 3) :
    anisoSiteEven (shiftAnisoSite3D x i) ↔ ¬anisoSiteEven x := by
  unfold anisoSiteEven
  have hsum : ((∑ j : Fin 3, (shiftAnisoSite3D x i j).val) % 2) =
      ((∑ j : Fin 3, (x j).val) + 1) % 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (shiftAnisoSite3D x i j).val)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => (x j).val) (Finset.mem_univ i)]
    have herase : (∑ j ∈ Finset.univ.erase i, (shiftAnisoSite3D x i j).val) =
        ∑ j ∈ Finset.univ.erase i, (x j).val := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold shiftAnisoSite3D
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]
    have hself : shiftAnisoSite3D x i i = x i + 1 := by
      unfold shiftAnisoSite3D; rw [Function.update_self]
    rw [hself]
    have hmod : (x i + 1).val % 2 = ((x i).val + 1) % 2 :=
      zmod_two_mul_val_add_one_mod_two (k := b i) (x i)
    let R := ∑ j ∈ Finset.univ.erase i, (x j).val
    change ((x i + 1).val + R) % 2 = ((x i).val + R + 1) % 2
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
    congr 1; omega
  rw [hsum]
  omega

theorem anisoSiteEven_unshift_iff {b : Fin 3 → ℕ} [∀ i, NeZero (b i)]
    (x : AnisoSite3D (evenSpatialSides b)) (i : Fin 3) :
    anisoSiteEven (unshiftAnisoSite3D x i) ↔ ¬anisoSiteEven x := by
  have h := anisoSiteEven_shift_iff (unshiftAnisoSite3D x i) i
  rw [shift_unshiftAnisoSite3D] at h
  tauto

theorem not_anisoSiteEven_shift {b : Fin 3 → ℕ} [∀ i, NeZero (b i)]
    {x : AnisoSite3D (evenSpatialSides b)} (hx : anisoSiteEven x) (i : Fin 3) :
    ¬anisoSiteEven (shiftAnisoSite3D x i) :=
  fun h => (anisoSiteEven_shift_iff x i).mp h hx

theorem not_anisoSiteEven_unshift {b : Fin 3 → ℕ} [∀ i, NeZero (b i)]
    {x : AnisoSite3D (evenSpatialSides b)} (hx : anisoSiteEven x) (i : Fin 3) :
    ¬anisoSiteEven (unshiftAnisoSite3D x i) :=
  fun h => (anisoSiteEven_unshift_iff x i).mp h hx

theorem card_anisoSiteEven_eq (b : Fin 3 → ℕ) [∀ i, NeZero (b i)] :
    Fintype.card { x : AnisoSite3D (evenSpatialSides b) // anisoSiteEven x } =
      4 * b 0 * b 1 * b 2 := by
  let S := AnisoSite3D (evenSpatialSides b)
  let e_parity : { x : S // anisoSiteEven x } ≃ { x : S // ¬anisoSiteEven x } :=
    { toFun := fun ⟨x, hx⟩ => ⟨shiftAnisoSite3D x 0, not_anisoSiteEven_shift hx 0⟩
      invFun := fun ⟨y, hy⟩ => ⟨unshiftAnisoSite3D y 0, (anisoSiteEven_unshift_iff y 0).mpr hy⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (unshift_shiftAnisoSite3D x 0)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (shift_unshiftAnisoSite3D y 0) }
  have heq : Fintype.card { x : S // anisoSiteEven x } =
      Fintype.card { x : S // ¬anisoSiteEven x } := Fintype.card_congr e_parity
  have hsum : Fintype.card { x : S // anisoSiteEven x } +
      Fintype.card { x : S // ¬anisoSiteEven x } = Fintype.card S := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (anisoSiteEven (b := b)))
  let V := b 0 * b 1 * b 2
  have htot : Fintype.card S = 8 * V := by
    change Fintype.card (∀ i : Fin 3, ZMod (evenSpatialSides b i)) = _
    rw [Fintype.card_pi, Fin.prod_univ_three]
    simp only [ZMod.card]
    dsimp only [evenSpatialSides, V]
    ring
  have htarget : 4 * b 0 * b 1 * b 2 = 4 * V := by dsimp only [V]; ring
  rw [← heq, htot] at hsum
  rw [htarget]
  change Fintype.card { x : S // anisoSiteEven x } = 4 * V
  omega

private lemma continuous_sun_trace_re_weing {N : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → SUN N} (hf : Continuous f) :
    Continuous (fun x => ((f x).1.trace.re)) := by
  have hsum : (fun x => ((f x).1.trace.re)) =
      fun x => ∑ i : Fin N, (((f x).1 i i).re) := by
    funext x
    change Complex.reAddGroupHom (∑ i : Fin N, (f x).1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (hentry.comp (continuous_subtype_val.comp hf))

private lemma fintype_prod_le_prod_of_nonneg {α : Type*} [Fintype α]
    (f g : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) :
    (∏ a : α, f a) ≤ ∏ a : α, g a := by
  classical
  have hgen : ∀ s : Finset α, (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun x _ => h0 x)
          (le_trans (h0 a) (hfg a))
  exact hgen Finset.univ

/-- **Unconditional Non-Abelian `SU(N)` (`N ≥ 2`) `1 / N²` Weingarten Bound on `(2, 2b₀, 2b₁, 2b₂)`**:
For every `N ≥ 2`, even-sided spatial 3-torus `(2 b₀, 2 b₁, 2 b₂)` (`b_i ≥ 1`), and `β ∈ ℝ`:
`log Z_N(2, 2b₀, 2b₁, 2b₂; β) - (1 / 2) log Z_N(4, 2b₀, 2b₁, 2b₂; β) ≤ 576 * (b₀ b₁ b₂) * exp(6 |β|) * β² / N²`. -/
theorem anisoDoublingDefect_two_evenSpatial_le_weingarten
    {N : ℕ} (hN : 2 ≤ N) (b : Fin 3 → ℕ) [∀ i, NeZero (b i)] (β : ℝ) :
    Real.log (partitionFunction N (anisoTorusDim 2 (evenSpatialSides b)) β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N (anisoTorusDim 4 (evenSpatialSides b)) β) ≤
    576 * ((b 0 * b 1 * b 2 : ℕ) : ℝ) * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2 := by
  let s := evenSpatialSides b
  let Ev := { x : AnisoSite3D s // anisoSiteEven x }
  let Od := { x : AnisoSite3D s // ¬anisoSiteEven x }
  let φ : AnisoSliceConfig N s → ℝ := fun u =>
    Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u +
      (3 / 2 : ℝ) * (Fintype.card (AnisoSite3D s) : ℝ) * β))
  let E : AnisoSliceConfig N s → AnisoSliceConfig N s → ℝ := fun u₀ u₁ =>
    ∫ v : AnisoTempConfig N s,
      Real.exp (∑ q : AnisoSite3D s × Fin 3,
        β * (((anisoElecPlaqHolonomy u₀ v u₁ q).1.trace.re) / (N : ℝ)))
      ∂(anisoTempHaar N s)
  have hK_factor : ∀ u₀ u₁ : AnisoSliceConfig N s,
      anisoUnitSliceKernel N s β u₀ u₁ = φ u₀ * E u₀ u₁ * φ u₁ := by
    intro u₀ u₁
    unfold anisoUnitSliceKernel anisoSlabWeight anisoElectricAction
    dsimp only [φ, E]
    have hcard : (Fintype.card (AnisoSite3D s × Fin 3) : ℝ) =
        3 * (Fintype.card (AnisoSite3D s) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have hpt : ∀ v : AnisoTempConfig N s,
        Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₀ +
          β * (∑ q : AnisoSite3D s × Fin 3,
            (1 - ((anisoElecPlaqHolonomy u₀ v u₁ q).1.trace.re) / (N : ℝ))) +
          (1 / 2 : ℝ) * anisoMagneticAction β u₁)) =
        (Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₀ +
            (3 / 2 : ℝ) * (Fintype.card (AnisoSite3D s) : ℝ) * β)) *
          Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₁ +
            (3 / 2 : ℝ) * (Fintype.card (AnisoSite3D s) : ℝ) * β))) *
          Real.exp (∑ q : AnisoSite3D s × Fin 3,
            β * (((anisoElecPlaqHolonomy u₀ v u₁ q).1.trace.re) / (N : ℝ))) := by
      intro v
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hcard, mul_sub, Finset.mul_sum]
      ring
    simp_rw [hpt]
    rw [integral_const_mul]
    ring
  -- Continuity of `φ` and `E`
  have hφ_c : Continuous φ :=
    Real.continuous_exp.comp (((continuous_const.mul (continuous_anisoMagneticAction β)).add
      continuous_const).neg)
  have hE_c : Continuous (Function.uncurry E) := by
    have hpt : Function.uncurry E = fun p : AnisoSliceConfig N s × AnisoSliceConfig N s =>
        anisoUnitSliceKernel N s β p.1 p.2 / (φ p.1 * φ p.2) := by
      funext ⟨u₀, u₁⟩
      change E u₀ u₁ = _
      rw [hK_factor u₀ u₁]
      have hne : φ u₀ * φ u₁ ≠ 0 := ne_of_gt (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      have hcomm : φ u₀ * E u₀ u₁ * φ u₁ = E u₀ u₁ * (φ u₀ * φ u₁) := by ring
      rw [hcomm, mul_div_cancel_right₀ _ hne]
    rw [hpt]
    exact (continuous_anisoUnitSliceKernel N s β).div
      ((hφ_c.comp continuous_fst).mul (hφ_c.comp continuous_snd))
      fun ⟨u₀, u₁⟩ => ne_of_gt (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  -- Bipartite checkerboard conditioning of `E u₀ u₁`
  let c_hi : ℝ := Real.exp (288 * ((b 0 * b 1 * b 2 : ℕ) : ℝ) *
    Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2)
  have hE_bounds : ∀ u₀ u₁ : AnisoSliceConfig N s, 1 ≤ E u₀ u₁ ∧ E u₀ u₁ ≤ c_hi := by
    intro u₀ u₁
    let ep := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : AnisoSite3D s => SUN N)
      (anisoSiteEven (b := b))
    let μEv : Measure (Ev → SUN N) := Measure.pi fun _ => sunHaar N
    let μOd : Measure (Od → SUN N) := Measure.pi fun _ => sunHaar N
    have hmp : MeasurePreserving ep (anisoTempHaar N s) (μEv.prod μOd) :=
      MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : AnisoSite3D s => sunHaar N) (anisoSiteEven (b := b))
    -- 6-neighbor interaction matrices at an even site `x : Ev` given `vOd : Od → SUN N`
    let M_site : (Od → SUN N) → Ev → (Fin 3 ⊕ Fin 3) → SUN N := fun vOd x dir =>
      match dir with
      | Sum.inl i =>
          let y_od : Od := ⟨shiftAnisoSite3D x.1 i, not_anisoSiteEven_shift x.2 i⟩
          u₁ (x.1, i) * (vOd y_od)⁻¹ * (u₀ (x.1, i))⁻¹
      | Sum.inr i =>
          let z_od : Od := ⟨unshiftAnisoSite3D x.1 i, not_anisoSiteEven_unshift x.2 i⟩
          (u₁ (z_od.1, i))⁻¹ * (vOd z_od)⁻¹ * u₀ (z_od.1, i)
    let F_site : (Od → SUN N) → Ev → SUN N → ℝ := fun vOd x g =>
      Real.exp (∑ dir : Fin 3 ⊕ Fin 3,
        β * (((g * M_site vOd x dir).1.trace.re) / (N : ℝ)))
    -- Split the sum over `q : AnisoSite3D s × Fin 3` by parity of `q.1`
    have hsum_split : ∀ p : (Ev → SUN N) × (Od → SUN N),
        Real.exp (∑ q : AnisoSite3D s × Fin 3,
          β * (((anisoElecPlaqHolonomy u₀ (ep.symm p) u₁ q).1.trace.re) / (N : ℝ))) =
        ∏ x : Ev, F_site p.2 x (p.1 x) := by
      rintro ⟨vEv, vOd⟩
      let v := ep.symm (vEv, vOd)
      have hv_ev : ∀ x : Ev, v x.1 = vEv x := fun x => by
        dsimp only [v, ep]; simp [x.2]
      have hv_od : ∀ y : Od, v y.1 = vOd y := fun y => by
        dsimp only [v, ep]; simp [y.2]
      dsimp only [F_site]
      rw [← Real.exp_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      have hpart : (∑ x : AnisoSite3D s, ∑ i : Fin 3,
          β * (((anisoElecPlaqHolonomy u₀ v u₁ (x, i)).1.trace.re) / (N : ℝ))) =
          (∑ x : Ev, ∑ i : Fin 3,
            β * (((anisoElecPlaqHolonomy u₀ v u₁ (x.1, i)).1.trace.re) / (N : ℝ))) +
          (∑ y : Od, ∑ i : Fin 3,
            β * (((anisoElecPlaqHolonomy u₀ v u₁ (y.1, i)).1.trace.re) / (N : ℝ))) := by
        rw [← Equiv.sum_comp (Equiv.sumCompl (anisoSiteEven (b := b))), Fintype.sum_sum_type]
        rfl
      rw [hpart]
      have hod_reindex :
          (∑ y : Od, ∑ i : Fin 3,
            β * (((anisoElecPlaqHolonomy u₀ v u₁ (y.1, i)).1.trace.re) / (N : ℝ))) =
          ∑ x : Ev, ∑ i : Fin 3,
            β * (((vEv x * M_site vOd x (Sum.inr i)).1.trace.re) / (N : ℝ)) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        let bij_i : Ev ≃ Od :=
          { toFun := fun x => ⟨unshiftAnisoSite3D x.1 i, not_anisoSiteEven_unshift x.2 i⟩
            invFun := fun y => ⟨shiftAnisoSite3D y.1 i,
              (anisoSiteEven_shift_iff y.1 i).mpr y.2⟩
            left_inv := fun x => Subtype.ext (shift_unshiftAnisoSite3D x.1 i)
            right_inv := fun y => Subtype.ext (unshift_shiftAnisoSite3D y.1 i) }
        rw [← Equiv.sum_comp bij_i]
        refine Finset.sum_congr rfl fun x _ => ?_
        let z_od : Od := bij_i x
        have hshift_z : shiftAnisoSite3D z_od.1 i = x.1 := shift_unshiftAnisoSite3D x.1 i
        let A : SUN N := u₀ (z_od.1, i)
        let B : SUN N := vEv x * ((u₁ (z_od.1, i))⁻¹ * (vOd z_od)⁻¹)
        have hinv_hol : (anisoElecPlaqHolonomy u₀ v u₁ (z_od.1, i))⁻¹ = A * B := by
          unfold anisoElecPlaqHolonomy
          dsimp only [A, B]
          rw [hshift_z, hv_ev x, hv_od z_od]
          group
        have hrhs_ba : vEv x * M_site vOd x (Sum.inr i) = B * A := by
          have hz_eq : (⟨unshiftAnisoSite3D x.1 i, not_anisoSiteEven_unshift x.2 i⟩ : Od) = z_od := rfl
          have hz1 : unshiftAnisoSite3D x.1 i = z_od.1 := rfl
          dsimp only [M_site, A, B]
          rw [hz_eq, hz1]
          group
        have htr_ab : (A * B).1.trace = (B * A).1.trace :=
          Matrix.trace_mul_comm A.1 B.1
        have htr_inv : ((anisoElecPlaqHolonomy u₀ v u₁ (z_od.1, i))⁻¹).1.trace.re =
            (anisoElecPlaqHolonomy u₀ v u₁ (z_od.1, i)).1.trace.re := by
          rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
        rw [← htr_inv, hinv_hol, htr_ab, ← hrhs_ba]
      have hev_eq :
          (∑ x : Ev, ∑ i : Fin 3,
            β * (((anisoElecPlaqHolonomy u₀ v u₁ (x.1, i)).1.trace.re) / (N : ℝ))) =
          ∑ x : Ev, ∑ i : Fin 3,
            β * (((vEv x * M_site vOd x (Sum.inl i)).1.trace.re) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        let y_od : Od := ⟨shiftAnisoSite3D x.1 i, not_anisoSiteEven_shift x.2 i⟩
        have hhol : anisoElecPlaqHolonomy u₀ v u₁ (x.1, i) =
            vEv x * M_site vOd x (Sum.inl i) := by
          unfold anisoElecPlaqHolonomy
          dsimp only [M_site]
          change v x.1 * u₁ (x.1, i) * (v y_od.1)⁻¹ * (u₀ (x.1, i))⁻¹ =
            vEv x * (u₁ (x.1, i) * (vOd y_od)⁻¹ * (u₀ (x.1, i))⁻¹)
          rw [hv_ev x, hv_od y_od]
          group
        rw [hhol]
      rw [hev_eq, hod_reindex, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Fintype.sum_sum_type
        (fun dir : Fin 3 ⊕ Fin 3 =>
          β * (((vEv x * M_site vOd x dir).1.trace.re) / (N : ℝ)))).symm
    -- Compute `E u₀ u₁` via Fubini over `μEv.prod μOd`
    have hE_fubini : E u₀ u₁ =
        ∫ vOd : Od → SUN N, (∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) ∂μOd := by
      dsimp only [E]
      rw [← hmp.symm.integral_comp' (fun v : AnisoTempConfig N s =>
        Real.exp (∑ q : AnisoSite3D s × Fin 3,
          β * (((anisoElecPlaqHolonomy u₀ v u₁ q).1.trace.re) / (N : ℝ))))]
      have hcongr : (∫ p : (Ev → SUN N) × (Od → SUN N),
          Real.exp (∑ q : AnisoSite3D s × Fin 3,
            β * (((anisoElecPlaqHolonomy u₀ (ep.symm p) u₁ q).1.trace.re) / (N : ℝ)))
          ∂(μEv.prod μOd)) =
          ∫ p : (Ev → SUN N) × (Od → SUN N),
            (∏ x : Ev, F_site p.2 x (p.1 x)) ∂(μEv.prod μOd) :=
        integral_congr_ae (Filter.Eventually.of_forall hsum_split)
      change (∫ p : (Ev → SUN N) × (Od → SUN N),
        Real.exp (∑ q : AnisoSite3D s × Fin 3,
          β * (((anisoElecPlaqHolonomy u₀ (ep.symm p) u₁ q).1.trace.re) / (N : ℝ)))
        ∂(μEv.prod μOd)) = _
      rw [hcongr]
      have hcont_F_joint : Continuous (fun p : (Ev → SUN N) × (Od → SUN N) =>
          ∏ x : Ev, F_site p.2 x (p.1 x)) := by
        refine continuous_finsetProd _ fun x _ => ?_
        dsimp only [F_site]
        refine Real.continuous_exp.comp (continuous_finsetSum _ fun dir _ => ?_)
        refine continuous_const.mul ((continuous_sun_trace_re_weing ?_).div_const _)
        have cg : Continuous (fun p : (Ev → SUN N) × (Od → SUN N) => p.1 x) :=
          (continuous_apply x).comp continuous_fst
        have cM : Continuous (fun p : (Ev → SUN N) × (Od → SUN N) => M_site p.2 x dir) := by
          cases dir with
          | inl i =>
              dsimp only [M_site]
              exact (continuous_const.mul
                (((continuous_apply _).comp continuous_snd).inv)).mul continuous_const
          | inr i =>
              dsimp only [M_site]
              exact (continuous_const.mul
                (((continuous_apply _).comp continuous_snd).inv)).mul continuous_const
        exact cg.mul cM
      have hint_prod : Integrable (fun p : (Ev → SUN N) × (Od → SUN N) =>
          ∏ x : Ev, F_site p.2 x (p.1 x)) (μEv.prod μOd) :=
        hcont_F_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_prod_symm _ hint_prod]
      refine integral_congr_ae (Filter.Eventually.of_forall fun vOd => ?_)
      dsimp only
      refine integral_fintype_pi_prod_eq (sunHaar N) (fun x g => F_site vOd x g) fun x => ?_
      dsimp only [F_site]
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun dir _ => ?_)
      exact continuous_const.mul
        ((continuous_sun_trace_re_weing (continuous_id.mul continuous_const)).div_const _)
    -- Apply `integral_sunHaar_exp_re_trace_sum_bounds` to each `x : Ev`
    have hsite_bounds : ∀ (vOd : Od → SUN N) (x : Ev),
        1 ≤ ∫ g : SUN N, F_site vOd x g ∂(sunHaar N) ∧
        (∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) ≤
          Real.exp (72 * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2) := by
      intro vOd x
      have hB : (∑ _dir : Fin 3 ⊕ Fin 3, |β|) ≤ 6 * |β| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
        push_cast; linarith
      have hb := integral_sunHaar_exp_re_trace_sum_bounds hN
        (M_site vOd x) (fun _ => β) hB
      have h72 : 2 * Real.exp (6 * |β|) * (6 * |β|) ^ 2 / (N : ℝ) ^ 2 =
          72 * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [h72] at hb
      exact hb
    have hprod_bounds : ∀ vOd : Od → SUN N,
        (1 : ℝ) ≤ (∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) ∧
        (∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) ≤ c_hi := by
      intro vOd
      have hlb : (1 : ℝ) ≤ ∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N) := by
        calc (1 : ℝ) = ∏ _x : Ev, (1 : ℝ) := by simp
          _ ≤ ∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N) :=
              fintype_prod_le_prod_of_nonneg _ _ (fun _ => zero_le_one)
                (fun x => (hsite_bounds vOd x).1)
      have hub : (∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) ≤ c_hi := by
        calc (∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N))
            ≤ ∏ _x : Ev, Real.exp (72 * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2) :=
                fintype_prod_le_prod_of_nonneg _ _
                  (fun x => le_trans zero_le_one (hsite_bounds vOd x).1)
                  (fun x => (hsite_bounds vOd x).2)
          _ = c_hi := by
              rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ,
                card_anisoSiteEven_eq b, nsmul_eq_mul]
              dsimp only [c_hi]
              congr 1; push_cast; ring
      exact ⟨hlb, hub⟩
    rw [hE_fubini]
    have hcont_od : Continuous (fun vOd : Od → SUN N =>
        ∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) := by
      refine continuous_finsetProd _ fun x _ => ?_
      have hc := continuous_parametric_integral_of_continuous (μ := sunHaar N)
        (f := fun (vOd : Od → SUN N) (g : SUN N) => F_site vOd x g)
        (by
          dsimp only [F_site]
          refine Real.continuous_exp.comp (continuous_finsetSum _ fun dir _ => ?_)
          refine continuous_const.mul ((continuous_sun_trace_re_weing ?_).div_const _)
          have cg : Continuous (fun p : (Od → SUN N) × SUN N => p.2) := continuous_snd
          have cM : Continuous (fun p : (Od → SUN N) × SUN N => M_site p.1 x dir) := by
            cases dir with
            | inl i =>
                dsimp only [M_site]
                exact (continuous_const.mul
                  (((continuous_apply _).comp continuous_fst).inv)).mul continuous_const
            | inr i =>
                dsimp only [M_site]
                exact (continuous_const.mul
                  (((continuous_apply _).comp continuous_fst).inv)).mul continuous_const
          exact cg.mul cM)
        (s := (Set.univ : Set (SUN N))) isCompact_univ
      rw [Measure.restrict_univ] at hc
      exact hc
    have hint_od : Integrable (fun vOd : Od → SUN N =>
        ∏ x : Ev, ∫ g : SUN N, F_site vOd x g ∂(sunHaar N)) μOd :=
      hcont_od.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm_lo := integral_mono (integrable_const (1 : ℝ)) hint_od fun vOd => (hprod_bounds vOd).1
    have hm_hi := integral_mono hint_od (integrable_const c_hi) fun vOd => (hprod_bounds vOd).2
    have hc1 : (∫ _vOd : Od → SUN N, (1 : ℝ) ∂μOd) = 1 := by simp [Measure.real, measure_univ]
    have hchi : (∫ _vOd : Od → SUN N, c_hi ∂μOd) = c_hi := by simp [Measure.real, measure_univ]
    exact ⟨hc1 ▸ hm_lo, hchi ▸ hm_hi⟩
  -- Apply `symmetricKernel_partitionDefect_le_of_sandwiched_factor`
  have hK_eq : anisoUnitSliceKernel N s β = fun u₀ u₁ => φ u₀ * E u₀ u₁ * φ u₁ :=
    funext fun u₀ => funext fun u₁ => hK_factor u₀ u₁
  have h21 : anisoTorusDim 2 s = anisoTorusDim (2 * 1) s := rfl
  have h41 : anisoTorusDim 4 s = anisoTorusDim (4 * 1) s := rfl
  have hiter1 : anisoIterSliceKernel N s β 1 = anisoUnitSliceKernel N s β := rfl
  rw [anisoPartitionFunction_congr_dim N h21 β,
    anisoPartitionFunction_congr_dim N h41 β,
    partitionFunction_aniso_even_eq_integral_iterSliceKernel_sq N 1 s β,
    partitionFunction_aniso_four_mul_eq_integral_compose_sq N 1 s β,
    hiter1, hK_eq]
  have hsand := symmetricKernel_partitionDefect_le_of_sandwiched_factor
    (anisoSliceHaar N s) φ hφ_c (fun _ => Real.exp_pos _) E hE_c zero_lt_one
    (fun u₀ u₁ => (hE_bounds u₀ u₁).1) (fun u₀ u₁ => (hE_bounds u₀ u₁).2)
  dsimp only at hsand
  have hlog_chi : 2 * Real.log (c_hi / 1) =
      576 * ((b 0 * b 1 * b 2 : ℕ) : ℝ) * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2 := by
    rw [div_one]
    dsimp only [c_hi]
    rw [Real.log_exp]
    ring
  linarith

/-- **Unconditional Non-Abelian `SU(N)` (`N ≥ 2`) `1 / N²` Weingarten Bound at Coarse Scale `b = 2`**:
`singleTorusPartitionDefect N 2 β ≤ 4608 * exp(6 |β|) * β² / N²` for all `N ≥ 2` and `β ∈ ℝ`. -/
theorem singleTorusPartitionDefect_two_le_weingarten
    {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    singleTorusPartitionDefect N 2 β ≤
      4608 * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2 := by
  let b : Fin 3 → ℕ := fun _ => 2
  have hh : halfTorusDim 2 = anisoTorusDim 2 (evenSpatialSides b) := by
    funext ν; fin_cases ν <;> rfl
  have hi : isoDoubleTorusDim 2 = anisoTorusDim 4 (evenSpatialSides b) := by
    funext ν; fin_cases ν <;> rfl
  unfold singleTorusPartitionDefect
  rw [anisoPartitionFunction_congr_dim N hh β, anisoPartitionFunction_congr_dim N hi β]
  have h := anisoDoublingDefect_two_evenSpatial_le_weingarten hN b β
  have hb8 : ((b 0 * b 1 * b 2 : ℕ) : ℝ) = 8 := by norm_num [b]
  rw [hb8] at h
  linarith

/-- **Unconditional All-Scale Macroscopic Cascade via Non-Abelian `SU(N)` Weingarten Suppression**:
For **any** coupling `β ∈ ℝ` and any `N ≥ 2` satisfying `4608 * exp(6 |β|) * β² ≤ N² / 100`
(spanning arbitrarily large `β` in the `'t Hooft` strong-coupling / large-`N` regime and giving an
explicit `1 / N`-scaled ball for every fixed `N ≥ 2`), every dyadic macroscopic scale `2^{n+1}`
satisfies `singleTorusPartitionDefect N (2 ^ (n + 1)) β ≤ (1 / 88) * (22 / 25) ^ (2 ^ n)`. -/
theorem singleTorusPartitionDefect_pow_two_le_of_weingarten
    {N : ℕ} (hN : 2 ≤ N) (β : ℝ)
    (hβN : 4608 * Real.exp (6 * |β|) * β ^ 2 ≤ (N : ℝ) ^ 2 / 100) :
    ∀ n : ℕ,
      singleTorusPartitionDefect N (2 ^ (n + 1)) β ≤
        (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have ha2 : singleTorusPartitionDefect N (2 * 1) β ≤ 1 / 100 := by
    have hmul1 : (2 : ℕ) * 1 = 2 := rfl
    rw [singleTorusPartitionDefect_congr N hmul1 β]
    calc singleTorusPartitionDefect N 2 β
        ≤ 4608 * Real.exp (6 * |β|) * β ^ 2 / (N : ℝ) ^ 2 :=
            singleTorusPartitionDefect_two_le_weingarten hN β
      _ ≤ ((N : ℝ) ^ 2 / 100) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hβN (le_of_lt hN2_pos)
      _ = 1 / 100 := by rw [div_right_comm, div_self (ne_of_gt hN2_pos)]
  intro n
  have hc := (singleTorusPartitionDefect_pow_two_mul_even_le N 1 β ha2 n).2
  have hpow : 2 ^ n * (2 * 1) = 2 ^ (n + 1) := by rw [pow_succ]
  rwa [singleTorusPartitionDefect_congr N hpow β] at hc


/-! ## Section 3: Boundary-Pin-Free Periodic 2-Step Odd-Slice Fubini–Haar Submersion, Elitzur Antipodal Cancellation, & Fixed-Anchor Coarse Re-Entry Cascade -/

/-- Bilateral multiplication `x ↦ a * x * b` as a Haar-measure-preserving measurable equivalence on
compact `SUN N`. -/
noncomputable def sunBimulMeasurableEquiv {N : ℕ} (a b : SUN N) : SUN N ≃ᵐ SUN N where
  toFun x := a * x * b
  invFun y := a⁻¹ * y * b⁻¹
  left_inv x := by group
  right_inv y := by group
  measurable_toFun := (measurable_const_mul a).mul_const b
  measurable_invFun := (measurable_const_mul a⁻¹).mul_const b⁻¹

theorem measurePreserving_sunBimulMeasurableEquiv {N : ℕ} (a b : SUN N) :
    MeasurePreserving (sunBimulMeasurableEquiv a b) (sunHaar N) (sunHaar N) where
  measurable := (sunBimulMeasurableEquiv a b).measurable
  map_eq := by
    have hcomp : (⇑(sunBimulMeasurableEquiv a b)) =
        (fun y : SUN N => y * b) ∘ (fun x : SUN N => a * x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_mul_const b) (measurable_const_mul a),
      (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self a,
      (instIsMulRightInvariantSUNHaar N).map_mul_right_eq_self b]

/-- 3D spatial gauge action `u_q ↦ g_{q.1} * u_q * g_{q.1 + e_{q.2}}⁻¹` on `AnisoSliceConfig N s`. -/
def anisoGaugeActSlice {N : ℕ} {s : Fin 3 → ℕ}
    (g : AnisoTempConfig N s) (u : AnisoSliceConfig N s) : AnisoSliceConfig N s :=
  fun q => g q.1 * u q * (g (shiftAnisoSite3D q.1 q.2))⁻¹

noncomputable def anisoGaugeActSliceMeasurableEquiv {N : ℕ} {s : Fin 3 → ℕ}
    (g : AnisoTempConfig N s) : AnisoSliceConfig N s ≃ᵐ AnisoSliceConfig N s :=
  MeasurableEquiv.piCongrRight fun q =>
    sunBimulMeasurableEquiv (g q.1) ((g (shiftAnisoSite3D q.1 q.2))⁻¹)

theorem measurePreserving_anisoGaugeActSlice
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (g : AnisoTempConfig N s) :
    MeasurePreserving (anisoGaugeActSliceMeasurableEquiv g)
      (anisoSliceHaar N s) (anisoSliceHaar N s) :=
  MeasureTheory.measurePreserving_pi
    (fun _ : AnisoSite3D s × Fin 3 => sunHaar N)
    (fun _ : AnisoSite3D s × Fin 3 => sunHaar N)
    fun q => measurePreserving_sunBimulMeasurableEquiv (g q.1) ((g (shiftAnisoSite3D q.1 q.2))⁻¹)

theorem anisoMagneticAction_gaugeActSlice
    {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)] (β : ℝ)
    (g : AnisoTempConfig N s) (u : AnisoSliceConfig N s) :
    anisoMagneticAction β (anisoGaugeActSlice g u) = anisoMagneticAction β u := by
  unfold anisoMagneticAction
  refine congrArg (β * ·) (Finset.sum_congr rfl fun P _ => ?_)
  have hconj : anisoMagPlaqHolonomy (anisoGaugeActSlice g u) P =
      g P.1 * anisoMagPlaqHolonomy u P * (g P.1)⁻¹ := by
    unfold anisoMagPlaqHolonomy anisoGaugeActSlice
    have hcomm_shift :
        shiftAnisoSite3D (shiftAnisoSite3D P.1 P.2.1.1) P.2.1.2 =
          shiftAnisoSite3D (shiftAnisoSite3D P.1 P.2.1.2) P.2.1.1 := by
      have hne : P.2.1.1 ≠ P.2.1.2 := ne_of_lt P.2.2
      unfold shiftAnisoSite3D
      rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
      exact Function.update_comm hne _ _ P.1
    rw [hcomm_shift]
    group
  have htr : (g P.1 * anisoMagPlaqHolonomy u P * (g P.1)⁻¹).1.trace =
      (anisoMagPlaqHolonomy u P).1.trace := by
    change ((g P.1).1 * (anisoMagPlaqHolonomy u P).1 * ((g P.1)⁻¹).1).trace = _
    rw [Matrix.trace_mul_cycle]
    have hinv : ((g P.1)⁻¹).1 * (g P.1).1 = 1 := by
      change ((g P.1)⁻¹ * g P.1).1 = 1; rw [inv_mul_cancel]; rfl
    rw [hinv, Matrix.one_mul]
  rw [hconj, htr]

/-- Two-sided electric pinning action on the odd 3D slice `w : AnisoSliceConfig N s` between
`u₀` (`t = 0`) and parallel-transported `u₂_tilde` (`t = 2`). -/
noncomputable def anisoOddSlicePinAction
    {N : ℕ} {s : Fin 3 → ℕ} [∀ i, NeZero (s i)]
    (β : ℝ) (u₀ u₂_tilde w : AnisoSliceConfig N s) : ℝ :=
  β * ∑ q : AnisoSite3D s × Fin 3,
    (2 - (((w q * (u₀ q)⁻¹).1.trace.re) + ((u₂_tilde q * (w q)⁻¹).1.trace.re)) / (N : ℝ))

/-- Partition function of the odd 3D spatial slice `t = 1` pinned between `u₀` and `u₂_tilde`. -/
noncomputable def anisoOddSlicePartition
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)]
    (β : ℝ) (u₀ u₂_tilde : AnisoSliceConfig N s) : ℝ :=
  ∫ w : AnisoSliceConfig N s,
    Real.exp (-(anisoMagneticAction β w + anisoOddSlicePinAction β u₀ u₂_tilde w))
    ∂(anisoSliceHaar N s)

/-- Abstract Fubini helper for `T^{(2)}(u₀, u₂) = ∫ u₁, (∫ v₀, Φ(u₀, v₀, u₁)) * (∫ v₁, Φ(u₁, v₁, u₂))`
avoiding large-product `whnf` unfolding. -/
private lemma integral_compose_two_slab_eq
    {S T : Type*}
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace T] [OpensMeasurableSpace T]
    (μS : Measure S) [IsProbabilityMeasure μS]
    (μT : Measure T) [IsProbabilityMeasure μT]
    (f g : T → S → ℝ)
    (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) :
    (∫ u₁ : S, (∫ v₀ : T, f v₀ u₁ ∂μT) * (∫ v₁ : T, g v₁ u₁ ∂μT) ∂μS) =
      ∫ v₀ : T, ∫ v₁ : T, ∫ u₁ : S, f v₀ u₁ * g v₁ u₁ ∂μS ∂μT ∂μT := by
  let μTT := μT.prod μT
  have hinner : ∀ u₁ : S,
      (∫ v₀ : T, f v₀ u₁ ∂μT) * (∫ v₁ : T, g v₁ u₁ ∂μT) =
        ∫ p : T × T, f p.1 u₁ * g p.2 u₁ ∂μTT := fun u₁ =>
    (MeasureTheory.integral_prod_mul (μ := μT) (ν := μT)
      (fun v₀ => f v₀ u₁) (fun v₁ => g v₁ u₁)).symm
  simp_rw [hinner]
  have hjoint_c : Continuous (fun q : S × (T × T) => f q.2.1 q.1 * g q.2.2 q.1) :=
    (hf.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).mul
      (hg.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  have hint_joint : Integrable (fun q : S × (T × T) => f q.2.1 q.1 * g q.2.2 q.1)
      (μS.prod μTT) :=
    hjoint_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_prod _ hint_joint,
    MeasureTheory.integral_prod_symm _ hint_joint]
  have houter_c : Continuous (fun p : T × T => ∫ u₁ : S, f p.1 u₁ * g p.2 u₁ ∂μS) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μS)
      (f := fun (p : T × T) (u₁ : S) => f p.1 u₁ * g p.2 u₁)
      ((hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      (s := (Set.univ : Set S)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc
  exact MeasureTheory.integral_prod _
    (houter_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **Exact Boundary-Pin-Free Periodic 2-Step Odd-Slice Fubini–Haar Submersion**:
Integrates out the relative temporal gauge `v₀` identically on any 3-torus `AnisoSite3D s`,
expressing `anisoIterSliceKernel N s β 2 u₀ u₂` in terms of coarse 2-step temporal links `V` and
the two-sidedly pinned odd 3D slice `anisoOddSlicePartition`. -/
theorem anisoIterSliceKernel_two_eq_coarseTemp_oddSlicePartition
    (N : ℕ) (s : Fin 3 → ℕ) [∀ i, NeZero (s i)] (β : ℝ)
    (u₀ u₂ : AnisoSliceConfig N s) :
    anisoIterSliceKernel N s β 2 u₀ u₂ =
      Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₀ +
          (1 / 2 : ℝ) * anisoMagneticAction β u₂)) *
        ∫ V : AnisoTempConfig N s,
          anisoOddSlicePartition N s β u₀ (anisoGaugeActSlice V u₂)
        ∂(anisoTempHaar N s) := by
  have h2 : anisoIterSliceKernel N s β 2 u₀ u₂ =
      kernelCompose (anisoSliceHaar N s)
        (anisoUnitSliceKernel N s β) (anisoUnitSliceKernel N s β) u₀ u₂ := rfl
  rw [h2]
  unfold kernelCompose anisoUnitSliceKernel
  have hf_c : Continuous (Function.uncurry fun (v₀ : AnisoTempConfig N s)
      (u₁ : AnisoSliceConfig N s) => anisoSlabWeight β u₀ v₀ u₁) := by
    have hc_arg : Continuous (fun p : AnisoTempConfig N s × AnisoSliceConfig N s =>
        ((u₀, p.2), p.1)) := (continuous_const.prodMk continuous_snd).prodMk continuous_fst
    exact ((continuous_anisoSlabWeight (N := N) (s := s) β).comp hc_arg).congr fun ⟨_, _⟩ => rfl
  have hg_c : Continuous (Function.uncurry fun (v₁ : AnisoTempConfig N s)
      (u₁ : AnisoSliceConfig N s) => anisoSlabWeight β u₁ v₁ u₂) := by
    have hc_arg : Continuous (fun p : AnisoTempConfig N s × AnisoSliceConfig N s =>
        ((p.2, u₂), p.1)) := (continuous_snd.prodMk continuous_const).prodMk continuous_fst
    exact ((continuous_anisoSlabWeight (N := N) (s := s) β).comp hc_arg).congr fun ⟨_, _⟩ => rfl
  rw [integral_compose_two_slab_eq (anisoSliceHaar N s) (anisoTempHaar N s)
    (fun v₀ u₁ => anisoSlabWeight β u₀ v₀ u₁) (fun v₁ u₁ => anisoSlabWeight β u₁ v₁ u₂)
    hf_c hg_c]
  -- For fixed `v₀`, change variables `v₁ = v₀⁻¹ * V` and `u₁ = anisoGaugeActSlice v₀⁻¹ w`
  have hv₀_indep : ∀ v₀ : AnisoTempConfig N s,
      (∫ v₁ : AnisoTempConfig N s, ∫ u₁ : AnisoSliceConfig N s,
        anisoSlabWeight β u₀ v₀ u₁ * anisoSlabWeight β u₁ v₁ u₂
        ∂(anisoSliceHaar N s) ∂(anisoTempHaar N s)) =
      Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₀ +
          (1 / 2 : ℝ) * anisoMagneticAction β u₂)) *
        ∫ V : AnisoTempConfig N s,
          anisoOddSlicePartition N s β u₀ (anisoGaugeActSlice V u₂)
        ∂(anisoTempHaar N s) := by
    intro v₀
    let v₀_inv : AnisoTempConfig N s := fun x => (v₀ x)⁻¹
    let shearV : AnisoTempConfig N s ≃ᵐ AnisoTempConfig N s :=
      MeasurableEquiv.piCongrRight fun x => sunBimulMeasurableEquiv (v₀_inv x) 1
    have hmpV : MeasurePreserving shearV (anisoTempHaar N s) (anisoTempHaar N s) :=
      MeasureTheory.measurePreserving_pi
        (fun _ : AnisoSite3D s => sunHaar N) (fun _ : AnisoSite3D s => sunHaar N)
        fun x => measurePreserving_sunBimulMeasurableEquiv (v₀_inv x) 1
    rw [← hmpV.integral_comp' (fun v₁ : AnisoTempConfig N s =>
      ∫ u₁ : AnisoSliceConfig N s,
        anisoSlabWeight β u₀ v₀ u₁ * anisoSlabWeight β u₁ v₁ u₂ ∂(anisoSliceHaar N s))]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    have hmpW := measurePreserving_anisoGaugeActSlice N s v₀_inv
    unfold anisoOddSlicePartition
    rw [← hmpW.integral_comp' (fun u₁ : AnisoSliceConfig N s =>
      anisoSlabWeight β u₀ v₀ u₁ * anisoSlabWeight β u₁ (shearV V) u₂),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    let u₁ := anisoGaugeActSlice v₀_inv w
    change anisoSlabWeight β u₀ v₀ u₁ * anisoSlabWeight β u₁ (shearV V) u₂ =
      Real.exp (-((1 / 2 : ℝ) * anisoMagneticAction β u₀ +
        (1 / 2 : ℝ) * anisoMagneticAction β u₂)) *
      Real.exp (-(anisoMagneticAction β w +
        anisoOddSlicePinAction β u₀ (anisoGaugeActSlice V u₂) w))
    unfold anisoSlabWeight
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hmag_u₁ : anisoMagneticAction β u₁ = anisoMagneticAction β w :=
      anisoMagneticAction_gaugeActSlice β v₀_inv w
    have helec_sum : anisoElectricAction β u₀ v₀ u₁ +
        anisoElectricAction β u₁ (shearV V) u₂ =
        anisoOddSlicePinAction β u₀ (anisoGaugeActSlice V u₂) w := by
      unfold anisoElectricAction anisoOddSlicePinAction
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (β * ·) (Finset.sum_congr rfl fun q _ => ?_)
      have hhol0 : anisoElecPlaqHolonomy u₀ v₀ u₁ q = w q * (u₀ q)⁻¹ := by
        unfold anisoElecPlaqHolonomy
        dsimp only [u₁, anisoGaugeActSlice, v₀_inv]
        group
      have hhol1 : v₀ q.1 * anisoElecPlaqHolonomy u₁ (shearV V) u₂ q * (v₀ q.1)⁻¹ =
          (anisoGaugeActSlice V u₂ q) * (w q)⁻¹ := by
        unfold anisoElecPlaqHolonomy anisoGaugeActSlice
        dsimp only [u₁, shearV, sunBimulMeasurableEquiv, v₀_inv]
        change v₀ q.1 * (((v₀ q.1)⁻¹ * V q.1 * 1) * u₂ q *
          (((v₀ (shiftAnisoSite3D q.1 q.2))⁻¹ * V (shiftAnisoSite3D q.1 q.2) * 1))⁻¹ *
          ((v₀ q.1)⁻¹ * w q * ((v₀ (shiftAnisoSite3D q.1 q.2))⁻¹)⁻¹)⁻¹) * (v₀ q.1)⁻¹ =
          (V q.1 * u₂ q * (V (shiftAnisoSite3D q.1 q.2))⁻¹) * (w q)⁻¹
        group
      have htr1 : (anisoElecPlaqHolonomy u₁ (shearV V) u₂ q).1.trace =
          ((anisoGaugeActSlice V u₂ q) * (w q)⁻¹).1.trace := by
        have hcyc : (v₀ q.1 * anisoElecPlaqHolonomy u₁ (shearV V) u₂ q * (v₀ q.1)⁻¹).1.trace =
            (anisoElecPlaqHolonomy u₁ (shearV V) u₂ q).1.trace := by
          change ((v₀ q.1).1 * (anisoElecPlaqHolonomy u₁ (shearV V) u₂ q).1 *
            ((v₀ q.1)⁻¹).1).trace = _
          rw [Matrix.trace_mul_cycle]
          have hinv : ((v₀ q.1)⁻¹).1 * (v₀ q.1).1 = 1 := by
            change ((v₀ q.1)⁻¹ * v₀ q.1).1 = 1; rw [inv_mul_cancel]; rfl
          rw [hinv, Matrix.one_mul]
        rw [← hcyc, hhol1]
      rw [hhol0, htr1]
      ring
    rw [hmag_u₁, ← helec_sum]
    ring
  simp_rw [hv₀_indep]
  rw [integral_const]
  have huniv : (anisoTempHaar N s).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [huniv, one_smul]

/-- **Exact Elitzur Antipodal Cut-Locus Cancellation on Periodic 4-Tori**:
Whenever a coarse `2 × 1` electric holonomy hits the antipodal cut locus `(u₂_tilde q).1 = -(u₀ q).1`,
the two electric pinning traces on the odd-slice link `w` cancel identically (`= 0`) for **all**
`w : SUN N`, eliminating `#102`'s block-spin Griffiths–Pearce singularity. -/
theorem anisoOddSlicePinTerm_antipodal_cancel
    {N : ℕ} (u₀_q u₂_q w_q : SUN N) (hantip : u₂_q.1 = -u₀_q.1) :
    ((w_q * u₀_q⁻¹).1.trace.re) + ((u₂_q * w_q⁻¹).1.trace.re) = 0 := by
  have hinv : ((w_q * u₀_q⁻¹)⁻¹).1 = u₀_q.1 * (w_q⁻¹).1 := by
    rw [_root_.mul_inv_rev, inv_inv]; rfl
  have htr_inv : ((w_q * u₀_q⁻¹)⁻¹).1.trace.re = (w_q * u₀_q⁻¹).1.trace.re := by
    rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have hneg : (u₂_q * w_q⁻¹).1.trace.re = -(u₀_q.1 * (w_q⁻¹).1).trace.re := by
    change (u₂_q.1 * (w_q⁻¹).1).trace.re = _
    rw [hantip, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  rw [hneg, ← hinv, htr_inv, add_neg_cancel]

/-- **Exact Bulk-Free-Energy Cancellation Across `k`-Step 4-Axis Periodic Coarsening**:
If `k`-step periodic coarsening `(2^k • L_coarse) → L_coarse` matches a coarse Wilson effective
coupling `β_eff` up to a common bulk free-energy density `f_bulk` per coarse site plus per-site
remainder `ε_RG` on `halfTorusDim b₀` (`8 b₀⁴` coarse sites) and `isoDoubleTorusDim b₀`
(`16 b₀⁴` coarse sites), then `f_bulk` cancels identically (`8 b₀⁴ - (1 / 2)(16 b₀⁴) = 0`) and
`singleTorusPartitionDefect N (2 ^ k * b₀) β ≤ singleTorusPartitionDefect N b₀ β_eff + 16 * b₀⁴ * ε_RG`. -/
theorem singleTorusPartitionDefect_le_of_coarseEffectiveAction_approx
    (N b₀ : ℕ) [NeZero b₀] (k : ℕ) (β β_eff f_bulk ε_RG : ℝ)
    (hhalf : |Real.log (partitionFunction N (halfTorusDim (2 ^ k * b₀)) β) -
        (8 * (b₀ : ℝ) ^ 4 * f_bulk + Real.log (partitionFunction N (halfTorusDim b₀) β_eff))| ≤
      8 * (b₀ : ℝ) ^ 4 * ε_RG)
    (hiso : |Real.log (partitionFunction N (isoDoubleTorusDim (2 ^ k * b₀)) β) -
        (16 * (b₀ : ℝ) ^ 4 * f_bulk + Real.log (partitionFunction N (isoDoubleTorusDim b₀) β_eff))| ≤
      16 * (b₀ : ℝ) ^ 4 * ε_RG) :
    singleTorusPartitionDefect N (2 ^ k * b₀) β ≤
      singleTorusPartitionDefect N b₀ β_eff + 16 * (b₀ : ℝ) ^ 4 * ε_RG := by
  have hh_ub := (abs_le.mp hhalf).2
  have hi_lb := (abs_le.mp hiso).1
  unfold singleTorusPartitionDefect
  linarith

/-- **Full UV-to-Macroscopic Scale-Bridging Cascade from Fixed-Anchor Coarse Re-Entry**:
Whenever `k`-step periodic coarsening from bare coupling `β` at physical scale `2^k * (2 m₀)` to
fixed coarse anchor `2 m₀` (`m₀ ≥ 1`) enters the `1 / 100` basin
`singleTorusPartitionDefect N (2 * m₀) β_eff + 256 * (m₀ : ℝ) ^ 4 * ε_RG ≤ 1 / 100` (with
`f_bulk` cancelling identically regardless of UV divergence), **every** macroscopic dyadic scale
`2 ^ (n + k) * (2 * m₀)` satisfies
`singleTorusPartitionDefect N (2 ^ (n + k) * (2 * m₀)) β ≤ (1 / 88) * (22 / 25) ^ (2 ^ n)`. -/
theorem singleTorusPartitionDefect_macroscopic_cascade_of_coarseEffectiveAction
    (N m₀ : ℕ) [NeZero m₀] (k : ℕ) (β β_eff f_bulk ε_RG : ℝ)
    (hhalf : |Real.log (partitionFunction N (halfTorusDim (2 ^ k * (2 * m₀))) β) -
        (8 * ((2 * m₀ : ℕ) : ℝ) ^ 4 * f_bulk +
          Real.log (partitionFunction N (halfTorusDim (2 * m₀)) β_eff))| ≤
      8 * ((2 * m₀ : ℕ) : ℝ) ^ 4 * ε_RG)
    (hiso : |Real.log (partitionFunction N (isoDoubleTorusDim (2 ^ k * (2 * m₀))) β) -
        (16 * ((2 * m₀ : ℕ) : ℝ) ^ 4 * f_bulk +
          Real.log (partitionFunction N (isoDoubleTorusDim (2 * m₀)) β_eff))| ≤
      16 * ((2 * m₀ : ℕ) : ℝ) ^ 4 * ε_RG)
    (hreentry : singleTorusPartitionDefect N (2 * m₀) β_eff +
        256 * (m₀ : ℝ) ^ 4 * ε_RG ≤ 1 / 100) :
    ∀ n : ℕ,
      singleTorusPartitionDefect N (2 ^ (n + k) * (2 * m₀)) β ≤
        (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) := by
  have hentry := singleTorusPartitionDefect_le_of_coarseEffectiveAction_approx N (2 * m₀) k
    β β_eff f_bulk ε_RG hhalf hiso
  have h256 : 16 * ((2 * m₀ : ℕ) : ℝ) ^ 4 * ε_RG = 256 * (m₀ : ℝ) ^ 4 * ε_RG := by
    push_cast; ring
  rw [h256] at hentry
  let mk : ℕ := 2 ^ k * m₀
  have h2mk : 2 ^ k * (2 * m₀) = 2 * mk := by dsimp [mk]; ring
  have ha_mk : singleTorusPartitionDefect N (2 * mk) β ≤ 1 / 100 := by
    rw [← singleTorusPartitionDefect_congr N h2mk β]
    linarith
  intro n
  have hc := (singleTorusPartitionDefect_pow_two_mul_even_le N mk β ha_mk n).2
  have hpow : 2 ^ n * (2 * mk) = 2 ^ (n + k) * (2 * m₀) := by
    dsimp [mk]; rw [pow_add]; ring
  rwa [singleTorusPartitionDefect_congr N hpow β] at hc

end TruthMines.YangMills4DMassGap
