module

public import TruthMines.YangMills4DMassGap.SingleTorusClockShiftToronAndAbelianObstruction
public import TruthMines.YangMills4DMassGap.SingleTorusExteriorSquareAndQuadraticDoubling

/-!
# `'t Hooft` `ℤ_N³` Electric-Flux Character Semigroup, Any-Floor Sector-I Super-Exponential Contraction, and Periodic-to-Open-Cap Variational Deflation

Unconditional machine-checked foundations advancing the boundary-pin-free single-torus partition
defect route `a_N(b; β) = log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N([2b]⁴; β) ≤ 0.01`:

1. **`ℤ_N³` Character Orthogonality & `'t Hooft` Electric-Flux Semigroup Decomposition**:
   - Decomposes the 4D half-torus transfer kernel `halfTorusSliceKernel N b m β` into its `N³`
     mutually orthogonal `'t Hooft` electric-flux character components `(A^{(e)}_m, B^{(e)}_m)`
     (`e ∈ (Fin 3 → ZMod N)`), proves reflection positivity of every electric-flux partition
     function `0 ≤ electricFluxPartitionFunction N b m β e = ∫∫ ((A^{(e)}_m)² + (B^{(e)}_m)²)`
     with exact resolution `∑_e Z^{(e)}_N(2m) = Z_N(2m)` and `Z^{(0)}_N = zeroFluxPartitionFunction`,
     and proves independent sector-by-sector doubling contraction
     `Z^{(e)}_N(4m) ≤ (Z^{(e)}_N(2m))²` for every `e ∈ ℤ_N³`.
2. **Exact Cosine Vortex-Gap Identity & Any-`α > 0` Arbitrary-Depth Sector-I Contraction**:
   - Proves that for every nonzero electric-flux sector `e ≠ 0`,
     `Z^{(0)}_N(2m) - Z^{(e)}_N(2m) = N⁻³ ∑_z (1 - Re(ω_N^{-⟨e, z⟩})) Z_N^{twist = z}(2m)`.
   - Consequently, **any** uniform `'t Hooft` twist floor `α * Z_N(2 m₀) ≤ Z_N^{twist = z}(2 m₀)`
     (`α ∈ [0, 1]`, e.g. `α = 27/100` matching `L = 4, β = 2.35` 4D `SU(2)` where `Z_tw/Z ≈ 0.278`,
     or `α = 1/10`) forces `0 ≤ Z^{(e)}_N(2 m₀) ≤ (1 - α) Z^{(0)}_N(2 m₀)` across all `N³ - 1`
     nonzero electric sectors simultaneously, yielding the arbitrary-depth super-exponential cascade
     `centerFluxRelativeExcess N b (2^r * m₀) β ≤ (N³ - 1) ((1 - α) exp(d₀ + 2 d₀²))^(2^r)`
     under `d₀ = zeroFluxTemporalDefect N b m₀ β ≤ 1 / 5`.
3. **Periodic-to-Open-Cap Variational Deflation Theorem**:
   - Bounds the periodic-torus zero-flux defect `zeroFluxTemporalDefect N b m β` directly by the
     splitting ratio against an **open-time** cylinder of length `2m + 2q` (`q ≥ 1`) with free
     temporal endpoints (`b₁([-q, 2m + q]) = 0`, zero periodic temporal wrap in the denominator):
     `d^{(0)}_{N, b}(2m; β) ≤ (1 / 2) log(Z^{(0)}_N(2m) * ⟨ξ, K_{red, 2q} ξ⟩ / ⟨ξ, K_{red, 2m + 2q} ξ⟩)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: `ℤ_N³` Character Orthogonality & `'t Hooft` Vortex Free-Energy Non-Negativity -/

/-- Non-negative `'t Hooft` magnetic center-vortex free energy
`F_vortex(z) = -log(Z_N^{twist = z}(2m, (2b)³; β) / Z_N(2m, (2b)³; β)) ≥ 0`. -/
noncomputable def vortexFreeEnergy
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (z : Fin 3 → ZMod N) : ℝ :=
  -Real.log (twistedKChordTwoPartitionFunction N b m β z /
    partitionFunction N (kChordTorusDim 2 m b) β)

theorem vortexFreeEnergy_nonneg
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (z : Fin 3 → ZMod N) :
    0 ≤ vortexFreeEnergy N b m β z := by
  unfold vortexFreeEnergy
  have htw_pos := twistedKChordTwoPartitionFunction_pos N b m β z
  have hZ_pos := partitionFunction_pos N (kChordTorusDim 2 m b) β
  have hle := twistedKChordTwoPartitionFunction_le_untwisted N b m β z
  have hdiv_le : twistedKChordTwoPartitionFunction N b m β z /
      partitionFunction N (kChordTorusDim 2 m b) β ≤ 1 :=
    (div_le_one hZ_pos).mpr hle
  have hlog_le : Real.log (twistedKChordTwoPartitionFunction N b m β z /
      partitionFunction N (kChordTorusDim 2 m b) β) ≤ 0 :=
    Real.log_nonpos (le_of_lt (div_pos htw_pos hZ_pos)) hdiv_le
  linarith

private lemma integral_spatialCenterTwist_comp
    {N b : ℕ} [NeZero N] [NeZero b] (z : Fin 3 → ZMod N)
    (f : SpatialSlice3DConfig N b → ℝ) :
    (∫ u : SpatialSlice3DConfig N b, f (spatialCenterTwist z u) ∂(slice3DHaar N b)) =
      ∫ u : SpatialSlice3DConfig N b, f u ∂(slice3DHaar N b) := by
  have hmp : MeasurePreserving (spatialCenterTwistMeasurableEquiv (N := N) (b := b) z)
      (slice3DHaar N b) (slice3DHaar N b) := by
    have hm := measurePreserving_spatialCenterTwist (N := N) (b := b) z
    have heq : (spatialCenterTwist (N := N) (b := b) z) =
        ⇑(spatialCenterTwistMeasurableEquiv z) :=
      funext fun u => (spatialCenterTwistMeasurableEquiv_apply z u).symm
    rwa [heq] at hm
  simpa only [spatialCenterTwistMeasurableEquiv_apply] using hmp.integral_comp' f

/-- Reflection invariance `Z_N^{twist = -z}(2m, (2b)³; β) = Z_N^{twist = z}(2m, (2b)³; β)`. -/
theorem twistedKChordTwoPartitionFunction_neg
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (z : Fin 3 → ZMod N) :
    twistedKChordTwoPartitionFunction N b m β (-z) =
      twistedKChordTwoPartitionFunction N b m β z := by
  unfold twistedKChordTwoPartitionFunction
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  dsimp only
  rw [← integral_spatialCenterTwist_comp z
    (fun u₁ => halfTorusSliceKernel N b m β u₀ u₁ *
      halfTorusSliceKernel N b m β u₀ (spatialCenterTwist (-z) u₁))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ => ?_)
  dsimp only
  rw [← spatialCenterTwist_add, neg_add_cancel, spatialCenterTwist_zero, mul_comm]

/-- Standard `ℤ_N³` pairing `⟨e, z⟩ = ∑_{i : Fin 3} e_i z_i ∈ ZMod N`. -/
def centerDot {N : ℕ} (e z : Fin 3 → ZMod N) : ZMod N :=
  ∑ i : Fin 3, e i * z i

@[simp] theorem centerDot_zero_left {N : ℕ} (z : Fin 3 → ZMod N) :
    centerDot (0 : Fin 3 → ZMod N) z = 0 := by
  simp [centerDot]

@[simp] theorem centerDot_zero_right {N : ℕ} (e : Fin 3 → ZMod N) :
    centerDot e (0 : Fin 3 → ZMod N) = 0 := by
  simp [centerDot]

theorem centerDot_add_right {N : ℕ} (e z₁ z₂ : Fin 3 → ZMod N) :
    centerDot e (z₁ + z₂) = centerDot e z₁ + centerDot e z₂ := by
  unfold centerDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

theorem centerDot_neg_right {N : ℕ} (e z : Fin 3 → ZMod N) :
    centerDot e (-z) = -centerDot e z := by
  unfold centerDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem star_centerScalar (N : ℕ) [NeZero N] (k : ZMod N) :
    star (centerScalar N k) = centerScalar N (-k) := by
  have h1 := centerScalar_conj_mul N k
  have h2 := centerScalar_add N (-k) k
  rw [neg_add_cancel, centerScalar_zero] at h2
  have hne : centerScalar N k ≠ 0 := by
    intro h0
    have hn := norm_centerScalar N k
    rw [h0, norm_zero] at hn
    norm_num at hn
  apply mul_right_cancel₀ hne
  rw [h1]
  exact h2

theorem centerScalar_neg_re (N : ℕ) [NeZero N] (k : ZMod N) :
    (centerScalar N (-k)).re = (centerScalar N k).re := by
  rw [← star_centerScalar]; rfl

theorem centerScalar_neg_im (N : ℕ) [NeZero N] (k : ZMod N) :
    (centerScalar N (-k)).im = -(centerScalar N k).im := by
  rw [← star_centerScalar]; rfl

/-- 1D character orthogonality on `ZMod N`:
`∑ k : ZMod N, ω_N^{c * k} = if c = 0 then N else 0`. -/
theorem sum_centerScalar_mul_eq (N : ℕ) [NeZero N] (c : ZMod N) :
    (∑ k : ZMod N, centerScalar N (c * k)) = if c = 0 then (N : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [centerScalar_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    set S : ℂ := ∑ k : ZMod N, centerScalar N (c * k)
    have hshift : centerScalar N c * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hpt : ∀ k : ZMod N,
          centerScalar N c * centerScalar N (c * k) = centerScalar N (c * (k + 1)) := by
        intro k
        rw [← centerScalar_add]
        congr 1; ring
      simp_rw [hpt]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun k => centerScalar N (c * k))
    have hsub : (centerScalar N c - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (centerScalar_ne_one_of_ne_zero hc))

/-- 3D character orthogonality on `(Fin 3 → ZMod N)`:
`∑ z : (Fin 3 → ZMod N), ω_N^{⟨e, z⟩} = if e = 0 then N³ else 0`. -/
theorem sum_centerScalar_centerDot_eq (N : ℕ) [NeZero N] (e : Fin 3 → ZMod N) :
    (∑ z : (Fin 3 → ZMod N), centerScalar N (centerDot e z)) =
      if e = 0 then (N : ℂ) ^ 3 else 0 := by
  have hprod : (∑ z : (Fin 3 → ZMod N), centerScalar N (centerDot e z)) =
      ∏ i : Fin 3, (∑ k : ZMod N, centerScalar N (e i * k)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold centerDot
    rw [Fin.sum_univ_three, Fin.prod_univ_three, centerScalar_add, centerScalar_add]
  rw [hprod]
  by_cases he : e = 0
  · subst he
    simp [centerScalar_zero, ZMod.card, pow_three]
  · simp only [he, ↓reduceIte]
    have hex : ∃ i : Fin 3, e i ≠ 0 := by
      by_contra h
      apply he
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_centerScalar_mul_eq N (e i₀)]
    simp [hi₀]

theorem sum_re_centerScalar_centerDot_eq (N : ℕ) [NeZero N] (e : Fin 3 → ZMod N) :
    (∑ z : (Fin 3 → ZMod N), (centerScalar N (centerDot e z)).re) =
      if e = 0 then (N : ℝ) ^ 3 else 0 := by
  by_cases he : e = 0
  · subst he
    have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
      rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
    have h1 : ∀ z : (Fin 3 → ZMod N), (centerScalar N (centerDot 0 z)).re = 1 := by
      intro z; rw [centerDot_zero_left, centerScalar_zero]; rfl
    simp_rw [h1]
    simp only [ ↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  · have h := congrArg Complex.re (sum_centerScalar_centerDot_eq N e)
    have hlhs : (∑ z : (Fin 3 → ZMod N), centerScalar N (centerDot e z)).re =
        ∑ z : (Fin 3 → ZMod N), (centerScalar N (centerDot e z)).re :=
      map_sum Complex.reAddGroupHom _ _
    rw [hlhs] at h
    simp only [he, ↓reduceIte, Complex.zero_re] at h ⊢
    exact h

theorem sum_one_sub_re_centerScalar_centerDot_eq
    (N : ℕ) [NeZero N] {e : Fin 3 → ZMod N} (he : e ≠ 0) :
    (∑ z : (Fin 3 → ZMod N), (1 - (centerScalar N (centerDot e z)).re)) = (N : ℝ) ^ 3 := by
  rw [Finset.sum_sub_distrib, sum_re_centerScalar_centerDot_eq N e]
  simp only [he, ↓reduceIte, sub_zero]
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]

/-! ## Section 2: `'t Hooft` Electric-Flux Character Semigroup `(A^{(e)}_m, B^{(e)}_m)`, Reflection Positivity `Z^{(e)}_N ≥ 0`, Cosine Vortex-Gap Identity, & Any-`α` Super-Exponential Cascade -/

/-- Abstract real Hermitian-pair kernel Cauchy–Schwarz inequality:
for continuous real kernels `A, B : Ω → Ω → ℝ` on a compact space `(Ω, μ)` with `A` symmetric
(`A x y = A y x`) and `B` skew-symmetric (`B x y = -B y x`), representing the complex Hermitian
kernel `K = A + i B`, the squared composition `K₂ = (A ⋆ A - B ⋆ B) + i (A ⋆ B + B ⋆ A)` satisfies
`∫∫ (A₂² + B₂²) ∂μ ∂μ ≤ (∫∫ (A² + B²) ∂μ ∂μ)²`. -/
theorem hermitianPairKernel_normSq_compose_le
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B : Ω → Ω → ℝ)
    (hA_c : Continuous (Function.uncurry A))
    (hB_c : Continuous (Function.uncurry B))
    (hA_symm : ∀ x y, A x y = A y x)
    (hB_skew : ∀ x y, B x y = -B y x) :
    (∫ x : Ω, ∫ z : Ω,
      ((kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2) ∂μ ∂μ) ≤
      (∫ x : Ω, ∫ y : Ω, ((A x y) ^ 2 + (B x y) ^ 2) ∂μ ∂μ) ^ 2 := by
  let N_row : Ω → ℝ := fun x => ∫ y : Ω, ((A x y) ^ 2 + (B x y) ^ 2) ∂μ
  have hN_c : Continuous N_row := by
    have hunc : Continuous (Function.uncurry (fun x y : Ω => (A x y) ^ 2 + (B x y) ^ 2)) :=
      ((hA_c.pow 2).add (hB_c.pow 2)).congr fun ⟨_, _⟩ => rfl
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y : Ω => (A x y) ^ 2 + (B x y) ^ 2) hunc (s := (Set.univ : Set Ω)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc
  have hpt_le : ∀ x z : Ω,
      (kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2 ≤
      N_row x * N_row z := by
    intro x z
    set I₁ : ℝ := kernelCompose μ A A x z - kernelCompose μ B B x z
    set I₂ : ℝ := kernelCompose μ A B x z + kernelCompose μ B A x z
    by_cases hI0 : I₁ ^ 2 + I₂ ^ 2 = 0
    · rw [hI0]
      exact mul_nonneg
        (integral_nonneg fun y => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (integral_nonneg fun y => add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hI_pos : 0 < I₁ ^ 2 + I₂ ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hI0)
      have hc_lA : Continuous (fun y : Ω => A x y) :=
        (hA_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
      have hc_rA : Continuous (fun y : Ω => A y z) :=
        (hA_c.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl
      have hc_lB : Continuous (fun y : Ω => B x y) :=
        (hB_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
      have hc_rB : Continuous (fun y : Ω => B y z) :=
        (hB_c.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl
      have hint : ∀ {g : Ω → ℝ}, Continuous g → Integrable g μ := fun hg =>
        hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      let φ : Ω → ℝ := fun y =>
        I₁ * (A x y * A y z - B x y * B y z) + I₂ * (A x y * B y z + B x y * A y z)
      have hφ_c : Continuous φ :=
        (continuous_const.mul ((hc_lA.mul hc_rA).sub (hc_lB.mul hc_rB))).add
          (continuous_const.mul ((hc_lA.mul hc_rB).add (hc_lB.mul hc_rA)))
      have hφ_int_eq : (∫ y : Ω, φ y ∂μ) = I₁ ^ 2 + I₂ ^ 2 := by
        dsimp only [φ]
        rw [integral_add
            (f := fun y => I₁ * (A x y * A y z - B x y * B y z))
            (g := fun y => I₂ * (A x y * B y z + B x y * A y z))
            (hint (continuous_const.mul ((hc_lA.mul hc_rA).sub (hc_lB.mul hc_rB))))
            (hint (continuous_const.mul ((hc_lA.mul hc_rB).add (hc_lB.mul hc_rA)))),
          integral_const_mul, integral_const_mul,
          integral_sub (f := fun y => A x y * A y z) (g := fun y => B x y * B y z)
            (hint (hc_lA.mul hc_rA)) (hint (hc_lB.mul hc_rB)),
          integral_add (f := fun y => A x y * B y z) (g := fun y => B x y * A y z)
            (hint (hc_lA.mul hc_rB)) (hint (hc_lB.mul hc_rA))]
        change I₁ * I₁ + I₂ * I₂ = I₁ ^ 2 + I₂ ^ 2
        ring
      let f₁ : Ω → ℝ := fun y => Real.sqrt ((A x y) ^ 2 + (B x y) ^ 2)
      let f₂ : Ω → ℝ := fun y => Real.sqrt ((A y z) ^ 2 + (B y z) ^ 2)
      have hf₁_c : Continuous f₁ := Real.continuous_sqrt.comp ((hc_lA.pow 2).add (hc_lB.pow 2))
      have hf₂_c : Continuous f₂ := Real.continuous_sqrt.comp ((hc_rA.pow 2).add (hc_rB.pow 2))
      have hbf : ∀ y : Ω, φ y ≤ Real.sqrt (I₁ ^ 2 + I₂ ^ 2) * (f₁ y * f₂ y) := by
        intro y
        have hsq_id : (φ y) ^ 2 ≤
            (I₁ ^ 2 + I₂ ^ 2) * ((A x y) ^ 2 + (B x y) ^ 2) * ((A y z) ^ 2 + (B y z) ^ 2) := by
          dsimp only [φ]
          nlinarith [sq_nonneg (I₂ * (A x y * A y z - B x y * B y z) -
            I₁ * (A x y * B y z + B x y * A y z))]
        have hrhs_eq : Real.sqrt (I₁ ^ 2 + I₂ ^ 2) * (f₁ y * f₂ y) =
            Real.sqrt ((I₁ ^ 2 + I₂ ^ 2) * ((A x y) ^ 2 + (B x y) ^ 2) *
              ((A y z) ^ 2 + (B y z) ^ 2)) := by
          dsimp only [f₁, f₂]
          rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)),
            ← Real.sqrt_mul (le_of_lt hI_pos), mul_assoc]
        rw [hrhs_eq]
        exact le_trans (le_abs_self (φ y)) (by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq_id)
      have hint_le : (∫ y : Ω, φ y ∂μ) ≤
          ∫ y : Ω, Real.sqrt (I₁ ^ 2 + I₂ ^ 2) * (f₁ y * f₂ y) ∂μ :=
        integral_mono (hint hφ_c) (hint (continuous_const.mul (hf₁_c.mul hf₂_c))) hbf
      rw [hφ_int_eq, integral_const_mul] at hint_le
      have hsq_le : (I₁ ^ 2 + I₂ ^ 2) ^ 2 ≤
          (I₁ ^ 2 + I₂ ^ 2) * (∫ y : Ω, f₁ y * f₂ y ∂μ) ^ 2 := by
        have hmul := mul_self_le_mul_self (le_of_lt hI_pos) hint_le
        calc (I₁ ^ 2 + I₂ ^ 2) ^ 2
            = (I₁ ^ 2 + I₂ ^ 2) * (I₁ ^ 2 + I₂ ^ 2) := sq _
          _ ≤ (Real.sqrt (I₁ ^ 2 + I₂ ^ 2) * ∫ y : Ω, f₁ y * f₂ y ∂μ) *
                (Real.sqrt (I₁ ^ 2 + I₂ ^ 2) * ∫ y : Ω, f₁ y * f₂ y ∂μ) := hmul
          _ = (Real.sqrt (I₁ ^ 2 + I₂ ^ 2)) ^ 2 * (∫ y : Ω, f₁ y * f₂ y ∂μ) ^ 2 := by ring
          _ = (I₁ ^ 2 + I₂ ^ 2) * (∫ y : Ω, f₁ y * f₂ y ∂μ) ^ 2 := by
                rw [Real.sq_sqrt (le_of_lt hI_pos)]
      have hcs := sq_integral_mul_le_integral_sq_mul μ hf₁_c hf₂_c
      have hf₁_sq : (∫ y : Ω, (f₁ y) ^ 2 ∂μ) = N_row x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only [f₁]
        exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hf₂_sq : (∫ y : Ω, (f₂ y) ^ 2 ∂μ) = N_row z := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only [f₂]
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
          hA_symm y z, hB_skew y z, neg_sq]
      rw [hf₁_sq, hf₂_sq] at hcs
      have hcomb : (I₁ ^ 2 + I₂ ^ 2) ^ 2 ≤ (I₁ ^ 2 + I₂ ^ 2) * (N_row x * N_row z) :=
        le_trans hsq_le (mul_le_mul_of_nonneg_left hcs (le_of_lt hI_pos))
      nlinarith
  have hAA_c := continuous_kernelCompose μ hA_c hA_c
  have hBB_c := continuous_kernelCompose μ hB_c hB_c
  have hAB_c := continuous_kernelCompose μ hA_c hB_c
  have hBA_c := continuous_kernelCompose μ hB_c hA_c
  have hLHS_unc : Continuous (Function.uncurry (fun x z : Ω =>
      (kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2)) :=
    (((hAA_c.sub hBB_c).pow 2).add ((hAB_c.add hBA_c).pow 2)).congr fun ⟨_, _⟩ => rfl
  have hinner : ∀ x : Ω,
      (∫ z : Ω, ((kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2) ∂μ) ≤
        N_row x * ∫ z : Ω, N_row z ∂μ := by
    intro x
    have hc_x : Continuous (fun z : Ω =>
        (kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
          (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2) :=
      (hLHS_unc.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
    have h1 : (∫ z : Ω, ((kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2) ∂μ) ≤
        ∫ z : Ω, N_row x * N_row z ∂μ :=
      integral_mono
        (hc_x.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hN_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun z => hpt_le x z)
    rwa [integral_const_mul] at h1
  have hLHS_row_c : Continuous (fun x : Ω =>
      ∫ z : Ω, ((kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2) ∂μ) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x z : Ω =>
        (kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
          (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2)
      hLHS_unc (s := (Set.univ : Set Ω)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc
  have h2 : (∫ x : Ω, ∫ z : Ω,
      ((kernelCompose μ A A x z - kernelCompose μ B B x z) ^ 2 +
        (kernelCompose μ A B x z + kernelCompose μ B A x z) ^ 2) ∂μ ∂μ) ≤
      ∫ x : Ω, N_row x * (∫ z : Ω, N_row z ∂μ) ∂μ :=
    integral_mono
      (hLHS_row_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hN_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hinner
  rw [integral_mul_const, ← sq] at h2
  exact h2

/-- Real part `A^{(e)}_{N, b, m, β}` of the `'t Hooft` electric-flux transfer kernel in sector
`e ∈ (Fin 3 → ZMod N)`. -/
noncomputable def electricFluxSliceKernelRe
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N)
    (u₀ u₁ : SpatialSlice3DConfig N b) : ℝ :=
  ((N : ℝ) ^ 3)⁻¹ *
    ∑ z : (Fin 3 → ZMod N),
      (centerScalar N (centerDot e z)).re *
        halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁)

/-- Imaginary part `B^{(e)}_{N, b, m, β}` of the `'t Hooft` electric-flux transfer kernel
`K^{(e)}_m = N⁻³ ∑_z ω_N^{-⟨e, z⟩} K_m(u₀, T_z u₁)` in sector `e ∈ (Fin 3 → ZMod N)`. -/
noncomputable def electricFluxSliceKernelIm
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N)
    (u₀ u₁ : SpatialSlice3DConfig N b) : ℝ :=
  -((N : ℝ) ^ 3)⁻¹ *
    ∑ z : (Fin 3 → ZMod N),
      (centerScalar N (centerDot e z)).im *
        halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁)

/-- `'t Hooft` electric-flux sector partition function
`Z^{(e)}_N(2m, (2b)³; β) = N⁻³ ∑_{z ∈ ℤ_N³} Re(ω_N^{⟨e, z⟩}) Z_N^{twist = z}(2m, (2b)³; β)`. -/
noncomputable def electricFluxPartitionFunction
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N) : ℝ :=
  ((N : ℝ) ^ 3)⁻¹ *
    ∑ z : (Fin 3 → ZMod N),
      (centerScalar N (centerDot e z)).re *
        twistedKChordTwoPartitionFunction N b m β z

theorem continuous_electricFluxSliceKernelRe
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N) :
    Continuous (Function.uncurry (electricFluxSliceKernelRe N b m β e)) := by
  have hK := continuous_halfTorusSliceKernel N b m β
  have hc : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e z)).re *
          halfTorusSliceKernel N b m β p.1 (spatialCenterTwist z p.2)) :=
    continuous_const.mul (continuous_finsetSum _ fun z _ =>
      continuous_const.mul
        ((hK.comp (continuous_fst.prodMk
          ((continuous_spatialCenterTwist z).comp continuous_snd))).congr fun ⟨_, _⟩ => rfl))
  exact hc.congr fun ⟨_, _⟩ => rfl

theorem continuous_electricFluxSliceKernelIm
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N) :
    Continuous (Function.uncurry (electricFluxSliceKernelIm N b m β e)) := by
  have hK := continuous_halfTorusSliceKernel N b m β
  have hc : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      -((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e z)).im *
          halfTorusSliceKernel N b m β p.1 (spatialCenterTwist z p.2)) :=
    continuous_const.mul (continuous_finsetSum _ fun z _ =>
      continuous_const.mul
        ((hK.comp (continuous_fst.prodMk
          ((continuous_spatialCenterTwist z).comp continuous_snd))).congr fun ⟨_, _⟩ => rfl))
  exact hc.congr fun ⟨_, _⟩ => rfl

theorem electricFluxSliceKernelRe_symm
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (e : Fin 3 → ZMod N)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    electricFluxSliceKernelRe N b m β e u₀ u₁ =
      electricFluxSliceKernelRe N b m β e u₁ u₀ := by
  unfold electricFluxSliceKernelRe
  refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) ?_
  rw [← Equiv.sum_comp (Equiv.neg (Fin 3 → ZMod N))
    (fun z => (centerScalar N (centerDot e z)).re *
      halfTorusSliceKernel N b m β u₁ (spatialCenterTwist z u₀))]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (centerScalar N (centerDot e z)).re *
      halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁) =
    (centerScalar N (centerDot e (-z))).re *
      halfTorusSliceKernel N b m β u₁ (spatialCenterTwist (-z) u₀)
  rw [centerDot_neg_right, centerScalar_neg_re,
    halfTorusSliceKernel_spatialCenterTwist_swap N b m β z u₀ u₁,
    halfTorusSliceKernel_symm N b m β]

theorem electricFluxSliceKernelIm_skew
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (e : Fin 3 → ZMod N)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    electricFluxSliceKernelIm N b m β e u₀ u₁ =
      -electricFluxSliceKernelIm N b m β e u₁ u₀ := by
  unfold electricFluxSliceKernelIm
  have hsum : (∑ z : (Fin 3 → ZMod N),
      (centerScalar N (centerDot e z)).im *
        halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁)) =
    -(∑ z : (Fin 3 → ZMod N),
      (centerScalar N (centerDot e z)).im *
        halfTorusSliceKernel N b m β u₁ (spatialCenterTwist z u₀)) := by
    rw [← Finset.sum_neg_distrib,
      ← Equiv.sum_comp (Equiv.neg (Fin 3 → ZMod N))
        (fun z => -((centerScalar N (centerDot e z)).im *
          halfTorusSliceKernel N b m β u₁ (spatialCenterTwist z u₀)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (centerScalar N (centerDot e z)).im *
        halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁) =
      -((centerScalar N (centerDot e (-z))).im *
        halfTorusSliceKernel N b m β u₁ (spatialCenterTwist (-z) u₀))
    rw [centerDot_neg_right, centerScalar_neg_im,
      halfTorusSliceKernel_spatialCenterTwist_swap N b m β z u₀ u₁,
      halfTorusSliceKernel_symm N b m β]
    ring
  rw [hsum]; ring

/-- At `e = 0`, `electricFluxPartitionFunction` reduces identically to `zeroFluxPartitionFunction`. -/
theorem electricFluxPartitionFunction_zero
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) :
    electricFluxPartitionFunction N b m β 0 = zeroFluxPartitionFunction N b m β := by
  unfold electricFluxPartitionFunction zeroFluxPartitionFunction
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : (centerScalar N (centerDot 0 z)).re = 1 := by
    rw [centerDot_zero_left, centerScalar_zero]; rfl
  rw [h1, one_mul]

/-- Exact resolution of the untwisted partition function across all `N³` electric-flux sectors:
`∑_{e ∈ ℤ_N³} Z^{(e)}_N(2m, (2b)³; β) = Z_N(2m, (2b)³; β)`. -/
theorem sum_electricFluxPartitionFunction_eq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    (∑ e : (Fin 3 → ZMod N), electricFluxPartitionFunction N b m β e) =
      partitionFunction N (kChordTorusDim 2 m b) β := by
  unfold electricFluxPartitionFunction
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ z : (Fin 3 → ZMod N),
      (∑ e : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e z)).re *
          twistedKChordTwoPartitionFunction N b m β z) =
        if z = 0 then (N : ℝ) ^ 3 * twistedKChordTwoPartitionFunction N b m β 0 else 0 := by
    intro z
    rw [← Finset.sum_mul]
    have hsym_dot : ∀ e : (Fin 3 → ZMod N), centerDot e z = centerDot z e := by
      intro e; unfold centerDot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [hsym_dot]
    rw [sum_re_centerScalar_centerDot_eq N z]
    by_cases hz : z = 0 <;> simp [hz]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hN_ne : ((N : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [inv_mul_cancel_left₀ hN_ne, twistedKChordTwoPartitionFunction_zero]

/-- Helper cross-integral for shifted half-torus kernels:
`∫∫ K_m(u₀, T_{z₁} u₁) * K_m(u₀, T_{z₂} u₁) ∂μ ∂μ = Z_N^{twist = z₁ - z₂}(2m, (2b)³; β)`. -/
theorem integral_halfTorusSliceKernel_twist_mul_eq
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (z₁ z₂ : Fin 3 → ZMod N) :
    (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₁ : SpatialSlice3DConfig N b,
        halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z₁ u₁) *
          halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z₂ u₁)
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      twistedKChordTwoPartitionFunction N b m β (z₁ - z₂) := by
  unfold twistedKChordTwoPartitionFunction
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  dsimp only
  rw [← integral_spatialCenterTwist_comp (-z₂)
    (fun u₁ => halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z₁ u₁) *
      halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z₂ u₁))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ => ?_)
  dsimp only
  rw [← spatialCenterTwist_add, ← spatialCenterTwist_add, add_neg_cancel, spatialCenterTwist_zero,
    sub_eq_add_neg, mul_comm]

/-- **Exact Hilbert–Schmidt Representation & Reflection Positivity of `Z^{(e)}_N(2m, (2b)³; β)`**:
`∫∫ ((A^{(e)}_m)² + (B^{(e)}_m)²) ∂μ ∂μ = electricFluxPartitionFunction N b m β e`. -/
theorem integral_normSq_electricFluxSliceKernel_eq
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N) :
    (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₁ : SpatialSlice3DConfig N b,
        ((electricFluxSliceKernelRe N b m β e u₀ u₁) ^ 2 +
          (electricFluxSliceKernelIm N b m β e u₀ u₁) ^ 2)
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      electricFluxPartitionFunction N b m β e := by
  let μ := slice3DHaar N b
  let K := halfTorusSliceKernel N b m β
  have hK_c := continuous_halfTorusSliceKernel N b m β
  have hpt : ∀ u₀ u₁ : SpatialSlice3DConfig N b,
      (electricFluxSliceKernelRe N b m β e u₀ u₁) ^ 2 +
        (electricFluxSliceKernelIm N b m β e u₀ u₁) ^ 2 =
      ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁ : (Fin 3 → ZMod N), ∑ z₂ : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          (K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁)) := by
    intro u₀ u₁
    unfold electricFluxSliceKernelRe electricFluxSliceKernelIm
    have htrig : ∀ z₁ z₂ : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e z₁)).re * (centerScalar N (centerDot e z₂)).re +
          (centerScalar N (centerDot e z₁)).im * (centerScalar N (centerDot e z₂)).im =
        (centerScalar N (centerDot e (z₁ - z₂))).re := by
      intro z₁ z₂
      rw [sub_eq_add_neg, centerDot_add_right, centerScalar_add, centerDot_neg_right,
        ← star_centerScalar, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    calc (((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).re *
            K u₀ (spatialCenterTwist z₁ u₁)) ^ 2 +
          (-((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).im *
            K u₀ (spatialCenterTwist z₁ u₁)) ^ 2
        = ((N : ℝ) ^ 3)⁻¹ ^ 2 *
            ((∑ z₁, (centerScalar N (centerDot e z₁)).re * K u₀ (spatialCenterTwist z₁ u₁)) *
              (∑ z₂, (centerScalar N (centerDot e z₂)).re * K u₀ (spatialCenterTwist z₂ u₁)) +
            (∑ z₁, (centerScalar N (centerDot e z₁)).im * K u₀ (spatialCenterTwist z₁ u₁)) *
              (∑ z₂, (centerScalar N (centerDot e z₂)).im * K u₀ (spatialCenterTwist z₂ u₁))) := by
          ring
      _ = ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
            ((centerScalar N (centerDot e z₁)).re * (centerScalar N (centerDot e z₂)).re +
              (centerScalar N (centerDot e z₁)).im * (centerScalar N (centerDot e z₂)).im) *
            (K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁)) := by
          congr 1
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z₂ _ => by ring
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun z₁ _ =>
            Finset.sum_congr rfl fun z₂ _ => by rw [htrig z₁ z₂]
  simp_rw [hpt]
  have hinner : ∀ u₀ : SpatialSlice3DConfig N b,
      (∫ u₁ : SpatialSlice3DConfig N b,
        ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
          (centerScalar N (centerDot e (z₁ - z₂))).re *
            (K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁)) ∂μ) =
      ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          ∫ u₁ : SpatialSlice3DConfig N b,
            K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁) ∂μ := by
    intro u₀
    rw [integral_const_mul]
    congr 1
    have hg_int : ∀ z₁ z₂ : (Fin 3 → ZMod N),
        Integrable (fun u₁ : SpatialSlice3DConfig N b =>
          (centerScalar N (centerDot e (z₁ - z₂))).re *
            (K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁))) μ := by
      intro z₁ z₂
      exact (continuous_const.mul
        (((hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z₁))).mul
          (hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z₂)))).congr
          fun _ => rfl)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun z₁ _ =>
      integrable_finsetSum Finset.univ fun z₂ _ => hg_int z₁ z₂]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun z₂ _ => hg_int z₁ z₂]
    refine Finset.sum_congr rfl fun z₂ _ => integral_const_mul _ _
  change (∫ u₀ : SpatialSlice3DConfig N b,
    ∫ u₁ : SpatialSlice3DConfig N b,
      ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          (K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁)) ∂μ ∂μ) = _
  simp_rw [hinner]
  rw [integral_const_mul]
  have hR_int : ∀ z₁ z₂ : (Fin 3 → ZMod N),
      Integrable (fun u₀ : SpatialSlice3DConfig N b =>
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          ∫ u₁ : SpatialSlice3DConfig N b,
            K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁) ∂μ) μ := by
    intro z₁ z₂
    have hunc : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
        K p.1 (spatialCenterTwist z₁ p.2) * K p.1 (spatialCenterTwist z₂ p.2)) :=
      ((hK_c.comp (continuous_fst.prodMk ((continuous_spatialCenterTwist z₁).comp continuous_snd))).mul
        (hK_c.comp (continuous_fst.prodMk ((continuous_spatialCenterTwist z₂).comp continuous_snd)))).congr
        fun ⟨_, _⟩ => rfl
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun u₀ u₁ : SpatialSlice3DConfig N b =>
        K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁))
      hunc (s := (Set.univ : Set (SpatialSlice3DConfig N b))) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact (continuous_const.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun z₁ _ =>
    integrable_finsetSum Finset.univ fun z₂ _ => hR_int z₁ z₂]
  have houter : (∑ z₁ : (Fin 3 → ZMod N),
      ∫ u₀ : SpatialSlice3DConfig N b, ∑ z₂ : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          (∫ u₁ : SpatialSlice3DConfig N b,
            K u₀ (spatialCenterTwist z₁ u₁) * K u₀ (spatialCenterTwist z₂ u₁) ∂μ) ∂μ) =
      ∑ z₁ : (Fin 3 → ZMod N), ∑ z₂ : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          twistedKChordTwoPartitionFunction N b m β (z₁ - z₂) := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun z₂ _ => hR_int z₁ z₂]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_halfTorusSliceKernel_twist_mul_eq N b m β z₁ z₂
  rw [houter, Finset.sum_comm]
  have hshift_z : ∀ z₂ : (Fin 3 → ZMod N),
      (∑ z₁ : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e (z₁ - z₂))).re *
          twistedKChordTwoPartitionFunction N b m β (z₁ - z₂)) =
      ∑ w : (Fin 3 → ZMod N),
        (centerScalar N (centerDot e w)).re *
          twistedKChordTwoPartitionFunction N b m β w := by
    intro z₂
    exact Equiv.sum_comp (Equiv.subRight z₂)
      (fun w => (centerScalar N (centerDot e w)).re *
        twistedKChordTwoPartitionFunction N b m β w)
  simp_rw [hshift_z]
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hN_ne : ((N : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  unfold electricFluxPartitionFunction
  field_simp [hN_ne]

/-- **Reflection Positivity of Every `'t Hooft` Electric-Flux Sector Partition Function**:
`0 ≤ Z^{(e)}_N(2m, (2b)³; β)` for all `N, b, m ≥ 1`, `β ∈ ℝ`, and `e ∈ ℤ_N³`. -/
theorem electricFluxPartitionFunction_nonneg
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N) :
    0 ≤ electricFluxPartitionFunction N b m β e := by
  rw [← integral_normSq_electricFluxSliceKernel_eq N b m β e]
  exact integral_nonneg fun u₀ =>
    integral_nonneg fun u₁ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Helper integral `∫ u₁, K_{m₁}(u₀, T_{z₁} u₁) * K_{m₂}(u₁, T_{z₂} u₂) ∂μ = K_{m₁+m₂}(u₀, T_{z₁+z₂} u₂)`. -/
theorem integral_halfTorusSliceKernel_twist_compose_eq
    (N b m₁ m₂ : ℕ) [NeZero N] [NeZero b] [NeZero m₁] [NeZero m₂] (β : ℝ)
    (z₁ z₂ : Fin 3 → ZMod N) (u₀ u₂ : SpatialSlice3DConfig N b) :
    (∫ u₁ : SpatialSlice3DConfig N b,
      halfTorusSliceKernel N b m₁ β u₀ (spatialCenterTwist z₁ u₁) *
        halfTorusSliceKernel N b m₂ β u₁ (spatialCenterTwist z₂ u₂)
      ∂(slice3DHaar N b)) =
      halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist (z₁ + z₂) u₂) := by
  rw [← integral_spatialCenterTwist_comp (-z₁)
    (fun u₁ => halfTorusSliceKernel N b m₁ β u₀ (spatialCenterTwist z₁ u₁) *
      halfTorusSliceKernel N b m₂ β u₁ (spatialCenterTwist z₂ u₂))]
  have hpt : (fun v₁ : SpatialSlice3DConfig N b =>
      halfTorusSliceKernel N b m₁ β u₀ (spatialCenterTwist z₁ (spatialCenterTwist (-z₁) v₁)) *
        halfTorusSliceKernel N b m₂ β (spatialCenterTwist (-z₁) v₁) (spatialCenterTwist z₂ u₂)) =
      fun v₁ => halfTorusSliceKernel N b m₁ β u₀ v₁ *
        halfTorusSliceKernel N b m₂ β v₁ (spatialCenterTwist (z₁ + z₂) u₂) := by
    funext v₁
    rw [← spatialCenterTwist_add, add_neg_cancel, spatialCenterTwist_zero]
    congr 1
    have hb := halfTorusSliceKernel_spatialCenterTwist_both N b m₂ β z₁
      (spatialCenterTwist (-z₁) v₁) (spatialCenterTwist z₂ u₂)
    rw [← spatialCenterTwist_add, add_neg_cancel, spatialCenterTwist_zero,
      ← spatialCenterTwist_add] at hb
    exact hb.symm
  rw [hpt]
  exact (halfTorusSliceKernel_add N b m₁ m₂ β u₀ (spatialCenterTwist (z₁ + z₂) u₂)).symm

/-- **Exact Character Semigroup Closure (Real & Imaginary Parts)** of `(A^{(e)}_m, B^{(e)}_m)`. -/
theorem electricFluxSliceKernel_add
    (N b m₁ m₂ : ℕ) [NeZero N] [NeZero b] [NeZero m₁] [NeZero m₂] (β : ℝ)
    (e : Fin 3 → ZMod N) (u₀ u₂ : SpatialSlice3DConfig N b) :
    electricFluxSliceKernelRe N b (m₁ + m₂) β e u₀ u₂ =
        kernelCompose (slice3DHaar N b)
          (electricFluxSliceKernelRe N b m₁ β e) (electricFluxSliceKernelRe N b m₂ β e) u₀ u₂ -
        kernelCompose (slice3DHaar N b)
          (electricFluxSliceKernelIm N b m₁ β e) (electricFluxSliceKernelIm N b m₂ β e) u₀ u₂ ∧
      electricFluxSliceKernelIm N b (m₁ + m₂) β e u₀ u₂ =
        kernelCompose (slice3DHaar N b)
          (electricFluxSliceKernelRe N b m₁ β e) (electricFluxSliceKernelIm N b m₂ β e) u₀ u₂ +
        kernelCompose (slice3DHaar N b)
          (electricFluxSliceKernelIm N b m₁ β e) (electricFluxSliceKernelRe N b m₂ β e) u₀ u₂ := by
  let μ := slice3DHaar N b
  let K₁ := halfTorusSliceKernel N b m₁ β
  let K₂ := halfTorusSliceKernel N b m₂ β
  have hK₁_c := continuous_halfTorusSliceKernel N b m₁ β
  have hK₂_c := continuous_halfTorusSliceKernel N b m₂ β
  have hint_c : ∀ {g : SpatialSlice3DConfig N b → ℝ}, Continuous g → Integrable g μ := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcA₁ : Continuous (fun u₁ => electricFluxSliceKernelRe N b m₁ β e u₀ u₁) :=
    ((continuous_electricFluxSliceKernelRe N b m₁ β e).comp
      (continuous_const.prodMk continuous_id)).congr fun _ => rfl
  have hcA₂ : Continuous (fun u₁ => electricFluxSliceKernelRe N b m₂ β e u₁ u₂) :=
    ((continuous_electricFluxSliceKernelRe N b m₂ β e).comp
      (continuous_id.prodMk continuous_const)).congr fun _ => rfl
  have hcB₁ : Continuous (fun u₁ => electricFluxSliceKernelIm N b m₁ β e u₀ u₁) :=
    ((continuous_electricFluxSliceKernelIm N b m₁ β e).comp
      (continuous_const.prodMk continuous_id)).congr fun _ => rfl
  have hcB₂ : Continuous (fun u₁ => electricFluxSliceKernelIm N b m₂ β e u₁ u₂) :=
    ((continuous_electricFluxSliceKernelIm N b m₂ β e).comp
      (continuous_id.prodMk continuous_const)).congr fun _ => rfl
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hN_ne : ((N : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hg_int : ∀ (r : ℝ) (z₁ z₂ : Fin 3 → ZMod N),
      Integrable (fun u₁ : SpatialSlice3DConfig N b =>
        r * (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂))) μ := by
    intro r z₁ z₂
    exact hint_c (continuous_const.mul
      (((hK₁_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z₁))).mul
        (hK₂_c.comp (continuous_id.prodMk continuous_const))).congr fun _ => rfl))
  constructor
  · unfold kernelCompose
    change _ = (∫ u₁, electricFluxSliceKernelRe N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelRe N b m₂ β e u₁ u₂ ∂μ) -
      (∫ u₁, electricFluxSliceKernelIm N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelIm N b m₂ β e u₁ u₂ ∂μ)
    rw [← integral_sub
      (f := fun u₁ => electricFluxSliceKernelRe N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelRe N b m₂ β e u₁ u₂)
      (g := fun u₁ => electricFluxSliceKernelIm N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelIm N b m₂ β e u₁ u₂)
      (hint_c (hcA₁.mul hcA₂))
      (hint_c (hcB₁.mul hcB₂))]
    have hpt : (fun u₁ : SpatialSlice3DConfig N b =>
        electricFluxSliceKernelRe N b m₁ β e u₀ u₁ * electricFluxSliceKernelRe N b m₂ β e u₁ u₂ -
          electricFluxSliceKernelIm N b m₁ β e u₀ u₁ * electricFluxSliceKernelIm N b m₂ β e u₁ u₂) =
        fun u₁ => ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
          (centerScalar N (centerDot e (z₁ + z₂))).re *
            (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂)) := by
      funext u₁
      unfold electricFluxSliceKernelRe electricFluxSliceKernelIm
      have htrig : ∀ z₁ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e z₁)).re * (centerScalar N (centerDot e z₂)).re -
            (centerScalar N (centerDot e z₁)).im * (centerScalar N (centerDot e z₂)).im =
          (centerScalar N (centerDot e (z₁ + z₂))).re := by
        intro z₁ z₂
        rw [centerDot_add_right, centerScalar_add, Complex.mul_re]
      calc (((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).re *
              K₁ u₀ (spatialCenterTwist z₁ u₁)) *
            (((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).re *
              K₂ u₁ (spatialCenterTwist z₂ u₂)) -
            (-((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).im *
              K₁ u₀ (spatialCenterTwist z₁ u₁)) *
            (-((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).im *
              K₂ u₁ (spatialCenterTwist z₂ u₂))
          = ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
              ((centerScalar N (centerDot e z₁)).re * (centerScalar N (centerDot e z₂)).re -
                (centerScalar N (centerDot e z₁)).im * (centerScalar N (centerDot e z₂)).im) *
              (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂)) := by
            have h1 : (((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).re *
                K₁ u₀ (spatialCenterTwist z₁ u₁)) *
              (((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).re *
                K₂ u₁ (spatialCenterTwist z₂ u₂)) -
              (-((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).im *
                K₁ u₀ (spatialCenterTwist z₁ u₁)) *
              (-((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).im *
                K₂ u₁ (spatialCenterTwist z₂ u₂)) =
              ((N : ℝ) ^ 3)⁻¹ ^ 2 *
                ((∑ z₁, (centerScalar N (centerDot e z₁)).re * K₁ u₀ (spatialCenterTwist z₁ u₁)) *
                  (∑ z₂, (centerScalar N (centerDot e z₂)).re * K₂ u₁ (spatialCenterTwist z₂ u₂)) -
                (∑ z₁, (centerScalar N (centerDot e z₁)).im * K₁ u₀ (spatialCenterTwist z₁ u₁)) *
                  (∑ z₂, (centerScalar N (centerDot e z₂)).im * K₂ u₁ (spatialCenterTwist z₂ u₂))) := by
              ring
            rw [h1]; congr 1
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z₂ _ => by ring
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun z₁ _ =>
              Finset.sum_congr rfl fun z₂ _ => by rw [htrig z₁ z₂]
    rw [hpt, integral_const_mul,
      integral_finsetSum Finset.univ fun z₁ _ =>
        integrable_finsetSum Finset.univ fun z₂ _ => hg_int _ z₁ z₂]
    have hsum_eval : (∑ z₁ : (Fin 3 → ZMod N),
        ∫ u₁, ∑ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e (z₁ + z₂))).re *
            (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂)) ∂μ) =
        ∑ z₁ : (Fin 3 → ZMod N), ∑ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e (z₁ + z₂))).re *
            halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist (z₁ + z₂) u₂) := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [integral_finsetSum Finset.univ fun z₂ _ => hg_int _ z₁ z₂]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_halfTorusSliceKernel_twist_compose_eq N b m₁ m₂ β z₁ z₂ u₀ u₂
    rw [hsum_eval]
    have hshift : ∀ z₁ : (Fin 3 → ZMod N),
        (∑ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e (z₁ + z₂))).re *
            halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist (z₁ + z₂) u₂)) =
        ∑ w : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e w)).re *
            halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist w u₂) :=
      fun z₁ => Equiv.sum_comp (Equiv.addLeft z₁)
        (fun w => (centerScalar N (centerDot e w)).re *
          halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist w u₂))
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    unfold electricFluxSliceKernelRe
    field_simp [hN_ne]
  · unfold kernelCompose
    change _ = (∫ u₁, electricFluxSliceKernelRe N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelIm N b m₂ β e u₁ u₂ ∂μ) +
      (∫ u₁, electricFluxSliceKernelIm N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelRe N b m₂ β e u₁ u₂ ∂μ)
    rw [← integral_add
      (f := fun u₁ => electricFluxSliceKernelRe N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelIm N b m₂ β e u₁ u₂)
      (g := fun u₁ => electricFluxSliceKernelIm N b m₁ β e u₀ u₁ *
        electricFluxSliceKernelRe N b m₂ β e u₁ u₂)
      (hint_c (hcA₁.mul hcB₂))
      (hint_c (hcB₁.mul hcA₂))]
    have hpt : (fun u₁ : SpatialSlice3DConfig N b =>
        electricFluxSliceKernelRe N b m₁ β e u₀ u₁ * electricFluxSliceKernelIm N b m₂ β e u₁ u₂ +
          electricFluxSliceKernelIm N b m₁ β e u₀ u₁ * electricFluxSliceKernelRe N b m₂ β e u₁ u₂) =
        fun u₁ => -((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
          (centerScalar N (centerDot e (z₁ + z₂))).im *
            (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂)) := by
      funext u₁
      unfold electricFluxSliceKernelRe electricFluxSliceKernelIm
      have htrig : ∀ z₁ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e z₁)).re * (centerScalar N (centerDot e z₂)).im +
            (centerScalar N (centerDot e z₁)).im * (centerScalar N (centerDot e z₂)).re =
          (centerScalar N (centerDot e (z₁ + z₂))).im := by
        intro z₁ z₂
        rw [centerDot_add_right, centerScalar_add, Complex.mul_im]
      calc (((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).re *
              K₁ u₀ (spatialCenterTwist z₁ u₁)) *
            (-((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).im *
              K₂ u₁ (spatialCenterTwist z₂ u₂)) +
            (-((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).im *
              K₁ u₀ (spatialCenterTwist z₁ u₁)) *
            (((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).re *
              K₂ u₁ (spatialCenterTwist z₂ u₂))
          = -((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ z₁, ∑ z₂,
              ((centerScalar N (centerDot e z₁)).re * (centerScalar N (centerDot e z₂)).im +
                (centerScalar N (centerDot e z₁)).im * (centerScalar N (centerDot e z₂)).re) *
              (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂)) := by
            have h1 : (((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).re *
                K₁ u₀ (spatialCenterTwist z₁ u₁)) *
              (-((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).im *
                K₂ u₁ (spatialCenterTwist z₂ u₂)) +
              (-((N : ℝ) ^ 3)⁻¹ * ∑ z₁, (centerScalar N (centerDot e z₁)).im *
                K₁ u₀ (spatialCenterTwist z₁ u₁)) *
              (((N : ℝ) ^ 3)⁻¹ * ∑ z₂, (centerScalar N (centerDot e z₂)).re *
                K₂ u₁ (spatialCenterTwist z₂ u₂)) =
              -((N : ℝ) ^ 3)⁻¹ ^ 2 *
                ((∑ z₁, (centerScalar N (centerDot e z₁)).re * K₁ u₀ (spatialCenterTwist z₁ u₁)) *
                  (∑ z₂, (centerScalar N (centerDot e z₂)).im * K₂ u₁ (spatialCenterTwist z₂ u₂)) +
                (∑ z₁, (centerScalar N (centerDot e z₁)).im * K₁ u₀ (spatialCenterTwist z₁ u₁)) *
                  (∑ z₂, (centerScalar N (centerDot e z₂)).re * K₂ u₁ (spatialCenterTwist z₂ u₂))) := by
              ring
            rw [h1]; congr 1
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z₂ _ => by ring
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun z₁ _ =>
              Finset.sum_congr rfl fun z₂ _ => by rw [htrig z₁ z₂]
    rw [hpt, integral_const_mul,
      integral_finsetSum Finset.univ fun z₁ _ =>
        integrable_finsetSum Finset.univ fun z₂ _ => hg_int _ z₁ z₂]
    have hsum_eval : (∑ z₁ : (Fin 3 → ZMod N),
        ∫ u₁, ∑ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e (z₁ + z₂))).im *
            (K₁ u₀ (spatialCenterTwist z₁ u₁) * K₂ u₁ (spatialCenterTwist z₂ u₂)) ∂μ) =
        ∑ z₁ : (Fin 3 → ZMod N), ∑ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e (z₁ + z₂))).im *
            halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist (z₁ + z₂) u₂) := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [integral_finsetSum Finset.univ fun z₂ _ => hg_int _ z₁ z₂]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_halfTorusSliceKernel_twist_compose_eq N b m₁ m₂ β z₁ z₂ u₀ u₂
    rw [hsum_eval]
    have hshift : ∀ z₁ : (Fin 3 → ZMod N),
        (∑ z₂ : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e (z₁ + z₂))).im *
            halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist (z₁ + z₂) u₂)) =
        ∑ w : (Fin 3 → ZMod N),
          (centerScalar N (centerDot e w)).im *
            halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist w u₂) :=
      fun z₁ => Equiv.sum_comp (Equiv.addLeft z₁)
        (fun w => (centerScalar N (centerDot e w)).im *
          halfTorusSliceKernel N b (m₁ + m₂) β u₀ (spatialCenterTwist w u₂))
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    unfold electricFluxSliceKernelIm
    field_simp [hN_ne]

/-- **Independent Sector-by-Sector Doubling Contraction of Every Electric-Flux Partition Function**:
`Z^{(e)}_N(4m, (2b)³; β) ≤ (Z^{(e)}_N(2m, (2b)³; β)) ^ 2` for every `e ∈ ℤ_N³`. -/
theorem electricFluxPartitionFunction_double_le_sq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (e : Fin 3 → ZMod N) :
    electricFluxPartitionFunction N b (2 * m) β e ≤
      (electricFluxPartitionFunction N b m β e) ^ 2 := by
  have hle := hermitianPairKernel_normSq_compose_le (slice3DHaar N b)
    (electricFluxSliceKernelRe N b m β e) (electricFluxSliceKernelIm N b m β e)
    (continuous_electricFluxSliceKernelRe N b m β e)
    (continuous_electricFluxSliceKernelIm N b m β e)
    (electricFluxSliceKernelRe_symm N b m β e)
    (electricFluxSliceKernelIm_skew N b m β e)
  rw [integral_normSq_electricFluxSliceKernel_eq N b m β e] at hle
  rw [← integral_normSq_electricFluxSliceKernel_eq N b (2 * m) β e]
  have hlhs : (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₂ : SpatialSlice3DConfig N b,
        ((electricFluxSliceKernelRe N b (2 * m) β e u₀ u₂) ^ 2 +
          (electricFluxSliceKernelIm N b (2 * m) β e u₀ u₂) ^ 2)
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      ∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₂ : SpatialSlice3DConfig N b,
        ((kernelCompose (slice3DHaar N b)
            (electricFluxSliceKernelRe N b m β e)
            (electricFluxSliceKernelRe N b m β e) u₀ u₂ -
          kernelCompose (slice3DHaar N b)
            (electricFluxSliceKernelIm N b m β e)
            (electricFluxSliceKernelIm N b m β e) u₀ u₂) ^ 2 +
        (kernelCompose (slice3DHaar N b)
            (electricFluxSliceKernelRe N b m β e)
            (electricFluxSliceKernelIm N b m β e) u₀ u₂ +
          kernelCompose (slice3DHaar N b)
            (electricFluxSliceKernelIm N b m β e)
            (electricFluxSliceKernelRe N b m β e) u₀ u₂) ^ 2)
        ∂(slice3DHaar N b) ∂(slice3DHaar N b) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
    dsimp only
    have hadd := electricFluxSliceKernel_add N b m m β e u₀ u₂
    rw [← Nat.two_mul m] at hadd
    rw [hadd.1, hadd.2]
  rwa [hlhs]

/-- **Exact Cosine Vortex-Gap Identity**:
For every `e ∈ ℤ_N³`,
`Z^{(0)}_N(2m) - Z^{(e)}_N(2m) = N⁻³ ∑_z (1 - Re(ω_N^{⟨e, z⟩})) Z_N^{twist = z}(2m)`. -/
theorem zeroFlux_sub_electricFluxPartitionFunction_eq
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (e : Fin 3 → ZMod N) :
    zeroFluxPartitionFunction N b m β - electricFluxPartitionFunction N b m β e =
      ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N),
          (1 - (centerScalar N (centerDot e z)).re) *
            twistedKChordTwoPartitionFunction N b m β z := by
  unfold zeroFluxPartitionFunction electricFluxPartitionFunction
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => by ring

/-- **Any-Floor Nonzero Electric-Flux Suppression Theorem**:
If `α * Z_N(2m, (2b)³; β) ≤ Z_N^{twist = z}(2m, (2b)³; β)` for all `z ∈ ℤ_N³` with `0 ≤ α`, then
**every** nonzero electric-flux sector `e ≠ 0` satisfies
`0 ≤ Z^{(e)}_N(2m) ≤ Z^{(0)}_N(2m) - α * Z_N(2m) ≤ (1 - α) * Z^{(0)}_N(2m)`. -/
theorem electricFluxPartitionFunction_le_one_sub_mul_zeroFlux
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    {α : ℝ} (hα_nn : 0 ≤ α)
    (htwist : ∀ z : (Fin 3 → ZMod N),
      α * partitionFunction N (kChordTorusDim 2 m b) β ≤
        twistedKChordTwoPartitionFunction N b m β z)
    {e : Fin 3 → ZMod N} (he : e ≠ 0) :
    electricFluxPartitionFunction N b m β e ≤
      (1 - α) * zeroFluxPartitionFunction N b m β := by
  have hdiff := zeroFlux_sub_electricFluxPartitionFunction_eq N b m β e
  have h1_sub_nn : ∀ z : (Fin 3 → ZMod N), 0 ≤ 1 - (centerScalar N (centerDot e z)).re := by
    intro z
    have hle : (centerScalar N (centerDot e z)).re ≤ 1 :=
      le_trans (Complex.re_le_norm _) (le_of_eq (norm_centerScalar N (centerDot e z)))
    linarith
  have hsum_ge : (N : ℝ) ^ 3 * (α * partitionFunction N (kChordTorusDim 2 m b) β) ≤
      ∑ z : (Fin 3 → ZMod N),
        (1 - (centerScalar N (centerDot e z)).re) *
          twistedKChordTwoPartitionFunction N b m β z := by
    calc (N : ℝ) ^ 3 * (α * partitionFunction N (kChordTorusDim 2 m b) β)
        = (∑ z : (Fin 3 → ZMod N), (1 - (centerScalar N (centerDot e z)).re)) *
            (α * partitionFunction N (kChordTorusDim 2 m b) β) := by
            rw [sum_one_sub_re_centerScalar_centerDot_eq N he]
      _ = ∑ z : (Fin 3 → ZMod N),
            (1 - (centerScalar N (centerDot e z)).re) *
              (α * partitionFunction N (kChordTorusDim 2 m b) β) := Finset.sum_mul _ _ _
      _ ≤ ∑ z : (Fin 3 → ZMod N),
            (1 - (centerScalar N (centerDot e z)).re) *
              twistedKChordTwoPartitionFunction N b m β z :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (htwist z) (h1_sub_nn z)
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hgap : α * partitionFunction N (kChordTorusDim 2 m b) β ≤
      zeroFluxPartitionFunction N b m β - electricFluxPartitionFunction N b m β e := by
    rw [hdiff]
    calc α * partitionFunction N (kChordTorusDim 2 m b) β
        = ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) ^ 3 * (α * partitionFunction N (kChordTorusDim 2 m b) β)) :=
          (inv_mul_cancel_left₀ (ne_of_gt hN_pos) _).symm
      _ ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ z,
            (1 - (centerScalar N (centerDot e z)).re) *
              twistedKChordTwoPartitionFunction N b m β z :=
          mul_le_mul_of_nonneg_left hsum_ge (le_of_lt (inv_pos.mpr hN_pos))
  have hW_le_Z : zeroFluxPartitionFunction N b m β ≤
      partitionFunction N (kChordTorusDim 2 m b) β :=
    zeroFluxPartitionFunction_le_untwisted N b m β
  have hαW_le : α * zeroFluxPartitionFunction N b m β ≤
      α * partitionFunction N (kChordTorusDim 2 m b) β :=
    mul_le_mul_of_nonneg_left hW_le_Z hα_nn
  linarith

/-- One-step ratio doubling inequality for each electric-flux sector `e`:
`Z^{(e)}_N(4m) / Z^{(0)}_N(4m) ≤ exp(2 * d^{(0)}_{N, b}(2m; β)) * (Z^{(e)}_N(2m) / Z^{(0)}_N(2m))²`. -/
theorem electricFluxRatio_double_le
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (e : Fin 3 → ZMod N) :
    electricFluxPartitionFunction N b (2 * m) β e /
        zeroFluxPartitionFunction N b (2 * m) β ≤
      Real.exp (2 * zeroFluxTemporalDefect N b m β) *
        (electricFluxPartitionFunction N b m β e /
          zeroFluxPartitionFunction N b m β) ^ 2 := by
  set W₂ := zeroFluxPartitionFunction N b m β
  set W₄ := zeroFluxPartitionFunction N b (2 * m) β
  set Ze₂ := electricFluxPartitionFunction N b m β e
  set Ze₄ := electricFluxPartitionFunction N b (2 * m) β e
  have hW₂_pos : 0 < W₂ := zeroFluxPartitionFunction_pos N b m β
  have hW₄_pos : 0 < W₄ := zeroFluxPartitionFunction_pos N b (2 * m) β
  have hexp_eq : Real.exp (2 * zeroFluxTemporalDefect N b m β) = W₂ ^ 2 / W₄ := by
    have hrew : 2 * zeroFluxTemporalDefect N b m β = 2 * Real.log W₂ - Real.log W₄ := by
      unfold zeroFluxTemporalDefect
      change 2 * (Real.log W₂ - (1 / 2 : ℝ) * Real.log W₄) = _
      ring
    rw [hrew, Real.exp_sub, Real.exp_log hW₄_pos,
      show (2 : ℝ) * Real.log W₂ = Real.log (W₂ ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (sq_pos_of_pos hW₂_pos)]
  rw [hexp_eq]
  have hW₂_ne : W₂ ≠ 0 := ne_of_gt hW₂_pos
  have hW₄_ne : W₄ ≠ 0 := ne_of_gt hW₄_pos
  have hRHS : (W₂ ^ 2 / W₄) * (Ze₂ / W₂) ^ 2 = Ze₂ ^ 2 / W₄ := by field_simp [hW₂_ne, hW₄_ne]
  rw [hRHS]
  exact div_le_div_of_nonneg_right
    (electricFluxPartitionFunction_double_le_sq N b m β e) (le_of_lt hW₄_pos)

/-- **Arbitrary-Depth Any-Floor Sector-I Super-Exponential Contraction Theorem**:
Suppose at coarse temporal sub-chord `m₀` on spatial side `2b`:
1. `d₀ := zeroFluxTemporalDefect N b m₀ β ≤ 1 / 5`, and
2. `α * Z_N(2 m₀, (2b)³; β) ≤ Z_N^{twist = z}(2 m₀, (2b)³; β)` for all `z ∈ ℤ_N³` (`0 ≤ α ≤ 1`).
Then for every doubling depth `r : ℕ`,
`centerFluxRelativeExcess N b (2 ^ r * m₀) β ≤ ((N : ℝ) ^ 3 - 1) * ((1 - α) * exp(d₀ + 2 * d₀ ^ 2)) ^ (2 ^ r)`. -/
theorem centerFluxRelativeExcess_pow_two_mul_le_of_twistFloor
    (N b m₀ : ℕ) [NeZero N] [NeZero b] [NeZero m₀] (β : ℝ)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_le1 : α ≤ 1)
    (htwist₀ : ∀ z : (Fin 3 → ZMod N),
      α * partitionFunction N (kChordTorusDim 2 m₀ b) β ≤
        twistedKChordTwoPartitionFunction N b m₀ β z)
    (hd₀ : zeroFluxTemporalDefect N b m₀ β ≤ 1 / 5) (r : ℕ) :
    haveI : NeZero (2 ^ r * m₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) (NeZero.ne m₀)⟩
    centerFluxRelativeExcess N b (2 ^ r * m₀) β ≤
      ((N : ℝ) ^ 3 - 1) *
        ((1 - α) * Real.exp (zeroFluxTemporalDefect N b m₀ β +
          2 * (zeroFluxTemporalDefect N b m₀ β) ^ 2)) ^ (2 ^ r) := by
  set d₀ := zeroFluxTemporalDefect N b m₀ β
  have hd₀_nn : 0 ≤ d₀ := zeroFluxTemporalDefect_nonneg N b m₀ β
  have hdj_tight : ∀ k : ℕ, 2 ≤ k →
      zeroFluxTemporalDefect N b (2 ^ k * m₀) β ≤
        (27 / 25 : ℝ) * d₀ ^ 2 * (1 / 5 : ℝ) ^ (k - 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1
        have hd₁ := zeroFluxTemporalDefect_double_le_three_mul_sq N b m₀ β hd₀
        have hd₁_nn := zeroFluxTemporalDefect_nonneg N b (2 * m₀) β
        have hd₁_le : zeroFluxTemporalDefect N b (2 * m₀) β ≤ (3 / 5 : ℝ) * d₀ := by
          have hm : 3 * d₀ ^ 2 ≤ 3 * (1 / 5 : ℝ) * d₀ := by
            have := mul_le_mul_of_nonneg_right hd₀ hd₀_nn; linarith
          linarith
        have hd₁_15 : zeroFluxTemporalDefect N b (2 * m₀) β ≤ 1 / 5 := by linarith
        have h4 : 2 ^ (1 + 1) * m₀ = 2 * (2 * m₀) := by ring
        rw [h4]
        have h0 : (1 / 5 : ℝ) ^ (1 + 1 - 2) = 1 := by norm_num
        rw [h0, mul_one]
        have hd₂ := zeroFluxTemporalDefect_double_le_three_mul_sq N b (2 * m₀) β hd₁_15
        have hsq : (zeroFluxTemporalDefect N b (2 * m₀) β) ^ 2 ≤ ((3 / 5 : ℝ) * d₀) ^ 2 :=
          pow_le_pow_left₀ hd₁_nn hd₁_le 2
        linarith
      · have hm2 : 2 ≤ m := by omega
        have ihm := ih hm2
        have hne_m : NeZero (2 ^ m * m₀) :=
          ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) (NeZero.ne m₀)⟩
        have hdm_nn : 0 ≤ zeroFluxTemporalDefect N b (2 ^ m * m₀) β :=
          @zeroFluxTemporalDefect_nonneg N b (2 ^ m * m₀) _ _ hne_m β
        have hpow_le1 : (1 / 5 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hdm_le : zeroFluxTemporalDefect N b (2 ^ m * m₀) β ≤ 1 / 15 := by
          have hsq : d₀ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hd₀_nn hd₀ 2
          have h1 : (27 / 25 : ℝ) * d₀ ^ 2 * (1 / 5 : ℝ) ^ (m - 2) ≤
              (27 / 25 : ℝ) * (1 / 5 : ℝ) ^ 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hpow_le1
              (pow_nonneg (by norm_num) _) (by norm_num)
          linarith
        have hrew : 2 ^ (m + 1) * m₀ = 2 * (2 ^ m * m₀) := by ring
        rw [hrew]
        have hstep := @zeroFluxTemporalDefect_double_le_three_mul_sq N b (2 ^ m * m₀) _ _ hne_m β
          (by linarith)
        calc zeroFluxTemporalDefect N b (2 * (2 ^ m * m₀)) β
            ≤ (3 * zeroFluxTemporalDefect N b (2 ^ m * m₀) β) *
                zeroFluxTemporalDefect N b (2 ^ m * m₀) β := by linarith
          _ ≤ (3 * (1 / 15 : ℝ)) * ((27 / 25 : ℝ) * d₀ ^ 2 * (1 / 5 : ℝ) ^ (m - 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdm_le (by norm_num)) ihm hdm_nn (by norm_num)
          _ = (27 / 25 : ℝ) * d₀ ^ 2 * ((1 / 5 : ℝ) * (1 / 5 : ℝ) ^ (m - 2)) := by ring
          _ = (27 / 25 : ℝ) * d₀ ^ 2 * (1 / 5 : ℝ) ^ (m - 1) := by
              rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  let E : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | 1 => d₀
    | m + 2 => d₀ + (9 / 5 : ℝ) * d₀ ^ 2 - (3 / 10 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m
  have hE_step : ∀ k : ℕ,
      E k + zeroFluxTemporalDefect N b (2 ^ k * m₀) β / (2 : ℝ) ^ k ≤ E (k + 1) := by
    intro k
    match k with
    | 0 =>
      dsimp only [E]
      rw [pow_zero, one_mul, pow_zero, div_one, zero_add]
    | 1 =>
      dsimp only [E]
      rw [pow_one, pow_one, pow_zero, mul_one]
      have hd₁ := zeroFluxTemporalDefect_double_le_three_mul_sq N b m₀ β hd₀
      linarith
    | m + 2 =>
      dsimp only [E]
      have hdm := hdj_tight (m + 2) (by omega)
      simp only [Nat.add_sub_cancel] at hdm
      have hdiv : zeroFluxTemporalDefect N b (2 ^ (m + 2) * m₀) β / (2 : ℝ) ^ (m + 2) ≤
          (27 / 100 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m := by
        have h2pow : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
        rw [h2pow, div_le_iff₀ (by positivity)]
        calc zeroFluxTemporalDefect N b (2 ^ (m + 2) * m₀) β
            ≤ (27 / 25 : ℝ) * d₀ ^ 2 * (1 / 5 : ℝ) ^ m := hdm
          _ = (27 / 100 : ℝ) * d₀ ^ 2 * ((1 / 10 : ℝ) ^ m * (2 : ℝ) ^ m) * 4 := by
              rw [← mul_pow]; norm_num; ring
          _ = (27 / 100 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m * (4 * (2 : ℝ) ^ m) := by ring
      have hslack : (27 / 100 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m ≤
          (3 / 10 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m -
            (3 / 10 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ (m + 1) := by
        have hrw : (3 / 10 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m -
            (3 / 10 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ (m + 1) =
            (27 / 100 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m := by
          rw [pow_succ]; ring
        linarith
      linarith
  have hE_le : ∀ k : ℕ, E k ≤ d₀ + 2 * d₀ ^ 2 := by
    intro k
    match k with
    | 0 => nlinarith [sq_nonneg d₀]
    | 1 => nlinarith [sq_nonneg d₀]
    | m + 2 =>
      dsimp only [E]
      have hnn : 0 ≤ (3 / 10 : ℝ) * d₀ ^ 2 * (1 / 10 : ℝ) ^ m :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by norm_num) _)
      nlinarith [sq_nonneg d₀]
  have hsector : ∀ (k : ℕ) {e : Fin 3 → ZMod N}, e ≠ 0 →
      haveI : NeZero (2 ^ k * m₀) :=
        ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) (NeZero.ne m₀)⟩
      electricFluxPartitionFunction N b (2 ^ k * m₀) β e /
          zeroFluxPartitionFunction N b (2 ^ k * m₀) β ≤
        ((1 - α) * Real.exp (E k)) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro e he
      simp only [pow_zero, one_mul, E, Real.exp_zero, mul_one, pow_one]
      have hW_pos := zeroFluxPartitionFunction_pos N b m₀ β
      rw [div_le_iff₀ hW_pos]
      exact electricFluxPartitionFunction_le_one_sub_mul_zeroFlux N b m₀ β hα_nn htwist₀ he
    | succ k ih =>
      intro e he
      have hne_k : NeZero (2 ^ k * m₀) :=
        ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) (NeZero.ne m₀)⟩
      have ihk := @ih e he
      have hrew : 2 ^ (k + 1) * m₀ = 2 * (2 ^ k * m₀) := by ring
      have hstep : electricFluxPartitionFunction N b (2 ^ (k + 1) * m₀) β e /
          zeroFluxPartitionFunction N b (2 ^ (k + 1) * m₀) β ≤
        Real.exp (2 * zeroFluxTemporalDefect N b (2 ^ k * m₀) β) *
          (electricFluxPartitionFunction N b (2 ^ k * m₀) β e /
            zeroFluxPartitionFunction N b (2 ^ k * m₀) β) ^ 2 := by
        simpa only [← hrew] using @electricFluxRatio_double_le N b (2 ^ k * m₀) _ _ hne_k β e
      have hrat_nn : 0 ≤ electricFluxPartitionFunction N b (2 ^ k * m₀) β e /
          zeroFluxPartitionFunction N b (2 ^ k * m₀) β :=
        div_nonneg (electricFluxPartitionFunction_nonneg N b (2 ^ k * m₀) β e)
          (le_of_lt (zeroFluxPartitionFunction_pos N b (2 ^ k * m₀) β))
      have hsq : (electricFluxPartitionFunction N b (2 ^ k * m₀) β e /
          zeroFluxPartitionFunction N b (2 ^ k * m₀) β) ^ 2 ≤
          (((1 - α) * Real.exp (E k)) ^ (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ hrat_nn ihk 2
      have hexp_pow : Real.exp (2 * zeroFluxTemporalDefect N b (2 ^ k * m₀) β) *
          (((1 - α) * Real.exp (E k)) ^ (2 ^ k)) ^ 2 =
          ((1 - α) * Real.exp (E k + zeroFluxTemporalDefect N b (2 ^ k * m₀) β / (2 : ℝ) ^ k)) ^
            (2 ^ (k + 1)) := by
        have hp2 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        rw [hp2, ← pow_mul, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have hexp_add : Real.exp (2 * zeroFluxTemporalDefect N b (2 ^ k * m₀) β) *
            Real.exp (((2 ^ k * 2 : ℕ) : ℝ) * E k) =
            Real.exp (((2 ^ k * 2 : ℕ) : ℝ) *
              (E k + zeroFluxTemporalDefect N b (2 ^ k * m₀) β / (2 : ℝ) ^ k)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
          field_simp [h2k_ne]
          ring
        calc Real.exp (2 * zeroFluxTemporalDefect N b (2 ^ k * m₀) β) *
              ((1 - α) ^ (2 ^ k * 2) * Real.exp (((2 ^ k * 2 : ℕ) : ℝ) * E k))
            = (1 - α) ^ (2 ^ k * 2) *
                (Real.exp (2 * zeroFluxTemporalDefect N b (2 ^ k * m₀) β) *
                  Real.exp (((2 ^ k * 2 : ℕ) : ℝ) * E k)) := by ring
          _ = (1 - α) ^ (2 ^ k * 2) *
                Real.exp (((2 ^ k * 2 : ℕ) : ℝ) *
                  (E k + zeroFluxTemporalDefect N b (2 ^ k * m₀) β / (2 : ℝ) ^ k)) := by
              rw [hexp_add]
      calc electricFluxPartitionFunction N b (2 ^ (k + 1) * m₀) β e /
            zeroFluxPartitionFunction N b (2 ^ (k + 1) * m₀) β
          ≤ Real.exp (2 * zeroFluxTemporalDefect N b (2 ^ k * m₀) β) *
              (((1 - α) * Real.exp (E k)) ^ (2 ^ k)) ^ 2 :=
            le_trans hstep (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _))
        _ = ((1 - α) * Real.exp (E k +
              zeroFluxTemporalDefect N b (2 ^ k * m₀) β / (2 : ℝ) ^ k)) ^ (2 ^ (k + 1)) := hexp_pow
        _ ≤ ((1 - α) * Real.exp (E (k + 1))) ^ (2 ^ (k + 1)) :=
            pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hE_step k)) (by linarith)) _
  -- Sum over all `N³ - 1` nonzero sectors `e ≠ 0`
  have hne_r : NeZero (2 ^ r * m₀) :=
    ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) (NeZero.ne m₀)⟩
  have hW_pos : 0 < zeroFluxPartitionFunction N b (2 ^ r * m₀) β :=
    zeroFluxPartitionFunction_pos N b (2 ^ r * m₀) β
  have hsum_Z := @sum_electricFluxPartitionFunction_eq N b (2 ^ r * m₀) _ _ hne_r β
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 3 → ZMod N)),
    electricFluxPartitionFunction_zero] at hsum_Z
  have hη_eq : @centerFluxRelativeExcess N b (2 ^ r * m₀) _ _ hne_r β =
      ∑ e ∈ Finset.univ.erase (0 : Fin 3 → ZMod N),
        electricFluxPartitionFunction N b (2 ^ r * m₀) β e /
          zeroFluxPartitionFunction N b (2 ^ r * m₀) β := by
    unfold centerFluxRelativeExcess
    rw [← hsum_Z, ← Finset.sum_div]
    have hW_ne : zeroFluxPartitionFunction N b (2 ^ r * m₀) β ≠ 0 := ne_of_gt hW_pos
    field_simp [hW_ne]
    ring
  rw [hη_eq]
  have hcard_erase : ((Finset.univ.erase (0 : Fin 3 → ZMod N)).card : ℝ) = (N : ℝ) ^ 3 - 1 := by
    have h1 : (Finset.univ.erase (0 : Fin 3 → ZMod N)).card =
        Fintype.card (Fin 3 → ZMod N) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card (Fin 3 → ZMod N) := Fintype.card_pos
    rw [h1, Nat.cast_sub hpos, Fintype.card_pi]
    simp [ZMod.card, pow_three]
  calc ∑ e ∈ Finset.univ.erase (0 : Fin 3 → ZMod N),
        electricFluxPartitionFunction N b (2 ^ r * m₀) β e /
          zeroFluxPartitionFunction N b (2 ^ r * m₀) β
      ≤ ∑ _e ∈ Finset.univ.erase (0 : Fin 3 → ZMod N),
          ((1 - α) * Real.exp (E r)) ^ (2 ^ r) :=
        Finset.sum_le_sum fun e he => hsector r (Finset.mem_erase.mp he).1
    _ = ((N : ℝ) ^ 3 - 1) * ((1 - α) * Real.exp (E r)) ^ (2 ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    _ ≤ ((N : ℝ) ^ 3 - 1) * ((1 - α) * Real.exp (d₀ + 2 * d₀ ^ 2)) ^ (2 ^ r) := by
        have hN3_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
          one_le_pow₀ (by exact_mod_cast NeZero.pos N)
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hE_le r)) (by linarith)) _)
          (by linarith)


/-! ## Section 3: Periodic-to-Open-Cap Variational Deflation Theorem -/

/-- **Abstract Open-Cap Variational Lower Bound on `√T₄` & Upper Bound on `log T₂ - (1/2) log T₄`**:
For any continuous positive symmetric kernel `K` on a compact probability space `(S, μ)` and any
continuous non-negative trial state `ψ : S → ℝ` (`ψ ≥ 0`, `∃ x, 0 < ψ x`),
`log T₂ - (1/2) log T₄ ≤ log(T₂ * ∫ ψ² ∂μ / ∫ (K ψ)² ∂μ)`. -/
theorem symmetricKernel_partitionDefect_le_log_traceTwo_mul_trial_div
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x)
    {ψ : S → ℝ} (hψ_c : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_pos : 0 < ∫ x : S, (ψ x) ^ 2 ∂μ) :
    let K₂ := kernelCompose μ K K
    let T₂ := ∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x : S, ∫ z : S, (K₂ x z) ^ 2 ∂μ ∂μ
    Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄ ≤
      Real.log (T₂ * (∫ x : S, (ψ x) ^ 2 ∂μ) /
        (∫ x : S, (kernelApply μ K ψ x) ^ 2 ∂μ)) := by
  intro K₂ T₂ T₄
  set c := Real.sqrt (∫ x : S, (ψ x) ^ 2 ∂μ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hψ_pos
  have hc_sq : c ^ 2 = ∫ x : S, (ψ x) ^ 2 ∂μ := Real.sq_sqrt (le_of_lt hψ_pos)
  let ϕ : S → ℝ := fun x => ψ x / c
  have hϕ_c : Continuous ϕ := hψ_c.div_const c
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x => div_nonneg (hψ_nn x) (le_of_lt hc_pos)
  have hϕ_norm : (∫ x : S, (ϕ x) ^ 2 ∂μ) = 1 := by
    have hpt : (fun x : S => (ϕ x) ^ 2) = fun x => c⁻¹ ^ 2 * (ψ x) ^ 2 := by
      funext x; dsimp only [ϕ]; ring
    rw [hpt, integral_const_mul, ← hc_sq]
    field_simp [ne_of_gt hc_pos]
  have hdef := symmetricKernel_partitionDefect_le_log_one_add_ortho_sq_div
    μ K hK_c hK_pos hK_symm hϕ_c hϕ_nn hϕ_norm
  dsimp only at hdef
  have hpyth := integral_kernel_sq_eq_add_ortho_sq μ hK_c hϕ_c hϕ_norm
  -- Check denominator `∫ (kernelApply μ K ϕ x)² = c⁻² * ∫ (kernelApply μ K ψ x)² > 0`
  have hKϕ_eq : ∀ x : S, kernelApply μ K ϕ x = kernelApply μ K ψ x / c := by
    intro x
    unfold kernelApply
    dsimp only [ϕ]
    have hpt : (fun y : S => K x y * (ψ y / c)) = fun y => (K x y * ψ y) / c := by
      funext y; ring
    rw [hpt, integral_div]
  have hKψ_c : Continuous (kernelApply μ K ψ) := continuous_kernelApply μ hK_c hψ_c
  -- Positivity of `∫ (K ψ)²`: pick min of `K(x, ·)` and integrate against `ψ`
  have hKψ_pos_pt : ∀ x : S, 0 < kernelApply μ K ψ x := by
    intro x
    have hKx_c : Continuous (fun y : S => K x y) :=
      (hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
    obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hKx_c.continuousOn
    obtain ⟨yM, _, hyM⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hψ_c.continuousOn
    -- Since `0 < ∫ ψ² ≤ (ψ yM)²`, `0 < ψ yM`
    have hψM_pos : 0 < ψ yM := by
      by_contra hle0
      have h0 : ∀ y : S, (ψ y) ^ 2 = 0 := by
        intro y
        have h1 : ψ y ≤ 0 := le_trans (hyM (Set.mem_univ y)) (le_of_not_gt hle0)
        have h2 : ψ y = 0 := le_antisymm h1 (hψ_nn y)
        simp [h2]
      simp_rw [h0] at hψ_pos
      simp at hψ_pos
    -- Also `∫ ψ > 0` because `(ψ y)² ≤ ψ yM * ψ y`
    have hint_ψ_pos : 0 < ∫ y : S, ψ y ∂μ := by
      have hle_sq : ∀ y : S, (ψ y) ^ 2 ≤ ψ yM * ψ y := by
        intro y
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hyM (Set.mem_univ y)) (hψ_nn y)
      have hi_le : (∫ y : S, (ψ y) ^ 2 ∂μ) ≤ ∫ y : S, ψ yM * ψ y ∂μ :=
        integral_mono
          ((hψ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul hψ_c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hle_sq
      rw [integral_const_mul] at hi_le
      nlinarith
    have hpt_ge : ∀ y : S, K x ym * ψ y ≤ K x y * ψ y :=
      fun y => mul_le_mul_of_nonneg_right (hym (Set.mem_univ y)) (hψ_nn y)
    have hint_ge : (∫ y : S, K x ym * ψ y ∂μ) ≤ kernelApply μ K ψ x :=
      integral_mono
        ((continuous_const.mul hψ_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hKx_c.mul hψ_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hpt_ge
    rw [integral_const_mul] at hint_ge
    exact lt_of_lt_of_le (mul_pos (hK_pos x ym) hint_ψ_pos) hint_ge
  have hKψ_sq_pos : 0 < ∫ x : S, (kernelApply μ K ψ x) ^ 2 ∂μ := by
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) (hKψ_c.pow 2).continuousOn
    have hle : (∫ _x : S, (kernelApply μ K ψ xm) ^ 2 ∂μ) ≤
        ∫ x : S, (kernelApply μ K ψ x) ^ 2 ∂μ :=
      integral_mono (integrable_const _)
        ((hKψ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun x => hxm (Set.mem_univ x))
    have hconst : (∫ _x : S, (kernelApply μ K ψ xm) ^ 2 ∂μ) = (kernelApply μ K ψ xm) ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hKψ_pos_pt xm)) (hconst ▸ hle)
  have hdenom_eq : (∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ) =
      (∫ x : S, (kernelApply μ K ψ x) ^ 2 ∂μ) / (∫ x : S, (ψ x) ^ 2 ∂μ) := by
    have hpt : (fun x : S => (kernelApply μ K ϕ x) ^ 2) =
        fun x => (kernelApply μ K ψ x) ^ 2 / c ^ 2 := by
      funext x; rw [hKϕ_eq x, div_pow]
    rw [hpt, integral_div, hc_sq]
  have hKϕ_sq_pos : 0 < ∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ := by
    rw [hdenom_eq]; exact div_pos hKψ_sq_pos hψ_pos
  have h1_add : 1 + (∫ x : S, ∫ y : S, (K x y - kernelApply μ K ϕ x * ϕ y) ^ 2 ∂μ ∂μ) /
      (∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ) =
      T₂ / (∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ) := by
    have hne : (∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ) ≠ 0 := ne_of_gt hKϕ_sq_pos
    dsimp only [T₂]
    rw [hpyth]
    field_simp [hne]
  rw [h1_add, hdenom_eq, div_div_eq_mul_div] at hdef
  exact hdef

/-- **Periodic-to-Open-Cap Variational Deflation Bound for `zeroFluxTemporalDefect`**:
For every open-cap thickness `q ≥ 1` and every continuous non-negative boundary cap weight
`ξ : CombLoop3DConfig N b → ℝ` (`ξ ≥ 0`, `0 < ∫ ξ² ∂μL`), setting `ψ_q = K_{red, q} ξ` yields
`zeroFluxTemporalDefect N b m β ≤ log(Z_N^{(0)}(2m) * ∫ (K_{red, q} ξ)² / ∫ (K_{red, m + q} ξ)²)`,
comparing the periodic `2m`-torus directly against an **open-time** cylinder of length `2m + 2q`
with free temporal endpoints (`b₁([-q, 2m + q]) = 0`). -/
theorem zeroFluxTemporalDefect_le_log_periodic_mul_openCap_div
    (N b m q : ℕ) [NeZero N] [NeZero b] [NeZero m] [NeZero q] (β : ℝ)
    {ξ : CombLoop3DConfig N b → ℝ} (hξ_c : Continuous ξ) (hξ_nn : ∀ w, 0 ≤ ξ w)
    (hξ_pos : 0 < ∫ w : CombLoop3DConfig N b, (ξ w) ^ 2 ∂(combLoopHaar N b)) :
    let μL := combLoopHaar N b
    let ψ_q := kernelApply μL (zeroFluxReducedLoopKernel N b q β) ξ
    let ψ_mq := kernelApply μL (zeroFluxReducedLoopKernel N b (m + q) β) ξ
    zeroFluxTemporalDefect N b m β ≤
      Real.log (zeroFluxPartitionFunction N b m β *
        (∫ w : CombLoop3DConfig N b, (ψ_q w) ^ 2 ∂μL) /
        (∫ w : CombLoop3DConfig N b, (ψ_mq w) ^ 2 ∂μL)) := by
  intro μL ψ_q ψ_mq
  have hKq_c := continuous_zeroFluxReducedLoopKernel N b q β
  have hψq_c : Continuous ψ_q := continuous_kernelApply μL hKq_c hξ_c
  have hψq_nn : ∀ w, 0 ≤ ψ_q w := fun w =>
    integral_nonneg fun w' =>
      mul_nonneg (le_of_lt (zeroFluxReducedLoopKernel_pos N b q β w w')) (hξ_nn w')
  -- Positivity of `∫ ψ_q²`
  have hψq_pos : 0 < ∫ w : CombLoop3DConfig N b, (ψ_q w) ^ 2 ∂μL := by
    obtain ⟨yM, _, hyM⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set (CombLoop3DConfig N b)).Nonempty) hξ_c.continuousOn
    have hξM_pos : 0 < ξ yM := by
      by_contra hle0
      have h0 : ∀ y, (ξ y) ^ 2 = 0 := fun y => by
        have h1 : ξ y = 0 := le_antisymm (le_trans (hyM (Set.mem_univ y)) (le_of_not_gt hle0)) (hξ_nn y)
        simp [h1]
      simp_rw [h0] at hξ_pos; simp at hξ_pos
    have hint_ξ_pos : 0 < ∫ y, ξ y ∂μL := by
      have hi : (∫ y, (ξ y) ^ 2 ∂μL) ≤ ∫ y, ξ yM * ξ y ∂μL :=
        integral_mono
          ((hξ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul hξ_c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (fun y => by rw [sq]; exact mul_le_mul_of_nonneg_right (hyM (Set.mem_univ y)) (hξ_nn y))
      rw [integral_const_mul] at hi; nlinarith
    have hpt_pos : ∀ w, 0 < ψ_q w := fun w => by
      have hKw_c : Continuous (fun y => zeroFluxReducedLoopKernel N b q β w y) :=
        (hKq_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
      obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn
        (Set.univ_nonempty : (Set.univ : Set (CombLoop3DConfig N b)).Nonempty) hKw_c.continuousOn
      have hi : (∫ y, zeroFluxReducedLoopKernel N b q β w ym * ξ y ∂μL) ≤ ψ_q w :=
        integral_mono
          ((continuous_const.mul hξ_c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hKw_c.mul hξ_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (fun y => mul_le_mul_of_nonneg_right (hym (Set.mem_univ y)) (hξ_nn y))
      rw [integral_const_mul] at hi
      exact lt_of_lt_of_le (mul_pos (zeroFluxReducedLoopKernel_pos N b q β w ym) hint_ξ_pos) hi
    obtain ⟨wm, _, hwm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set (CombLoop3DConfig N b)).Nonempty)
      (hψq_c.pow 2).continuousOn
    have hle : (∫ _w, (ψ_q wm) ^ 2 ∂μL) ≤ ∫ w, (ψ_q w) ^ 2 ∂μL :=
      integral_mono (integrable_const _)
        ((hψq_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun w => hwm (Set.mem_univ w))
    have hc : (∫ _w, (ψ_q wm) ^ 2 ∂μL) = (ψ_q wm) ^ 2 := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hpt_pos wm)) (hc ▸ hle)
  -- Semigroup composition `kernelApply μL K_{red, m} ψ_q = ψ_{m + q}`
  have hcomp_apply : kernelApply μL (zeroFluxReducedLoopKernel N b m β) ψ_q = ψ_mq := by
    funext w₀
    dsimp only [ψ_q, ψ_mq, kernelApply]
    have hKm_c := continuous_zeroFluxReducedLoopKernel N b m β
    have hf_c : Continuous (fun p : CombLoop3DConfig N b × CombLoop3DConfig N b =>
        zeroFluxReducedLoopKernel N b m β w₀ p.1 *
          (zeroFluxReducedLoopKernel N b q β p.1 p.2 * ξ p.2)) :=
      ((hKm_c.comp (continuous_const.prodMk continuous_fst)).mul
        ((hKq_c.mul (hξ_c.comp continuous_snd)))).congr fun ⟨_, _⟩ => rfl
    have hint : Integrable (fun p : CombLoop3DConfig N b × CombLoop3DConfig N b =>
        zeroFluxReducedLoopKernel N b m β w₀ p.1 *
          (zeroFluxReducedLoopKernel N b q β p.1 p.2 * ξ p.2)) (μL.prod μL) :=
      hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlhs : (∫ w₁, zeroFluxReducedLoopKernel N b m β w₀ w₁ *
        (∫ w₂, zeroFluxReducedLoopKernel N b q β w₁ w₂ * ξ w₂ ∂μL) ∂μL) =
        ∫ w₁, ∫ w₂, zeroFluxReducedLoopKernel N b m β w₀ w₁ *
          (zeroFluxReducedLoopKernel N b q β w₁ w₂ * ξ w₂) ∂μL ∂μL := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w₁ => ?_)
      dsimp only
      rw [← integral_const_mul]
    rw [hlhs, MeasureTheory.integral_integral_swap hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₂ => ?_)
    dsimp only
    have hassoc : (fun w₁ => zeroFluxReducedLoopKernel N b m β w₀ w₁ *
        (zeroFluxReducedLoopKernel N b q β w₁ w₂ * ξ w₂)) =
        fun w₁ => (zeroFluxReducedLoopKernel N b m β w₀ w₁ *
          zeroFluxReducedLoopKernel N b q β w₁ w₂) * ξ w₂ := by
      funext w₁; ring
    rw [hassoc, integral_mul_const]
    congr 1
    exact (zeroFluxReducedLoopKernel_add N b m q β w₀ w₂).symm
  have hbound := symmetricKernel_partitionDefect_le_log_traceTwo_mul_trial_div
    μL (zeroFluxReducedLoopKernel N b m β)
    (continuous_zeroFluxReducedLoopKernel N b m β)
    (zeroFluxReducedLoopKernel_pos N b m β)
    (zeroFluxReducedLoopKernel_symm N b m β)
    hψq_c hψq_nn hψq_pos
  dsimp only at hbound
  rw [hcomp_apply] at hbound
  unfold zeroFluxTemporalDefect
  rw [zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq N b m β,
    zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq N b m β]
  exact hbound

end TruthMines.YangMills4DMassGap
