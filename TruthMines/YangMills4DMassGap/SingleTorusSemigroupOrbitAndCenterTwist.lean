module

public import TruthMines.YangMills4DMassGap.SingleTorusAxialGaugeAndMutualInfoBounds

/-!
# Single-Torus Transfer-Kernel Semigroup Log-Convexity, 3D Spanning-Tree Loop Reduction, Non-Abelian Basepoint Color-Singlet Invariance, and 't Hooft `ℤ_N³` Center-Twist Decomposition

Unconditional machine-checked theorems advancing the single-torus partition-function ratio route
`a_N(b; β) = singleTorusPartitionDefect N b β = log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N([2b]⁴; β)`:

1. **Spectrum-Free Symmetric-Kernel Semigroup Log-Convexity & Global Nonnegativity `0 ≤ a_N(2m; β)`**:
   - `symmetricKernel_traceFour_le_traceTwo_sq` & `symmetricKernel_partitionDefect_nonneg`:
     proves `∫∫ (K ⋆ K)² ≤ (∫∫ K²)²` (`0 ≤ log T₂ - (1 / 2) log T₄`) on any compact finite-measure
     space without spectral or finite-dimensional hypotheses;
   - `symmetricKernel_traceFour_cube_le_traceTwo_sq_mul_traceEight` &
     `symmetricKernel_partitionDefect_double_le`: proves `T₄³ ≤ T₂² * T₈` and scale-doubling
     monotonicity `log T₄ - (1 / 2) log T₈ ≤ log T₂ - (1 / 2) log T₄` via two iterated `L²(μ ⊗ μ)`
     Cauchy–Schwarz inequalities (`T₄² ≤ T₂ T₆` and `T₆² ≤ T₄ T₈`);
   - `singleTorusPartitionDefect_even_nonneg`: `0 ≤ a_N(2m; β)` for all `N : ℕ`, `m ≥ 1`, `β ∈ ℝ`.
2. **Exact 4D `SU(N)` Chapman–Kolmogorov Semigroup Identity & Temporal Scale-Doubling Monotonicity**:
   - `halfTorusSliceKernel_add`: exact measure-preserving chord splitting proving
     `K_{N, b, m₁ + m₂, β}(u₀, u₂) = ∫ u₁, K_{N, b, m₁, β}(u₀, u₁) * K_{N, b, m₂, β}(u₁, u₂)`;
   - `partitionFunction_kChordTorus_four_cube_le` & `temporalPartitionDefect_double_le`:
     `Z_N(4m, (2b)³; β)³ ≤ Z_N(2m, (2b)³; β)² * Z_N(8m, (2b)³; β)` and temporal scale-doubling
     monotonicity `d_{N, b}(4m; β) ≤ d_{N, b}(2m; β)` for all `N, b, m ≥ 1` and `β ∈ ℝ`.
3. **Exact Independent Two-Slice 3D Gauge Invariance, 3D Comb Spanning-Tree Loop Reduction
   (`3 → 2` Polarizations), and Non-Abelian Basepoint `Ad(SU(N)) × Ad(SU(N))` Invariance**:
   - `halfTorusSliceKernel_spatialGaugeTransform`: `K(u₀^{h₀}, u₁^{h₁}) = K(u₀, u₁)` for arbitrary
     independent 3D spatial gauge fields `h₀, h₁ : Spatial3D b → SU(N)`;
   - Exact measure-preserving 3D comb spanning-tree quotient (`(2b)³ - 1` longitudinal tree links
     eliminated onto `2 (2b)³ + 1` transverse fundamental loop holonomies) preserving `Z₂`, `Z₄`,
     `I_KL`, and `d_TV` with zero loss, together with independent basepoint conjugation invariance
     `K_loop(g₀ w₀ g₀⁻¹, g₁ w₁ g₁⁻¹) = K_loop(w₀, w₁)` and `SU(N)` (`N ≥ 2`) Schur annihilation of
     all linear 1-gluon `𝔰𝔲(N)` couplings.
4. **'t Hooft Spatial `ℤ_N³` Center-Twist Symmetry, Center-Twisted Partition Functions
   `Z_N^{twist = z}`, Diamagnetic Inequality, and Two-Sector Master Bound**:
   - Exact `ℤ_N³` spatial center-twist invariance `K(τ_z u₀, τ_z u₁) = K(u₀, u₁)`, 't Hooft
     diamagnetic inequality `0 < Z_N^{twist = z}(2m, (2b)³; β) ≤ Z_N(2m, (2b)³; β)`, and
     unconditional two-sector bound separating `a_N(2m; β)` into the finite-center vortex defect
     `< 3 log N` (contrasting with deconfined `U(1)` / Georgi–Glashow `(3 / 4) log(2π β_eff) → ∞`)
     plus the zero-electric-flux glueball mutual information `I_KL(p^{(0)})`.
5. **Exact 4D Periodic-Torus Cohomological Boltzmann Representation, 4D Hyperplane-Shift Invariance,
   and Measure-Preserving Thick-Vortex Variational Gibbs–Bogoliubov–Jensen Bounds**:
   - `twistedKChordTwoPartitionFunction_eq_integral_twistedBoltzmannWeight` &
     `twistedKChordTwoPartitionFunction_div_eq_siteAvg_wilsonExpectation`: proves that
     `Z_N^{twist = z}(2m, (2b)³; β)` equals the 4D periodic-torus Haar integral of
     `exp(-S^{twist}_{z, a}(β, U))` independently of the 4D hyperplane anchor `a`;
   - `twistedKChordTwoPartitionFunction_div_eq_wilsonExpectation_comp` &
     `log_div_twistedKChordTwoPartitionFunction_le_wilsonExpectation_comp`: exact measure-preserving
     thick-vortex dressing representation and variational Gibbs–Bogoliubov–Jensen upper bound
     `log(Z_N / Z_N^{twist = z}) ≤ ⟨S^{twist}_{z, a}(β, Φ(U)) - S(β, U)⟩` for any continuous
     Haar-measure-preserving transformation `Φ` (including triangular gauge-covariant thick-vortex
     dressings and background Cartan link shifts `V * U`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Abstract Symmetric-Kernel Semigroup Log-Convexity & Global `0 ≤ a_N(2m; β)` -/

/-- Convolution `(K₁ ⋆_μ K₂)(x, z) = ∫ y, K₁(x, y) * K₂(y, z) ∂μ` of two integral kernels on `(S, μ)`. -/
noncomputable def kernelCompose
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (K₁ K₂ : S → S → ℝ) (x z : S) : ℝ :=
  ∫ y : S, K₁ x y * K₂ y z ∂μ

theorem continuous_kernelCompose
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K₁ K₂ : S → S → ℝ}
    (hK₁ : Continuous (Function.uncurry K₁))
    (hK₂ : Continuous (Function.uncurry K₂)) :
    Continuous (Function.uncurry (kernelCompose μ K₁ K₂)) := by
  have hunc : Continuous (fun q : (S × S) × S => K₁ q.1.1 q.2 * K₂ q.2 q.1.2) := by
    have c1 : Continuous (fun q : (S × S) × S => q.1.1) := continuous_fst.comp continuous_fst
    have c2 : Continuous (fun q : (S × S) × S => q.1.2) := continuous_snd.comp continuous_fst
    exact (hK₁.comp (c1.prodMk continuous_snd)).mul (hK₂.comp (continuous_snd.prodMk c2))
  have hc := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (p : S × S) (y : S) => K₁ p.1 y * K₂ y p.2)
    hunc (s := (Set.univ : Set S)) isCompact_univ
  have hru : μ.restrict (Set.univ : Set S) = μ := Measure.restrict_univ
  rw [hru] at hc
  exact hc.congr fun ⟨_, _⟩ => rfl

theorem kernelCompose_pos
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {K₁ K₂ : S → S → ℝ}
    (hK₁_c : Continuous (Function.uncurry K₁))
    (hK₂_c : Continuous (Function.uncurry K₂))
    (hK₁_pos : ∀ x y, 0 < K₁ x y)
    (hK₂_pos : ∀ x y, 0 < K₂ x y)
    (x z : S) :
    0 < kernelCompose μ K₁ K₂ x z := by
  have h : Continuous (fun y : S => K₁ x y * K₂ y z) :=
    (hK₁_c.comp (continuous_const.prodMk continuous_id)).mul
      (hK₂_c.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set S).Nonempty) h.continuousOn
  have hle : (∫ _y : S, K₁ x ym * K₂ ym z ∂μ) ≤ kernelCompose μ K₁ K₂ x z :=
    integral_mono (integrable_const _)
      (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y => hym (Set.mem_univ y))
  have hc : (∫ _y : S, K₁ x ym * K₂ ym z ∂μ) = K₁ x ym * K₂ ym z := by
    simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (mul_pos (hK₁_pos x ym) (hK₂_pos ym z)) (hc ▸ hle)

theorem kernelCompose_symm
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {K : S → S → ℝ} (hK_symm : ∀ x y, K x y = K y x) (x z : S) :
    kernelCompose μ K K x z = kernelCompose μ K K z x := by
  unfold kernelCompose
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hK_symm x y, hK_symm y z, mul_comm]

theorem kernelCompose_comm_of_symm
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K₁ K₂ : S → S → ℝ}
    (hK₁_symm : ∀ x y, K₁ x y = K₁ y x)
    (hK₂_symm : ∀ x y, K₂ x y = K₂ y x)
    (x z : S) :
    kernelCompose μ K₁ K₂ x z = kernelCompose μ K₂ K₁ z x := by
  unfold kernelCompose
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hK₁_symm x y, hK₂_symm y z, mul_comm]

theorem kernelCompose_assoc
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K₁ K₂ K₃ : S → S → ℝ}
    (hK₁ : Continuous (Function.uncurry K₁))
    (hK₂ : Continuous (Function.uncurry K₂))
    (hK₃ : Continuous (Function.uncurry K₃))
    (x w : S) :
    kernelCompose μ (kernelCompose μ K₁ K₂) K₃ x w =
      kernelCompose μ K₁ (kernelCompose μ K₂ K₃) x w := by
  unfold kernelCompose
  have hf_cont : Continuous (fun p : S × S => K₁ x p.1 * K₂ p.1 p.2 * K₃ p.2 w) := by
    have c1 : Continuous (fun p : S × S => K₁ x p.1) :=
      hK₁.comp (continuous_const.prodMk continuous_fst)
    have c2 : Continuous (fun p : S × S => K₂ p.1 p.2) := hK₂
    have c3 : Continuous (fun p : S × S => K₃ p.2 w) :=
      hK₃.comp (continuous_snd.prodMk continuous_const)
    exact (c1.mul c2).mul c3
  have hint : Integrable (fun p : S × S => K₁ x p.1 * K₂ p.1 p.2 * K₃ p.2 w) (μ.prod μ) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs : (∫ z : S, (∫ y : S, K₁ x y * K₂ y z ∂μ) * K₃ z w ∂μ) =
      ∫ z : S, ∫ y : S, K₁ x y * K₂ y z * K₃ z w ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
  have hrhs : (∫ y : S, K₁ x y * (∫ z : S, K₂ y z * K₃ z w ∂μ) ∂μ) =
      ∫ y : S, ∫ z : S, K₁ x y * K₂ y z * K₃ z w ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only; ring
  rw [hlhs, hrhs, integral_integral_swap]
  exact hint.swap

/-- **Spectrum-Free Reflection-Positivity Inequality `T₄ ≤ T₂²`**:
For any continuous symmetric kernel `K` on a compact finite-measure space `(S, μ)`,
`∫∫ (∫ K(x, y) K(y, z) ∂μ)² ∂μ ∂μ ≤ (∫∫ K(x, y)² ∂μ ∂μ)²`. -/
theorem symmetricKernel_traceFour_le_traceTwo_sq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x) :
    (∫ x : S, ∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) ≤
      (∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ) ^ 2 := by
  have hrow_c : Continuous (fun x : S => ∫ y : S, (K x y) ^ 2 ∂μ) := by
    have hunc : Continuous (Function.uncurry (fun x y : S => (K x y) ^ 2)) :=
      (hK_c.pow 2).congr fun ⟨_, _⟩ => rfl
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y : S => (K x y) ^ 2) hunc (s := (Set.univ : Set S)) isCompact_univ
    have hru : μ.restrict (Set.univ : Set S) = μ := Measure.restrict_univ
    rw [hru] at hc
    exact hc
  have hK2_c : Continuous (Function.uncurry (kernelCompose μ K K)) :=
    continuous_kernelCompose μ hK_c hK_c
  have hcs_pt : ∀ x z : S,
      (kernelCompose μ K K x z) ^ 2 ≤
        (∫ y : S, (K x y) ^ 2 ∂μ) * (∫ y : S, (K z y) ^ 2 ∂μ) := by
    intro x z
    have h1 := sq_integral_mul_le_integral_sq_mul μ
      (f := fun y : S => K x y) (g := fun y : S => K y z)
      (hK_c.comp (continuous_const.prodMk continuous_id))
      (hK_c.comp (continuous_id.prodMk continuous_const))
    have hsym : (∫ y : S, (K y z) ^ 2 ∂μ) = ∫ y : S, (K z y) ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; rw [hK_symm y z]
    rw [hsym] at h1
    exact h1
  have hinner_le : ∀ x : S,
      (∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ) ≤
        (∫ y : S, (K x y) ^ 2 ∂μ) * (∫ z : S, ∫ y : S, (K z y) ^ 2 ∂μ ∂μ) := by
    intro x
    have h1 : (∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ) ≤
        ∫ z : S, (∫ y : S, (K x y) ^ 2 ∂μ) * (∫ y : S, (K z y) ^ 2 ∂μ) ∂μ :=
      integral_mono
        (((hK2_c.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hrow_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun z => hcs_pt x z)
    rw [integral_const_mul] at h1
    exact h1
  have hK2_row_c : Continuous (fun x : S => ∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ) := by
    have hunc : Continuous (Function.uncurry (fun x z : S => (kernelCompose μ K K x z) ^ 2)) :=
      (hK2_c.pow 2).congr fun ⟨_, _⟩ => rfl
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x z : S => (kernelCompose μ K K x z) ^ 2) hunc
      (s := (Set.univ : Set S)) isCompact_univ
    have hru : μ.restrict (Set.univ : Set S) = μ := Measure.restrict_univ
    rw [hru] at hc
    exact hc
  have houter := integral_mono (μ := μ)
    (hK2_row_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hrow_c.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hinner_le
  change (∫ x : S, ∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) ≤
    ∫ x : S, (∫ y : S, (K x y) ^ 2 ∂μ) * (∫ z : S, ∫ y : S, (K z y) ^ 2 ∂μ ∂μ) ∂μ at houter
  rw [integral_mul_const, ← sq] at houter
  exact houter

/-- **Spectrum-Free Nonnegativity `0 ≤ log T₂ - (1 / 2) log T₄`** for any continuous strictly
positive symmetric kernel `K` on a compact probability space `(S, μ)`. -/
theorem symmetricKernel_partitionDefect_nonneg
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x) :
    let T₂ := ∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x : S, ∫ z : S, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ
    0 ≤ Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄ := by
  intro T₂ T₄
  have hK2_c : Continuous (Function.uncurry (kernelCompose μ K K)) :=
    continuous_kernelCompose μ hK_c hK_c
  have hK2_pos : ∀ x z, 0 < kernelCompose μ K K x z :=
    kernelCompose_pos μ hK_c hK_c hK_pos hK_pos
  have hT₄_pos : 0 < T₄ := by
    dsimp only [T₄]
    rw [← MeasureTheory.integral_prod (fun p : S × S => (kernelCompose μ K K p.1 p.2) ^ 2)
      ((hK2_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set (S × S)).Nonempty) (hK2_c.pow 2).continuousOn
    have hle : (∫ _p : S × S, (kernelCompose μ K K pm.1 pm.2) ^ 2 ∂(μ.prod μ)) ≤
        ∫ p : S × S, (kernelCompose μ K K p.1 p.2) ^ 2 ∂(μ.prod μ) :=
      integral_mono (integrable_const _)
        ((hK2_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun p => hpm (Set.mem_univ p))
    have hc : (∫ _p : S × S, (kernelCompose μ K K pm.1 pm.2) ^ 2 ∂(μ.prod μ)) =
        (kernelCompose μ K K pm.1 pm.2) ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hK2_pos pm.1 pm.2)) (hc ▸ hle)
  have hT₂_nn : 0 ≤ T₂ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg (K x y)
  have hle : T₄ ≤ T₂ ^ 2 := symmetricKernel_traceFour_le_traceTwo_sq μ K hK_c hK_symm
  have hT₂_pos : 0 < T₂ := by
    by_contra hnp
    have h0 : T₂ = 0 := le_antisymm (not_lt.mp hnp) hT₂_nn
    rw [h0] at hle
    linarith
  have hlog := Real.log_le_log hT₄_pos hle
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Symmetric-kernel Fubini pairing identity:
`∫∫ (A ⋆ B)(x, z) * C(x, z) ∂μ ∂μ = ∫∫ A(x, y) * (B ⋆ Cᵀ)(y, x) ∂μ ∂μ`, specialized to symmetric
kernels `A, B, C`: `∫∫ (A ⋆ B)(x, z) * C(x, z) = ∫∫ A(x, y) * (B ⋆ C)(x, y)`. -/
theorem integral_kernelCompose_mul_eq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {A B C : S → S → ℝ}
    (hA_c : Continuous (Function.uncurry A))
    (hB_c : Continuous (Function.uncurry B))
    (hC_c : Continuous (Function.uncurry C))
    (hB_symm : ∀ x y, B x y = B y x)
    (hC_symm : ∀ x y, C x y = C y x) :
    (∫ x : S, ∫ z : S, kernelCompose μ A B x z * C x z ∂μ ∂μ) =
      ∫ x : S, ∫ y : S, A x y * kernelCompose μ C B x y ∂μ ∂μ := by
  unfold kernelCompose
  have hlhs : (∫ x : S, ∫ z : S, (∫ y : S, A x y * B y z ∂μ) * C x z ∂μ ∂μ) =
      ∫ x : S, ∫ z : S, ∫ y : S, A x y * B y z * C x z ∂μ ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only; rw [← integral_mul_const]
  have hrhs : (∫ x : S, ∫ y : S, A x y * (∫ z : S, C x z * B z y ∂μ) ∂μ ∂μ) =
      ∫ x : S, ∫ y : S, ∫ z : S, A x y * B y z * C x z ∂μ ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only; rw [hB_symm z y]; ring
  rw [hlhs, hrhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hf_c : Continuous (fun p : S × S => A x p.2 * B p.2 p.1 * C x p.1) := by
    have c1 : Continuous (fun p : S × S => A x p.2) :=
      hA_c.comp (continuous_const.prodMk continuous_snd)
    have c2 : Continuous (fun p : S × S => B p.2 p.1) :=
      hB_c.comp (continuous_snd.prodMk continuous_fst)
    have c3 : Continuous (fun p : S × S => C x p.1) :=
      hC_c.comp (continuous_const.prodMk continuous_fst)
    exact (c1.mul c2).mul c3
  have _ := hC_symm
  exact integral_integral_swap
    (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **Spectrum-Free Scale-Doubling Log-Convexity `T₄³ ≤ T₂² * T₈`**:
For any continuous symmetric kernel `K` on a compact finite-measure space `(S, μ)` with
`K₂ = K ⋆ K` and `K₄ = K₂ ⋆ K₂`,
`(∫∫ K₂²)³ ≤ (∫∫ K²)² * (∫∫ K₄²)`. -/
theorem symmetricKernel_traceFour_cube_le_traceTwo_sq_mul_traceEight
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x) :
    let K₂ := kernelCompose μ K K
    let K₄ := kernelCompose μ K₂ K₂
    (∫ x : S, ∫ z : S, (K₂ x z) ^ 2 ∂μ ∂μ) ^ 3 ≤
      (∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ) ^ 2 *
        (∫ x : S, ∫ v : S, (K₄ x v) ^ 2 ∂μ ∂μ) := by
  intro K₂ K₄
  let K₃ := kernelCompose μ K₂ K
  have hK₂_c : Continuous (Function.uncurry K₂) := continuous_kernelCompose μ hK_c hK_c
  have hK₂_symm : ∀ x z, K₂ x z = K₂ z x := kernelCompose_symm μ hK_symm
  have hK₃_c : Continuous (Function.uncurry K₃) := continuous_kernelCompose μ hK₂_c hK_c
  have hK₃_symm : ∀ x w, K₃ x w = K₃ w x := by
    intro x w
    dsimp only [K₃]
    rw [kernelCompose_comm_of_symm μ hK₂_symm hK_symm x w]
    exact (kernelCompose_assoc μ hK_c hK_c hK_c w x).symm
  have hK₄_c : Continuous (Function.uncurry K₄) := continuous_kernelCompose μ hK₂_c hK₂_c
  set T₂ : ℝ := ∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ
  set T₄ : ℝ := ∫ x : S, ∫ z : S, (K₂ x z) ^ 2 ∂μ ∂μ
  set T₆ : ℝ := ∫ x : S, ∫ w : S, (K₃ x w) ^ 2 ∂μ ∂μ
  set T₈ : ℝ := ∫ x : S, ∫ v : S, (K₄ x v) ^ 2 ∂μ ∂μ
  have hT₄_nn : 0 ≤ T₄ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  -- Step 1: T₄ = ∫∫ K * K₃, so T₄² ≤ T₂ * T₆
  have hT₄_eq : T₄ = ∫ x : S, ∫ y : S, K x y * K₃ x y ∂μ ∂μ := by
    dsimp only [T₄, K₃]
    have hsq : (∫ x : S, ∫ z : S, (K₂ x z) ^ 2 ∂μ ∂μ) =
        ∫ x : S, ∫ z : S, kernelCompose μ K K x z * K₂ x z ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [K₂]; ring
    rw [hsq]
    exact integral_kernelCompose_mul_eq μ hK_c hK_c hK₂_c hK_symm hK₂_symm
  have hcs1 : T₄ ^ 2 ≤ T₂ * T₆ := by
    rw [hT₄_eq]
    rw [← MeasureTheory.integral_prod (fun p : S × S => K p.1 p.2 * K₃ p.1 p.2)
      ((hK_c.mul hK₃_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h1 := sq_integral_mul_le_integral_sq_mul (μ.prod μ)
      (f := fun p : S × S => K p.1 p.2) (g := fun p : S × S => K₃ p.1 p.2)
      (hK_c.congr fun ⟨_, _⟩ => rfl) (hK₃_c.congr fun ⟨_, _⟩ => rfl)
    have hp2 : (∫ p : S × S, (K p.1 p.2) ^ 2 ∂(μ.prod μ)) = T₂ :=
      MeasureTheory.integral_prod (fun p : S × S => (K p.1 p.2) ^ 2)
        ((hK_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hp6 : (∫ p : S × S, (K₃ p.1 p.2) ^ 2 ∂(μ.prod μ)) = T₆ :=
      MeasureTheory.integral_prod (fun p : S × S => (K₃ p.1 p.2) ^ 2)
        ((hK₃_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hp2, hp6] at h1
    exact h1
  -- Step 2: T₆ = ∫∫ K₂ * K₄, so T₆² ≤ T₄ * T₈
  have hK₃_star_K : ∀ x v : S, kernelCompose μ K₃ K x v = K₄ x v := by
    intro x v
    dsimp only [K₃, K₄]
    exact kernelCompose_assoc μ hK₂_c hK_c hK_c x v
  have hT₆_eq : T₆ = ∫ x : S, ∫ z : S, K₂ x z * K₄ x z ∂μ ∂μ := by
    dsimp only [T₆]
    have hsq : (∫ x : S, ∫ w : S, (K₃ x w) ^ 2 ∂μ ∂μ) =
        ∫ x : S, ∫ w : S, kernelCompose μ K₂ K x w * K₃ x w ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only [K₃]; ring
    rw [hsq, integral_kernelCompose_mul_eq μ hK₂_c hK_c hK₃_c hK_symm hK₃_symm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hK₃_star_K x z]
  have hcs2 : T₆ ^ 2 ≤ T₄ * T₈ := by
    rw [hT₆_eq]
    rw [← MeasureTheory.integral_prod (fun p : S × S => K₂ p.1 p.2 * K₄ p.1 p.2)
      ((hK₂_c.mul hK₄_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h2 := sq_integral_mul_le_integral_sq_mul (μ.prod μ)
      (f := fun p : S × S => K₂ p.1 p.2) (g := fun p : S × S => K₄ p.1 p.2)
      (hK₂_c.congr fun ⟨_, _⟩ => rfl) (hK₄_c.congr fun ⟨_, _⟩ => rfl)
    have hp4 : (∫ p : S × S, (K₂ p.1 p.2) ^ 2 ∂(μ.prod μ)) = T₄ :=
      MeasureTheory.integral_prod (fun p : S × S => (K₂ p.1 p.2) ^ 2)
        ((hK₂_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hp8 : (∫ p : S × S, (K₄ p.1 p.2) ^ 2 ∂(μ.prod μ)) = T₈ :=
      MeasureTheory.integral_prod (fun p : S × S => (K₄ p.1 p.2) ^ 2)
        ((hK₄_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hp4, hp8] at h2
    exact h2
  -- Step 3: Combine T₄² ≤ T₂ * T₆ and T₆² ≤ T₄ * T₈
  by_cases hT₄_zero : T₄ = 0
  · rw [hT₄_zero]; norm_num
    exact mul_nonneg (sq_nonneg T₂)
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  · have hT₄_pos : 0 < T₄ := lt_of_le_of_ne hT₄_nn (Ne.symm hT₄_zero)
    have hT₂_nn : 0 ≤ T₂ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hT₆_nn : 0 ≤ T₆ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hpow4 : T₄ ^ 4 ≤ T₂ ^ 2 * T₆ ^ 2 := by
      have hsq_nn : 0 ≤ T₄ ^ 2 := sq_nonneg T₄
      have h1 := mul_le_mul hcs1 hcs1 hsq_nn (mul_nonneg hT₂_nn hT₆_nn)
      linarith [show (T₄ ^ 2) * (T₄ ^ 2) = T₄ ^ 4 by ring,
        show (T₂ * T₆) * (T₂ * T₆) = T₂ ^ 2 * T₆ ^ 2 by ring]
    have hmul : T₄ ^ 4 ≤ T₄ * (T₂ ^ 2 * T₈) := by
      calc T₄ ^ 4 ≤ T₂ ^ 2 * T₆ ^ 2 := hpow4
        _ ≤ T₂ ^ 2 * (T₄ * T₈) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg T₂)
        _ = T₄ * (T₂ ^ 2 * T₈) := by ring
    have hcancel : T₄ * T₄ ^ 3 ≤ T₄ * (T₂ ^ 2 * T₈) := by
      linarith [show T₄ * T₄ ^ 3 = T₄ ^ 4 by ring]
    exact le_of_mul_le_mul_left hcancel hT₄_pos

/-- **Spectrum-Free Scale-Doubling Monotonicity `log T₄ - (1 / 2) log T₈ ≤ log T₂ - (1 / 2) log T₄`**
for any continuous strictly positive symmetric kernel `K` on a compact probability space `(S, μ)`. -/
theorem symmetricKernel_partitionDefect_double_le
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x) :
    let K₂ := kernelCompose μ K K
    let K₄ := kernelCompose μ K₂ K₂
    let T₂ := ∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x : S, ∫ z : S, (K₂ x z) ^ 2 ∂μ ∂μ
    let T₈ := ∫ x : S, ∫ v : S, (K₄ x v) ^ 2 ∂μ ∂μ
    Real.log T₄ - (1 / 2 : ℝ) * Real.log T₈ ≤
      Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄ := by
  intro K₂ K₄ T₂ T₄ T₈
  have hK₂_c : Continuous (Function.uncurry K₂) := continuous_kernelCompose μ hK_c hK_c
  have hK₂_pos : ∀ x z, 0 < K₂ x z := kernelCompose_pos μ hK_c hK_c hK_pos hK_pos
  have hK₄_c : Continuous (Function.uncurry K₄) := continuous_kernelCompose μ hK₂_c hK₂_c
  have hK₄_pos : ∀ x v, 0 < K₄ x v := kernelCompose_pos μ hK₂_c hK₂_c hK₂_pos hK₂_pos
  have hpos_int : ∀ (M : S → S → ℝ), Continuous (Function.uncurry M) →
      (∀ a b, 0 < M a b) → 0 < ∫ a : S, ∫ b : S, (M a b) ^ 2 ∂μ ∂μ := by
    intro M hMc hMp
    rw [← MeasureTheory.integral_prod (fun p : S × S => (M p.1 p.2) ^ 2)
      ((hMc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set (S × S)).Nonempty) (hMc.pow 2).continuousOn
    have hle : (∫ _p : S × S, (M pm.1 pm.2) ^ 2 ∂(μ.prod μ)) ≤
        ∫ p : S × S, (M p.1 p.2) ^ 2 ∂(μ.prod μ) :=
      integral_mono (integrable_const _)
        ((hMc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun p => hpm (Set.mem_univ p))
    have hc : (∫ _p : S × S, (M pm.1 pm.2) ^ 2 ∂(μ.prod μ)) = (M pm.1 pm.2) ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hMp pm.1 pm.2)) (hc ▸ hle)
  have hT₂_pos : 0 < T₂ := hpos_int K hK_c hK_pos
  have hT₄_pos : 0 < T₄ := hpos_int K₂ hK₂_c hK₂_pos
  have hT₈_pos : 0 < T₈ := hpos_int K₄ hK₄_c hK₄_pos
  have hcube : T₄ ^ 3 ≤ T₂ ^ 2 * T₈ :=
    symmetricKernel_traceFour_cube_le_traceTwo_sq_mul_traceEight μ K hK_c hK_symm
  have hlog := Real.log_le_log (pow_pos hT₄_pos 3) hcube
  rw [Real.log_pow, Nat.cast_ofNat,
    Real.log_mul (ne_of_gt (sq_pos_of_pos hT₂_pos)) (ne_of_gt hT₈_pos),
    Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- **Unconditional Reflection-Positivity Nonnegativity `0 ≤ a_N(2m; β)`**:
For all `N : ℕ`, `m ≥ 1`, and `β ∈ ℝ`, `0 ≤ singleTorusPartitionDefect N (2 * m) β`. -/
theorem singleTorusPartitionDefect_even_nonneg
    (N m : ℕ) [NeZero m] (β : ℝ) :
    0 ≤ singleTorusPartitionDefect N (2 * m) β := by
  have hnn := symmetricKernel_partitionDefect_nonneg
    (μ := slice3DHaar N (2 * m))
    (K := halfTorusSliceKernel N (2 * m) m β)
    (continuous_halfTorusSliceKernel N (2 * m) m β)
    (halfTorusSliceKernel_pos N (2 * m) m β)
    (halfTorusSliceKernel_symm N (2 * m) m β)
  dsimp only at hnn
  unfold singleTorusPartitionDefect
  rw [partitionFunction_halfTorus_even_eq_integral_sliceKernel_sq N m β,
    partitionFunction_isoDoubleTorus_even_eq_integral_sliceKernelTwo_sq N m β]
  exact hnn



private lemma dite_true_branch {α : Type*} {P : Prop} [Decidable P] (h : P)
    (t : P → α) (e : ¬P → α) : (if hp : P then t hp else e hp) = t h := by
  cases ‹Decidable P› with
  | isFalse hnp => exact absurd h hnp
  | isTrue hp => rfl

private lemma dite_false_branch {α : Type*} {P : Prop} [Decidable P] (h : ¬P)
    (t : P → α) (e : ¬P → α) : (if hp : P then t hp else e hp) = e h := by
  cases ‹Decidable P› with
  | isTrue hp => exact absurd hp h
  | isFalse hnp => rfl

/-! ## Section 2: Exact 4D `SU(N)` Chapman–Kolmogorov Semigroup Identity & Temporal Scale-Doubling Monotonicity -/

/-- Three-way link index sum splitting `ChordInteriorLink b (m₁ + m₂)` at intermediate slice `r = m₁`. -/
abbrev ChordSplitLinkSum (b m₁ m₂ : ℕ) :=
  ChordInteriorLink b m₁ ⊕ ((Spatial3D b × Fin 3) ⊕ ChordInteriorLink b m₂)

/-- Forward map assembling a link of `ChordInteriorLink b (m₁ + m₂)` from the first length-`m₁`
chord, the intermediate `r = m₁` spatial slice, or the second length-`m₂` chord. -/
def chordSplitLinkToFun {b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] :
    ChordSplitLinkSum b m₁ m₂ → ChordInteriorLink b (m₁ + m₂)
  | Sum.inl q₁ =>
      ⟨((⟨q₁.1.1.1.val, by have := q₁.1.1.1.isLt; omega⟩, q₁.1.1.2), q₁.1.2), q₁.2⟩
  | Sum.inr (Sum.inl e) =>
      ⟨((⟨m₁, by have := NeZero.pos m₂; omega⟩, e.1), e.2.succ),
        by simp [NeZero.ne m₁]⟩
  | Sum.inr (Sum.inr q₂) =>
      ⟨((⟨m₁ + q₂.1.1.1.val, by have := q₂.1.1.1.isLt; omega⟩, q₂.1.1.2), q₂.1.2),
        by
          have hm₁ : 0 < m₁ := NeZero.pos m₁
          intro ⟨h0, _⟩
          dsimp only at h0
          omega⟩

/-- Inverse map decomposing `q : ChordInteriorLink b (m₁ + m₂)` across `r < m₁`, `(r = m₁, μ ≠ 0)`,
and `r ≥ m₁` (second chord). -/
def chordSplitLinkInvFun {b m₁ m₂ : ℕ} (q : ChordInteriorLink b (m₁ + m₂)) :
    ChordSplitLinkSum b m₁ m₂ :=
  let r := q.1.1.1.val
  let x := q.1.1.2
  let μ := q.1.2
  if hlt : r < m₁ then
    Sum.inl ⟨((⟨r, hlt⟩, x), μ), q.2⟩
  else if hmid : r = m₁ ∧ μ ≠ 0 then
    Sum.inr (Sum.inl (x, μ.pred hmid.2))
  else
    Sum.inr (Sum.inr ⟨((⟨r - m₁, by have := q.1.1.1.isLt; omega⟩, x), μ), by
      intro ⟨h0, hμ⟩
      dsimp only at h0
      exact hmid ⟨by omega, hμ⟩⟩)

/-- Exact link bijection `ChordSplitLinkSum b m₁ m₂ ≃ ChordInteriorLink b (m₁ + m₂)`. -/
def chordSplitLinkEquiv (b m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    ChordSplitLinkSum b m₁ m₂ ≃ ChordInteriorLink b (m₁ + m₂) where
  toFun := chordSplitLinkToFun
  invFun := chordSplitLinkInvFun
  left_inv s := by
    rcases s with q₁ | (⟨x, i⟩ | q₂)
    · rcases q₁ with ⟨⟨⟨r₁, x⟩, μ⟩, hq₁⟩
      unfold chordSplitLinkToFun chordSplitLinkInvFun
      dsimp only
      rw [dite_true_branch r₁.isLt]
    · unfold chordSplitLinkToFun chordSplitLinkInvFun
      dsimp only
      rw [dite_false_branch (Nat.lt_irrefl m₁), dite_true_branch ⟨rfl, Fin.succ_ne_zero i⟩]
      simp
    · rcases q₂ with ⟨⟨⟨r₂, x⟩, μ⟩, hq₂⟩
      dsimp only at hq₂
      unfold chordSplitLinkToFun chordSplitLinkInvFun
      dsimp only
      have hnot_lt : ¬(m₁ + r₂.val < m₁) := by omega
      have hnot_mid : ¬(m₁ + r₂.val = m₁ ∧ μ ≠ 0) := by
        intro ⟨heq, hμ⟩
        exact hq₂ ⟨by omega, hμ⟩
      rw [dite_false_branch hnot_lt, dite_false_branch hnot_mid]
      congr 2
      apply Subtype.ext
      refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
      dsimp only; omega
  right_inv q := by
    rcases q with ⟨⟨⟨r, x⟩, μ⟩, hq⟩
    unfold chordSplitLinkInvFun
    dsimp only
    by_cases hlt : r.val < m₁
    · rw [dite_true_branch hlt]; rfl
    · rw [dite_false_branch hlt]
      by_cases hmid : r.val = m₁ ∧ μ ≠ 0
      · rw [dite_true_branch hmid]
        unfold chordSplitLinkToFun
        apply Subtype.ext
        refine Prod.ext (Prod.ext (Fin.ext hmid.1.symm) rfl) ?_
        exact Fin.succ_pred μ hmid.2
      · rw [dite_false_branch hmid]
        unfold chordSplitLinkToFun
        apply Subtype.ext
        refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
        dsimp only; omega

/-- Assembled length-`(m₁ + m₂)` interior chord configuration from `(w₁, (u₁, w₂))`. -/
noncomputable def chordSplitMeasurableEquiv (N b m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    (ChordInteriorConfig N b m₁ × (SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂)) ≃ᵐ
      ChordInteriorConfig N b (m₁ + m₂) :=
  ((MeasurableEquiv.refl (ChordInteriorConfig N b m₁)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Spatial3D b × Fin 3) ⊕ ChordInteriorLink b m₂ => SUN N)).symm).trans
    (((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : ChordSplitLinkSum b m₁ m₂ => SUN N)).symm).trans
      (MeasurableEquiv.piCongrLeft
        (fun _ : ChordInteriorLink b (m₁ + m₂) => SUN N)
        (chordSplitLinkEquiv b m₁ m₂)))

theorem measurePreserving_chordSplitMeasurableEquiv (N b m₁ m₂ : ℕ)
    [NeZero b] [NeZero m₁] [NeZero m₂] :
    MeasurePreserving (chordSplitMeasurableEquiv N b m₁ m₂)
      ((chordHaar N b m₁).prod ((slice3DHaar N b).prod (chordHaar N b m₂)))
      (chordHaar N b (m₁ + m₂)) := by
  unfold chordSplitMeasurableEquiv chordHaar slice3DHaar
  have h1 := (MeasurePreserving.id (Measure.pi fun _ : ChordInteriorLink b m₁ => sunHaar N)).prod
    (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : (Spatial3D b × Fin 3) ⊕ ChordInteriorLink b m₂ => sunHaar N))
  have h2 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ChordSplitLinkSum b m₁ m₂ => sunHaar N)
  have h3 := measurePreserving_piCongrLeft
    (fun _ : ChordInteriorLink b (m₁ + m₂) => sunHaar N)
    (chordSplitLinkEquiv b m₁ m₂)
  exact h3.comp (h2.comp h1)

lemma chordSplitMeasurableEquiv_apply_inl {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (w₁ : ChordInteriorConfig N b m₁) (u₁ : SpatialSlice3DConfig N b)
    (w₂ : ChordInteriorConfig N b m₂) (q₁ : ChordInteriorLink b m₁) :
    chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))
      (chordSplitLinkEquiv b m₁ m₂ (Sum.inl q₁)) = w₁ q₁ := by
  unfold chordSplitMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

lemma chordSplitMeasurableEquiv_apply_mid {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (w₁ : ChordInteriorConfig N b m₁) (u₁ : SpatialSlice3DConfig N b)
    (w₂ : ChordInteriorConfig N b m₂) (e : Spatial3D b × Fin 3) :
    chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))
      (chordSplitLinkEquiv b m₁ m₂ (Sum.inr (Sum.inl e))) = u₁ e := by
  unfold chordSplitMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

lemma chordSplitMeasurableEquiv_apply_inr {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (w₁ : ChordInteriorConfig N b m₁) (u₁ : SpatialSlice3DConfig N b)
    (w₂ : ChordInteriorConfig N b m₂) (q₂ : ChordInteriorLink b m₂) :
    chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))
      (chordSplitLinkEquiv b m₁ m₂ (Sum.inr (Sum.inr q₂))) = w₂ q₂ := by
  unfold chordSplitMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

lemma evalChordLink_chordSplit_first {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂)
    (r : ℕ) (hr : r ≤ m₁) (x : Spatial3D b) (μ : Fin 4) (hμ_lt : μ = 0 → r < m₁) :
    evalChordLink u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        r (by omega) x μ (fun h0 => by have := hμ_lt h0; omega) =
      evalChordLink u₀ w₁ u₁ r hr x μ hμ_lt := by
  unfold evalChordLink
  by_cases h0 : μ = 0
  · simp only [h0, ↓reduceDIte]
    let q₁ : ChordInteriorLink b m₁ := ⟨((⟨r, hμ_lt h0⟩, x), 0), by simp⟩
    have hq_eq : (⟨((⟨r, by have := hμ_lt h0; omega⟩, x), (0 : Fin 4)), by simp⟩ :
        ChordInteriorLink b (m₁ + m₂)) = chordSplitLinkEquiv b m₁ m₂ (Sum.inl q₁) := rfl
    rw [hq_eq, chordSplitMeasurableEquiv_apply_inl]
  · simp only [h0, ↓reduceDIte]
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceDIte]
      have hne_sum : r ≠ m₁ + m₂ := by have := NeZero.pos m₂; omega
      simp only [hne_sum, ↓reduceDIte]
      by_cases hrm₁ : r = m₁
      · subst r
        simp only [↓reduceDIte]
        have hq_eq : (⟨((⟨m₁, by have := NeZero.pos m₂; omega⟩, x), μ), by simp [hr0]⟩ :
            ChordInteriorLink b (m₁ + m₂)) =
            chordSplitLinkEquiv b m₁ m₂ (Sum.inr (Sum.inl (x, μ.pred h0))) := by
          apply Subtype.ext
          refine Prod.ext (Prod.ext rfl rfl) ?_
          exact (Fin.succ_pred μ h0).symm
        rw [hq_eq, chordSplitMeasurableEquiv_apply_mid]
      · simp only [hrm₁, ↓reduceDIte]
        let q₁ : ChordInteriorLink b m₁ := ⟨((⟨r, by omega⟩, x), μ), by simp [hr0]⟩
        have hq_eq : (⟨((⟨r, by omega⟩, x), μ), by simp [hr0]⟩ :
            ChordInteriorLink b (m₁ + m₂)) = chordSplitLinkEquiv b m₁ m₂ (Sum.inl q₁) := rfl
        rw [hq_eq, chordSplitMeasurableEquiv_apply_inl]

lemma evalChordLink_chordSplit_second {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂)
    (r₂ : ℕ) (hr₂ : r₂ ≤ m₂) (x : Spatial3D b) (μ : Fin 4) (hμ_lt : μ = 0 → r₂ < m₂) :
    evalChordLink u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        (m₁ + r₂) (by omega) x μ (fun h0 => by have := hμ_lt h0; omega) =
      evalChordLink u₁ w₂ u₂ r₂ hr₂ x μ hμ_lt := by
  unfold evalChordLink
  by_cases h0 : μ = 0
  · simp only [h0, ↓reduceDIte]
    let q₂ : ChordInteriorLink b m₂ := ⟨((⟨r₂, hμ_lt h0⟩, x), 0), by simp⟩
    have hq_eq : (⟨((⟨m₁ + r₂, by have := hμ_lt h0; omega⟩, x), (0 : Fin 4)), by simp⟩ :
        ChordInteriorLink b (m₁ + m₂)) = chordSplitLinkEquiv b m₁ m₂ (Sum.inr (Sum.inr q₂)) := rfl
    rw [hq_eq, chordSplitMeasurableEquiv_apply_inr]
  · simp only [h0, ↓reduceDIte]
    have hne0 : m₁ + r₂ ≠ 0 := by have := NeZero.pos m₁; omega
    rw [dite_false_branch hne0]
    by_cases hr₂0 : r₂ = 0
    · subst r₂
      rw [dite_true_branch rfl]
      have hne_sum : m₁ + 0 ≠ m₁ + m₂ := by have := NeZero.pos m₂; omega
      rw [dite_false_branch hne_sum]
      have hq_eq : (⟨((⟨m₁ + 0, by omega⟩, x), μ), fun h => hne0 h.1⟩ :
          ChordInteriorLink b (m₁ + m₂)) =
          chordSplitLinkEquiv b m₁ m₂ (Sum.inr (Sum.inl (x, μ.pred h0))) := by
        apply Subtype.ext
        refine Prod.ext (Prod.ext (Fin.ext (show m₁ + 0 = m₁ by omega)) rfl) ?_
        exact (Fin.succ_pred μ h0).symm
      rw [hq_eq, chordSplitMeasurableEquiv_apply_mid]
    · rw [dite_false_branch hr₂0]
      by_cases hr₂m : r₂ = m₂
      · subst r₂
        rw [dite_true_branch rfl, dite_true_branch rfl]
      · have hne_sum : m₁ + r₂ ≠ m₁ + m₂ := by omega
        rw [dite_false_branch hne_sum, dite_false_branch hr₂m]
        let q₂ : ChordInteriorLink b m₂ := ⟨((⟨r₂, by omega⟩, x), μ), fun h => hr₂0 h.1⟩
        have hq_eq : (⟨((⟨m₁ + r₂, by omega⟩, x), μ), fun h => hne0 h.1⟩ :
            ChordInteriorLink b (m₁ + m₂)) =
            chordSplitLinkEquiv b m₁ m₂ (Sum.inr (Sum.inr q₂)) := rfl
        rw [hq_eq, chordSplitMeasurableEquiv_apply_inr]

/-- Three-way plaquette index sum splitting `ChordPlaquette b (m₁ + m₂)` at slice `r = m₁`. -/
abbrev ChordSplitPlaqSum (b m₁ m₂ : ℕ) :=
  ChordPlaquette b m₁ ⊕ (MagPlaq3D b ⊕ ChordPlaquette b m₂)

def chordSplitPlaqToFun {b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] :
    ChordSplitPlaqSum b m₁ m₂ → ChordPlaquette b (m₁ + m₂)
  | Sum.inl p₁ =>
      ⟨((⟨p₁.1.1.1.val, by have := p₁.1.1.1.isLt; omega⟩, p₁.1.1.2), p₁.1.2), p₁.2⟩
  | Sum.inr (Sum.inl P) =>
      ⟨((⟨m₁, by have := NeZero.pos m₂; omega⟩, P.1),
        ⟨(P.2.1.1.succ, P.2.1.2.succ), Fin.succ_lt_succ_iff.mpr P.2.2⟩),
        by simp [NeZero.ne m₁]⟩
  | Sum.inr (Sum.inr p₂) =>
      ⟨((⟨m₁ + p₂.1.1.1.val, by have := p₂.1.1.1.isLt; omega⟩, p₂.1.1.2), p₂.1.2),
        by
          have hm₁ : 0 < m₁ := NeZero.pos m₁
          intro ⟨h0, _⟩
          dsimp only at h0
          omega⟩

def chordSplitPlaqInvFun {b m₁ m₂ : ℕ} (p : ChordPlaquette b (m₁ + m₂)) :
    ChordSplitPlaqSum b m₁ m₂ :=
  let r := p.1.1.1.val
  let x := p.1.1.2
  let pl := p.1.2
  if hlt : r < m₁ then
    Sum.inl ⟨((⟨r, hlt⟩, x), pl), p.2⟩
  else if hmid : r = m₁ ∧ pl.1.1 ≠ 0 then
    have hν : pl.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le pl.1.1) pl.2)
    Sum.inr (Sum.inl (x, ⟨(pl.1.1.pred hmid.2, pl.1.2.pred hν), by
      rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
      exact pl.2⟩))
  else
    Sum.inr (Sum.inr ⟨((⟨r - m₁, by have := p.1.1.1.isLt; omega⟩, x), pl), by
      intro ⟨h0, hμ⟩
      dsimp only at h0
      exact hmid ⟨by omega, hμ⟩⟩)

def chordSplitPlaqEquiv (b m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    ChordSplitPlaqSum b m₁ m₂ ≃ ChordPlaquette b (m₁ + m₂) where
  toFun := chordSplitPlaqToFun
  invFun := chordSplitPlaqInvFun
  left_inv s := by
    rcases s with p₁ | (⟨x, ⟨⟨i, j⟩, hij⟩⟩ | p₂)
    · rcases p₁ with ⟨⟨⟨r₁, x⟩, pl⟩, hp₁⟩
      unfold chordSplitPlaqToFun chordSplitPlaqInvFun
      dsimp only
      rw [dite_true_branch r₁.isLt]
    · unfold chordSplitPlaqToFun chordSplitPlaqInvFun
      dsimp only
      rw [dite_false_branch (Nat.lt_irrefl m₁), dite_true_branch ⟨rfl, Fin.succ_ne_zero i⟩]
      simp
    · rcases p₂ with ⟨⟨⟨r₂, x⟩, pl⟩, hp₂⟩
      dsimp only at hp₂
      unfold chordSplitPlaqToFun chordSplitPlaqInvFun
      dsimp only
      have hnot_lt : ¬(m₁ + r₂.val < m₁) := by omega
      have hnot_mid : ¬(m₁ + r₂.val = m₁ ∧ pl.1.1 ≠ 0) := by
        intro ⟨heq, hμ⟩
        exact hp₂ ⟨by omega, hμ⟩
      rw [dite_false_branch hnot_lt, dite_false_branch hnot_mid]
      congr 2
      apply Subtype.ext
      refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
      dsimp only; omega
  right_inv p := by
    rcases p with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt_μν⟩⟩, hp⟩
    unfold chordSplitPlaqInvFun
    dsimp only
    by_cases hlt : r.val < m₁
    · rw [dite_true_branch hlt]; rfl
    · rw [dite_false_branch hlt]
      by_cases hmid : r.val = m₁ ∧ μ ≠ 0
      · rw [dite_true_branch hmid]
        unfold chordSplitPlaqToFun
        apply Subtype.ext
        refine Prod.ext (Prod.ext (Fin.ext hmid.1.symm) rfl) ?_
        apply Subtype.ext
        exact Prod.ext (Fin.succ_pred μ hmid.2)
          (Fin.succ_pred ν (ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt_μν)))
      · rw [dite_false_branch hmid]
        unfold chordSplitPlaqToFun
        apply Subtype.ext
        refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
        dsimp only; omega

lemma chordPlaqHolonomy_chordSplit_inl {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂)
    (p₁ : ChordPlaquette b m₁) :
    chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        (chordSplitPlaqEquiv b m₁ m₂ (Sum.inl p₁)) =
      chordPlaqHolonomy u₀ w₁ u₁ p₁ := by
  change chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
      (chordSplitPlaqToFun (Sum.inl p₁)) = _
  rcases p₁ with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp₁⟩
  unfold chordSplitPlaqToFun chordPlaqHolonomy
  dsimp only
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  rw [evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ r.val (le_of_lt r.isLt) x μ (fun _ => r.isLt),
    evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ r.val (le_of_lt r.isLt)
      (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r.isLt),
    evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ r.val (le_of_lt r.isLt) x ν
      (fun h => absurd h hν)]
  by_cases hμ : μ = 0
  · rw [dite_true_branch hμ, dite_true_branch hμ]
    rw [evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ (r.val + 1) (by omega) x ν
      (fun h => absurd h hν)]
  · rw [dite_false_branch hμ, dite_false_branch hμ]
    rw [evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ r.val (le_of_lt r.isLt)
      (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν)]

lemma chordPlaqHolonomy_chordSplit_mid {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂)
    (P : MagPlaq3D b) :
    chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        (chordSplitPlaqEquiv b m₁ m₂ (Sum.inr (Sum.inl P))) =
      slice3DPlaqHolonomy u₁ P := by
  change chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
      (chordSplitPlaqToFun (Sum.inr (Sum.inl P))) = _
  rcases P with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  unfold chordSplitPlaqToFun chordPlaqHolonomy slice3DPlaqHolonomy
  dsimp only
  have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
  rw [dite_false_branch hi0]
  have he0 := evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ m₁ (le_refl m₁) x i.succ
    (fun h => absurd h hi0)
  have he1 := evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ m₁ (le_refl m₁)
    (shiftSpatial3D x ((i.succ).pred hi0)) j.succ (fun h => absurd h hj0)
  have he2 := evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ m₁ (le_refl m₁)
    (shiftSpatial3D x ((j.succ).pred hj0)) i.succ (fun h => absurd h hi0)
  have he3 := evalChordLink_chordSplit_first u₀ u₁ u₂ w₁ w₂ m₁ (le_refl m₁) x j.succ
    (fun h => absurd h hj0)
  rw [he0, he1, he2, he3]
  have hne0 : m₁ ≠ 0 := NeZero.ne m₁
  unfold evalChordLink
  rw [dite_false_branch hi0, dite_false_branch hne0, dite_true_branch rfl,
    dite_false_branch hj0, dite_false_branch hne0, dite_true_branch rfl,
    dite_false_branch hi0, dite_false_branch hne0, dite_true_branch rfl,
    dite_false_branch hj0, dite_false_branch hne0, dite_true_branch rfl]
  simp

lemma chordPlaqHolonomy_chordSplit_inr {N b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂)
    (p₂ : ChordPlaquette b m₂) :
    chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        (chordSplitPlaqEquiv b m₁ m₂ (Sum.inr (Sum.inr p₂))) =
      chordPlaqHolonomy u₁ w₂ u₂ p₂ := by
  change chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
      (chordSplitPlaqToFun (Sum.inr (Sum.inr p₂))) = _
  rcases p₂ with ⟨⟨⟨r₂, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp₂⟩
  unfold chordSplitPlaqToFun chordPlaqHolonomy
  dsimp only
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  rw [evalChordLink_chordSplit_second u₀ u₁ u₂ w₁ w₂ r₂.val (le_of_lt r₂.isLt) x μ
        (fun _ => r₂.isLt),
    evalChordLink_chordSplit_second u₀ u₁ u₂ w₁ w₂ r₂.val (le_of_lt r₂.isLt)
      (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r₂.isLt),
    evalChordLink_chordSplit_second u₀ u₁ u₂ w₁ w₂ r₂.val (le_of_lt r₂.isLt) x ν
      (fun h => absurd h hν)]
  by_cases hμ : μ = 0
  · rw [dite_true_branch hμ, dite_true_branch hμ]
    have hlhs : evalChordLink u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        (m₁ + r₂.val + 1) (by omega) x ν (fun h => absurd h hν) =
      evalChordLink u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
        (m₁ + (r₂.val + 1)) (by omega) x ν (fun h => absurd h hν) := by
      congr 1
    rw [hlhs, evalChordLink_chordSplit_second u₀ u₁ u₂ w₁ w₂ (r₂.val + 1) (by omega) x ν
      (fun h => absurd h hν)]
  · rw [dite_false_branch hμ, dite_false_branch hμ]
    rw [evalChordLink_chordSplit_second u₀ u₁ u₂ w₁ w₂ r₂.val (le_of_lt r₂.isLt)
      (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν)]

theorem chordAction_chordSplit {N b m₁ m₂ : ℕ} [NeZero b] [NeZero m₁] [NeZero m₂]
    (β : ℝ) (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂) :
    chordAction β u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂ =
      chordAction β u₀ w₁ u₁ + slice3DMagneticAction β u₁ + chordAction β u₁ w₂ u₂ := by
  unfold chordAction slice3DMagneticAction
  rw [← Fintype.sum_equiv (chordSplitPlaqEquiv b m₁ m₂)
    (fun s => 1 - ((chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
      (chordSplitPlaqEquiv b m₁ m₂ s)).1.trace.re) / (N : ℝ))
    (fun p => 1 - ((chordPlaqHolonomy u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂
      p).1.trace.re) / (N : ℝ))
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [chordPlaqHolonomy_chordSplit_inl, chordPlaqHolonomy_chordSplit_mid,
    chordPlaqHolonomy_chordSplit_inr]
  ring

theorem chordIntegrand_chordSplit {N b m₁ m₂ : ℕ} [NeZero b] [NeZero m₁] [NeZero m₂]
    (β : ℝ) (u₀ u₁ u₂ : SpatialSlice3DConfig N b)
    (w₁ : ChordInteriorConfig N b m₁) (w₂ : ChordInteriorConfig N b m₂) :
    chordIntegrand β u₀ (chordSplitMeasurableEquiv N b m₁ m₂ (w₁, (u₁, w₂))) u₂ =
      chordIntegrand β u₀ w₁ u₁ * chordIntegrand β u₁ w₂ u₂ := by
  unfold chordIntegrand
  rw [chordAction_chordSplit, ← Real.exp_add]
  congr 1; ring

/-- **Exact 4D `SU(N)` Chapman–Kolmogorov Semigroup Identity (`K_{m₁ + m₂} = K_{m₁} ⋆ K_{m₂}`)**:
For all `N, b, m₁, m₂ ≥ 1` (`N : ℕ`) and `β ∈ ℝ`,
`halfTorusSliceKernel N b (m₁ + m₂) β u₀ u₂ = ∫ u₁, K_{m₁}(u₀, u₁) * K_{m₂}(u₁, u₂) ∂slice3DHaar`. -/
theorem halfTorusSliceKernel_add (N b m₁ m₂ : ℕ) [NeZero b] [NeZero m₁] [NeZero m₂]
    (β : ℝ) (u₀ u₂ : SpatialSlice3DConfig N b) :
    halfTorusSliceKernel N b (m₁ + m₂) β u₀ u₂ =
      kernelCompose (slice3DHaar N b)
        (halfTorusSliceKernel N b m₁ β) (halfTorusSliceKernel N b m₂ β) u₀ u₂ := by
  unfold halfTorusSliceKernel kernelCompose
  let G : ChordInteriorConfig N b m₁ ×
      (SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂) → ℝ :=
    fun q => chordIntegrand β u₀ q.1 q.2.1 * chordIntegrand β q.2.1 q.2.2 u₂
  have hc1 : Continuous (fun q : ChordInteriorConfig N b m₁ ×
      (SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂) =>
      chordIntegrand β u₀ q.1 q.2.1) := by
    have hmap : Continuous (fun q : ChordInteriorConfig N b m₁ ×
        (SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂) =>
        ((u₀, q.2.1), q.1)) :=
      (continuous_const.prodMk (continuous_fst.comp continuous_snd)).prodMk continuous_fst
    exact ((continuous_chordIntegrand_uncurry (N := N) (b := b) (m := m₁) β).comp hmap).congr
      fun _ => rfl
  have hc2 : Continuous (fun q : ChordInteriorConfig N b m₁ ×
      (SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂) =>
      chordIntegrand β q.2.1 q.2.2 u₂) := by
    have hmap : Continuous (fun q : ChordInteriorConfig N b m₁ ×
        (SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂) =>
        ((q.2.1, u₂), q.2.2)) :=
      ((continuous_fst.comp continuous_snd).prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_snd)
    exact ((continuous_chordIntegrand_uncurry (N := N) (b := b) (m := m₂) β).comp hmap).congr
      fun _ => rfl
  have hstep1 : (∫ w, chordIntegrand β u₀ w u₂ ∂(chordHaar N b (m₁ + m₂))) =
      ∫ q, G q ∂((chordHaar N b m₁).prod ((slice3DHaar N b).prod (chordHaar N b m₂))) := by
    rw [← (measurePreserving_chordSplitMeasurableEquiv N b m₁ m₂).integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨w₁, u₁, w₂⟩ => ?_)
    exact chordIntegrand_chordSplit β u₀ u₁ u₂ w₁ w₂
  have hstep2 : (∫ q, G q ∂((chordHaar N b m₁).prod ((slice3DHaar N b).prod (chordHaar N b m₂)))) =
      ∫ w₁, ∫ p, G (w₁, p) ∂((slice3DHaar N b).prod (chordHaar N b m₂)) ∂(chordHaar N b m₁) :=
    MeasureTheory.integral_prod G
      ((hc1.mul hc2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hstep3 : (∫ w₁, ∫ p, G (w₁, p)
      ∂((slice3DHaar N b).prod (chordHaar N b m₂)) ∂(chordHaar N b m₁)) =
      ∫ p, ∫ w₁, G (w₁, p) ∂(chordHaar N b m₁) ∂((slice3DHaar N b).prod (chordHaar N b m₂)) :=
    MeasureTheory.integral_integral_swap
      (((hc1.mul hc2).congr fun ⟨_, _⟩ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  let H : SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂ → ℝ :=
    fun p => (∫ w₁, chordIntegrand β u₀ w₁ p.1 ∂(chordHaar N b m₁)) *
      chordIntegrand β p.1 p.2 u₂
  have hstep4 : (∫ p, ∫ w₁, G (w₁, p) ∂(chordHaar N b m₁)
      ∂((slice3DHaar N b).prod (chordHaar N b m₂))) =
      ∫ p, H p ∂((slice3DHaar N b).prod (chordHaar N b m₂)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [G, H]
    exact integral_mul_const _ _
  have hH_c : Continuous H := by
    have hK₁ : Continuous (fun u₁ : SpatialSlice3DConfig N b =>
        ∫ w₁, chordIntegrand β u₀ w₁ u₁ ∂(chordHaar N b m₁)) :=
      ((continuous_halfTorusSliceKernel N b m₁ β).comp (continuous_const.prodMk continuous_id)).congr
        fun _ => rfl
    have hmap2 : Continuous (fun p : SpatialSlice3DConfig N b × ChordInteriorConfig N b m₂ =>
        ((p.1, u₂), p.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    exact (hK₁.comp continuous_fst).mul
      (((continuous_chordIntegrand_uncurry (N := N) (b := b) (m := m₂) β).comp hmap2).congr
        fun _ => rfl)
  have hstep5 : (∫ p, H p ∂((slice3DHaar N b).prod (chordHaar N b m₂))) =
      ∫ u₁, ∫ w₂, H (u₁, w₂) ∂(chordHaar N b m₂) ∂(slice3DHaar N b) :=
    MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := chordHaar N b m₂) H
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hstep6 : (∫ u₁, ∫ w₂, H (u₁, w₂) ∂(chordHaar N b m₂) ∂(slice3DHaar N b)) =
      ∫ u₁, (∫ w₁, chordIntegrand β u₀ w₁ u₁ ∂(chordHaar N b m₁)) *
        (∫ w₂, chordIntegrand β u₁ w₂ u₂ ∂(chordHaar N b m₂)) ∂(slice3DHaar N b) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
    dsimp only [H]
    exact integral_const_mul _ _
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans hstep6))))

/-- General `k = 2` chord partition-function formula `Z_N(2m, (2b)³; β) = ∫∫ K_{N, b, m, β}(u₀, u₁)²`. -/
theorem partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    partitionFunction N (kChordTorusDim 2 m b) β =
      ∫ u₀ : SpatialSlice3DConfig N b,
        ∫ u₁ : SpatialSlice3DConfig N b,
          (halfTorusSliceKernel N b m β u₀ u₁) ^ 2
          ∂(slice3DHaar N b) ∂(slice3DHaar N b) := by
  have h1 := integral_kChordTorus_sliceObservable N 2 m b β
    (Φ := fun _ => (1 : ℝ)) continuous_const
  have hlhs : (∫ U : GaugeConfig N (kChordTorusDim 2 m b),
      (1 : ℝ) * boltzmannWeight β U ∂(configHaar N (kChordTorusDim 2 m b))) =
      partitionFunction N (kChordTorusDim 2 m b) β := by
    simp [partitionFunction]
  rw [← hlhs, h1]
  have hprod2 : ∀ u : Fin 2 → SpatialSlice3DConfig N b,
      (1 : ℝ) * (∏ s : Fin 2, halfTorusSliceKernel N b m β (u s) (u (finCyclicSucc s))) =
      (halfTorusSliceKernel N b m β (u 0) (u 1)) ^ 2 := by
    intro u
    rw [one_mul, Fin.prod_univ_two]
    have hc0 : finCyclicSucc (0 : Fin 2) = 1 := rfl
    have hc1 : finCyclicSucc (1 : Fin 2) = 0 := rfl
    rw [hc0, hc1, halfTorusSliceKernel_symm N b m β (u 1) (u 0), sq]
  simp_rw [hprod2]
  let g : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b → ℝ :=
    fun p => (halfTorusSliceKernel N b m β p.1 p.2) ^ 2
  have hg_c : Continuous g := (continuous_halfTorusSliceKernel N b m β).pow 2
  have hfin2 := (measurePreserving_finTwoArrow (slice3DHaar N b)).integral_comp' g
  change (∫ u : Fin 2 → SpatialSlice3DConfig N b,
      g (MeasurableEquiv.finTwoArrow u) ∂(Measure.pi fun _ => slice3DHaar N b)) = _
  rw [hfin2, MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b) g
    (hg_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

/-- General `k = 4` chord partition-function formula
`Z_N(4m, (2b)³; β) = ∫∫ (K_{N, b, m, β} ⋆ K_{N, b, m, β})²`. -/
theorem partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    partitionFunction N (kChordTorusDim 4 m b) β =
      ∫ u₀ : SpatialSlice3DConfig N b,
        ∫ u₂ : SpatialSlice3DConfig N b,
          (kernelCompose (slice3DHaar N b)
            (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) u₀ u₂) ^ 2
          ∂(slice3DHaar N b) ∂(slice3DHaar N b) := by
  have h1 := integral_kChordTorus_sliceObservable N 4 m b β
    (Φ := fun _ => (1 : ℝ)) continuous_const
  have hlhs : (∫ U : GaugeConfig N (kChordTorusDim 4 m b),
      (1 : ℝ) * boltzmannWeight β U ∂(configHaar N (kChordTorusDim 4 m b))) =
      partitionFunction N (kChordTorusDim 4 m b) β := by
    simp [partitionFunction]
  rw [← hlhs, h1]
  exact integral_fin4_cyclic_eq_integral_kernelTwo_sq (slice3DHaar N b)
    (halfTorusSliceKernel N b m β)
    (continuous_halfTorusSliceKernel N b m β)
    (halfTorusSliceKernel_symm N b m β)

/-- **Unconditional 4D `SU(N)` Temporal Partition-Function Log-Convexity (`Z₄³ ≤ Z₂² * Z₈`)**:
For all `N, b, m ≥ 1` (`N : ℕ`) and `β ∈ ℝ`,
`Z_N(4m, (2b)³; β)³ ≤ Z_N(2m, (2b)³; β)² * Z_N(8m, (2b)³; β)`. -/
theorem partitionFunction_kChordTorus_four_cube_le
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    (partitionFunction N (kChordTorusDim 4 m b) β) ^ 3 ≤
      (partitionFunction N (kChordTorusDim 2 m b) β) ^ 2 *
        partitionFunction N (kChordTorusDim 4 (2 * m) b) β := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have h2 := partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq N b m β
  have h4 := partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq N b m β
  have h8_raw := partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq N b (2 * m) β
  have hK2m : halfTorusSliceKernel N b (2 * m) β =
      kernelCompose (slice3DHaar N b)
        (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) := by
    funext u₀ u₂
    have hm : 2 * m = m + m := by omega
    rw [hm]
    exact halfTorusSliceKernel_add N b m m β u₀ u₂
  rw [hK2m] at h8_raw
  rw [h2, h4, h8_raw]
  exact symmetricKernel_traceFour_cube_le_traceTwo_sq_mul_traceEight
    (slice3DHaar N b) (halfTorusSliceKernel N b m β)
    (continuous_halfTorusSliceKernel N b m β)
    (halfTorusSliceKernel_symm N b m β)

/-- **Unconditional 4D `SU(N)` Temporal Scale-Doubling Monotonicity**:
For all `N, b, m ≥ 1` (`N : ℕ`) and `β ∈ ℝ`, doubling the temporal extent from `2m → 4m` to
`4m → 8m` at fixed spatial box `(2b)³` monotonically decreases the temporal partition defect:
`log Z_N(4m, (2b)³; β) - (1 / 2) log Z_N(8m, (2b)³; β) ≤ log Z_N(2m, (2b)³; β) - (1 / 2) log Z_N(4m, (2b)³; β)`. -/
theorem temporalPartitionDefect_double_le
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    Real.log (partitionFunction N (kChordTorusDim 4 m b) β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N (kChordTorusDim 4 (2 * m) b) β) ≤
      Real.log (partitionFunction N (kChordTorusDim 2 m b) β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N (kChordTorusDim 4 m b) β) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have h2 := partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq N b m β
  have h4 := partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq N b m β
  have h8 := partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq N b (2 * m) β
  have hK2m : halfTorusSliceKernel N b (2 * m) β =
      kernelCompose (slice3DHaar N b)
        (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) := by
    funext u₀ u₂
    have hm : 2 * m = m + m := by omega
    rw [hm]
    exact halfTorusSliceKernel_add N b m m β u₀ u₂
  rw [hK2m] at h8
  rw [h2, h4, h8]
  exact symmetricKernel_partitionDefect_double_le
    (slice3DHaar N b) (halfTorusSliceKernel N b m β)
    (continuous_halfTorusSliceKernel N b m β)
    (halfTorusSliceKernel_pos N b m β)
    (halfTorusSliceKernel_symm N b m β)


instance instNeZeroTwoMul (b : ℕ) [NeZero b] : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩

/-! ## Section 3: Exact Independent Two-Slice 3D Gauge Invariance, 3D Comb Spanning-Tree Loop Reduction (`3 → 2` Polarizations), and Non-Abelian Basepoint `Ad(SU(N)) × Ad(SU(N))` Invariance -/

private lemma group_plaq_conj {G : Type*} [Group G] (a b c d x y z w : G) :
    (a * x * b⁻¹) * (b * y * c⁻¹) * (d * z * c⁻¹)⁻¹ * (a * w * d⁻¹)⁻¹ =
      a * (x * y * z⁻¹ * w⁻¹) * a⁻¹ := by
  group

private lemma group_tree_cancel {G : Type*} [Group G] (a x : G) :
    a * x * (a * x)⁻¹ = 1 := by
  group

private lemma group_bilateral_left_inv {G : Type*} [Group G] (a b c : G) :
    a⁻¹ * (a * b * c⁻¹) * c = b := by
  group

private lemma group_bilateral_right_inv {G : Type*} [Group G] (a b c : G) :
    a * (a⁻¹ * b * c) * c⁻¹ = b := by
  group

private lemma measurePreserving_integral_comp_cont
    {α β : Type*} [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [OpensMeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
    {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Continuous g) :
    (∫ x : α, g (f x) ∂μ) = ∫ y : β, g y ∂ν := by
  have hmap : μ.map f = ν := hf.map_eq
  have hint : Integrable g (μ.map f) := by
    rw [hmap]
    exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hmap, MeasureTheory.integral_map hf.measurable.aemeasurable hint.aestronglyMeasurable]

/-- Bilateral multiplication `x ↦ g * x * k⁻¹` on `SU(N)` as a `MeasurableEquiv`. -/
noncomputable def sunBilateralMeasurableEquiv {N : ℕ} (g k : SUN N) : SUN N ≃ᵐ SUN N :=
  ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight k⁻¹)).toMeasurableEquiv

@[simp]
lemma sunBilateralMeasurableEquiv_apply {N : ℕ} (g k x : SUN N) :
    sunBilateralMeasurableEquiv g k x = g * x * k⁻¹ := rfl

theorem measurePreserving_sunBilateralMeasurableEquiv {N : ℕ} (g k : SUN N) :
    MeasurePreserving (sunBilateralMeasurableEquiv g k) (sunHaar N) (sunHaar N) where
  measurable := (sunBilateralMeasurableEquiv g k).measurable
  map_eq := by
    have hcomp : (⇑(sunBilateralMeasurableEquiv g k) : SUN N → SUN N) =
        (fun y : SUN N => y * k⁻¹) ∘ (fun x : SUN N => g * x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_mul_const k⁻¹) (measurable_const_mul g),
      (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self g,
      (instIsMulRightInvariantSUNHaar N).map_mul_right_eq_self k⁻¹]

/-- Local 3D spatial gauge transformation `u ↦ u^h` on `SpatialSlice3DConfig N b` as a
measure-preserving `MeasurableEquiv`. -/
noncomputable def spatialSlice3DGaugeMeasurableEquiv {N b : ℕ}
    (h : Spatial3D b → SUN N) : SpatialSlice3DConfig N b ≃ᵐ SpatialSlice3DConfig N b :=
  MeasurableEquiv.piCongrRight fun e =>
    sunBilateralMeasurableEquiv (h e.1) (h (shiftSpatial3D e.1 e.2))

@[simp]
lemma spatialSlice3DGaugeMeasurableEquiv_apply {N b : ℕ}
    (h : Spatial3D b → SUN N) (u : SpatialSlice3DConfig N b) :
    spatialSlice3DGaugeMeasurableEquiv h u = spatialSlice3DGaugeTransform h u := rfl

theorem measurePreserving_spatialSlice3DGaugeMeasurableEquiv {N b : ℕ} [NeZero b]
    (h : Spatial3D b → SUN N) :
    MeasurePreserving (spatialSlice3DGaugeMeasurableEquiv h)
      (slice3DHaar N b) (slice3DHaar N b) := by
  unfold spatialSlice3DGaugeMeasurableEquiv slice3DHaar
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Spatial3D b × Fin 3 => sunHaar N)
    (fun _ : Spatial3D b × Fin 3 => sunHaar N)
    fun e => measurePreserving_sunBilateralMeasurableEquiv (h e.1) (h (shiftSpatial3D e.1 e.2))

lemma shiftSpatial3D_comm {b : ℕ} (x : Spatial3D b) (i j : Fin 3) :
    shiftSpatial3D (shiftSpatial3D x i) j = shiftSpatial3D (shiftSpatial3D x j) i := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext k
    unfold shiftSpatial3D
    by_cases hkj : k = j
    · subst hkj; simp [Function.update_of_ne (Ne.symm hij)]
    · by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hkj]
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki]

lemma sun_trace_conj {N : ℕ} (g M : SUN N) :
    ((g * M * g⁻¹).1).trace = M.1.trace := by
  have hval : (g * M * g⁻¹).1 = g.1 * M.1 * (g⁻¹).1 := rfl
  have hmul_inv : (g⁻¹).1 * g.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  rw [hval, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]

theorem slice3DPlaqHolonomy_spatialGaugeTransform {N b : ℕ}
    (h : Spatial3D b → SUN N) (u : SpatialSlice3DConfig N b) (P : MagPlaq3D b) :
    slice3DPlaqHolonomy (spatialSlice3DGaugeTransform h u) P =
      h P.1 * slice3DPlaqHolonomy u P * (h P.1)⁻¹ := by
  unfold slice3DPlaqHolonomy spatialSlice3DGaugeTransform
  rw [shiftSpatial3D_comm P.1 P.2.1.2 P.2.1.1]
  exact group_plaq_conj _ _ _ _ _ _ _ _

theorem slice3DMagneticAction_spatialGaugeTransform {N b : ℕ} [NeZero b]
    (β : ℝ) (h : Spatial3D b → SUN N) (u : SpatialSlice3DConfig N b) :
    slice3DMagneticAction β (spatialSlice3DGaugeTransform h u) =
      slice3DMagneticAction β u := by
  unfold slice3DMagneticAction
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [slice3DPlaqHolonomy_spatialGaugeTransform, sun_trace_conj]

/-- Open-chord interior gauge transformation matching independent bottom (`h₀` at `r = 0`) and
top (`h₁` at `r = m`) 3D spatial gauge transformations while fixing interior layers `1 ≤ r < m`. -/
noncomputable def chordInteriorGaugeEquiv {N b : ℕ} (m : ℕ)
    (h₀ h₁ : Spatial3D b → SUN N) :
    ChordInteriorConfig N b m ≃ᵐ ChordInteriorConfig N b m :=
  MeasurableEquiv.piCongrRight fun q =>
    sunBilateralMeasurableEquiv
      (if q.1.2 = 0 ∧ q.1.1.1.val = 0 then h₀ q.1.1.2 else 1)
      (if q.1.2 = 0 ∧ q.1.1.1.val + 1 = m then h₁ q.1.1.2 else 1)

@[simp]
lemma chordInteriorGaugeEquiv_apply {N b m : ℕ}
    (h₀ h₁ : Spatial3D b → SUN N) (w : ChordInteriorConfig N b m)
    (q : ChordInteriorLink b m) :
    chordInteriorGaugeEquiv m h₀ h₁ w q =
      (if q.1.2 = 0 ∧ q.1.1.1.val = 0 then h₀ q.1.1.2 else 1) * w q *
        (if q.1.2 = 0 ∧ q.1.1.1.val + 1 = m then h₁ q.1.1.2 else 1)⁻¹ := rfl

theorem measurePreserving_chordInteriorGaugeEquiv {N b m : ℕ} [NeZero b]
    (h₀ h₁ : Spatial3D b → SUN N) :
    MeasurePreserving (chordInteriorGaugeEquiv m h₀ h₁)
      (chordHaar N b m) (chordHaar N b m) := by
  unfold chordInteriorGaugeEquiv chordHaar
  exact MeasureTheory.measurePreserving_pi _ _ fun q =>
    measurePreserving_sunBilateralMeasurableEquiv _ _

/-- Site gauge profile across `0 ≤ r ≤ m` (`m ≥ 1`): `h₀` at `r = 0`, `h₁` at `r = m`, `1` inside. -/
def chordSiteGauge {N b : ℕ} (m : ℕ) (h₀ h₁ : Spatial3D b → SUN N)
    (r : ℕ) (x : Spatial3D b) : SUN N :=
  if r = 0 then h₀ x else if r = m then h₁ x else 1

lemma evalChordLink_chordInteriorGaugeEquiv {N b m : ℕ} [NeZero m]
    (h₀ h₁ : Spatial3D b → SUN N)
    (u₀ u₁ : SpatialSlice3DConfig N b) (w : ChordInteriorConfig N b m)
    (r : ℕ) (hr : r ≤ m) (x : Spatial3D b) (μ : Fin 4) (hμ_lt : μ = 0 → r < m) :
    evalChordLink (spatialSlice3DGaugeTransform h₀ u₀)
        (chordInteriorGaugeEquiv m h₀ h₁ w)
        (spatialSlice3DGaugeTransform h₁ u₁) r hr x μ hμ_lt =
      chordSiteGauge m h₀ h₁ r x * evalChordLink u₀ w u₁ r hr x μ hμ_lt *
        (if h0 : μ = 0 then
          chordSiteGauge m h₀ h₁ (r + 1) x
        else
          chordSiteGauge m h₀ h₁ r (shiftSpatial3D x (μ.pred h0)))⁻¹ := by
  have hm_ne : m ≠ 0 := NeZero.ne m
  unfold evalChordLink
  by_cases h0 : μ = 0
  · rw [dite_true_branch h0, dite_true_branch h0, dite_true_branch h0, chordInteriorGaugeEquiv_apply]
    unfold chordSiteGauge
    have hr_lt : r < m := hμ_lt h0
    have hr_ne_m : r ≠ m := by omega
    have hr1_ne0 : r + 1 ≠ 0 := by omega
    dsimp only
    simp [hr_ne_m]
  · rw [dite_false_branch h0, dite_false_branch h0, dite_false_branch h0]
    by_cases hr0 : r = 0
    · rw [dite_true_branch hr0, dite_true_branch hr0]
      unfold spatialSlice3DGaugeTransform chordSiteGauge
      simp [hr0]
    · rw [dite_false_branch hr0, dite_false_branch hr0]
      by_cases hrm : r = m
      · rw [dite_true_branch hrm, dite_true_branch hrm]
        unfold spatialSlice3DGaugeTransform chordSiteGauge
        simp [hrm, hm_ne]
      · rw [dite_false_branch hrm, dite_false_branch hrm, chordInteriorGaugeEquiv_apply]
        unfold chordSiteGauge
        dsimp only
        simp [h0, hr0, hrm]

lemma chordPlaqHolonomy_chordInteriorGaugeEquiv {N b m : ℕ} [NeZero m]
    (h₀ h₁ : Spatial3D b → SUN N)
    (u₀ u₁ : SpatialSlice3DConfig N b) (w : ChordInteriorConfig N b m)
    (p : ChordPlaquette b m) :
    chordPlaqHolonomy (spatialSlice3DGaugeTransform h₀ u₀)
        (chordInteriorGaugeEquiv m h₀ h₁ w)
        (spatialSlice3DGaugeTransform h₁ u₁) p =
      chordSiteGauge m h₀ h₁ p.1.1.1.val p.1.1.2 * chordPlaqHolonomy u₀ w u₁ p *
        (chordSiteGauge m h₀ h₁ p.1.1.1.val p.1.1.2)⁻¹ := by
  rcases p with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩
  unfold chordPlaqHolonomy
  dsimp only
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  rw [evalChordLink_chordInteriorGaugeEquiv h₀ h₁ u₀ u₁ w r.val (le_of_lt r.isLt) x μ
        (fun _ => r.isLt),
    evalChordLink_chordInteriorGaugeEquiv h₀ h₁ u₀ u₁ w r.val (le_of_lt r.isLt)
      (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r.isLt),
    evalChordLink_chordInteriorGaugeEquiv h₀ h₁ u₀ u₁ w r.val (le_of_lt r.isLt) x ν
      (fun h => absurd h hν)]
  by_cases hμ : μ = 0
  · rw [dite_true_branch hμ, dite_true_branch hμ, dite_true_branch hμ, dite_true_branch hμ,
      dite_false_branch hν]
    rw [evalChordLink_chordInteriorGaugeEquiv h₀ h₁ u₀ u₁ w (r.val + 1) (by omega) x ν
      (fun h => absurd h hν), dite_false_branch hν]
    exact group_plaq_conj _ _ _ _ _ _ _ _
  · rw [dite_false_branch hμ, dite_false_branch hμ, dite_false_branch hμ, dite_false_branch hμ,
      dite_false_branch hν]
    rw [evalChordLink_chordInteriorGaugeEquiv h₀ h₁ u₀ u₁ w r.val (le_of_lt r.isLt)
      (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν), dite_false_branch hν,
      shiftSpatial3D_comm x (ν.pred hν) (μ.pred hμ)]
    exact group_plaq_conj _ _ _ _ _ _ _ _

theorem chordIntegrand_chordInteriorGaugeEquiv {N b m : ℕ} [NeZero b] [NeZero m]
    (β : ℝ) (h₀ h₁ : Spatial3D b → SUN N)
    (u₀ u₁ : SpatialSlice3DConfig N b) (w : ChordInteriorConfig N b m) :
    chordIntegrand β (spatialSlice3DGaugeTransform h₀ u₀)
        (chordInteriorGaugeEquiv m h₀ h₁ w)
        (spatialSlice3DGaugeTransform h₁ u₁) =
      chordIntegrand β u₀ w u₁ := by
  have hact : chordAction β (spatialSlice3DGaugeTransform h₀ u₀)
      (chordInteriorGaugeEquiv m h₀ h₁ w)
      (spatialSlice3DGaugeTransform h₁ u₁) = chordAction β u₀ w u₁ := by
    unfold chordAction
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [chordPlaqHolonomy_chordInteriorGaugeEquiv, sun_trace_conj]
  unfold chordIntegrand
  rw [slice3DMagneticAction_spatialGaugeTransform β h₀ u₀,
    slice3DMagneticAction_spatialGaugeTransform β h₁ u₁, hact]

/-- **Exact Independent Two-Slice 3D Spatial Gauge Invariance of `halfTorusSliceKernel`**:
For all `N, b, m ≥ 1` (`N : ℕ`), `β ∈ ℝ`, and **independent** 3D spatial gauge transformations
`h₀, h₁ : Spatial3D b → SUN N`,
`halfTorusSliceKernel N b m β (u₀^{h₀}) (u₁^{h₁}) = halfTorusSliceKernel N b m β u₀ u₁`. -/
theorem halfTorusSliceKernel_spatialGaugeTransform
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ)
    (h₀ h₁ : Spatial3D b → SUN N) (u₀ u₁ : SpatialSlice3DConfig N b) :
    halfTorusSliceKernel N b m β
        (spatialSlice3DGaugeTransform h₀ u₀)
        (spatialSlice3DGaugeTransform h₁ u₁) =
      halfTorusSliceKernel N b m β u₀ u₁ := by
  unfold halfTorusSliceKernel
  rw [← (measurePreserving_chordInteriorGaugeEquiv (N := N) (b := b) (m := m) h₀ h₁).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  exact chordIntegrand_chordInteriorGaugeEquiv β h₀ h₁ u₀ u₁ w

/-- Decidable predicate for the 3D comb spanning tree `𝒯_{3D}` on `Spatial3D b = (ℤ / 2bℤ)³`
rooted at `(0, 0, 0)`: trunk along axis `0`, ribs along axis `1`, twigs along axis `2`. -/
def IsCombTree3DLink {b : ℕ} (e : Spatial3D b × Fin 3) : Prop :=
  (e.2 = 0 ∧ (e.1 0).val + 1 < 2 * b ∧ e.1 1 = 0 ∧ e.1 2 = 0) ∨
  (e.2 = 1 ∧ (e.1 1).val + 1 < 2 * b ∧ e.1 2 = 0) ∨
  (e.2 = 2 ∧ (e.1 2).val + 1 < 2 * b)

instance instDecidablePredIsCombTree3DLink {b : ℕ} :
    DecidablePred (IsCombTree3DLink (b := b)) := by
  intro e; unfold IsCombTree3DLink; infer_instance

/-- Longitudinal tree links (`(2b)³ - 1` links) of the 3D comb spanning tree on `Spatial3D b`. -/
abbrev CombTree3DLink (b : ℕ) := { e : Spatial3D b × Fin 3 // IsCombTree3DLink e }

/-- Transverse fundamental-cycle loop links (`2 (2b)³ + 1` links) outside the 3D comb tree. -/
abbrev CombLoop3DLink (b : ℕ) := { e : Spatial3D b × Fin 3 // ¬IsCombTree3DLink e }

abbrev CombTree3DConfig (N b : ℕ) := CombTree3DLink b → SUN N
abbrev CombLoop3DConfig (N b : ℕ) := CombLoop3DLink b → SUN N

noncomputable def combTreeHaar (N b : ℕ) [NeZero b] : Measure (CombTree3DConfig N b) :=
  Measure.pi fun _ => sunHaar N

noncomputable def combLoopHaar (N b : ℕ) [NeZero b] : Measure (CombLoop3DConfig N b) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasureCombTreeHaar (N b : ℕ) [NeZero b] :
    IsProbabilityMeasure (combTreeHaar N b) := by
  unfold combTreeHaar; infer_instance

instance instIsProbabilityMeasureCombLoopHaar (N b : ℕ) [NeZero b] :
    IsProbabilityMeasure (combLoopHaar N b) := by
  unfold combLoopHaar; infer_instance

/-- 3D site constructor `(x₀, x₁, x₂) : Spatial3D b`. -/
def mkSpatial3D {b : ℕ} (x₀ x₁ x₂ : ZMod (2 * b)) : Spatial3D b
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

@[simp] lemma mkSpatial3D_zero {b : ℕ} (x₀ x₁ x₂ : ZMod (2 * b)) :
    mkSpatial3D x₀ x₁ x₂ 0 = x₀ := rfl
@[simp] lemma mkSpatial3D_one {b : ℕ} (x₀ x₁ x₂ : ZMod (2 * b)) :
    mkSpatial3D x₀ x₁ x₂ 1 = x₁ := rfl
@[simp] lemma mkSpatial3D_two {b : ℕ} (x₀ x₁ x₂ : ZMod (2 * b)) :
    mkSpatial3D x₀ x₁ x₂ 2 = x₂ := rfl

lemma mkSpatial3D_eta {b : ℕ} (x : Spatial3D b) :
    mkSpatial3D (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

private lemma zmod_add_one_ne_zero_of_lt {n : ℕ} [NeZero n] (a : ZMod n) (h : a.val + 1 < n) :
    a + 1 ≠ 0 := by
  intro heq
  have hcast : a + 1 = ((a.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast] at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt h, ZMod.val_zero] at hv
  omega

private lemma zmod_sub_one_val_succ {n : ℕ} [NeZero n] (a : ZMod n) (ha : a ≠ 0) :
    (a - 1).val + 1 = a.val := by
  have ha_pos : 0 < a.val := by
    by_contra h0
    have hv0 : a.val = 0 := by omega
    exact ha (ZMod.val_injective n (by simpa [ZMod.val_zero] using hv0))
  have hlt : a.val - 1 < n := by have := ZMod.val_lt a; omega
  have heq : a - 1 = ((a.val - 1 : ℕ) : ZMod n) := by
    have h1 : ((a.val - 1 : ℕ) : ZMod n) + 1 = a := by
      have hnat : ((a.val - 1 + 1 : ℕ) : ZMod n) = ((a.val - 1 : ℕ) : ZMod n) + 1 := by
        push_cast; rfl
      rw [← hnat, show a.val - 1 + 1 = a.val by omega, ZMod.natCast_zmod_val]
    calc a - 1 = (((a.val - 1 : ℕ) : ZMod n) + 1) - 1 := by rw [h1]
      _ = ((a.val - 1 : ℕ) : ZMod n) := by ring
  rw [heq, ZMod.val_natCast_of_lt hlt]
  omega

/-- Exact bijection between the 3D comb spanning-tree edges `CombTree3DLink b` and non-root spatial
sites `{ y : Spatial3D b // y ≠ 0 }`, proving `|𝒯_{3D}| = (2b)³ - 1`. -/
def combTreeEndpointEquiv (b : ℕ) [NeZero b] :
    CombTree3DLink b ≃ { y : Spatial3D b // y ≠ 0 } where
  toFun e := ⟨shiftSpatial3D e.1.1 e.1.2, by
    rcases e with ⟨⟨x, i⟩, he⟩
    fin_cases i
    · have hx0 : (x 0).val + 1 < 2 * b := by
        unfold IsCombTree3DLink at he; simp at he; exact he.1
      intro h0
      have hc := congrFun h0 0
      simp [shiftSpatial3D] at hc
      exact zmod_add_one_ne_zero_of_lt (x 0) hx0 hc
    · have hx1 : (x 1).val + 1 < 2 * b := by
        unfold IsCombTree3DLink at he; simp at he; exact he.1
      intro h0
      have hc := congrFun h0 1
      simp [shiftSpatial3D] at hc
      exact zmod_add_one_ne_zero_of_lt (x 1) hx1 hc
    · have hx2 : (x 2).val + 1 < 2 * b := by
        unfold IsCombTree3DLink at he; simp at he; exact he
      intro h0
      have hc := congrFun h0 2
      simp [shiftSpatial3D] at hc
      exact zmod_add_one_ne_zero_of_lt (x 2) hx2 hc⟩
  invFun y :=
    if h2 : y.1 2 ≠ 0 then
      ⟨(mkSpatial3D (y.1 0) (y.1 1) (y.1 2 - 1), 2),
        Or.inr (Or.inr ⟨rfl, by
          dsimp only [mkSpatial3D]
          rw [zmod_sub_one_val_succ (y.1 2) h2]
          exact ZMod.val_lt (y.1 2)⟩)⟩
    else if h1 : y.1 1 ≠ 0 then
      ⟨(mkSpatial3D (y.1 0) (y.1 1 - 1) 0, 1),
        Or.inr (Or.inl ⟨rfl, by
          dsimp only [mkSpatial3D]
          rw [zmod_sub_one_val_succ (y.1 1) h1]
          exact ZMod.val_lt (y.1 1), rfl⟩)⟩
    else
      ⟨(mkSpatial3D (y.1 0 - 1) 0 0, 0),
        Or.inl ⟨rfl, by
          have h0 : y.1 0 ≠ 0 := by
            intro hy0
            apply y.2
            ext j; fin_cases j
            · exact hy0
            · exact not_not.mp h1
            · exact not_not.mp h2
          dsimp only [mkSpatial3D]
          rw [zmod_sub_one_val_succ (y.1 0) h0]
          exact ZMod.val_lt (y.1 0), rfl, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨⟨x, i⟩, he⟩
    fin_cases i
    · have htree : (x 0).val + 1 < 2 * b ∧ x 1 = 0 ∧ x 2 = 0 := by
        unfold IsCombTree3DLink at he; simpa using he
      rcases htree with ⟨hx0, hx1, hx2⟩
      have hs2 : shiftSpatial3D x 0 2 = 0 := by simp [shiftSpatial3D, hx2]
      have hs1 : shiftSpatial3D x 0 1 = 0 := by simp [shiftSpatial3D, hx1]
      dsimp only
      simp only [Fin.zero_eta]
      rw [dite_false_branch (not_not.mpr hs2), dite_false_branch (not_not.mpr hs1)]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      ext j; fin_cases j <;> simp [shiftSpatial3D, hx1, hx2]
    · have htree : (x 1).val + 1 < 2 * b ∧ x 2 = 0 := by
        unfold IsCombTree3DLink at he; simpa using he
      rcases htree with ⟨hx1, hx2⟩
      have hs2 : shiftSpatial3D x 1 2 = 0 := by simp [shiftSpatial3D, hx2]
      have hs1 : shiftSpatial3D x 1 1 ≠ 0 := by
        simp only [shiftSpatial3D, Function.update_self]
        exact zmod_add_one_ne_zero_of_lt (x 1) hx1
      dsimp only
      simp only [Fin.mk_one]
      rw [dite_false_branch (not_not.mpr hs2), dite_true_branch hs1]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      ext j; fin_cases j <;> simp [shiftSpatial3D, hx2]
    · have hx2 : (x 2).val + 1 < 2 * b := by
        unfold IsCombTree3DLink at he; simpa using he
      have hs2 : shiftSpatial3D x 2 2 ≠ 0 := by
        simp only [shiftSpatial3D, Function.update_self]
        exact zmod_add_one_ne_zero_of_lt (x 2) hx2
      dsimp only
      simp only [Fin.reduceFinMk]
      rw [dite_true_branch hs2]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      ext j; fin_cases j <;> simp [shiftSpatial3D]
  right_inv y := by
    dsimp only
    by_cases h2 : y.1 2 ≠ 0
    · rw [dite_true_branch h2]
      apply Subtype.ext
      ext j; fin_cases j <;> simp [shiftSpatial3D, mkSpatial3D]
    · rw [dite_false_branch h2]
      have hy2 : y.1 2 = 0 := not_not.mp h2
      by_cases h1 : y.1 1 ≠ 0
      · rw [dite_true_branch h1]
        apply Subtype.ext
        ext j; fin_cases j <;> simp [shiftSpatial3D, mkSpatial3D, hy2]
      · rw [dite_false_branch h1]
        have hy1 : y.1 1 = 0 := not_not.mp h1
        apply Subtype.ext
        ext j; fin_cases j <;> simp [shiftSpatial3D, mkSpatial3D, hy1, hy2]

/-- Exact cardinality of longitudinal 3D comb tree links: `|𝒯_{3D}| = (2b)³ - 1`. -/
theorem card_combTree3DLink (b : ℕ) [NeZero b] :
    Fintype.card (CombTree3DLink b) = (2 * b) ^ 3 - 1 := by
  have : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
  rw [Fintype.card_congr (combTreeEndpointEquiv b)]
  have hsub : Fintype.card { y : Spatial3D b // y ≠ 0 } =
      (Finset.univ.erase (0 : Spatial3D b)).card :=
    Fintype.card_of_subtype (Finset.univ.erase (0 : Spatial3D b)) (by simp)
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcard3 : Fintype.card (Spatial3D b) = (2 * b) ^ 3 := by
    rw [Fintype.card_pi]
    simp [ZMod.card, pow_three]
  rw [hcard3]

/-- Exact cardinality of transverse 3D fundamental loop links: `|𝒯_{3D}^c| = 2 (2b)³ + 1`. -/
theorem card_combLoop3DLink (b : ℕ) [NeZero b] :
    Fintype.card (CombLoop3DLink b) = 2 * (2 * b) ^ 3 + 1 := by
  have : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
  have htot : Fintype.card (CombTree3DLink b) + Fintype.card (CombLoop3DLink b) =
      Fintype.card (Spatial3D b × Fin 3) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (IsCombTree3DLink (b := b)))
  have hcard_all : Fintype.card (Spatial3D b × Fin 3) = 3 * (2 * b) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    simp [ZMod.card]
    ring
  rw [card_combTree3DLink b, hcard_all] at htot
  have hpos : 1 ≤ (2 * b) ^ 3 := Nat.one_le_pow 3 (2 * b) (by have := NeZero.pos b; omega)
  omega

/-- Trunk holonomy along `((0, 0, 0), 0) → … → ((n - 1, 0, 0), 0)` reading only `CombTree3DConfig`. -/
noncomputable def combTrunkProd {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b) :
    ∀ (n : ℕ), n < 2 * b → SUN N
  | 0, _ => 1
  | n + 1, hn =>
      haveI : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
      combTrunkProd t n (by omega) *
        t ⟨(mkSpatial3D (n : ZMod (2 * b)) 0 0, 0),
          Or.inl ⟨rfl, by
            dsimp only [mkSpatial3D]
            rw [ZMod.val_natCast_of_lt (by omega)]
            exact hn, rfl, rfl⟩⟩

/-- Rib holonomy along `((x₀, 0, 0), 1) → … → ((x₀, n - 1, 0), 1)` reading only `CombTree3DConfig`. -/
noncomputable def combRibProd {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    (x₀ : ZMod (2 * b)) : ∀ (n : ℕ), n < 2 * b → SUN N
  | 0, _ => 1
  | n + 1, hn =>
      haveI : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
      combRibProd t x₀ n (by omega) *
        t ⟨(mkSpatial3D x₀ (n : ZMod (2 * b)) 0, 1),
          Or.inr (Or.inl ⟨rfl, by
            dsimp only [mkSpatial3D]
            rw [ZMod.val_natCast_of_lt (by omega)]
            exact hn, rfl⟩)⟩

/-- Twig holonomy along `((x₀, x₁, 0), 2) → … → ((x₀, x₁, n - 1), 2)` reading only `CombTree3DConfig`. -/
noncomputable def combTwigProd {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    (x₀ x₁ : ZMod (2 * b)) : ∀ (n : ℕ), n < 2 * b → SUN N
  | 0, _ => 1
  | n + 1, hn =>
      haveI : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
      combTwigProd t x₀ x₁ n (by omega) *
        t ⟨(mkSpatial3D x₀ x₁ (n : ZMod (2 * b)), 2),
          Or.inr (Or.inr ⟨rfl, by
            dsimp only [mkSpatial3D]
            rw [ZMod.val_natCast_of_lt (by omega)]
            exact hn⟩)⟩

/-- Unique path holonomy from root `(0, 0, 0)` to `x : Spatial3D b` along the 3D comb tree `𝒯_{3D}`,
depending exclusively on the tree coordinates `t : CombTree3DConfig N b`. -/
noncomputable def combTreePathFromTree {N b : ℕ} [NeZero b]
    (t : CombTree3DConfig N b) (x : Spatial3D b) : SUN N :=
  haveI : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
  combTrunkProd t (x 0).val (ZMod.val_lt (x 0)) *
    combRibProd t (x 0) (x 1).val (ZMod.val_lt (x 1)) *
    combTwigProd t (x 0) (x 1) (x 2).val (ZMod.val_lt (x 2))

theorem continuous_combTreePathFromTree {N b : ℕ} [NeZero b] (x : Spatial3D b) :
    Continuous (fun t : CombTree3DConfig N b => combTreePathFromTree t x) := by
  have : NeZero (2 * b) := ⟨by have := NeZero.pos b; omega⟩
  have htr : ∀ (n : ℕ) (hn : n < 2 * b),
      Continuous (fun t : CombTree3DConfig N b => combTrunkProd t n hn) := by
    intro n
    induction n with
    | zero => intro _; exact continuous_const
    | succ n ih =>
        intro hn
        exact (ih (by omega)).mul (continuous_apply _)
  have hrib : ∀ (x₀ : ZMod (2 * b)) (n : ℕ) (hn : n < 2 * b),
      Continuous (fun t : CombTree3DConfig N b => combRibProd t x₀ n hn) := by
    intro x₀ n
    induction n with
    | zero => intro _; exact continuous_const
    | succ n ih =>
        intro hn
        exact (ih (by omega)).mul (continuous_apply _)
  have htw : ∀ (x₀ x₁ : ZMod (2 * b)) (n : ℕ) (hn : n < 2 * b),
      Continuous (fun t : CombTree3DConfig N b => combTwigProd t x₀ x₁ n hn) := by
    intro x₀ x₁ n
    induction n with
    | zero => intro _; exact continuous_const
    | succ n ih =>
        intro hn
        exact (ih (by omega)).mul (continuous_apply _)
  unfold combTreePathFromTree
  exact ((htr _ _).mul (hrib _ _ _)).mul (htw _ _ _ _)

private lemma combTrunkProd_eq_one_of_zero {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    (n : ℕ) (hn : n < 2 * b) (h0 : n = 0) : combTrunkProd t n hn = 1 := by
  subst h0; rfl

private lemma combRibProd_eq_one_of_zero {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    (x₀ : ZMod (2 * b)) (n : ℕ) (hn : n < 2 * b) (h0 : n = 0) :
    combRibProd t x₀ n hn = 1 := by
  subst h0; rfl

private lemma combTwigProd_eq_one_of_zero {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    (x₀ x₁ : ZMod (2 * b)) (n : ℕ) (hn : n < 2 * b) (h0 : n = 0) :
    combTwigProd t x₀ x₁ n hn = 1 := by
  subst h0; rfl

private lemma combTrunkProd_congr {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (hn₁ : n₁ < 2 * b) (hn₂ : n₂ < 2 * b) :
    combTrunkProd t n₁ hn₁ = combTrunkProd t n₂ hn₂ := by
  subst h; rfl

private lemma combRibProd_congr {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    {x₀ y₀ : ZMod (2 * b)} (hx : x₀ = y₀)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (hn₁ : n₁ < 2 * b) (hn₂ : n₂ < 2 * b) :
    combRibProd t x₀ n₁ hn₁ = combRibProd t y₀ n₂ hn₂ := by
  subst hx; subst hn; rfl

private lemma combTwigProd_congr {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b)
    {x₀ y₀ x₁ y₁ : ZMod (2 * b)} (hx₀ : x₀ = y₀) (hx₁ : x₁ = y₁)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (hn₁ : n₁ < 2 * b) (hn₂ : n₂ < 2 * b) :
    combTwigProd t x₀ x₁ n₁ hn₁ = combTwigProd t y₀ y₁ n₂ hn₂ := by
  subst hx₀; subst hx₁; subst hn; rfl

lemma combTreePathFromTree_zero {N b : ℕ} [NeZero b] (t : CombTree3DConfig N b) :
    combTreePathFromTree t 0 = 1 := by
  unfold combTreePathFromTree
  have hz : ∀ j : Fin 3, ((0 : Spatial3D b) j).val = 0 := fun _ => ZMod.val_zero
  rw [combTrunkProd_eq_one_of_zero t _ _ (hz 0),
    combRibProd_eq_one_of_zero t _ _ _ (hz 1),
    combTwigProd_eq_one_of_zero t _ _ _ _ (hz 2),
    mul_one, mul_one]

lemma combTreePathFromTree_step {N b : ℕ} [NeZero b]
    (t : CombTree3DConfig N b) (e : CombTree3DLink b) :
    combTreePathFromTree t (shiftSpatial3D e.1.1 e.1.2) =
      combTreePathFromTree t e.1.1 * t e := by
  have hval_add1 : ∀ (a : ZMod (2 * b)), a.val + 1 < 2 * b → (a + 1).val = a.val + 1 := by
    intro a ha
    have hc : a + 1 = ((a.val + 1 : ℕ) : ZMod (2 * b)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast_of_lt ha]
  rcases e with ⟨⟨x, i⟩, he⟩
  fin_cases i
  · change combTreePathFromTree t (shiftSpatial3D x 0) =
      combTreePathFromTree t x * t ⟨(x, 0), he⟩
    have htree : (x 0).val + 1 < 2 * b ∧ x 1 = 0 ∧ x 2 = 0 := by
      unfold IsCombTree3DLink at he; simpa using he
    rcases htree with ⟨hx0, hx1, hx2⟩
    unfold combTreePathFromTree
    have hs0 : (shiftSpatial3D x 0 0).val = (x 0).val + 1 := by
      simp only [shiftSpatial3D, Function.update_self]; exact hval_add1 (x 0) hx0
    have hs1 : (shiftSpatial3D x 0 1).val = 0 := by simp [shiftSpatial3D, hx1]
    have hs2 : (shiftSpatial3D x 0 2).val = 0 := by simp [shiftSpatial3D, hx2]
    rw [combRibProd_eq_one_of_zero t _ _ _ hs1,
      combTwigProd_eq_one_of_zero t _ _ _ _ hs2,
      combRibProd_eq_one_of_zero t _ _ _ (by simp [hx1]),
      combTwigProd_eq_one_of_zero t _ _ _ _ (by simp [hx2]),
      mul_one, mul_one, mul_one, mul_one,
      combTrunkProd_congr t hs0 _ hx0]
    dsimp only [combTrunkProd]
    refine congrArg (combTrunkProd t (x 0).val _ * ·) ?_
    congr 1
    apply Subtype.ext
    dsimp only
    refine Prod.ext ?_ rfl
    ext j; fin_cases j <;> simp [mkSpatial3D, hx1, hx2]
  · change combTreePathFromTree t (shiftSpatial3D x 1) =
      combTreePathFromTree t x * t ⟨(x, 1), he⟩
    have htree : (x 1).val + 1 < 2 * b ∧ x 2 = 0 := by
      unfold IsCombTree3DLink at he; simpa using he
    rcases htree with ⟨hx1, hx2⟩
    unfold combTreePathFromTree
    have hs0 : shiftSpatial3D x 1 0 = x 0 := by simp [shiftSpatial3D]
    have hs1 : (shiftSpatial3D x 1 1).val = (x 1).val + 1 := by
      simp only [shiftSpatial3D, Function.update_self]; exact hval_add1 (x 1) hx1
    have hs2 : (shiftSpatial3D x 1 2).val = 0 := by simp [shiftSpatial3D, hx2]
    rw [combTwigProd_eq_one_of_zero t _ _ _ _ hs2,
      combTwigProd_eq_one_of_zero t _ _ _ _ (by simp [hx2]),
      mul_one, mul_one,
      combTrunkProd_congr t (congrArg ZMod.val hs0) _ (ZMod.val_lt (x 0)),
      combRibProd_congr t hs0 hs1 _ hx1]
    dsimp only [combRibProd]
    rw [← mul_assoc]
    refine congrArg ((combTrunkProd t (x 0).val _ * combRibProd t (x 0) (x 1).val _) * ·) ?_
    congr 1
    apply Subtype.ext
    dsimp only
    refine Prod.ext ?_ rfl
    rw [ZMod.natCast_zmod_val, ← hx2, mkSpatial3D_eta]
  · change combTreePathFromTree t (shiftSpatial3D x 2) =
      combTreePathFromTree t x * t ⟨(x, 2), he⟩
    have hx2 : (x 2).val + 1 < 2 * b := by
      unfold IsCombTree3DLink at he; simpa using he
    unfold combTreePathFromTree
    have hs0 : shiftSpatial3D x 2 0 = x 0 := by simp [shiftSpatial3D]
    have hs1 : shiftSpatial3D x 2 1 = x 1 := by simp [shiftSpatial3D]
    have hs2 : (shiftSpatial3D x 2 2).val = (x 2).val + 1 := by
      simp only [shiftSpatial3D, Function.update_self]; exact hval_add1 (x 2) hx2
    rw [combTrunkProd_congr t (congrArg ZMod.val hs0) _ (ZMod.val_lt (x 0)),
      combRibProd_congr t hs0 (congrArg ZMod.val hs1) _ (ZMod.val_lt (x 1)),
      combTwigProd_congr t hs0 hs1 hs2 _ hx2]
    dsimp only [combTwigProd]
    rw [← mul_assoc]
    refine congrArg
      ((combTrunkProd t (x 0).val _ * combRibProd t (x 0) (x 1).val _ *
        combTwigProd t (x 0) (x 1) (x 2).val _) * ·) ?_
    congr 1
    apply Subtype.ext
    dsimp only
    refine Prod.ext ?_ rfl
    rw [ZMod.natCast_zmod_val, mkSpatial3D_eta]

/-- Embedding `CombLoop3DConfig N b → SpatialSlice3DConfig N b` setting all `(2b)³ - 1` tree links
to `1` and keeping the `2 (2b)³ + 1` fundamental loop holonomies on non-tree links. -/
noncomputable def combLoopEmbed {N b : ℕ} (w : CombLoop3DConfig N b) : SpatialSlice3DConfig N b :=
  fun e => if h : IsCombTree3DLink e then 1 else w ⟨e, h⟩

theorem continuous_combLoopEmbed {N b : ℕ} :
    Continuous (combLoopEmbed (N := N) (b := b)) := by
  refine continuous_pi fun e => ?_
  by_cases h : IsCombTree3DLink e
  · have hfn : (fun w : CombLoop3DConfig N b => combLoopEmbed w e) = fun _ => 1 := by
      funext w; unfold combLoopEmbed; exact dite_true_branch h _ _
    rw [hfn]; exact continuous_const
  · let el : CombLoop3DLink b := ⟨e, h⟩
    have hfn : (fun w : CombLoop3DConfig N b => combLoopEmbed w e) = fun w => w el := by
      funext w; unfold combLoopEmbed; exact dite_false_branch h _ _
    rw [hfn]; exact continuous_apply el

/-- Projection `SpatialSlice3DConfig N b → CombLoop3DConfig N b` sending `u` to its basepoint-rooted
fundamental-cycle loop holonomies `H_u(x) * u(x, i) * H_u(x + e_i)⁻¹`. -/
noncomputable def combLoopProj {N b : ℕ} [NeZero b]
    (u : SpatialSlice3DConfig N b) : CombLoop3DConfig N b :=
  let t : CombTree3DConfig N b := fun e => u e.1
  fun e =>
    combTreePathFromTree t e.1.1 * u e.1 *
      (combTreePathFromTree t (shiftSpatial3D e.1.1 e.1.2))⁻¹

theorem continuous_combLoopProj {N b : ℕ} [NeZero b] :
    Continuous (combLoopProj (N := N) (b := b)) := by
  have ht_c : Continuous (fun (u : SpatialSlice3DConfig N b) (e : CombTree3DLink b) => u e.1) :=
    continuous_pi fun e => continuous_apply e.1
  refine continuous_pi fun e => ?_
  unfold combLoopProj
  exact (((continuous_combTreePathFromTree e.1.1).comp ht_c).mul (continuous_apply e.1)).mul
    (((continuous_combTreePathFromTree (shiftSpatial3D e.1.1 e.1.2)).comp ht_c).inv)

/-- Exact gauge-fixing identity: transforming `u` by `combTreePathFromTree (u|_{tree})` sets all
tree links to `1` and equals `combLoopEmbed (combLoopProj u)`. -/
theorem spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed
    {N b : ℕ} [NeZero b] (u : SpatialSlice3DConfig N b) :
    spatialSlice3DGaugeTransform
      (combTreePathFromTree (fun e : CombTree3DLink b => u e.1)) u =
      combLoopEmbed (combLoopProj u) := by
  funext e
  unfold spatialSlice3DGaugeTransform combLoopEmbed
  by_cases h : IsCombTree3DLink e
  · rw [dite_true_branch h]
    let et : CombTree3DLink b := ⟨e, h⟩
    have hstep := combTreePathFromTree_step (fun q : CombTree3DLink b => u q.1) et
    dsimp only [et] at hstep
    rw [hstep]
    exact group_tree_cancel _ _
  · rw [dite_false_branch h]
    rfl

/-- Reduced 4D `SU(N)` half-torus transfer kernel on the `2 (2b)³ + 1`-link transverse loop space. -/
noncomputable def reducedLoopSliceKernel (N b m : ℕ) [NeZero b]
    (β : ℝ) (w₀ w₁ : CombLoop3DConfig N b) : ℝ :=
  halfTorusSliceKernel N b m β (combLoopEmbed w₀) (combLoopEmbed w₁)

theorem continuous_reducedLoopSliceKernel (N b m : ℕ) [NeZero b] (β : ℝ) :
    Continuous (Function.uncurry (reducedLoopSliceKernel N b m β)) :=
  ((continuous_halfTorusSliceKernel N b m β).comp
    ((continuous_combLoopEmbed.comp continuous_fst).prodMk
      (continuous_combLoopEmbed.comp continuous_snd))).congr fun ⟨_, _⟩ => rfl

theorem reducedLoopSliceKernel_pos (N b m : ℕ) [NeZero b] (β : ℝ)
    (w₀ w₁ : CombLoop3DConfig N b) :
    0 < reducedLoopSliceKernel N b m β w₀ w₁ :=
  halfTorusSliceKernel_pos N b m β (combLoopEmbed w₀) (combLoopEmbed w₁)

theorem reducedLoopSliceKernel_symm (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ)
    (w₀ w₁ : CombLoop3DConfig N b) :
    reducedLoopSliceKernel N b m β w₀ w₁ = reducedLoopSliceKernel N b m β w₁ w₀ :=
  halfTorusSliceKernel_symm N b m β (combLoopEmbed w₀) (combLoopEmbed w₁)

/-- **Exact Pointwise Reduction of `halfTorusSliceKernel` to `reducedLoopSliceKernel`**:
`K_{N, b, m, β}(u₀, u₁) = K^{\mathrm{loop}}_{N, b, m, β}(combLoopProj u₀, combLoopProj u₁)`. -/
theorem halfTorusSliceKernel_eq_reducedLoopSliceKernel
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    halfTorusSliceKernel N b m β u₀ u₁ =
      reducedLoopSliceKernel N b m β (combLoopProj u₀) (combLoopProj u₁) := by
  unfold reducedLoopSliceKernel
  rw [← spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed u₀,
    ← spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed u₁,
    halfTorusSliceKernel_spatialGaugeTransform]

/-- Triangular shear homeomorphism `(t, w_raw) ↦ (t, H_t * w_raw * H_t⁻¹)` on
`CombTree3DConfig N b × CombLoop3DConfig N b`. -/
noncomputable def combTreeLoopShearHomeomorph (N b : ℕ) [NeZero b] :
    (CombTree3DConfig N b × CombLoop3DConfig N b) ≃ₜ
      (CombTree3DConfig N b × CombLoop3DConfig N b) where
  toFun p :=
    (p.1, fun e =>
      combTreePathFromTree p.1 e.1.1 * p.2 e *
        (combTreePathFromTree p.1 (shiftSpatial3D e.1.1 e.1.2))⁻¹)
  invFun q :=
    (q.1, fun e =>
      (combTreePathFromTree q.1 e.1.1)⁻¹ * q.2 e *
        combTreePathFromTree q.1 (shiftSpatial3D e.1.1 e.1.2))
  left_inv := fun ⟨t, w⟩ => by
    refine Prod.ext rfl (funext fun e => ?_)
    exact group_bilateral_left_inv _ _ _
  right_inv := fun ⟨t, w'⟩ => by
    refine Prod.ext rfl (funext fun e => ?_)
    exact group_bilateral_right_inv _ _ _
  continuous_toFun := by
    refine continuous_fst.prodMk (continuous_pi fun e => ?_)
    exact (((continuous_combTreePathFromTree e.1.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)).mul
      (((continuous_combTreePathFromTree (shiftSpatial3D e.1.1 e.1.2)).comp continuous_fst).inv)
  continuous_invFun := by
    refine continuous_fst.prodMk (continuous_pi fun e => ?_)
    exact ((((continuous_combTreePathFromTree e.1.1).comp continuous_fst).inv).mul
      ((continuous_apply e).comp continuous_snd)).mul
      ((continuous_combTreePathFromTree (shiftSpatial3D e.1.1 e.1.2)).comp continuous_fst)

theorem measurePreserving_combTreeLoopShear (N b : ℕ) [NeZero b] :
    MeasurePreserving (combTreeLoopShearHomeomorph N b).toMeasurableEquiv
      ((combTreeHaar N b).prod (combLoopHaar N b))
      ((combTreeHaar N b).prod (combLoopHaar N b)) where
  measurable := (combTreeLoopShearHomeomorph N b).toMeasurableEquiv.measurable
  map_eq := by
    let Φ := (combTreeLoopShearHomeomorph N b).toMeasurableEquiv
    have hfiber : ∀ t : CombTree3DConfig N b,
        MeasurePreserving
          (MeasurableEquiv.piCongrRight fun e : CombLoop3DLink b =>
            sunBilateralMeasurableEquiv
              (combTreePathFromTree t e.1.1)
              (combTreePathFromTree t (shiftSpatial3D e.1.1 e.1.2)))
          (combLoopHaar N b) (combLoopHaar N b) := by
      intro t
      unfold combLoopHaar
      exact MeasureTheory.measurePreserving_pi
        (fun _ : CombLoop3DLink b => sunHaar N)
        (fun _ : CombLoop3DLink b => sunHaar N)
        (fun e =>
          measurePreserving_sunBilateralMeasurableEquiv
            (combTreePathFromTree t e.1.1)
            (combTreePathFromTree t (shiftSpatial3D e.1.1 e.1.2)))
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply Φ.measurable (hs.prod ht),
      Measure.prod_apply (Φ.measurable (hs.prod ht))]
    have hslice : ∀ x : CombTree3DConfig N b,
        (combLoopHaar N b) (Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ => (combLoopHaar N b) t) x := by
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t)) =
            (MeasurableEquiv.piCongrRight fun e : CombLoop3DLink b =>
              sunBilateralMeasurableEquiv
                (combTreePathFromTree x e.1.1)
                (combTreePathFromTree x (shiftSpatial3D e.1.1 e.1.2))) ⁻¹' t := by
          ext w
          simp [Φ, combTreeLoopShearHomeomorph, hx]
          rfl
        rw [hpre, (hfiber x).measure_preimage ht.nullMeasurableSet]
      · rw [Set.indicator_of_notMem hx]
        have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
          ext w
          simp [Φ, combTreeLoopShearHomeomorph, hx]
        rw [hpre, measure_empty]
    simp_rw [hslice]
    rw [MeasureTheory.lintegral_indicator hs, MeasureTheory.lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]

/-- Full measure-preserving decomposition `SpatialSlice3DConfig N b ≃ᵐ CombTree3DConfig N b × CombLoop3DConfig N b`
sending `u ↦ (u|_{tree}, combLoopProj u)`. -/
noncomputable def combTreeLoopMeasurableEquiv (N b : ℕ) [NeZero b] :
    SpatialSlice3DConfig N b ≃ᵐ (CombTree3DConfig N b × CombLoop3DConfig N b) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Spatial3D b × Fin 3 => SUN N)
    (IsCombTree3DLink (b := b))).trans
    (combTreeLoopShearHomeomorph N b).toMeasurableEquiv

theorem measurePreserving_combTreeLoopMeasurableEquiv (N b : ℕ) [NeZero b] :
    MeasurePreserving (combTreeLoopMeasurableEquiv N b)
      (slice3DHaar N b) ((combTreeHaar N b).prod (combLoopHaar N b)) := by
  unfold combTreeLoopMeasurableEquiv
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Spatial3D b × Fin 3 => SUN N)
        (IsCombTree3DLink (b := b)))
      (slice3DHaar N b) ((combTreeHaar N b).prod (combLoopHaar N b)) := by
    unfold slice3DHaar combTreeHaar combLoopHaar
    exact measurePreserving_piEquivPiSubtypeProd
      (fun _ : Spatial3D b × Fin 3 => sunHaar N) (IsCombTree3DLink (b := b))
  exact (measurePreserving_combTreeLoopShear N b).comp h1

/-- Pushing `slice3DHaar N b` forward along `combLoopProj` gives the exact product `SU(N)` Haar
probability measure `combLoopHaar N b` on `(SU(N))^{2(2b)³ + 1}`. -/
theorem measurePreserving_combLoopProj (N b : ℕ) [NeZero b] :
    MeasurePreserving (combLoopProj (N := N) (b := b))
      (slice3DHaar N b) (combLoopHaar N b) := by
  have hcomp : (combLoopProj (N := N) (b := b)) =
      Prod.snd ∘ ⇑(combTreeLoopMeasurableEquiv N b) := rfl
  rw [hcomp]
  exact (MeasureTheory.measurePreserving_snd (μ := combTreeHaar N b) (ν := combLoopHaar N b)).comp
    (measurePreserving_combTreeLoopMeasurableEquiv N b)

/-- **Exact Lossless 3D Loop-Space Formula for `Z_N(2m, (2b)³; β)` (`3 → 2` Polarizations)**:
Integrates out all `(2b)³ - 1` longitudinal tree links with factor `1`. -/
theorem partitionFunction_kChordTorus_two_eq_integral_reducedLoopKernel_sq
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    partitionFunction N (kChordTorusDim 2 m b) β =
      ∫ w₀ : CombLoop3DConfig N b,
        ∫ w₁ : CombLoop3DConfig N b,
          (reducedLoopSliceKernel N b m β w₀ w₁) ^ 2
          ∂(combLoopHaar N b) ∂(combLoopHaar N b) := by
  rw [partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq N b m β]
  have hmp_prod := (measurePreserving_combLoopProj N b).prod (measurePreserving_combLoopProj N b)
  let G : CombLoop3DConfig N b × CombLoop3DConfig N b → ℝ :=
    fun q => (reducedLoopSliceKernel N b m β q.1 q.2) ^ 2
  have hG_c : Continuous G :=
    ((continuous_reducedLoopSliceKernel N b m β).pow 2).congr fun ⟨_, _⟩ => rfl
  have hK_sq_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      (halfTorusSliceKernel N b m β p.1 p.2) ^ 2) :=
    ((continuous_halfTorusSliceKernel N b m β).pow 2).congr fun ⟨_, _⟩ => rfl
  have hstep1 : (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₁ : SpatialSlice3DConfig N b,
        (halfTorusSliceKernel N b m β u₀ u₁) ^ 2
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      ∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
        G (Prod.map combLoopProj combLoopProj p)
        ∂((slice3DHaar N b).prod (slice3DHaar N b)) := by
    rw [← MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b)
      (fun p => (halfTorusSliceKernel N b m β p.1 p.2) ^ 2)
      (hK_sq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u₀, u₁⟩ => ?_)
    dsimp only [G, Prod.map]
    rw [halfTorusSliceKernel_eq_reducedLoopSliceKernel]
  have hstep2 : (∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
      G (Prod.map combLoopProj combLoopProj p)
      ∂((slice3DHaar N b).prod (slice3DHaar N b))) =
      ∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
      ∂((combLoopHaar N b).prod (combLoopHaar N b)) :=
    measurePreserving_integral_comp_cont hmp_prod hG_c
  have hstep3 : (∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
      ∂((combLoopHaar N b).prod (combLoopHaar N b))) =
      ∫ w₀ : CombLoop3DConfig N b,
        ∫ w₁ : CombLoop3DConfig N b,
          (reducedLoopSliceKernel N b m β w₀ w₁) ^ 2
          ∂(combLoopHaar N b) ∂(combLoopHaar N b) :=
    MeasureTheory.integral_prod (μ := combLoopHaar N b) (ν := combLoopHaar N b) G
      (hG_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Exact Lossless 3D Loop-Space Formula for `Z_N(4m, (2b)³; β)` (`3 → 2` Polarizations)**. -/
theorem partitionFunction_kChordTorus_four_eq_integral_reducedLoopKernelTwo_sq
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    partitionFunction N (kChordTorusDim 4 m b) β =
      ∫ w₀ : CombLoop3DConfig N b,
        ∫ w₂ : CombLoop3DConfig N b,
          (kernelCompose (combLoopHaar N b)
            (reducedLoopSliceKernel N b m β) (reducedLoopSliceKernel N b m β) w₀ w₂) ^ 2
          ∂(combLoopHaar N b) ∂(combLoopHaar N b) := by
  rw [partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq N b m β]
  have hconv : ∀ u₀ u₂ : SpatialSlice3DConfig N b,
      kernelCompose (slice3DHaar N b)
        (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) u₀ u₂ =
      kernelCompose (combLoopHaar N b)
        (reducedLoopSliceKernel N b m β) (reducedLoopSliceKernel N b m β)
        (combLoopProj u₀) (combLoopProj u₂) := by
    intro u₀ u₂
    unfold kernelCompose
    have hfn : (fun u₁ : SpatialSlice3DConfig N b =>
        halfTorusSliceKernel N b m β u₀ u₁ * halfTorusSliceKernel N b m β u₁ u₂) =
        fun u₁ =>
          reducedLoopSliceKernel N b m β (combLoopProj u₀) (combLoopProj u₁) *
            reducedLoopSliceKernel N b m β (combLoopProj u₁) (combLoopProj u₂) := by
      funext u₁
      rw [halfTorusSliceKernel_eq_reducedLoopSliceKernel N b m β u₀ u₁,
        halfTorusSliceKernel_eq_reducedLoopSliceKernel N b m β u₁ u₂]
    have hrc : Continuous (fun w₁ : CombLoop3DConfig N b =>
        reducedLoopSliceKernel N b m β (combLoopProj u₀) w₁ *
          reducedLoopSliceKernel N b m β w₁ (combLoopProj u₂)) :=
      (((continuous_reducedLoopSliceKernel N b m β).comp
        (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
      (((continuous_reducedLoopSliceKernel N b m β).comp
        (continuous_id.prodMk continuous_const)).congr fun _ => rfl)
    rw [hfn]
    exact measurePreserving_integral_comp_cont (measurePreserving_combLoopProj N b) hrc
  have hmp_prod := (measurePreserving_combLoopProj N b).prod (measurePreserving_combLoopProj N b)
  let G : CombLoop3DConfig N b × CombLoop3DConfig N b → ℝ :=
    fun q => (kernelCompose (combLoopHaar N b)
      (reducedLoopSliceKernel N b m β) (reducedLoopSliceKernel N b m β) q.1 q.2) ^ 2
  have hG_c : Continuous G :=
    ((continuous_kernelCompose (combLoopHaar N b)
      (continuous_reducedLoopSliceKernel N b m β)
      (continuous_reducedLoopSliceKernel N b m β)).pow 2).congr fun ⟨_, _⟩ => rfl
  have hK2_sq_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      (kernelCompose (slice3DHaar N b)
        (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) p.1 p.2) ^ 2) :=
    ((continuous_kernelCompose (slice3DHaar N b)
      (continuous_halfTorusSliceKernel N b m β)
      (continuous_halfTorusSliceKernel N b m β)).pow 2).congr fun ⟨_, _⟩ => rfl
  have hstep1 : (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₂ : SpatialSlice3DConfig N b,
        (kernelCompose (slice3DHaar N b)
          (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) u₀ u₂) ^ 2
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      ∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
        G (Prod.map combLoopProj combLoopProj p)
        ∂((slice3DHaar N b).prod (slice3DHaar N b)) := by
    rw [← MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b)
      (fun p => (kernelCompose (slice3DHaar N b)
        (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β) p.1 p.2) ^ 2)
      (hK2_sq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u₀, u₂⟩ => ?_)
    dsimp only [G, Prod.map]
    rw [hconv u₀ u₂]
  have hstep2 : (∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
      G (Prod.map combLoopProj combLoopProj p)
      ∂((slice3DHaar N b).prod (slice3DHaar N b))) =
      ∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
      ∂((combLoopHaar N b).prod (combLoopHaar N b)) :=
    measurePreserving_integral_comp_cont hmp_prod hG_c
  have hstep3 : (∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
      ∂((combLoopHaar N b).prod (combLoopHaar N b))) =
      ∫ w₀ : CombLoop3DConfig N b,
        ∫ w₂ : CombLoop3DConfig N b,
          (kernelCompose (combLoopHaar N b)
            (reducedLoopSliceKernel N b m β) (reducedLoopSliceKernel N b m β) w₀ w₂) ^ 2
          ∂(combLoopHaar N b) ∂(combLoopHaar N b) :=
    MeasureTheory.integral_prod (μ := combLoopHaar N b) (ν := combLoopHaar N b) G
      (hG_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Unconditional Reduced 3D Loop-Space Mutual-Information Upper Bound on `a_N(2m; β)`**:
Eliminates all `(4m)³ - 1` longitudinal 3D spatial tree links, bounding `a_N(2m; β)` directly by
the mutual information of the `2 (4m)³ + 1` transverse fundamental loop holonomies at `t = 0` and `t = m`. -/
theorem singleTorusPartitionDefect_even_le_reducedLoop_mutualInfo
    (N m : ℕ) [NeZero m] (β : ℝ) :
    let K := reducedLoopSliceKernel N (2 * m) m β
    let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
    let p : CombLoop3DConfig N (2 * m) → CombLoop3DConfig N (2 * m) → ℝ :=
      fun w₀ w₁ => (K w₀ w₁) ^ 2 / Z₂
    let π : CombLoop3DConfig N (2 * m) → ℝ :=
      fun w₀ => ∫ w₁, p w₀ w₁ ∂(combLoopHaar N (2 * m))
    singleTorusPartitionDefect N (2 * m) β ≤
      ∫ w₀, ∫ w₁, p w₀ w₁ * Real.log (p w₀ w₁ / (π w₀ * π w₁))
        ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  intro K Z₂ p π
  have hmi := symmetricKernel_partitionDefect_le_mutualInfo
    (μ := combLoopHaar N (2 * m))
    (K := K)
    (continuous_reducedLoopSliceKernel N (2 * m) m β)
    (reducedLoopSliceKernel_pos N (2 * m) m β)
    (reducedLoopSliceKernel_symm N (2 * m) m β)
  dsimp only at hmi
  have hdim2 : halfTorusDim (2 * m) = kChordTorusDim 2 m (2 * m) := by
    funext μ; fin_cases μ <;> rfl
  have hdim4 : isoDoubleTorusDim (2 * m) = kChordTorusDim 4 m (2 * m) := by
    funext μ; fin_cases μ
    · change 2 * (2 * m) = 4 * m; omega
    · rfl
    · rfl
    · rfl
  have hZ2 : Z₂ = ∫ w₀, ∫ w₁, (K w₀ w₁) ^ 2 ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m)) := by
    dsimp only [Z₂]
    rw [partitionFunction_congr_dim N hdim2 β]
    exact partitionFunction_kChordTorus_two_eq_integral_reducedLoopKernel_sq N (2 * m) m β
  have hZ4 : partitionFunction N (isoDoubleTorusDim (2 * m)) β =
      ∫ w₀, ∫ w₂, (∫ w₁, K w₀ w₁ * K w₁ w₂ ∂(combLoopHaar N (2 * m))) ^ 2
        ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m)) := by
    rw [partitionFunction_congr_dim N hdim4 β]
    exact partitionFunction_kChordTorus_four_eq_integral_reducedLoopKernelTwo_sq N (2 * m) m β
  unfold singleTorusPartitionDefect
  change Real.log Z₂ - (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) ≤ _
  simpa only [← hZ2, ← hZ4] using hmi

/-- Diagonal basepoint conjugation `(combLoopConj g w)(e) = g * w(e) * g⁻¹` on `CombLoop3DConfig`. -/
noncomputable def combLoopConj {N b : ℕ} (g : SUN N) (w : CombLoop3DConfig N b) :
    CombLoop3DConfig N b :=
  fun e => g * w e * g⁻¹

lemma combLoopEmbed_combLoopConj {N b : ℕ} (g : SUN N) (w : CombLoop3DConfig N b) :
    combLoopEmbed (combLoopConj g w) =
      spatialSlice3DGaugeTransform (fun _ => g) (combLoopEmbed w) := by
  funext e
  unfold spatialSlice3DGaugeTransform combLoopEmbed combLoopConj
  dsimp only
  by_cases h : IsCombTree3DLink e
  · rw [dite_true_branch h, dite_true_branch h, mul_one, mul_inv_cancel]
  · rw [dite_false_branch h, dite_false_branch h]

/-- **Exact Independent Basepoint `Ad(SU(N)) × Ad(SU(N))` Color-Singlet Invariance of
`reducedLoopSliceKernel`**:
Because the periodic 3-torus `(ℤ / 2bℤ)³` has **zero boundary pins**, `reducedLoopSliceKernel` is
invariant under independent global `SU(N)` conjugations `g₀, g₁ ∈ SU(N)` on the two opposite slices:
`K^{\mathrm{loop}}(g₀ w₀ g₀⁻¹, g₁ w₁ g₁⁻¹) = K^{\mathrm{loop}}(w₀, w₁)`. -/
theorem reducedLoopSliceKernel_basepointConj
    (N b m : ℕ) [NeZero b] [NeZero m] (β : ℝ)
    (g₀ g₁ : SUN N) (w₀ w₁ : CombLoop3DConfig N b) :
    reducedLoopSliceKernel N b m β (combLoopConj g₀ w₀) (combLoopConj g₁ w₁) =
      reducedLoopSliceKernel N b m β w₀ w₁ := by
  unfold reducedLoopSliceKernel
  rw [combLoopEmbed_combLoopConj g₀ w₀, combLoopEmbed_combLoopConj g₁ w₁]
  exact halfTorusSliceKernel_spatialGaugeTransform N b m β (fun _ => g₀) (fun _ => g₁) _ _

/-- **Non-Abelian `SU(N)` (`N ≥ 2`) Schur Annihilation of Linear 1-Gluon Cross-Slice Couplings**:
For any linear cross-slice coupling matrix `C : Matrix (Fin N) (Fin N) ℂ` and traceless Lie-algebra
perturbation `X : Matrix (Fin N) (Fin N) ℂ` (`X.trace = 0`), averaging `Tr(C * Ad_g(X))` over the
unpinned basepoint color orientation `g ∈ SU(N)` vanishes identically (in sharp contrast to Abelian
`U(1)` where `Ad_g = id` transmits 1-photon modes at linear order). -/
theorem integral_sunHaar_trace_mul_sunAdjoint_eq_zero
    {N : ℕ} (C X : Matrix (Fin N) (Fin N) ℂ) (hX : X.trace = 0) :
    (∫ g : SUN N, (C * sunAdjoint g X).trace ∂(sunHaar N)) = 0 := by
  let f : Fin N → Fin N → SUN N → ℂ := fun i j g => C i j * sunAdjoint g X j i
  have hf_int : ∀ i j : Fin N, Integrable (f i j) (sunHaar N) := fun i j =>
    (continuous_const.mul (continuous_sunAdjoint_entry X j i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand : (fun g : SUN N => (C * sunAdjoint g X).trace) =
      fun g : SUN N => ∑ i : Fin N, (∑ j : Fin N, f i j g) := by
    funext g
    simp [f, Matrix.trace, Matrix.mul_apply]
  rw [hexpand, integral_finsetSum Finset.univ
    (f := fun (i : Fin N) (g : SUN N) => ∑ j : Fin N, f i j g)
    (fun i _ => integrable_finsetSum Finset.univ fun j _ => hf_int i j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum Finset.univ (f := f i) (fun j _ => hf_int i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only [f]
  rw [integral_const_mul, integral_sunHaar_conj_entry_eq_zero hX j i, mul_zero]


/-! ## Section 4: 't Hooft Spatial `ℤ_N³` Center-Twist Symmetry, Center-Twisted Partition Functions `Z_N^{twist = z}`, Diamagnetic Inequality, and Exact Two-Sector Master Bound -/

lemma centerPhase_zero_eq_one (N : ℕ) [NeZero N] : centerPhase N 0 = 1 := by
  apply Subtype.ext
  change centerScalar N 0 • (1 : Matrix (Fin N) (Fin N) ℂ) = 1
  rw [centerScalar_zero, one_smul]

lemma centerPhase_comm {N : ℕ} [NeZero N] (k : ZMod N) (U : SUN N) :
    centerPhase N k * U = U * centerPhase N k := by
  apply Subtype.ext
  change (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) * U.1 =
    U.1 * (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ))
  simp

lemma centerPhase_inv_eq_neg (N : ℕ) [NeZero N] (k : ZMod N) :
    (centerPhase N k)⁻¹ = centerPhase N (-k) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← centerPhase_mul, neg_add_cancel, centerPhase_zero_eq_one]

private lemma group_central_plaq_cancel {G : Type*} [Group G] {ci cj : G}
    (hci : ∀ g : G, ci * g = g * ci) (hcj : ∀ g : G, cj * g = g * cj)
    (a b c d : G) :
    (ci * a) * (cj * b) * (ci * c)⁻¹ * (cj * d)⁻¹ = a * b * c⁻¹ * d⁻¹ := by
  rw [_root_.mul_inv_rev ci c, _root_.mul_inv_rev cj d]
  calc (ci * a) * (cj * b) * (c⁻¹ * ci⁻¹) * (d⁻¹ * cj⁻¹)
      = ci * (a * (cj * (b * c⁻¹))) * ci⁻¹ * (d⁻¹ * cj⁻¹) := by group
    _ = (a * (cj * (b * c⁻¹))) * ci * ci⁻¹ * (d⁻¹ * cj⁻¹) := by rw [hci]
    _ = a * (cj * (b * c⁻¹ * d⁻¹)) * cj⁻¹ := by group
    _ = a * ((b * c⁻¹ * d⁻¹) * cj) * cj⁻¹ := by rw [hcj]
    _ = a * b * c⁻¹ * d⁻¹ := by group

private lemma sq_sum_le_card_mul_sum_sq_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      have hdiff : 0 ≤ ∑ j ∈ s, (f a - f j) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : (∑ j ∈ s, (f a - f j) ^ 2) =
          (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
        have h1 : ∀ j ∈ s, (f a - f j) ^ 2 = (f a) ^ 2 - 2 * f a * f j + (f j) ^ 2 :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      nlinarith

/-- Singular 't Hooft spatial `ℤ_N³` center twist multiplying spatial links `(x, i)` crossing the
hyperplane `x i = 0` by `centerPhase N (z i) ∈ Z(SU(N))`. -/
noncomputable def spatialCenterTwist {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (u : SpatialSlice3DConfig N b) : SpatialSlice3DConfig N b :=
  fun e => if e.1 e.2 = 0 then centerPhase N (z e.2) * u e else u e

@[simp]
theorem spatialCenterTwist_zero {N b : ℕ} [NeZero N] (u : SpatialSlice3DConfig N b) :
    spatialCenterTwist (0 : Fin 3 → ZMod N) u = u := by
  funext e
  unfold spatialCenterTwist
  simp [centerPhase_zero_eq_one]

theorem spatialCenterTwist_add {N b : ℕ} [NeZero N]
    (z₁ z₂ : Fin 3 → ZMod N) (u : SpatialSlice3DConfig N b) :
    spatialCenterTwist (z₁ + z₂) u = spatialCenterTwist z₁ (spatialCenterTwist z₂ u) := by
  funext e
  unfold spatialCenterTwist
  by_cases h : e.1 e.2 = 0
  · simp [h, centerPhase_mul, mul_assoc]
  · simp [h]

theorem spatialCenterTwist_neg_cancel {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (u : SpatialSlice3DConfig N b) :
    spatialCenterTwist z (spatialCenterTwist (-z) u) = u := by
  rw [← spatialCenterTwist_add, add_neg_cancel, spatialCenterTwist_zero]

/-- `spatialCenterTwist z` as a measure-preserving `MeasurableEquiv` on `SpatialSlice3DConfig N b`. -/
noncomputable def spatialCenterTwistMeasurableEquiv {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) : SpatialSlice3DConfig N b ≃ᵐ SpatialSlice3DConfig N b :=
  MeasurableEquiv.piCongrRight fun e =>
    sunBilateralMeasurableEquiv
      (if e.1 e.2 = 0 then centerPhase N (z e.2) else 1) 1

@[simp]
lemma spatialCenterTwistMeasurableEquiv_apply {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (u : SpatialSlice3DConfig N b) :
    spatialCenterTwistMeasurableEquiv z u = spatialCenterTwist z u := by
  funext e
  unfold spatialCenterTwistMeasurableEquiv spatialCenterTwist
  change sunBilateralMeasurableEquiv
    (if e.1 e.2 = 0 then centerPhase N (z e.2) else 1) 1 (u e) = _
  rw [sunBilateralMeasurableEquiv_apply, inv_one, mul_one]
  by_cases h : e.1 e.2 = 0 <;> simp [h]

theorem measurePreserving_spatialCenterTwist {N b : ℕ} [NeZero N] [NeZero b]
    (z : Fin 3 → ZMod N) :
    MeasurePreserving (spatialCenterTwist (N := N) (b := b) z)
      (slice3DHaar N b) (slice3DHaar N b) := by
  have heq : (spatialCenterTwist (N := N) (b := b) z) =
      ⇑(spatialCenterTwistMeasurableEquiv z) := by
    funext u; exact (spatialCenterTwistMeasurableEquiv_apply z u).symm
  rw [heq]
  unfold spatialCenterTwistMeasurableEquiv slice3DHaar
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Spatial3D b × Fin 3 => sunHaar N)
    (fun _ : Spatial3D b × Fin 3 => sunHaar N)
    fun _ => measurePreserving_sunBilateralMeasurableEquiv _ _

theorem continuous_spatialCenterTwist {N b : ℕ} [NeZero N] (z : Fin 3 → ZMod N) :
    Continuous (spatialCenterTwist (N := N) (b := b) z) := by
  refine continuous_pi fun e => ?_
  by_cases h : e.1 e.2 = 0
  · have hfn : (fun u : SpatialSlice3DConfig N b => spatialCenterTwist z u e) =
        fun u => centerPhase N (z e.2) * u e := by
      funext u; unfold spatialCenterTwist; simp [h]
    rw [hfn]; exact continuous_const.mul (continuous_apply e)
  · have hfn : (fun u : SpatialSlice3DConfig N b => spatialCenterTwist z u e) =
        fun u => u e := by
      funext u; unfold spatialCenterTwist; simp [h]
    rw [hfn]; exact continuous_apply e

theorem slice3DPlaqHolonomy_spatialCenterTwist {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (u : SpatialSlice3DConfig N b) (P : MagPlaq3D b) :
    slice3DPlaqHolonomy (spatialCenterTwist z u) P = slice3DPlaqHolonomy u P := by
  rcases P with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  have hne : i ≠ j := ne_of_lt hij
  unfold slice3DPlaqHolonomy
  dsimp only
  have hs_ji : shiftSpatial3D x j i = x i := by
    simp [shiftSpatial3D, Function.update_of_ne hne]
  have hs_ij : shiftSpatial3D x i j = x j := by
    simp [shiftSpatial3D, Function.update_of_ne (Ne.symm hne)]
  let ci : SUN N := if x i = 0 then centerPhase N (z i) else 1
  let cj : SUN N := if x j = 0 then centerPhase N (z j) else 1
  have hci : ∀ g : SUN N, ci * g = g * ci := by
    intro g; dsimp only [ci]; split_ifs <;> simp [centerPhase_comm]
  have hcj : ∀ g : SUN N, cj * g = g * cj := by
    intro g; dsimp only [cj]; split_ifs <;> simp [centerPhase_comm]
  have h0 : spatialCenterTwist z u (x, i) = ci * u (x, i) := by
    unfold spatialCenterTwist; dsimp only [ci]; split_ifs <;> simp
  have h1 : spatialCenterTwist z u (shiftSpatial3D x i, j) = cj * u (shiftSpatial3D x i, j) := by
    unfold spatialCenterTwist; dsimp only [cj]
    by_cases hxj : x j = 0 <;> simp [hs_ij, hxj]
  have h2 : spatialCenterTwist z u (shiftSpatial3D x j, i) = ci * u (shiftSpatial3D x j, i) := by
    unfold spatialCenterTwist; dsimp only [ci]
    by_cases hxi : x i = 0 <;> simp [hs_ji, hxi]
  have h3 : spatialCenterTwist z u (x, j) = cj * u (x, j) := by
    unfold spatialCenterTwist; dsimp only [cj]; split_ifs <;> simp
  rw [h0, h1, h2, h3]
  exact group_central_plaq_cancel hci hcj _ _ _ _

theorem slice3DMagneticAction_spatialCenterTwist {N b : ℕ} [NeZero N] [NeZero b]
    (β : ℝ) (z : Fin 3 → ZMod N) (u : SpatialSlice3DConfig N b) :
    slice3DMagneticAction β (spatialCenterTwist z u) = slice3DMagneticAction β u := by
  unfold slice3DMagneticAction
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [slice3DPlaqHolonomy_spatialCenterTwist]

/-- Interior spatial center-twist factor on `ChordInteriorLink b m`. -/
noncomputable def chordInteriorCenterFactor {N b m : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (q : ChordInteriorLink b m) : SUN N :=
  if h0 : q.1.2 = 0 then
    1
  else if q.1.1.2 (q.1.2.pred h0) = 0 then
    centerPhase N (z (q.1.2.pred h0))
  else
    1

noncomputable def chordInteriorCenterTwistEquiv {N b m : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) :
    ChordInteriorConfig N b m ≃ᵐ ChordInteriorConfig N b m :=
  MeasurableEquiv.piCongrRight fun q =>
    sunBilateralMeasurableEquiv (chordInteriorCenterFactor z q) 1

@[simp]
lemma chordInteriorCenterTwistEquiv_apply {N b m : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (w : ChordInteriorConfig N b m) (q : ChordInteriorLink b m) :
    chordInteriorCenterTwistEquiv z w q = chordInteriorCenterFactor z q * w q := by
  change sunBilateralMeasurableEquiv (chordInteriorCenterFactor z q) 1 (w q) = _
  rw [sunBilateralMeasurableEquiv_apply, inv_one, mul_one]

theorem measurePreserving_chordInteriorCenterTwistEquiv {N b m : ℕ} [NeZero N] [NeZero b]
    (z : Fin 3 → ZMod N) :
    MeasurePreserving (chordInteriorCenterTwistEquiv (N := N) (b := b) (m := m) z)
      (chordHaar N b m) (chordHaar N b m) := by
  unfold chordInteriorCenterTwistEquiv chordHaar
  exact MeasureTheory.measurePreserving_pi
    (fun _ : ChordInteriorLink b m => sunHaar N)
    (fun _ : ChordInteriorLink b m => sunHaar N)
    fun _ => measurePreserving_sunBilateralMeasurableEquiv _ _

noncomputable def linkCenterFactor {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (x : Spatial3D b) (μ : Fin 4) : SUN N :=
  if h0 : μ = 0 then
    1
  else if x (μ.pred h0) = 0 then
    centerPhase N (z (μ.pred h0))
  else
    1

lemma linkCenterFactor_comm {N b : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N) (x : Spatial3D b) (μ : Fin 4) (g : SUN N) :
    linkCenterFactor z x μ * g = g * linkCenterFactor z x μ := by
  unfold linkCenterFactor
  by_cases h0 : μ = 0
  · rw [dite_true_branch h0]; simp
  · rw [dite_false_branch h0]
    split_ifs <;> simp [centerPhase_comm]

lemma evalChordLink_spatialCenterTwist_both {N b m : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N)
    (u₀ u₁ : SpatialSlice3DConfig N b) (w : ChordInteriorConfig N b m)
    (r : ℕ) (hr : r ≤ m) (x : Spatial3D b) (μ : Fin 4) (hμ_lt : μ = 0 → r < m) :
    evalChordLink (spatialCenterTwist z u₀)
        (chordInteriorCenterTwistEquiv z w)
        (spatialCenterTwist z u₁) r hr x μ hμ_lt =
      linkCenterFactor z x μ * evalChordLink u₀ w u₁ r hr x μ hμ_lt := by
  unfold evalChordLink linkCenterFactor
  by_cases h0 : μ = 0
  · rw [dite_true_branch h0, dite_true_branch h0, dite_true_branch h0,
      chordInteriorCenterTwistEquiv_apply]
    unfold chordInteriorCenterFactor
    simp
  · rw [dite_false_branch h0, dite_false_branch h0, dite_false_branch h0]
    by_cases hr0 : r = 0
    · rw [dite_true_branch hr0, dite_true_branch hr0]
      unfold spatialCenterTwist; dsimp only
      split_ifs <;> simp
    · rw [dite_false_branch hr0, dite_false_branch hr0]
      by_cases hrm : r = m
      · rw [dite_true_branch hrm, dite_true_branch hrm]
        unfold spatialCenterTwist; dsimp only
        split_ifs <;> simp
      · rw [dite_false_branch hrm, dite_false_branch hrm, chordInteriorCenterTwistEquiv_apply]
        unfold chordInteriorCenterFactor
        rw [dite_false_branch h0]

lemma chordPlaqHolonomy_spatialCenterTwist_both {N b m : ℕ} [NeZero N]
    (z : Fin 3 → ZMod N)
    (u₀ u₁ : SpatialSlice3DConfig N b) (w : ChordInteriorConfig N b m)
    (p : ChordPlaquette b m) :
    chordPlaqHolonomy (spatialCenterTwist z u₀)
        (chordInteriorCenterTwistEquiv z w)
        (spatialCenterTwist z u₁) p =
      chordPlaqHolonomy u₀ w u₁ p := by
  rcases p with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩
  unfold chordPlaqHolonomy
  dsimp only
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  rw [evalChordLink_spatialCenterTwist_both z u₀ u₁ w r.val (le_of_lt r.isLt) x μ (fun _ => r.isLt),
    evalChordLink_spatialCenterTwist_both z u₀ u₁ w r.val (le_of_lt r.isLt)
      (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r.isLt),
    evalChordLink_spatialCenterTwist_both z u₀ u₁ w r.val (le_of_lt r.isLt) x ν
      (fun h => absurd h hν)]
  by_cases hμ : μ = 0
  · rw [dite_true_branch hμ, dite_true_branch hμ]
    rw [evalChordLink_spatialCenterTwist_both z u₀ u₁ w (r.val + 1) (by omega) x ν
      (fun h => absurd h hν)]
    have hc_shift : linkCenterFactor z (shiftSpatial3D x (ν.pred hν)) μ = linkCenterFactor z x μ := by
      unfold linkCenterFactor; simp [hμ]
    rw [hc_shift]
    exact group_central_plaq_cancel (linkCenterFactor_comm z x μ) (linkCenterFactor_comm z x ν)
      _ _ _ _
  · rw [dite_false_branch hμ, dite_false_branch hμ]
    rw [evalChordLink_spatialCenterTwist_both z u₀ u₁ w r.val (le_of_lt r.isLt)
      (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν)]
    have hne_pred : μ.pred hμ ≠ ν.pred hν := by
      intro heq
      have h1 := congrArg Fin.succ heq
      rw [Fin.succ_pred, Fin.succ_pred] at h1
      exact (ne_of_lt hlt) h1
    have hc_μ : linkCenterFactor z (shiftSpatial3D x (ν.pred hν)) μ = linkCenterFactor z x μ := by
      unfold linkCenterFactor
      rw [dite_false_branch hμ, dite_false_branch hμ]
      simp [shiftSpatial3D, Function.update_of_ne hne_pred]
    have hc_ν : linkCenterFactor z (shiftSpatial3D x (μ.pred hμ)) ν = linkCenterFactor z x ν := by
      unfold linkCenterFactor
      rw [dite_false_branch hν, dite_false_branch hν]
      simp [shiftSpatial3D, Function.update_of_ne (Ne.symm hne_pred)]
    rw [hc_μ, hc_ν]
    exact group_central_plaq_cancel (linkCenterFactor_comm z x μ) (linkCenterFactor_comm z x ν)
      _ _ _ _

/-- **Exact Diagonal Spatial `ℤ_N³` Center-Twist Invariance of `halfTorusSliceKernel`**:
`K_{N, b, m, β}(τ_z u₀, τ_z u₁) = K_{N, b, m, β}(u₀, u₁)` for every `z : Fin 3 → ZMod N`. -/
theorem halfTorusSliceKernel_spatialCenterTwist_both
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (z : Fin 3 → ZMod N) (u₀ u₁ : SpatialSlice3DConfig N b) :
    halfTorusSliceKernel N b m β (spatialCenterTwist z u₀) (spatialCenterTwist z u₁) =
      halfTorusSliceKernel N b m β u₀ u₁ := by
  unfold halfTorusSliceKernel
  rw [← (measurePreserving_chordInteriorCenterTwistEquiv (N := N) (b := b) (m := m) z).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only [Function.comp]
  have hact : chordAction β (spatialCenterTwist z u₀) (chordInteriorCenterTwistEquiv z w)
      (spatialCenterTwist z u₁) = chordAction β u₀ w u₁ := by
    unfold chordAction
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [chordPlaqHolonomy_spatialCenterTwist_both]
  unfold chordIntegrand
  rw [slice3DMagneticAction_spatialCenterTwist β z u₀,
    slice3DMagneticAction_spatialCenterTwist β z u₁, hact]

lemma halfTorusSliceKernel_spatialCenterTwist_swap
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (z : Fin 3 → ZMod N) (u₀ u₁ : SpatialSlice3DConfig N b) :
    halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁) =
      halfTorusSliceKernel N b m β (spatialCenterTwist (-z) u₀) u₁ := by
  have h := halfTorusSliceKernel_spatialCenterTwist_both N b m β (-z) u₀ (spatialCenterTwist z u₁)
  rw [← spatialCenterTwist_add, neg_add_cancel, spatialCenterTwist_zero] at h
  exact h.symm

private lemma continuous_kernel_twist_right
    {N b : ℕ} [NeZero N] [NeZero b]
    {M : SpatialSlice3DConfig N b → SpatialSlice3DConfig N b → ℝ}
    (hM : Continuous (Function.uncurry M)) (z : Fin 3 → ZMod N) :
    Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      M p.1 (spatialCenterTwist z p.2)) :=
  (hM.comp (continuous_fst.prodMk ((continuous_spatialCenterTwist z).comp continuous_snd))).congr
    fun ⟨_, _⟩ => rfl

/-- **'t Hooft Temporal-Spatial `ℤ_N³` Center-Twisted Partition Function `Z_N^{twist = z}(2m, (2b)³; β)`**:
Periodic temporal trace of two length-`m` chords glued with spatial center twist `z ∈ ℤ_N³`. -/
noncomputable def twistedKChordTwoPartitionFunction
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (z : Fin 3 → ZMod N) : ℝ :=
  ∫ u₀ : SpatialSlice3DConfig N b,
    ∫ u₁ : SpatialSlice3DConfig N b,
      halfTorusSliceKernel N b m β u₀ u₁ *
        halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁)
      ∂(slice3DHaar N b) ∂(slice3DHaar N b)

theorem twistedKChordTwoPartitionFunction_zero
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    twistedKChordTwoPartitionFunction N b m β 0 =
      partitionFunction N (kChordTorusDim 2 m b) β := by
  unfold twistedKChordTwoPartitionFunction
  rw [partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq N b m β]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
  dsimp only
  rw [spatialCenterTwist_zero, sq]

theorem twistedKChordTwoPartitionFunction_pos
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) (z : Fin 3 → ZMod N) :
    0 < twistedKChordTwoPartitionFunction N b m β z := by
  unfold twistedKChordTwoPartitionFunction
  let G : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b → ℝ :=
    fun p => halfTorusSliceKernel N b m β p.1 p.2 *
      halfTorusSliceKernel N b m β p.1 (spatialCenterTwist z p.2)
  have hK_c := continuous_halfTorusSliceKernel N b m β
  have hG_c : Continuous G :=
    ((hK_c.congr fun ⟨_, _⟩ => rfl).mul (continuous_kernel_twist_right hK_c z)).congr
      fun ⟨_, _⟩ => rfl
  rw [← MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b) G
    (hG_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMinOn
    (⟨((fun _ => 1), (fun _ => 1)), Set.mem_univ _⟩ :
      (Set.univ : Set (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b)).Nonempty)
    hG_c.continuousOn
  have hle : (∫ _p, G pm ∂((slice3DHaar N b).prod (slice3DHaar N b))) ≤
      ∫ p, G p ∂((slice3DHaar N b).prod (slice3DHaar N b)) :=
    integral_mono (μ := (slice3DHaar N b).prod (slice3DHaar N b)) (integrable_const _)
      (hG_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun p => hpm (Set.mem_univ p))
  have hc : (∫ _p, G pm ∂((slice3DHaar N b).prod (slice3DHaar N b))) = G pm := by
    simp [Measure.real, measure_univ]
  rw [hc] at hle
  have hG_pos : 0 < G pm :=
    mul_pos (halfTorusSliceKernel_pos N b m β pm.1 pm.2)
      (halfTorusSliceKernel_pos N b m β pm.1 (spatialCenterTwist z pm.2))
  exact lt_of_lt_of_le hG_pos hle

/-- **Unconditional 't Hooft Center-Vortex Diamagnetic Inequality (`Z_N^{twist = z} ≤ Z_N`)**:
Inserting any `ℤ_N³` spatial center twist `z` never increases the 4D `SU(N)` partition function:
`0 < Z_N^{twist = z}(2m, (2b)³; β) ≤ Z_N(2m, (2b)³; β)` for all `N, b, m ≥ 1` and `β ∈ ℝ`. -/
theorem twistedKChordTwoPartitionFunction_le_untwisted
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) (z : Fin 3 → ZMod N) :
    twistedKChordTwoPartitionFunction N b m β z ≤
      partitionFunction N (kChordTorusDim 2 m b) β := by
  let μ := slice3DHaar N b
  let f : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b → ℝ :=
    fun p => halfTorusSliceKernel N b m β p.1 p.2
  let g : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b → ℝ :=
    fun p => halfTorusSliceKernel N b m β p.1 (spatialCenterTwist z p.2)
  have hf_c : Continuous f := (continuous_halfTorusSliceKernel N b m β).congr fun ⟨_, _⟩ => rfl
  have hg_c : Continuous g := continuous_kernel_twist_right (continuous_halfTorusSliceKernel N b m β) z
  have hcs := sq_integral_mul_le_integral_sq_mul (μ.prod μ) hf_c hg_c
  have hlhs : (∫ p, f p * g p ∂(μ.prod μ)) = twistedKChordTwoPartitionFunction N b m β z :=
    MeasureTheory.integral_prod (μ := μ) (ν := μ) (fun p => f p * g p)
      (((hf_c.mul hg_c).congr fun _ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hf2_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b => (f p) ^ 2) :=
    (hf_c.pow 2).congr fun _ => rfl
  have hZ : partitionFunction N (kChordTorusDim 2 m b) β = ∫ p, (f p) ^ 2 ∂(μ.prod μ) := by
    rw [partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq N b m β]
    exact (MeasureTheory.integral_prod (μ := μ) (ν := μ) (fun p => (f p) ^ 2)
      (hf2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hg_eq : (∫ p, (g p) ^ 2 ∂(μ.prod μ)) = ∫ p, (f p) ^ 2 ∂(μ.prod μ) := by
    have hmp := (MeasurePreserving.id μ).prod
      (measurePreserving_spatialCenterTwist (N := N) (b := b) z)
    exact measurePreserving_integral_comp_cont hmp hf2_c
  rw [hlhs, hg_eq, ← hZ, ← sq] at hcs
  have hpos_tw := le_of_lt (twistedKChordTwoPartitionFunction_pos N b m β z)
  have hpos_Z := le_of_lt (partitionFunction_pos N (kChordTorusDim 2 m b) β)
  nlinarith [sq_nonneg (partitionFunction N (kChordTorusDim 2 m b) β -
    twistedKChordTwoPartitionFunction N b m β z)]

/-- **Zero-Electric-Flux ('t Hooft Twist-Averaged) Glueball Transfer Kernel `K^{(0)}_{N, b, m, β}`**:
Projects onto the `ℤ_N³`-invariant zero-electric-flux sector `(e = 0)`, annihilating all `N³ - 1`
non-zero spatial 't Hooft electric-flux / toron states. -/
noncomputable def zeroFluxSliceKernel
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) : ℝ :=
  ((N : ℝ) ^ 3)⁻¹ *
    ∑ z : (Fin 3 → ZMod N), halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁)

theorem continuous_zeroFluxSliceKernel
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) :
    Continuous (Function.uncurry (zeroFluxSliceKernel N b m β)) := by
  have hc : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N), halfTorusSliceKernel N b m β p.1 (spatialCenterTwist z p.2)) :=
    continuous_const.mul (continuous_finsetSum _ fun z _ =>
      continuous_kernel_twist_right (continuous_halfTorusSliceKernel N b m β) z)
  exact hc.congr fun ⟨_, _⟩ => rfl

theorem zeroFluxSliceKernel_pos
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    0 < zeroFluxSliceKernel N b m β u₀ u₁ := by
  unfold zeroFluxSliceKernel
  have hN_pos : (0 : ℝ) < ((N : ℝ) ^ 3)⁻¹ :=
    inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3)
  have hne : (Finset.univ : Finset (Fin 3 → ZMod N)).Nonempty := ⟨0, Finset.mem_univ _⟩
  refine mul_pos hN_pos (Finset.sum_pos (fun z _ => ?_) hne)
  exact halfTorusSliceKernel_pos N b m β u₀ (spatialCenterTwist z u₁)

theorem zeroFluxSliceKernel_symm
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b m β u₀ u₁ = zeroFluxSliceKernel N b m β u₁ u₀ := by
  unfold zeroFluxSliceKernel
  refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) ?_
  rw [← Equiv.sum_comp (Equiv.neg (Fin 3 → ZMod N))
    (fun z => halfTorusSliceKernel N b m β u₁ (spatialCenterTwist z u₀))]
  refine Finset.sum_congr rfl fun z _ => ?_
  change halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁) =
    halfTorusSliceKernel N b m β u₁ (spatialCenterTwist (-z) u₀)
  rw [halfTorusSliceKernel_spatialCenterTwist_swap N b m β z u₀ u₁,
    halfTorusSliceKernel_symm N b m β]

theorem zeroFluxSliceKernel_spatialCenterTwist_right
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (z₀ : Fin 3 → ZMod N) (u₀ u₁ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b m β u₀ (spatialCenterTwist z₀ u₁) =
      zeroFluxSliceKernel N b m β u₀ u₁ := by
  unfold zeroFluxSliceKernel
  refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) ?_
  rw [← Equiv.sum_comp (Equiv.addRight z₀)
    (fun z => halfTorusSliceKernel N b m β u₀ (spatialCenterTwist z u₁))]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [Equiv.coe_addRight]
  rw [← spatialCenterTwist_add]

theorem zeroFluxSliceKernel_spatialCenterTwist_left
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (z₀ : Fin 3 → ZMod N) (u₀ u₁ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b m β (spatialCenterTwist z₀ u₀) u₁ =
      zeroFluxSliceKernel N b m β u₀ u₁ := by
  rw [zeroFluxSliceKernel_symm, zeroFluxSliceKernel_spatialCenterTwist_right,
    zeroFluxSliceKernel_symm]

/-- Exact 2-chord norm of `zeroFluxSliceKernel`:
`∫∫ K^{(0)}(u₀, u₁)² = (1 / N³) ∑_{z ∈ ℤ_N³} Z_N^{twist = z}(2m, (2b)³; β)`. -/
theorem integral_zeroFluxSliceKernel_sq_eq
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) :
    (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₁ : SpatialSlice3DConfig N b,
        (zeroFluxSliceKernel N b m β u₀ u₁) ^ 2
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z := by
  let μ := slice3DHaar N b
  let K := halfTorusSliceKernel N b m β
  let K₀ := zeroFluxSliceKernel N b m β
  have hK_c := continuous_halfTorusSliceKernel N b m β
  have hK₀_c := continuous_zeroFluxSliceKernel N b m β
  have hpair : ∀ z : (Fin 3 → ZMod N),
      (∫ u₀, ∫ u₁, K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ ∂μ) =
        ((N : ℝ) ^ 3)⁻¹ *
          ∑ z' : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z' := by
    intro z
    have hshift : ∀ u₀ : SpatialSlice3DConfig N b,
        (∫ u₁, K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ) =
          ∫ u₁, K₀ u₀ u₁ * K u₀ u₁ ∂μ := by
      intro u₀
      let fz : SpatialSlice3DConfig N b → ℝ :=
        fun v => K₀ u₀ v * K u₀ (spatialCenterTwist z v)
      have hfz_c : Continuous fz :=
        (((hK₀_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
          (((hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z))).congr
            fun _ => rfl))).congr fun _ => rfl
      have hsub : (∫ u₁, fz u₁ ∂μ) = ∫ u₁, fz (spatialCenterTwist (-z) u₁) ∂μ :=
        (measurePreserving_integral_comp_cont
          (measurePreserving_spatialCenterTwist (N := N) (b := b) (-z)) hfz_c).symm
      change (∫ u₁, fz u₁ ∂μ) = _
      rw [hsub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
      dsimp only [fz, K₀, K]
      rw [zeroFluxSliceKernel_spatialCenterTwist_right N b m β (-z) u₀ u₁,
        spatialCenterTwist_neg_cancel z u₁]
    simp_rw [hshift]
    have hexp : ∀ u₀ : SpatialSlice3DConfig N b,
        (∫ u₁, K₀ u₀ u₁ * K u₀ u₁ ∂μ) =
          ((N : ℝ) ^ 3)⁻¹ *
            ∑ z' : (Fin 3 → ZMod N), ∫ u₁, K u₀ u₁ * K u₀ (spatialCenterTwist z' u₁) ∂μ := by
      intro u₀
      let g : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
        fun z' u₁ => K u₀ u₁ * K u₀ (spatialCenterTwist z' u₁)
      have hg_int : ∀ z', Integrable (g z') μ := fun z' =>
        ((((hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
          ((hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z'))).congr
            fun _ => rfl)).congr fun _ => rfl).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (fun u₁ : SpatialSlice3DConfig N b => K₀ u₀ u₁ * K u₀ u₁) =
          fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z' : (Fin 3 → ZMod N), g z' u₁ := by
        funext u₁
        dsimp only [K₀, K, g]
        unfold zeroFluxSliceKernel
        rw [mul_comm, mul_left_comm, Finset.mul_sum]
      rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g) fun z' _ => hg_int z']
    simp_rw [hexp]
    let R : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
      fun z' u₀ => ∫ u₁, K u₀ u₁ * K u₀ (spatialCenterTwist z' u₁) ∂μ
    have hR_int : ∀ z', Integrable (R z') μ := by
      intro z'
      have hunc : Continuous (Function.uncurry fun u₀ u₁ : SpatialSlice3DConfig N b =>
          K u₀ u₁ * K u₀ (spatialCenterTwist z' u₁)) :=
        ((hK_c.congr fun ⟨_, _⟩ => rfl).mul (continuous_kernel_twist_right hK_c z')).congr
          fun ⟨_, _⟩ => rfl
      have hc := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun u₀ u₁ => K u₀ u₁ * K u₀ (spatialCenterTwist z' u₁)) hunc
        (s := (Set.univ : Set (SpatialSlice3DConfig N b))) isCompact_univ
      have hru : μ.restrict (Set.univ : Set (SpatialSlice3DConfig N b)) = μ :=
        Measure.restrict_univ
      rw [hru] at hc
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ u₀, ((N : ℝ) ^ 3)⁻¹ * ∑ z', R z' u₀ ∂μ) = _
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := R) fun z' _ => hR_int z']
    rfl
  have houter : (∫ u₀, ∫ u₁, (K₀ u₀ u₁) ^ 2 ∂μ ∂μ) =
      ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N), ∫ u₀, ∫ u₁, K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ ∂μ := by
    have hinner : ∀ u₀ : SpatialSlice3DConfig N b,
        (∫ u₁, (K₀ u₀ u₁) ^ 2 ∂μ) =
          ((N : ℝ) ^ 3)⁻¹ *
            ∑ z : (Fin 3 → ZMod N), ∫ u₁, K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ := by
      intro u₀
      let g : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
        fun z u₁ => K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁)
      have hg_int : ∀ z, Integrable (g z) μ := fun z =>
        ((((hK₀_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
          ((hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z))).congr
            fun _ => rfl)).congr fun _ => rfl).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (fun u₁ : SpatialSlice3DConfig N b => (K₀ u₀ u₁) ^ 2) =
          fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), g z u₁ := by
        funext u₁
        rw [sq]
        dsimp only [K₀, K, g]
        conv_lhs => rhs; unfold zeroFluxSliceKernel
        rw [← mul_assoc, mul_comm (zeroFluxSliceKernel N b m β u₀ u₁), mul_assoc, Finset.mul_sum]
      rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g) fun z _ => hg_int z]
    simp_rw [hinner]
    let R : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
      fun z u₀ => ∫ u₁, K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ
    have hR_int : ∀ z, Integrable (R z) μ := by
      intro z
      have hunc : Continuous (Function.uncurry fun u₀ u₁ : SpatialSlice3DConfig N b =>
          K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁)) :=
        ((hK₀_c.congr fun ⟨_, _⟩ => rfl).mul (continuous_kernel_twist_right hK_c z)).congr
          fun ⟨_, _⟩ => rfl
      have hc := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun u₀ u₁ => K₀ u₀ u₁ * K u₀ (spatialCenterTwist z u₁)) hunc
        (s := (Set.univ : Set (SpatialSlice3DConfig N b))) isCompact_univ
      have hru : μ.restrict (Set.univ : Set (SpatialSlice3DConfig N b)) = μ :=
        Measure.restrict_univ
      rw [hru] at hc
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ u₀, ((N : ℝ) ^ 3)⁻¹ * ∑ z, R z u₀ ∂μ) = _
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := R) fun z _ => hR_int z]
  change (∫ u₀, ∫ u₁, (K₀ u₀ u₁) ^ 2 ∂μ ∂μ) = _
  rw [houter]
  simp_rw [hpair, Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hN_ne : (N : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- Convolution idempotence of `zeroFluxSliceKernel`:
`(K^{(0)} ⋆ K^{(0)})(u₀, u₂) = (1 / N³) ∑_{z ∈ ℤ_N³} (K ⋆ K)(u₀, τ_z u₂)`. -/
theorem kernelCompose_zeroFluxSliceKernel_eq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (u₀ u₂ : SpatialSlice3DConfig N b) :
    kernelCompose (slice3DHaar N b)
        (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β) u₀ u₂ =
      ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N),
          kernelCompose (slice3DHaar N b)
            (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β)
            u₀ (spatialCenterTwist z u₂) := by
  let μ := slice3DHaar N b
  let K := halfTorusSliceKernel N b m β
  let K₀ := zeroFluxSliceKernel N b m β
  have hK_c := continuous_halfTorusSliceKernel N b m β
  have hK₀_c := continuous_zeroFluxSliceKernel N b m β
  unfold kernelCompose
  let g₁ : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
    fun z₁ u₁ => K u₀ (spatialCenterTwist z₁ u₁) * K₀ u₁ u₂
  have hg₁_c : ∀ z₁, Continuous (g₁ z₁) := fun z₁ =>
    (((hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z₁))).congr
        fun _ => rfl).mul
      ((hK₀_c.comp (continuous_id.prodMk continuous_const)).congr
        fun _ => rfl)).congr fun _ => rfl
  have hfn : (fun u₁ : SpatialSlice3DConfig N b => K₀ u₀ u₁ * K₀ u₁ u₂) =
      fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z₁ : (Fin 3 → ZMod N), g₁ z₁ u₁ := by
    funext u₁
    dsimp only [K₀, K, g₁]
    conv_lhs => lhs; unfold zeroFluxSliceKernel
    rw [mul_assoc, Finset.sum_mul]
  change (∫ u₁, K₀ u₀ u₁ * K₀ u₁ u₂ ∂μ) = _
  rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g₁) fun z₁ _ =>
    (hg₁_c z₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hterm : ∀ z₁ : (Fin 3 → ZMod N),
      (∫ u₁, g₁ z₁ u₁ ∂μ) =
        ((N : ℝ) ^ 3)⁻¹ *
          ∑ z₂ : (Fin 3 → ZMod N), ∫ u₁, K u₀ u₁ * K u₁ (spatialCenterTwist z₂ u₂) ∂μ := by
    intro z₁
    have hsub : (∫ u₁, g₁ z₁ u₁ ∂μ) = ∫ u₁, g₁ z₁ (spatialCenterTwist (-z₁) u₁) ∂μ :=
      (measurePreserving_integral_comp_cont
        (measurePreserving_spatialCenterTwist (N := N) (b := b) (-z₁)) (hg₁_c z₁)).symm
    have hsimp : (∫ u₁, g₁ z₁ (spatialCenterTwist (-z₁) u₁) ∂μ) =
        ∫ u₁, K u₀ u₁ * K₀ u₁ u₂ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
      dsimp only [g₁, K, K₀]
      rw [spatialCenterTwist_neg_cancel z₁ u₁,
        zeroFluxSliceKernel_spatialCenterTwist_left N b m β (-z₁) u₁ u₂]
    rw [hsub, hsimp]
    let g₂ : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
      fun z₂ u₁ => K u₀ u₁ * K u₁ (spatialCenterTwist z₂ u₂)
    have hg₂_int : ∀ z₂, Integrable (g₂ z₂) μ := fun z₂ =>
      ((((hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
        ((hK_c.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl)).congr
          fun _ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn2 : (fun u₁ : SpatialSlice3DConfig N b => K u₀ u₁ * K₀ u₁ u₂) =
        fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z₂ : (Fin 3 → ZMod N), g₂ z₂ u₁ := by
      funext u₁
      dsimp only [K, K₀, g₂]
      unfold zeroFluxSliceKernel
      rw [← mul_assoc, mul_comm (halfTorusSliceKernel N b m β u₀ u₁), mul_assoc, Finset.mul_sum]
    rw [hfn2, integral_const_mul, integral_finsetSum Finset.univ (f := g₂) fun z₂ _ => hg₂_int z₂]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hN_ne : (N : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- Finite-group Bessel / Jensen inequality `∫∫ (K^{(0)} ⋆ K^{(0)})² ≤ Z_N(4m, (2b)³; β)`. -/
theorem integral_zeroFluxSliceKernelTwo_sq_le
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₂ : SpatialSlice3DConfig N b,
        (kernelCompose (slice3DHaar N b)
          (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β) u₀ u₂) ^ 2
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) ≤
      partitionFunction N (kChordTorusDim 4 m b) β := by
  let μ := slice3DHaar N b
  let K₂ := kernelCompose μ (halfTorusSliceKernel N b m β) (halfTorusSliceKernel N b m β)
  let K₀₂ := kernelCompose μ (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β)
  have hK₂_c : Continuous (Function.uncurry K₂) :=
    continuous_kernelCompose μ
      (continuous_halfTorusSliceKernel N b m β) (continuous_halfTorusSliceKernel N b m β)
  have hK₀₂_c : Continuous (Function.uncurry K₀₂) :=
    continuous_kernelCompose μ
      (continuous_zeroFluxSliceKernel N b m β) (continuous_zeroFluxSliceKernel N b m β)
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hN_ne : (N : ℝ) ^ 3 ≠ 0 := ne_of_gt hN_pos
  have hpt : ∀ u₀ u₂ : SpatialSlice3DConfig N b,
      (K₀₂ u₀ u₂) ^ 2 ≤
        ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), (K₂ u₀ (spatialCenterTwist z u₂)) ^ 2 := by
    intro u₀ u₂
    have heq : K₀₂ u₀ u₂ =
        ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), K₂ u₀ (spatialCenterTwist z u₂) :=
      kernelCompose_zeroFluxSliceKernel_eq N b m β u₀ u₂
    rw [heq, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq_finset (Finset.univ : Finset (Fin 3 → ZMod N))
      (fun z => K₂ u₀ (spatialCenterTwist z u₂))
    rw [Finset.card_univ, hcard] at hcs
    have hinv_nn : 0 ≤ (((N : ℝ) ^ 3)⁻¹) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hcs hinv_nn
    have hsimp : (((N : ℝ) ^ 3)⁻¹) ^ 2 * ((N : ℝ) ^ 3 *
        ∑ z : (Fin 3 → ZMod N), (K₂ u₀ (spatialCenterTwist z u₂)) ^ 2) =
        ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), (K₂ u₀ (spatialCenterTwist z u₂)) ^ 2 := by
      field_simp [hN_ne]
    linarith
  let gz : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b × SpatialSlice3DConfig N b → ℝ :=
    fun z p => (K₂ p.1 (spatialCenterTwist z p.2)) ^ 2
  have hgz_c : ∀ z, Continuous (gz z) := fun z =>
    ((continuous_kernel_twist_right hK₂_c z).pow 2).congr fun _ => rfl
  have hLHS_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      (K₀₂ p.1 p.2) ^ 2) := (hK₀₂_c.pow 2).congr fun ⟨_, _⟩ => rfl
  have hRHS_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), gz z p) :=
    continuous_const.mul (continuous_finsetSum _ fun z _ => hgz_c z)
  rw [partitionFunction_kChordTorus_four_eq_integral_sliceKernelTwo_sq N b m β]
  have hprod_lhs : (∫ u₀, ∫ u₂, (K₀₂ u₀ u₂) ^ 2 ∂μ ∂μ) =
      ∫ p, (K₀₂ p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (μ := μ) (ν := μ) (fun p => (K₀₂ p.1 p.2) ^ 2)
      (hLHS_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hK₂_sq_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      (K₂ p.1 p.2) ^ 2) := (hK₂_c.pow 2).congr fun ⟨_, _⟩ => rfl
  have hprod_rhs : (∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2 ∂μ ∂μ) =
      ∫ p, (K₂ p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (μ := μ) (ν := μ) (fun p => (K₂ p.1 p.2) ^ 2)
      (hK₂_sq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  change (∫ u₀, ∫ u₂, (K₀₂ u₀ u₂) ^ 2 ∂μ ∂μ) ≤ ∫ u₀, ∫ u₂, (K₂ u₀ u₂) ^ 2 ∂μ ∂μ
  rw [hprod_lhs, hprod_rhs]
  have hmono : (∫ p, (K₀₂ p.1 p.2) ^ 2 ∂(μ.prod μ)) ≤
      ∫ p, (((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), gz z p) ∂(μ.prod μ) :=
    integral_mono (μ := μ.prod μ)
      (hLHS_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hRHS_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun ⟨u₀, u₂⟩ => hpt u₀ u₂)
  refine le_trans hmono (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := gz) fun z _ =>
    (hgz_c z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hshift_eq : ∀ z : (Fin 3 → ZMod N),
      (∫ p, gz z p ∂(μ.prod μ)) = ∫ p, (K₂ p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    intro z
    have hmp := (MeasurePreserving.id μ).prod
      (measurePreserving_spatialCenterTwist (N := N) (b := b) z)
    exact measurePreserving_integral_comp_cont hmp hK₂_sq_c
  simp_rw [hshift_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- **Unconditional Finite-Center Ceiling on the 't Hooft Electric-Flux Defect (`< 3 log N`)**:
For all `N ≥ 2`, `b, m ≥ 1`, and **all `β ∈ ℝ`** (including arbitrarily large `β → ∞`), the
't Hooft center-twist free-energy defect is strictly bounded above by `3 log N < ∞`—contrasting
sharply with 4D compact `U(1)` and 4D `SU(2)` Georgi–Glashow, where the continuous `U(1)` center
produces `(3 / 4) log(2π β_eff) → +∞`. -/
theorem centerTwistDefect_lt_three_mul_log
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (b m : ℕ) [NeZero b] [NeZero m] (β : ℝ) :
    Real.log
        (((N : ℝ) ^ 3 * partitionFunction N (kChordTorusDim 2 m b) β) /
          (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z)) <
      3 * Real.log (N : ℝ) := by
  set Z₂ := partitionFunction N (kChordTorusDim 2 m b) β
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N (kChordTorusDim 2 m b) β
  have hFact : Fact (1 < N) := ⟨by omega⟩
  let z₁ : Fin 3 → ZMod N := fun _ => 1
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0
    have hc : ((1 : ZMod N).val : ℕ) = ((0 : ZMod N).val : ℕ) := congrArg ZMod.val (congrFun h0 0)
    rw [@ZMod.val_one N hFact, ZMod.val_zero] at hc
    omega
  have hsum_gt : Z₂ < ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun z : Fin 3 → ZMod N => twistedKChordTwoPartitionFunction N b m β z)
      (Finset.mem_univ (0 : Fin 3 → ZMod N))
    rw [← hsplit, twistedKChordTwoPartitionFunction_zero N b m β]
    have hmem₁ : z₁ ∈ Finset.univ.erase (0 : Fin 3 → ZMod N) :=
      Finset.mem_erase.mpr ⟨hz₁_ne, Finset.mem_univ z₁⟩
    have hpos₁ : 0 < twistedKChordTwoPartitionFunction N b m β z₁ :=
      twistedKChordTwoPartitionFunction_pos N b m β z₁
    have hrest_pos : 0 < ∑ z ∈ Finset.univ.erase (0 : Fin 3 → ZMod N),
        twistedKChordTwoPartitionFunction N b m β z :=
      lt_of_lt_of_le hpos₁ (Finset.single_le_sum
        (fun z _ => le_of_lt (twistedKChordTwoPartitionFunction_pos N b m β z)) hmem₁)
    linarith
  have hsum_pos : 0 < ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z :=
    lt_trans hZ₂_pos hsum_gt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hN_pos 3
  have hquot_lt : ((N : ℝ) ^ 3 * Z₂) /
      (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z) < (N : ℝ) ^ 3 := by
    rw [div_lt_iff₀ hsum_pos]
    exact mul_lt_mul_of_pos_left hsum_gt hN3_pos
  have hquot_pos : 0 < ((N : ℝ) ^ 3 * Z₂) /
      (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z) :=
    div_pos (mul_pos hN3_pos hZ₂_pos) hsum_pos
  have hlog := Real.log_lt_log hquot_pos hquot_lt
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  exact hlog

/-- **Unconditional Two-Sector Master Decomposition of `a_N(2m; β)` (`'t Hooft Center-Twist Defect
+ Zero-Flux Glueball Mutual Information`)**:
For all `N, m ≥ 1` and `β ∈ ℝ`, `singleTorusPartitionDefect N (2 * m) β` is bounded above by the
sum of:
1. the 't Hooft spatial `ℤ_N³` center-vortex defect
   `log(N³ Z_N(2m, (4m)³; β) / ∑_{z ∈ ℤ_N³} Z_N^{twist = z}(2m, (4m)³; β))`, and
2. the mutual information `I_KL(p^{(0)} ‖ π^{(0)} ⊗ π^{(0)})` of the `ℤ_N³`-invariant zero-flux
   glueball law `p^{(0)}(u₀, u₁) = K^{(0)}(u₀, u₁)² / W₂(0)`. -/
theorem singleTorusPartitionDefect_even_le_centerTwist_add_zeroFluxMutualInfo
    (N m : ℕ) [NeZero N] [NeZero m] (β : ℝ) :
    let K₀ := zeroFluxSliceKernel N (2 * m) m β
    let W₂ := ((N : ℝ) ^ 3)⁻¹ *
      ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z
    let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
    let p₀ : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ :=
      fun u₀ u₁ => (K₀ u₀ u₁) ^ 2 / W₂
    let π₀ : SpatialSlice3DConfig N (2 * m) → ℝ :=
      fun u₀ => ∫ u₁, p₀ u₀ u₁ ∂(slice3DHaar N (2 * m))
    singleTorusPartitionDefect N (2 * m) β ≤
      Real.log
          (((N : ℝ) ^ 3 * Z₂) /
            (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z)) +
        ∫ u₀, ∫ u₁, p₀ u₀ u₁ * Real.log (p₀ u₀ u₁ / (π₀ u₀ * π₀ u₁))
          ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) := by
  intro K₀ W₂ Z₂ p₀ π₀
  let μ := slice3DHaar N (2 * m)
  have hmi := symmetricKernel_partitionDefect_le_mutualInfo
    (μ := μ) (K := K₀)
    (continuous_zeroFluxSliceKernel N (2 * m) m β)
    (zeroFluxSliceKernel_pos N (2 * m) m β)
    (zeroFluxSliceKernel_symm N (2 * m) m β)
  dsimp only at hmi
  have hW₂_eq : (∫ u₀, ∫ u₁, (K₀ u₀ u₁) ^ 2 ∂μ ∂μ) = W₂ :=
    integral_zeroFluxSliceKernel_sq_eq N (2 * m) m β
  rw [hW₂_eq] at hmi
  set W₄ : ℝ := ∫ u₀, ∫ u₂, (kernelCompose μ K₀ K₀ u₀ u₂) ^ 2 ∂μ ∂μ
  have hK₀₂_c := continuous_kernelCompose μ
    (continuous_zeroFluxSliceKernel N (2 * m) m β) (continuous_zeroFluxSliceKernel N (2 * m) m β)
  have hK₀₂_pos := kernelCompose_pos μ
    (continuous_zeroFluxSliceKernel N (2 * m) m β) (continuous_zeroFluxSliceKernel N (2 * m) m β)
    (zeroFluxSliceKernel_pos N (2 * m) m β) (zeroFluxSliceKernel_pos N (2 * m) m β)
  have hW₄_pos : 0 < W₄ := by
    dsimp only [W₄]
    have hsq_c : Continuous (fun p : SpatialSlice3DConfig N (2 * m) ×
        SpatialSlice3DConfig N (2 * m) => (kernelCompose μ K₀ K₀ p.1 p.2) ^ 2) :=
      (hK₀₂_c.pow 2).congr fun ⟨_, _⟩ => rfl
    rw [← MeasureTheory.integral_prod (μ := μ) (ν := μ)
      (fun p => (kernelCompose μ K₀ K₀ p.1 p.2) ^ 2)
      (hsq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMinOn
      (⟨((fun _ => 1), (fun _ => 1)), Set.mem_univ _⟩ :
        (Set.univ : Set (SpatialSlice3DConfig N (2 * m) × SpatialSlice3DConfig N (2 * m))).Nonempty)
      hsq_c.continuousOn
    have hle : (∫ _p, (kernelCompose μ K₀ K₀ pm.1 pm.2) ^ 2 ∂(μ.prod μ)) ≤
        ∫ p, (kernelCompose μ K₀ K₀ p.1 p.2) ^ 2 ∂(μ.prod μ) :=
      integral_mono (μ := μ.prod μ) (integrable_const _)
        (hsq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun p => hpm (Set.mem_univ p))
    have hc : (∫ _p, (kernelCompose μ K₀ K₀ pm.1 pm.2) ^ 2 ∂(μ.prod μ)) =
        (kernelCompose μ K₀ K₀ pm.1 pm.2) ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hK₀₂_pos pm.1 pm.2)) (hc ▸ hle)
  have hdim4 : isoDoubleTorusDim (2 * m) = kChordTorusDim 4 m (2 * m) := by
    funext ν; fin_cases ν
    · change 2 * (2 * m) = 4 * m; omega
    · rfl
    · rfl
    · rfl
  have hW₄_le : W₄ ≤ partitionFunction N (isoDoubleTorusDim (2 * m)) β := by
    rw [partitionFunction_congr_dim N hdim4 β]
    exact integral_zeroFluxSliceKernelTwo_sq_le N (2 * m) m β
  have hlog_W₄ : Real.log W₄ ≤ Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) :=
    Real.log_le_log hW₄_pos hW₄_le
  have hne : (Finset.univ : Finset (Fin 3 → ZMod N)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z :=
    Finset.sum_pos (fun z _ => twistedKChordTwoPartitionFunction_pos N (2 * m) m β z) hne
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hW₂_pos : 0 < W₂ := mul_pos (inv_pos.mpr hN3_pos) hsum_pos
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N (halfTorusDim (2 * m)) β
  have hratio_eq : ((N : ℝ) ^ 3 * Z₂) /
      (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z) = Z₂ / W₂ := by
    dsimp only [W₂]
    field_simp [ne_of_gt hN3_pos, ne_of_gt hsum_pos]
  rw [hratio_eq, Real.log_div (ne_of_gt hZ₂_pos) (ne_of_gt hW₂_pos)]
  unfold singleTorusPartitionDefect
  change Real.log Z₂ - (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) ≤ _
  have hmi' : Real.log W₂ - (1 / 2 : ℝ) * Real.log W₄ ≤
      ∫ u₀, ∫ u₁, p₀ u₀ u₁ * Real.log (p₀ u₀ u₁ / (π₀ u₀ * π₀ u₁)) ∂μ ∂μ := hmi
  linarith


/-- Exact commutation between 't Hooft spatial `ℤ_N³` center twists and arbitrary local 3D `SU(N)`
gauge transformations: `τ_z(u^h) = (τ_z u)^h` (via centrality `Z(SU(N))`). -/
theorem spatialCenterTwist_spatialSlice3DGaugeTransform
    {N b : ℕ} [NeZero N] (z : Fin 3 → ZMod N)
    (h : Spatial3D b → SUN N) (u : SpatialSlice3DConfig N b) :
    spatialCenterTwist z (spatialSlice3DGaugeTransform h u) =
      spatialSlice3DGaugeTransform h (spatialCenterTwist z u) := by
  funext e
  unfold spatialCenterTwist spatialSlice3DGaugeTransform
  by_cases he : e.1 e.2 = 0
  · simp only [he, ↓reduceIte]
    calc centerPhase N (z e.2) * (h e.1 * u e * (h (shiftSpatial3D e.1 e.2))⁻¹)
        = (centerPhase N (z e.2) * h e.1) * u e * (h (shiftSpatial3D e.1 e.2))⁻¹ := by
            simp [mul_assoc]
      _ = (h e.1 * centerPhase N (z e.2)) * u e * (h (shiftSpatial3D e.1 e.2))⁻¹ := by
            rw [centerPhase_comm]
      _ = h e.1 * (centerPhase N (z e.2) * u e) * (h (shiftSpatial3D e.1 e.2))⁻¹ := by
            simp [mul_assoc]
  · simp [he]

/-- **Simultaneous Independent Two-Slice 3D Gauge Invariance of `zeroFluxSliceKernel`**:
`K^{(0)}_{N, b, m, β}(u₀^{h₀}, u₁^{h₁}) = K^{(0)}_{N, b, m, β}(u₀, u₁)` for arbitrary independent
local 3D spatial gauge transformations `h₀, h₁ : Spatial3D b → SUN N`. -/
theorem zeroFluxSliceKernel_spatialGaugeTransform
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (h₀ h₁ : Spatial3D b → SUN N) (u₀ u₁ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b m β
        (spatialSlice3DGaugeTransform h₀ u₀)
        (spatialSlice3DGaugeTransform h₁ u₁) =
      zeroFluxSliceKernel N b m β u₀ u₁ := by
  unfold zeroFluxSliceKernel
  refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) (Finset.sum_congr rfl fun z _ => ?_)
  rw [spatialCenterTwist_spatialSlice3DGaugeTransform z h₁ u₁,
    halfTorusSliceKernel_spatialGaugeTransform N b m β h₀ h₁ u₀ (spatialCenterTwist z u₁)]


/-- **Jointly Reduced Zero-Flux Transverse 3D Loop Transfer Kernel `K^{(0),\mathrm{loop}}_{N, b, m, β}`**:
Simultaneously projects onto the 't Hooft `ℤ_N³`-invariant zero-electric-flux sector `(e = 0)` and
eliminates all `(2b)³ - 1` longitudinal 3D comb-tree links onto `(SU(N))^{2(2b)³ + 1}`. -/
noncomputable def zeroFluxReducedLoopKernel
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (w₀ w₁ : CombLoop3DConfig N b) : ℝ :=
  zeroFluxSliceKernel N b m β (combLoopEmbed w₀) (combLoopEmbed w₁)

theorem continuous_zeroFluxReducedLoopKernel
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) :
    Continuous (Function.uncurry (zeroFluxReducedLoopKernel N b m β)) :=
  ((continuous_zeroFluxSliceKernel N b m β).comp
    ((continuous_combLoopEmbed.comp continuous_fst).prodMk
      (continuous_combLoopEmbed.comp continuous_snd))).congr fun ⟨_, _⟩ => rfl

theorem zeroFluxReducedLoopKernel_pos
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (w₀ w₁ : CombLoop3DConfig N b) :
    0 < zeroFluxReducedLoopKernel N b m β w₀ w₁ :=
  zeroFluxSliceKernel_pos N b m β (combLoopEmbed w₀) (combLoopEmbed w₁)

theorem zeroFluxReducedLoopKernel_symm
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (w₀ w₁ : CombLoop3DConfig N b) :
    zeroFluxReducedLoopKernel N b m β w₀ w₁ = zeroFluxReducedLoopKernel N b m β w₁ w₀ :=
  zeroFluxSliceKernel_symm N b m β (combLoopEmbed w₀) (combLoopEmbed w₁)

theorem zeroFluxSliceKernel_eq_zeroFluxReducedLoopKernel
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b m β u₀ u₁ =
      zeroFluxReducedLoopKernel N b m β (combLoopProj u₀) (combLoopProj u₁) := by
  unfold zeroFluxReducedLoopKernel
  rw [← spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed u₀,
    ← spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed u₁,
    zeroFluxSliceKernel_spatialGaugeTransform]

/-- **Independent Basepoint `Ad(SU(N)) × Ad(SU(N))` Color-Singlet Invariance of
`zeroFluxReducedLoopKernel`**:
`K^{(0),\mathrm{loop}}(g₀ w₀ g₀⁻¹, g₁ w₁ g₁⁻¹) = K^{(0),\mathrm{loop}}(w₀, w₁)` for all independent
`g₀, g₁ ∈ SU(N)`. -/
theorem zeroFluxReducedLoopKernel_basepointConj
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (g₀ g₁ : SUN N) (w₀ w₁ : CombLoop3DConfig N b) :
    zeroFluxReducedLoopKernel N b m β (combLoopConj g₀ w₀) (combLoopConj g₁ w₁) =
      zeroFluxReducedLoopKernel N b m β w₀ w₁ := by
  unfold zeroFluxReducedLoopKernel
  rw [combLoopEmbed_combLoopConj g₀ w₀, combLoopEmbed_combLoopConj g₁ w₁]
  exact zeroFluxSliceKernel_spatialGaugeTransform N b m β (fun _ => g₀) (fun _ => g₁) _ _

theorem integral_zeroFluxReducedLoopKernel_sq_eq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    (∫ w₀ : CombLoop3DConfig N b,
      ∫ w₁ : CombLoop3DConfig N b,
        (zeroFluxReducedLoopKernel N b m β w₀ w₁) ^ 2
        ∂(combLoopHaar N b) ∂(combLoopHaar N b)) =
      ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z := by
  rw [← integral_zeroFluxSliceKernel_sq_eq N b m β]
  have hmp_prod := (measurePreserving_combLoopProj N b).prod (measurePreserving_combLoopProj N b)
  let G : CombLoop3DConfig N b × CombLoop3DConfig N b → ℝ :=
    fun q => (zeroFluxReducedLoopKernel N b m β q.1 q.2) ^ 2
  have hG_c : Continuous G :=
    ((continuous_zeroFluxReducedLoopKernel N b m β).pow 2).congr fun ⟨_, _⟩ => rfl
  have hK₀_sq_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      (zeroFluxSliceKernel N b m β p.1 p.2) ^ 2) :=
    ((continuous_zeroFluxSliceKernel N b m β).pow 2).congr fun ⟨_, _⟩ => rfl
  have hstep1 : (∫ w₀ : CombLoop3DConfig N b,
      ∫ w₁ : CombLoop3DConfig N b,
        (zeroFluxReducedLoopKernel N b m β w₀ w₁) ^ 2
        ∂(combLoopHaar N b) ∂(combLoopHaar N b)) =
      ∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
        ∂((combLoopHaar N b).prod (combLoopHaar N b)) :=
    (MeasureTheory.integral_prod (μ := combLoopHaar N b) (ν := combLoopHaar N b) G
      (hG_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hstep2 : (∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
      ∂((combLoopHaar N b).prod (combLoopHaar N b))) =
      ∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
        G (Prod.map combLoopProj combLoopProj p)
        ∂((slice3DHaar N b).prod (slice3DHaar N b)) :=
    (measurePreserving_integral_comp_cont hmp_prod hG_c).symm
  have hstep3 : (∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
      G (Prod.map combLoopProj combLoopProj p)
      ∂((slice3DHaar N b).prod (slice3DHaar N b))) =
      ∫ u₀ : SpatialSlice3DConfig N b,
        ∫ u₁ : SpatialSlice3DConfig N b,
          (zeroFluxSliceKernel N b m β u₀ u₁) ^ 2
          ∂(slice3DHaar N b) ∂(slice3DHaar N b) := by
    rw [← MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b)
      (fun p => (zeroFluxSliceKernel N b m β p.1 p.2) ^ 2)
      (hK₀_sq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u₀, u₁⟩ => ?_)
    dsimp only [G, Prod.map]
    rw [← zeroFluxSliceKernel_eq_zeroFluxReducedLoopKernel]
  exact hstep1.trans (hstep2.trans hstep3)

theorem integral_zeroFluxReducedLoopKernelTwo_sq_le
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    (∫ w₀ : CombLoop3DConfig N b,
      ∫ w₂ : CombLoop3DConfig N b,
        (kernelCompose (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) w₀ w₂) ^ 2
        ∂(combLoopHaar N b) ∂(combLoopHaar N b)) ≤
      partitionFunction N (kChordTorusDim 4 m b) β := by
  refine le_trans (le_of_eq ?_) (integral_zeroFluxSliceKernelTwo_sq_le N b m β)
  have hconv : ∀ u₀ u₂ : SpatialSlice3DConfig N b,
      kernelCompose (slice3DHaar N b)
        (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β) u₀ u₂ =
      kernelCompose (combLoopHaar N b)
        (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β)
        (combLoopProj u₀) (combLoopProj u₂) := by
    intro u₀ u₂
    unfold kernelCompose
    have hfn : (fun u₁ : SpatialSlice3DConfig N b =>
        zeroFluxSliceKernel N b m β u₀ u₁ * zeroFluxSliceKernel N b m β u₁ u₂) =
        fun u₁ =>
          zeroFluxReducedLoopKernel N b m β (combLoopProj u₀) (combLoopProj u₁) *
            zeroFluxReducedLoopKernel N b m β (combLoopProj u₁) (combLoopProj u₂) := by
      funext u₁
      rw [zeroFluxSliceKernel_eq_zeroFluxReducedLoopKernel N b m β u₀ u₁,
        zeroFluxSliceKernel_eq_zeroFluxReducedLoopKernel N b m β u₁ u₂]
    have hrc : Continuous (fun w₁ : CombLoop3DConfig N b =>
        zeroFluxReducedLoopKernel N b m β (combLoopProj u₀) w₁ *
          zeroFluxReducedLoopKernel N b m β w₁ (combLoopProj u₂)) :=
      (((continuous_zeroFluxReducedLoopKernel N b m β).comp
        (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
      (((continuous_zeroFluxReducedLoopKernel N b m β).comp
        (continuous_id.prodMk continuous_const)).congr fun _ => rfl)
    rw [hfn]
    exact measurePreserving_integral_comp_cont (measurePreserving_combLoopProj N b) hrc
  have hmp_prod := (measurePreserving_combLoopProj N b).prod (measurePreserving_combLoopProj N b)
  let G : CombLoop3DConfig N b × CombLoop3DConfig N b → ℝ :=
    fun q => (kernelCompose (combLoopHaar N b)
      (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) q.1 q.2) ^ 2
  have hG_c : Continuous G :=
    ((continuous_kernelCompose (combLoopHaar N b)
      (continuous_zeroFluxReducedLoopKernel N b m β)
      (continuous_zeroFluxReducedLoopKernel N b m β)).pow 2).congr fun ⟨_, _⟩ => rfl
  have hK₀₂_sq_c : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      (kernelCompose (slice3DHaar N b)
        (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β) p.1 p.2) ^ 2) :=
    ((continuous_kernelCompose (slice3DHaar N b)
      (continuous_zeroFluxSliceKernel N b m β)
      (continuous_zeroFluxSliceKernel N b m β)).pow 2).congr fun ⟨_, _⟩ => rfl
  have hstep1 : (∫ w₀ : CombLoop3DConfig N b,
      ∫ w₂ : CombLoop3DConfig N b,
        (kernelCompose (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) w₀ w₂) ^ 2
        ∂(combLoopHaar N b) ∂(combLoopHaar N b)) =
      ∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
        ∂((combLoopHaar N b).prod (combLoopHaar N b)) :=
    (MeasureTheory.integral_prod (μ := combLoopHaar N b) (ν := combLoopHaar N b) G
      (hG_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hstep2 : (∫ q : CombLoop3DConfig N b × CombLoop3DConfig N b, G q
      ∂((combLoopHaar N b).prod (combLoopHaar N b))) =
      ∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
        G (Prod.map combLoopProj combLoopProj p)
        ∂((slice3DHaar N b).prod (slice3DHaar N b)) :=
    (measurePreserving_integral_comp_cont hmp_prod hG_c).symm
  have hstep3 : (∫ p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b,
      G (Prod.map combLoopProj combLoopProj p)
      ∂((slice3DHaar N b).prod (slice3DHaar N b))) =
      ∫ u₀ : SpatialSlice3DConfig N b,
        ∫ u₂ : SpatialSlice3DConfig N b,
          (kernelCompose (slice3DHaar N b)
            (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β) u₀ u₂) ^ 2
          ∂(slice3DHaar N b) ∂(slice3DHaar N b) := by
    rw [← MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b)
      (fun p => (kernelCompose (slice3DHaar N b)
        (zeroFluxSliceKernel N b m β) (zeroFluxSliceKernel N b m β) p.1 p.2) ^ 2)
      (hK₀₂_sq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u₀, u₂⟩ => ?_)
    dsimp only [G, Prod.map]
    rw [← hconv u₀ u₂]
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Jointly Reduced Two-Sector Master Bound on `a_N(2m; β)` (`'t Hooft Center-Twist Defect +
Zero-Flux Color-Singlet `2(4m)³ + 1`-Loop Mutual Information`)**:
Unites `'t Hooft` spatial `ℤ_N³` electric-flux projection with 3D comb spanning-tree loop reduction
(`3 → 2` polarizations and independent basepoint `Ad(SU(N)) × Ad(SU(N))` color-singlet invariance). -/
theorem singleTorusPartitionDefect_even_le_centerTwist_add_zeroFluxReducedLoopMutualInfo
    (N m : ℕ) [NeZero N] [NeZero m] (β : ℝ) :
    let K_red := zeroFluxReducedLoopKernel N (2 * m) m β
    let W₂ := ((N : ℝ) ^ 3)⁻¹ *
      ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z
    let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
    let p_red : CombLoop3DConfig N (2 * m) → CombLoop3DConfig N (2 * m) → ℝ :=
      fun w₀ w₁ => (K_red w₀ w₁) ^ 2 / W₂
    let π_red : CombLoop3DConfig N (2 * m) → ℝ :=
      fun w₀ => ∫ w₁, p_red w₀ w₁ ∂(combLoopHaar N (2 * m))
    singleTorusPartitionDefect N (2 * m) β ≤
      Real.log
          (((N : ℝ) ^ 3 * Z₂) /
            (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z)) +
        ∫ w₀, ∫ w₁, p_red w₀ w₁ * Real.log (p_red w₀ w₁ / (π_red w₀ * π_red w₁))
          ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m)) := by
  intro K_red W₂ Z₂ p_red π_red
  let μL := combLoopHaar N (2 * m)
  have hmi := symmetricKernel_partitionDefect_le_mutualInfo
    (μ := μL) (K := K_red)
    (continuous_zeroFluxReducedLoopKernel N (2 * m) m β)
    (zeroFluxReducedLoopKernel_pos N (2 * m) m β)
    (zeroFluxReducedLoopKernel_symm N (2 * m) m β)
  dsimp only at hmi
  have hW₂_eq : (∫ w₀, ∫ w₁, (K_red w₀ w₁) ^ 2 ∂μL ∂μL) = W₂ :=
    integral_zeroFluxReducedLoopKernel_sq_eq N (2 * m) m β
  rw [hW₂_eq] at hmi
  set W₄_red : ℝ := ∫ w₀, ∫ w₂, (kernelCompose μL K_red K_red w₀ w₂) ^ 2 ∂μL ∂μL
  have hK₂_c := continuous_kernelCompose μL
    (continuous_zeroFluxReducedLoopKernel N (2 * m) m β)
    (continuous_zeroFluxReducedLoopKernel N (2 * m) m β)
  have hK₂_pos := kernelCompose_pos μL
    (continuous_zeroFluxReducedLoopKernel N (2 * m) m β)
    (continuous_zeroFluxReducedLoopKernel N (2 * m) m β)
    (zeroFluxReducedLoopKernel_pos N (2 * m) m β)
    (zeroFluxReducedLoopKernel_pos N (2 * m) m β)
  have hW₄_pos : 0 < W₄_red := by
    dsimp only [W₄_red]
    have hsq_c : Continuous (fun p : CombLoop3DConfig N (2 * m) × CombLoop3DConfig N (2 * m) =>
        (kernelCompose μL K_red K_red p.1 p.2) ^ 2) :=
      (hK₂_c.pow 2).congr fun ⟨_, _⟩ => rfl
    rw [← MeasureTheory.integral_prod (μ := μL) (ν := μL)
      (fun p => (kernelCompose μL K_red K_red p.1 p.2) ^ 2)
      (hsq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMinOn
      (⟨((fun _ => 1), (fun _ => 1)), Set.mem_univ _⟩ :
        (Set.univ : Set (CombLoop3DConfig N (2 * m) × CombLoop3DConfig N (2 * m))).Nonempty)
      hsq_c.continuousOn
    have hle : (∫ _p, (kernelCompose μL K_red K_red pm.1 pm.2) ^ 2 ∂(μL.prod μL)) ≤
        ∫ p, (kernelCompose μL K_red K_red p.1 p.2) ^ 2 ∂(μL.prod μL) :=
      integral_mono (μ := μL.prod μL) (integrable_const _)
        (hsq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun p => hpm (Set.mem_univ p))
    have hc : (∫ _p, (kernelCompose μL K_red K_red pm.1 pm.2) ^ 2 ∂(μL.prod μL)) =
        (kernelCompose μL K_red K_red pm.1 pm.2) ^ 2 := by
      simp [Measure.real, measure_univ]
    rw [hc] at hle
    exact lt_of_lt_of_le (sq_pos_of_pos (hK₂_pos pm.1 pm.2)) hle
  have hdim4 : isoDoubleTorusDim (2 * m) = kChordTorusDim 4 m (2 * m) := by
    funext ν; fin_cases ν
    · change 2 * (2 * m) = 4 * m; omega
    · rfl
    · rfl
    · rfl
  have hW₄_le : W₄_red ≤ partitionFunction N (isoDoubleTorusDim (2 * m)) β := by
    rw [partitionFunction_congr_dim N hdim4 β]
    exact integral_zeroFluxReducedLoopKernelTwo_sq_le N (2 * m) m β
  have hlog_W₄ : Real.log W₄_red ≤ Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) :=
    Real.log_le_log hW₄_pos hW₄_le
  have hne : (Finset.univ : Finset (Fin 3 → ZMod N)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z :=
    Finset.sum_pos (fun z _ => twistedKChordTwoPartitionFunction_pos N (2 * m) m β z) hne
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hW₂_pos : 0 < W₂ := mul_pos (inv_pos.mpr hN3_pos) hsum_pos
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N (halfTorusDim (2 * m)) β
  have hratio_eq : ((N : ℝ) ^ 3 * Z₂) /
      (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z) = Z₂ / W₂ := by
    dsimp only [W₂]
    field_simp [ne_of_gt hN3_pos, ne_of_gt hsum_pos]
  rw [hratio_eq, Real.log_div (ne_of_gt hZ₂_pos) (ne_of_gt hW₂_pos)]
  unfold singleTorusPartitionDefect
  change Real.log Z₂ - (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) ≤ _
  have hmi' : Real.log W₂ - (1 / 2 : ℝ) * Real.log W₄_red ≤
      ∫ w₀, ∫ w₁, p_red w₀ w₁ * Real.log (p_red w₀ w₁ / (π_red w₀ * π_red w₁)) ∂μL ∂μL := hmi
  linarith

/-- **Quantitative Two-Sector `< 0.01` Criterion (`'t Hooft Center-Vortex Screening + Zero-Flux
Color-Singlet Loop Total Variation`)**:
If 't Hooft center-vortex disorder screens all spatial `ℤ_N³` twists to
`(249 / 250) * Z_N(2m, (4m)³; β) ≤ Z_N^{twist = z}(2m, (4m)³; β)` and the zero-flux reduced loop
joint law `p_red` has opposite-slice total-variation distance `≤ 298 / 100000` from product
marginals `π_red ⊗ π_red`, then `a_N(2m; β) < 1 / 100`. -/
theorem singleTorusPartitionDefect_even_lt_one_hundredth_of_centerTwist_and_zeroFluxLoop_tv
    (N m : ℕ) [NeZero N] [NeZero m] (β : ℝ)
    (hvortex : ∀ z : (Fin 3 → ZMod N),
      ((249 : ℝ) / 250) * partitionFunction N (halfTorusDim (2 * m)) β ≤
        twistedKChordTwoPartitionFunction N (2 * m) m β z)
    (htv :
      let K_red := zeroFluxReducedLoopKernel N (2 * m) m β
      let W₂ := ((N : ℝ) ^ 3)⁻¹ *
        ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z
      let p_red : CombLoop3DConfig N (2 * m) → CombLoop3DConfig N (2 * m) → ℝ :=
        fun w₀ w₁ => (K_red w₀ w₁) ^ 2 / W₂
      let π_red : CombLoop3DConfig N (2 * m) → ℝ :=
        fun w₀ => ∫ w₁, p_red w₀ w₁ ∂(combLoopHaar N (2 * m))
      (1 / 2 : ℝ) * (∫ w₀, ∫ w₁, |p_red w₀ w₁ - π_red w₀ * π_red w₁|
        ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m))) ≤ 298 / 100000) :
    singleTorusPartitionDefect N (2 * m) β < 1 / 100 := by
  let μL := combLoopHaar N (2 * m)
  let K_red := zeroFluxReducedLoopKernel N (2 * m) m β
  set W₂ := ((N : ℝ) ^ 3)⁻¹ *
    ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z
  set Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
  let p_red : CombLoop3DConfig N (2 * m) → CombLoop3DConfig N (2 * m) → ℝ :=
    fun w₀ w₁ => (K_red w₀ w₁) ^ 2 / W₂
  let π_red : CombLoop3DConfig N (2 * m) → ℝ :=
    fun w₀ => ∫ w₁, p_red w₀ w₁ ∂μL
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N (halfTorusDim (2 * m)) β
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hsum_ge : (N : ℝ) ^ 3 * (((249 : ℝ) / 250) * Z₂) ≤
      ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3 → ZMod N)))
      (fun z _ => hvortex z)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
    exact h1
  have hW₂_ge : ((249 : ℝ) / 250) * Z₂ ≤ W₂ := by
    dsimp only [W₂]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hN3_pos))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hN3_pos), one_mul] at hmul
    exact hmul
  have hW₂_pos : 0 < W₂ := lt_of_lt_of_le (by positivity) hW₂_ge
  -- Sector 1 bound: log(Z₂ / W₂) ≤ log(250 / 249) ≤ 1 / 249
  have hratio_le : Z₂ / W₂ ≤ (250 : ℝ) / 249 := by
    rw [div_le_div_iff₀ hW₂_pos (by norm_num : (0 : ℝ) < 249)]
    linarith
  have hlog_vortex : Real.log (Z₂ / W₂) ≤ 1 / 249 := by
    have h1 := Real.log_le_log (div_pos hZ₂_pos hW₂_pos) hratio_le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (250 : ℝ) / 249)
    linarith
  -- Sector 2 bound: Bhattacharyya fidelity F⁴ W₂² ≤ W₄_red ≤ Z₄
  have hW₂_int : (∫ w₀, ∫ w₁, (K_red w₀ w₁) ^ 2 ∂μL ∂μL) = W₂ :=
    integral_zeroFluxReducedLoopKernel_sq_eq N (2 * m) m β
  have hp_c : Continuous (fun q : CombLoop3DConfig N (2 * m) × CombLoop3DConfig N (2 * m) =>
      p_red q.1 q.2) :=
    (((continuous_zeroFluxReducedLoopKernel N (2 * m) m β).pow 2).congr fun ⟨_, _⟩ => rfl).div_const W₂
  have hπ_c : Continuous π_red := by
    have hunc : Continuous (Function.uncurry p_red) := hp_c.congr fun ⟨_, _⟩ => rfl
    have hc := continuous_parametric_integral_of_continuous (μ := μL)
      (f := p_red) hunc
      (s := (Set.univ : Set (CombLoop3DConfig N (2 * m)))) isCompact_univ
    have hru : μL.restrict (Set.univ : Set (CombLoop3DConfig N (2 * m))) = μL :=
      Measure.restrict_univ
    rw [hru] at hc
    exact hc
  have hπ_nn : ∀ w₀, 0 ≤ π_red w₀ := fun w₀ =>
    integral_nonneg fun w₁ =>
      le_of_lt (div_pos (sq_pos_of_pos (zeroFluxReducedLoopKernel_pos N (2 * m) m β w₀ w₁)) hW₂_pos)
  have hq_c : Continuous (fun q : CombLoop3DConfig N (2 * m) × CombLoop3DConfig N (2 * m) =>
      π_red q.1 * π_red q.2) :=
    (hπ_c.comp continuous_fst).mul (hπ_c.comp continuous_snd)
  have hp_int1 : (∫ q, p_red q.1 q.2 ∂(μL.prod μL)) = 1 := by
    rw [MeasureTheory.integral_prod (μ := μL) (ν := μL) (fun q => p_red q.1 q.2)
      (hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only [p_red]
    simp_rw [MeasureTheory.integral_div W₂]
    rw [hW₂_int, div_self (ne_of_gt hW₂_pos)]
  have hπ_int1 : (∫ w₀, π_red w₀ ∂μL) = 1 := by
    have h1 := MeasureTheory.integral_prod (μ := μL) (ν := μL) (fun q => p_red q.1 q.2)
      (hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    dsimp only [π_red]
    linarith
  have hq_int1 : (∫ q, π_red q.1 * π_red q.2 ∂(μL.prod μL)) = 1 := by
    rw [MeasureTheory.integral_prod_mul (μ := μL) (ν := μL) π_red π_red, hπ_int1, mul_one]
  have hbhat := symmetricKernel_bhattacharyya_pow_four_le_traceFour
    (μ := μL) (K := K_red) (ν := π_red)
    (continuous_zeroFluxReducedLoopKernel N (2 * m) m β)
    (fun w₀ w₁ => le_of_lt (zeroFluxReducedLoopKernel_pos N (2 * m) m β w₀ w₁))
    (zeroFluxReducedLoopKernel_symm N (2 * m) m β)
    hπ_c hπ_nn hπ_int1
    (by rw [hW₂_int]; exact hW₂_pos)
  dsimp only at hbhat
  rw [hW₂_int] at hbhat
  set F := ∫ w₀, ∫ w₁, Real.sqrt (p_red w₀ w₁ * π_red w₀ * π_red w₁) ∂μL ∂μL
  set W₄_red := ∫ w₀, ∫ w₂, (kernelCompose μL K_red K_red w₀ w₂) ^ 2 ∂μL ∂μL
  have hF_prod : F = ∫ q, Real.sqrt (p_red q.1 q.2 * (π_red q.1 * π_red q.2)) ∂(μL.prod μL) := by
    have hmul3 : (fun q : CombLoop3DConfig N (2 * m) × CombLoop3DConfig N (2 * m) =>
        Real.sqrt (p_red q.1 q.2 * π_red q.1 * π_red q.2)) =
        fun q => Real.sqrt (p_red q.1 q.2 * (π_red q.1 * π_red q.2)) := by
      funext q; rw [mul_assoc]
    dsimp only [F]
    have hsqrt_c : Continuous (fun q : CombLoop3DConfig N (2 * m) × CombLoop3DConfig N (2 * m) =>
        Real.sqrt (p_red q.1 q.2 * π_red q.1 * π_red q.2)) :=
      (Real.continuous_sqrt.comp (hp_c.mul hq_c)).congr fun q => by dsimp; rw [mul_assoc]
    rw [← MeasureTheory.integral_prod (μ := μL) (ν := μL)
      (fun q => Real.sqrt (p_red q.1 q.2 * π_red q.1 * π_red q.2))
      (hsqrt_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hmul3]
  have htv_prod : (1 / 2 : ℝ) *
      (∫ q, |p_red q.1 q.2 - π_red q.1 * π_red q.2| ∂(μL.prod μL)) ≤ 298 / 100000 := by
    rw [MeasureTheory.integral_prod (μ := μL) (ν := μL)
      (fun q => |p_red q.1 q.2 - π_red q.1 * π_red q.2|)
      (((hp_c.sub hq_c).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact htv
  have hl1_bhat := one_sub_half_L1_le_bhattacharyya (μL.prod μL)
    hp_c hq_c
    (fun q => le_of_lt (div_pos (sq_pos_of_pos (zeroFluxReducedLoopKernel_pos N (2 * m) m β q.1 q.2)) hW₂_pos))
    (fun q => mul_nonneg (hπ_nn q.1) (hπ_nn q.2))
    hp_int1 hq_int1
  rw [← hF_prod] at hl1_bhat
  have hF_ge : (99702 : ℝ) / 100000 ≤ F := by linarith
  have hF_pos : 0 < F := lt_of_lt_of_le (by norm_num) hF_ge
  have hdim4 : isoDoubleTorusDim (2 * m) = kChordTorusDim 4 m (2 * m) := by
    funext ν; fin_cases ν
    · change 2 * (2 * m) = 4 * m; omega
    · rfl
    · rfl
    · rfl
  have hW₄_le : W₄_red ≤ partitionFunction N (isoDoubleTorusDim (2 * m)) β := by
    rw [partitionFunction_congr_dim N hdim4 β]
    exact integral_zeroFluxReducedLoopKernelTwo_sq_le N (2 * m) m β
  have hZ₄_ge : F ^ 4 * W₂ ^ 2 ≤ partitionFunction N (isoDoubleTorusDim (2 * m)) β :=
    le_trans hbhat hW₄_le
  have hlog_Z₄ := Real.log_le_log (mul_pos (pow_pos hF_pos 4) (sq_pos_of_pos hW₂_pos)) hZ₄_ge
  rw [Real.log_mul (ne_of_gt (pow_pos hF_pos 4)) (ne_of_gt (sq_pos_of_pos hW₂_pos)),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog_Z₄
  have hinv_le : F⁻¹ ≤ (100000 : ℝ) / 99702 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hF_pos (by norm_num : (0 : ℝ) < 99702)]
    linarith
  have hneg_log_F : -Real.log F ≤ 298 / 99702 := by
    rw [← Real.log_inv]
    have h1 := Real.log_le_log (inv_pos.mpr hF_pos) hinv_le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (100000 : ℝ) / 99702)
    linarith
  have hlog_ZW : Real.log Z₂ - Real.log W₂ = Real.log (Z₂ / W₂) :=
    (Real.log_div (ne_of_gt hZ₂_pos) (ne_of_gt hW₂_pos)).symm
  unfold singleTorusPartitionDefect
  change Real.log Z₂ - (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) < 1 / 100
  linarith


/-! ## Section 5: Exact 4D Periodic-Torus Cohomological Boltzmann Representation, 4D Hyperplane-Shift Invariance, and Variational Thick-Vortex Gibbs–Bogoliubov–Jensen Bounds -/

private lemma ite_true_branch {α : Type*} {P : Prop} [Decidable P]
    (h : P) (a b : α) : (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_branch {α : Type*} {P : Prop} [Decidable P]
    (h : ¬ P) (a b : α) : (if P then a else b) = b := by
  split_ifs; rfl

instance instNeZeroKChordTorusDim (k m b : ℕ) [NeZero k] [NeZero m] [NeZero b] :
    ∀ μ : Fin 4, NeZero (kChordTorusDim k m b μ) := fun μ => by
  fin_cases μ
  · change NeZero (k * m)
    exact ⟨Nat.mul_ne_zero (NeZero.ne k) (NeZero.ne m)⟩
  · change NeZero (2 * b); exact inferInstance
  · change NeZero (2 * b); exact inferInstance
  · change NeZero (2 * b); exact inferInstance

/-- 't Hooft `ℤ_N³` center-twisted 4D plaquette holonomy anchored at 4D hyperplane origin `a : Site4D L`:
multiplies electric plaquettes `(X, 0 < ν)` crossing `(X 0 = a 0, X ν = a ν)` by `centerPhase N (-z i)`
(`i = ν.pred`), leaving all other electric and magnetic plaquettes untwisted. -/
noncomputable def twistedPlaquetteHolonomy
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (z : Fin 3 → ZMod N) (a : Site4D L)
    (U : GaugeConfig N L) (p : Plaquette4D L) : SUN N :=
  have hν : p.1.2.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le p.1.2.1) p.2)
  if p.1.2.1 = 0 ∧ p.1.1 0 = a 0 ∧ p.1.1 p.1.2.2 = a p.1.2.2 then
    centerPhase N (-z (p.1.2.2.pred hν)) * plaquetteHolonomy U p
  else
    plaquetteHolonomy U p

theorem continuous_twistedPlaquetteHolonomy
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (z : Fin 3 → ZMod N) (a : Site4D L) (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => twistedPlaquetteHolonomy z a U p) := by
  unfold twistedPlaquetteHolonomy
  dsimp only
  split_ifs
  · exact continuous_const.mul (continuous_plaquetteHolonomy p)
  · exact continuous_plaquetteHolonomy p

/-- 4D periodic-torus Wilson action with 't Hooft `ℤ_N³` temporal-spatial center twist anchored at `a`. -/
noncomputable def twistedWilsonAction
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p : Plaquette4D L,
    (1 - ((twistedPlaquetteHolonomy z a U p).1.trace.re) / (N : ℝ))

theorem continuous_twistedWilsonAction
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) (β : ℝ) :
    Continuous (fun U : GaugeConfig N L => twistedWilsonAction z a β U) := by
  unfold twistedWilsonAction
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun p _ => ?_)
  have hM : Continuous (fun U : GaugeConfig N L => (twistedPlaquetteHolonomy z a U p).1) :=
    continuous_subtype_val.comp (continuous_twistedPlaquetteHolonomy z a p)
  have htr : Continuous (fun U : GaugeConfig N L =>
      (twistedPlaquetteHolonomy z a U p).1.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).comp ((continuous_apply i).comp hM)
  exact continuous_const.sub ((Complex.continuous_re.comp htr).div_const _)

/-- 4D periodic-torus Boltzmann weight `exp(-S^{twist}_{z, a}(β, U))`. -/
noncomputable def twistedBoltzmannWeight
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  Real.exp (-twistedWilsonAction z a β U)

theorem continuous_twistedBoltzmannWeight
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a : Site4D L) (β : ℝ) :
    Continuous (twistedBoltzmannWeight (N := N) (L := L) z a β) :=
  Real.continuous_exp.comp (continuous_twistedWilsonAction z a β).neg

lemma twistedPlaquetteHolonomy_pullSiteTranslate
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (z : Fin 3 → ZMod N) (a d : Site4D L) (U : GaugeConfig N L) (p : Plaquette4D L) :
    twistedPlaquetteHolonomy z a (pullSiteTranslate N d U) p =
      twistedPlaquetteHolonomy z (a + d) U (siteTranslatePlaquetteEquiv d p) := by
  have hμ_eq : (siteTranslatePlaquetteEquiv d p).1.2.1 = p.1.2.1 := rfl
  have hν_eq : (siteTranslatePlaquetteEquiv d p).1.2.2 = p.1.2.2 := rfl
  have hx_eq : ∀ μ : Fin 4, (siteTranslatePlaquetteEquiv d p).1.1 μ = p.1.1 μ + d μ :=
    fun _ => rfl
  have hcond : (p.1.2.1 = 0 ∧ p.1.1 0 = a 0 ∧ p.1.1 p.1.2.2 = a p.1.2.2) ↔
      ((siteTranslatePlaquetteEquiv d p).1.2.1 = 0 ∧
        (siteTranslatePlaquetteEquiv d p).1.1 0 = (a + d) 0 ∧
        (siteTranslatePlaquetteEquiv d p).1.1 (siteTranslatePlaquetteEquiv d p).1.2.2 =
          (a + d) (siteTranslatePlaquetteEquiv d p).1.2.2) := by
    rw [hμ_eq, hν_eq, hx_eq 0, hx_eq p.1.2.2]
    simp only [Pi.add_apply, add_left_inj]
  unfold twistedPlaquetteHolonomy
  dsimp only
  rw [plaquetteHolonomy_pullSiteTranslate d U p]
  by_cases hc : p.1.2.1 = 0 ∧ p.1.1 0 = a 0 ∧ p.1.1 p.1.2.2 = a p.1.2.2
  · rw [ite_true_branch hc, ite_true_branch (hcond.mp hc)]
    rfl
  · rw [ite_false_branch hc, ite_false_branch (fun h' => hc (hcond.mpr h'))]

theorem twistedWilsonAction_pullSiteTranslate
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a d : Site4D L) (β : ℝ) (U : GaugeConfig N L) :
    twistedWilsonAction z a β (pullSiteTranslate N d U) =
      twistedWilsonAction z (a + d) β U := by
  unfold twistedWilsonAction
  apply congrArg (β * ·)
  simp_rw [twistedPlaquetteHolonomy_pullSiteTranslate]
  exact Fintype.sum_equiv (siteTranslatePlaquetteEquiv d)
    (fun p => 1 - ((twistedPlaquetteHolonomy z (a + d) U
      (siteTranslatePlaquetteEquiv d p)).1.trace.re) / (N : ℝ))
    (fun q => 1 - ((twistedPlaquetteHolonomy z (a + d) U q).1.trace.re) / (N : ℝ))
    (fun _ => rfl)

/-- **Cohomological 4D Hyperplane-Shift Invariance of the Twisted Partition Function**:
The integral of `twistedBoltzmannWeight z a β` over `configHaar N L` is completely independent of
the 4D hyperplane anchor site `a : Site4D L`. -/
theorem integral_twistedBoltzmannWeight_eq_of_sites
    {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Fin 3 → ZMod N) (a₁ a₂ : Site4D L) (β : ℝ) :
    (∫ U : GaugeConfig N L, twistedBoltzmannWeight z a₁ β U ∂(configHaar N L)) =
      ∫ U : GaugeConfig N L, twistedBoltzmannWeight z a₂ β U ∂(configHaar N L) := by
  have hmp : MeasurePreserving (pullSiteTranslate N (a₂ - a₁)) (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (siteTranslateLinkEquiv (a₂ - a₁)).symm
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only [Function.comp, twistedBoltzmannWeight]
  rw [twistedWilsonAction_pullSiteTranslate, add_sub_cancel]

private lemma chordPlaqHolonomy_spatialCenterTwist_bot_only
    {N b m : ℕ} [NeZero N] [NeZero m]
    (z : Fin 3 → ZMod N)
    (u_bot u_top : SpatialSlice3DConfig N b) (w : ChordInteriorConfig N b m)
    (p : ChordPlaquette b m) :
    have hν : p.1.2.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.1.2.2)
    chordPlaqHolonomy (spatialCenterTwist z u_bot) w u_top p =
      if p.1.2.1.1 = 0 ∧ p.1.1.1.val = 0 ∧ p.1.1.2 (p.1.2.1.2.pred hν) = 0 then
        centerPhase N (-z (p.1.2.1.2.pred hν)) * chordPlaqHolonomy u_bot w u_top p
      else
        chordPlaqHolonomy u_bot w u_top p := by
  rcases p with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩
  dsimp only
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have heval_ne : ∀ (r' : ℕ) (hr' : r' ≤ m) (x' : Spatial3D b) (μ' : Fin 4)
      (hμ'_lt : μ' = 0 → r' < m),
      ¬(μ' ≠ 0 ∧ r' = 0) →
        evalChordLink (spatialCenterTwist z u_bot) w u_top r' hr' x' μ' hμ'_lt =
          evalChordLink u_bot w u_top r' hr' x' μ' hμ'_lt := by
    intro r' hr' x' μ' hμ'_lt hnot
    unfold evalChordLink
    by_cases h0 : μ' = 0
    · rw [dite_true_branch h0, dite_true_branch h0]
    · rw [dite_false_branch h0, dite_false_branch h0]
      have hr'0 : r' ≠ 0 := fun h => hnot ⟨h0, h⟩
      rw [dite_false_branch hr'0, dite_false_branch hr'0]
  by_cases hμ : μ = 0
  · unfold chordPlaqHolonomy
    dsimp only
    rw [dite_true_branch hμ, dite_true_branch hμ]
    rw [heval_ne r.val (le_of_lt r.isLt) x μ (fun _ => r.isLt) (fun h => h.1 hμ),
      heval_ne (r.val + 1) (by omega) x ν (fun h => absurd h hν) (fun h => by omega),
      heval_ne r.val (le_of_lt r.isLt) (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r.isLt)
        (fun h => h.1 hμ)]
    by_cases hr0 : r.val = 0
    · have hl3 : evalChordLink (spatialCenterTwist z u_bot) w u_top r.val (le_of_lt r.isLt) x ν
          (fun h => absurd h hν) = spatialCenterTwist z u_bot (x, ν.pred hν) := by
        unfold evalChordLink
        rw [dite_false_branch hν, dite_true_branch hr0]
      have hl3' : evalChordLink u_bot w u_top r.val (le_of_lt r.isLt) x ν
          (fun h => absurd h hν) = u_bot (x, ν.pred hν) := by
        unfold evalChordLink
        rw [dite_false_branch hν, dite_true_branch hr0]
      rw [hl3, hl3']
      unfold spatialCenterTwist
      dsimp only
      by_cases hxi : x (ν.pred hν) = 0
      · rw [ite_true_branch hxi, ite_true_branch ⟨hμ, hr0, hxi⟩]
        set A := evalChordLink u_bot w u_top r.val (le_of_lt r.isLt) x μ (fun _ => r.isLt) *
          evalChordLink u_bot w u_top (r.val + 1) (by omega) x ν (fun h => absurd h hν) *
          (evalChordLink u_bot w u_top r.val (le_of_lt r.isLt)
            (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r.isLt))⁻¹
        set B := u_bot (x, ν.pred hν)
        rw [_root_.mul_inv_rev (centerPhase N (z (ν.pred hν))) B,
          centerPhase_inv_eq_neg N (z (ν.pred hν)),
          ← mul_assoc A (B⁻¹) (centerPhase N (-z (ν.pred hν))),
          ← centerPhase_comm (-z (ν.pred hν)) (A * B⁻¹)]
      · rw [ite_false_branch hxi, ite_false_branch (fun h => hxi h.2.2)]
    · rw [ite_false_branch (fun h : μ = 0 ∧ r.val = 0 ∧ x (ν.pred hν) = 0 => hr0 h.2.1),
        heval_ne r.val (le_of_lt r.isLt) x ν (fun h => absurd h hν) (fun h => hr0 h.2)]
  · rw [ite_false_branch (fun h : μ = 0 ∧ r.val = 0 ∧ x (ν.pred hν) = 0 => hμ h.1)]
    have hr0 : r.val ≠ 0 := fun h => hp ⟨h, hμ⟩
    unfold chordPlaqHolonomy
    dsimp only
    rw [dite_false_branch hμ, dite_false_branch hμ,
      heval_ne r.val (le_of_lt r.isLt) x μ (fun _ => r.isLt) (fun h => hr0 h.2),
      heval_ne r.val (le_of_lt r.isLt) (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν)
        (fun h => hr0 h.2),
      heval_ne r.val (le_of_lt r.isLt) (shiftSpatial3D x (ν.pred hν)) μ (fun _ => r.isLt)
        (fun h => hr0 h.2),
      heval_ne r.val (le_of_lt r.isLt) x ν (fun h => absurd h hν) (fun h => hr0 h.2)]

/-- Canonical 4D twist anchor site `(t = m, x = 0)` on `kChordTorusDim 2 m b`. -/
def halfCutOriginSite (m b : ℕ) [NeZero m] : Site4D (kChordTorusDim 2 m b) :=
  mkKChordSite 2 m (finMulEquivZMod 2 m (1, ⟨0, NeZero.pos m⟩)) 0

theorem twistedBoltzmannWeight_assembleKChord_two
    {N b m : ℕ} [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (β : ℝ)
    (u : Fin 2 → SpatialSlice3DConfig N b)
    (w : Fin 2 → ChordInteriorConfig N b m) :
    twistedBoltzmannWeight z (halfCutOriginSite m b) β
        (assembleKChordMeasurableEquiv N 2 m b (u, w)) =
      chordIntegrand β (u 0) (w 0) (u 1) *
        chordIntegrand β (spatialCenterTwist z (u 1)) (w 1) (u 0) := by
  let U := assembleKChordMeasurableEquiv N 2 m b (u, w)
  let a₀ := halfCutOriginSite m b
  have ha₀_t : a₀ 0 = finMulEquivZMod 2 m (1, ⟨0, NeZero.pos m⟩) := rfl
  have ha₀_x : ∀ i : Fin 3, a₀ i.succ = 0 := by intro i; fin_cases i <;> rfl
  have hact : twistedWilsonAction z a₀ β U =
      slice3DMagneticAction β (u 0) + slice3DMagneticAction β (spatialCenterTwist z (u 1)) +
        chordAction β (u 0) (w 0) (u 1) +
        chordAction β (spatialCenterTwist z (u 1)) (w 1) (u 0) := by
    rw [slice3DMagneticAction_spatialCenterTwist β z (u 1)]
    unfold twistedWilsonAction slice3DMagneticAction chordAction
    rw [← Fintype.sum_equiv (kChordPlaqEquiv 2 m b)
      (fun q => 1 - ((twistedPlaquetteHolonomy z a₀ U
        (kChordPlaqEquiv 2 m b q)).1.trace.re) / (N : ℝ))
      (fun p => 1 - ((twistedPlaquetteHolonomy z a₀ U p).1.trace.re) / (N : ℝ))
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hinl : ∀ (s : Fin 2) (P : MagPlaq3D b),
        twistedPlaquetteHolonomy z a₀ U (kChordPlaqEquiv 2 m b (Sum.inl (s, P))) =
          slice3DPlaqHolonomy (u s) P := by
      intro s P
      unfold twistedPlaquetteHolonomy
      dsimp only
      have hμ : (kChordPlaqEquiv 2 m b (Sum.inl (s, P))).1.2.1 ≠ 0 := by
        rw [kChordPlaqEquiv_apply_inl]; exact Fin.succ_ne_zero _
      rw [ite_false_branch (fun h => hμ h.1)]
      exact plaquetteHolonomy_assembleKChord_inl u w s P
    have hinr0 : ∀ p : ChordPlaquette b m,
        twistedPlaquetteHolonomy z a₀ U (kChordPlaqEquiv 2 m b (Sum.inr (0, p))) =
          chordPlaqHolonomy (u 0) (w 0) (u 1) p := by
      intro p
      have hc0 : finCyclicSucc (0 : Fin 2) = 1 := rfl
      have hhol := plaquetteHolonomy_assembleKChord_inr u w 0 p
      rw [hc0] at hhol
      unfold twistedPlaquetteHolonomy
      dsimp only
      have hne_t : (kChordPlaqEquiv 2 m b (Sum.inr (0, p))).1.1 0 ≠ a₀ 0 := by
        rw [kChordPlaqEquiv_apply_inr, ha₀_t]
        change finMulEquivZMod 2 m (0, p.1.1.1) ≠ finMulEquivZMod 2 m (1, ⟨0, NeZero.pos m⟩)
        intro heq
        have hinj := (finMulEquivZMod 2 m).injective heq
        have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst hinj
        exact absurd h01 (by decide)
      rw [ite_false_branch (fun h => hne_t h.2.1), hhol]
    have hinr1 : ∀ p : ChordPlaquette b m,
        twistedPlaquetteHolonomy z a₀ U (kChordPlaqEquiv 2 m b (Sum.inr (1, p))) =
          chordPlaqHolonomy (spatialCenterTwist z (u 1)) (w 1) (u 0) p := by
      intro p
      have hc1 : finCyclicSucc (1 : Fin 2) = 0 := rfl
      have hhol := plaquetteHolonomy_assembleKChord_inr u w 1 p
      rw [hc1] at hhol
      rw [chordPlaqHolonomy_spatialCenterTwist_bot_only z (u 1) (u 0) (w 1) p]
      have hμ_eq : (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.2.1 = p.1.2.1.1 := rfl
      have hν : p.1.2.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.1.2.2)
      have ht_iff : (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.1 0 = a₀ 0 ↔
          p.1.1.1.val = 0 := by
        rw [kChordPlaqEquiv_apply_inr, ha₀_t]
        change finMulEquivZMod 2 m (1, p.1.1.1) = finMulEquivZMod 2 m (1, ⟨0, NeZero.pos m⟩) ↔ _
        rw [(finMulEquivZMod 2 m).apply_eq_iff_eq, Prod.mk.injEq]
        exact ⟨fun h => congrArg Fin.val h.2, fun h => ⟨rfl, Fin.ext h⟩⟩
      have hx_iff : (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.1
          (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.2.2 =
          a₀ (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.2.2 ↔
          p.1.1.2 (p.1.2.1.2.pred hν) = 0 := by
        have hLHS : ∀ i₀ : Fin 3,
            ((kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.1 i₀.succ = a₀ i₀.succ) ↔
              p.1.1.2 i₀ = 0 := by
          intro i₀
          rw [ha₀_x, kChordPlaqEquiv_apply_inr]
          fin_cases i₀ <;> rfl
        have h1 := hLHS (p.1.2.1.2.pred hν)
        rw [Fin.succ_pred p.1.2.1.2 hν] at h1
        exact h1
      have hcond : ((kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.2.1 = 0 ∧
          (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.1 0 = a₀ 0 ∧
          (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.1
            (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.2.2 =
            a₀ (kChordPlaqEquiv 2 m b (Sum.inr (1, p))).1.2.2) ↔
          (p.1.2.1.1 = 0 ∧ p.1.1.1.val = 0 ∧ p.1.1.2 (p.1.2.1.2.pred hν) = 0) := by
        rw [hμ_eq, ht_iff, hx_iff]
      unfold twistedPlaquetteHolonomy
      dsimp only
      rw [hhol]
      by_cases hc : p.1.2.1.1 = 0 ∧ p.1.1.1.val = 0 ∧ p.1.1.2 (p.1.2.1.2.pred hν) = 0
      · rw [ite_true_branch (hcond.mpr hc), ite_true_branch hc]
        rfl
      · rw [ite_false_branch (fun h' => hc (hcond.mp h')), ite_false_branch hc]
    simp_rw [hinl, hinr0, hinr1]
    ring
  unfold twistedBoltzmannWeight chordIntegrand
  change Real.exp (-twistedWilsonAction z a₀ β U) = _
  rw [hact, slice3DMagneticAction_spatialCenterTwist β z (u 1), ← Real.exp_add]
  congr 1; ring

/-- **Exact 4D Periodic-Torus Cohomological Identity & Hyperplane-Shift Invariance of
`twistedKChordTwoPartitionFunction`**:
For **every** 4D anchor site `a : Site4D (kChordTorusDim 2 m b)` on `(2m, (2b)³)`,
`twistedKChordTwoPartitionFunction N b m β z` equals the 4D periodic-torus Haar integral of
`twistedBoltzmannWeight z a β`. -/
theorem twistedKChordTwoPartitionFunction_eq_integral_twistedBoltzmannWeight
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (kChordTorusDim 2 m b)) (β : ℝ) :
    twistedKChordTwoPartitionFunction N b m β z =
      ∫ U : GaugeConfig N (kChordTorusDim 2 m b),
        twistedBoltzmannWeight z a β U
        ∂(configHaar N (kChordTorusDim 2 m b)) := by
  rw [integral_twistedBoltzmannWeight_eq_of_sites z a (halfCutOriginSite m b) β]
  rw [← (measurePreserving_assembleKChordMeasurableEquiv N 2 m b).integral_comp']
  let μS : Measure (Fin 2 → SpatialSlice3DConfig N b) := Measure.pi fun _ => slice3DHaar N b
  let μW : Measure (Fin 2 → ChordInteriorConfig N b m) := Measure.pi fun _ => chordHaar N b m
  let G : (Fin 2 → SpatialSlice3DConfig N b) × (Fin 2 → ChordInteriorConfig N b m) → ℝ :=
    fun q => chordIntegrand β (q.1 0) (q.2 0) (q.1 1) *
      chordIntegrand β (spatialCenterTwist z (q.1 1)) (q.2 1) (q.1 0)
  have hG_eq : (fun q : (Fin 2 → SpatialSlice3DConfig N b) ×
      (Fin 2 → ChordInteriorConfig N b m) =>
      twistedBoltzmannWeight z (halfCutOriginSite m b) β
        (assembleKChordMeasurableEquiv N 2 m b q)) = G := by
    funext ⟨u, w⟩
    exact twistedBoltzmannWeight_assembleKChord_two z β u w
  have hc0 : Continuous (fun q : (Fin 2 → SpatialSlice3DConfig N b) ×
      (Fin 2 → ChordInteriorConfig N b m) =>
      chordIntegrand β (q.1 0) (q.2 0) (q.1 1)) := by
    have hmap : Continuous (fun q : (Fin 2 → SpatialSlice3DConfig N b) ×
        (Fin 2 → ChordInteriorConfig N b m) =>
        (((q.1 0), (q.1 1)), (q.2 0))) :=
      (((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk
        ((continuous_apply (0 : Fin 2)).comp continuous_snd)
    exact ((continuous_chordIntegrand_uncurry (N := N) (b := b) (m := m) β).comp hmap).congr
      fun _ => rfl
  have hc1 : Continuous (fun q : (Fin 2 → SpatialSlice3DConfig N b) ×
      (Fin 2 → ChordInteriorConfig N b m) =>
      chordIntegrand β (spatialCenterTwist z (q.1 1)) (q.2 1) (q.1 0)) := by
    have hmap : Continuous (fun q : (Fin 2 → SpatialSlice3DConfig N b) ×
        (Fin 2 → ChordInteriorConfig N b m) =>
        ((spatialCenterTwist z (q.1 1), (q.1 0)), (q.2 1))) :=
      (((continuous_spatialCenterTwist z).comp
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk
        ((continuous_apply (0 : Fin 2)).comp continuous_fst)).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_snd)
    exact ((continuous_chordIntegrand_uncurry (N := N) (b := b) (m := m) β).comp hmap).congr
      fun _ => rfl
  change _ = ∫ q, twistedBoltzmannWeight z (halfCutOriginSite m b) β
      (assembleKChordMeasurableEquiv N 2 m b q) ∂(μS.prod μW)
  rw [hG_eq, MeasureTheory.integral_prod (μ := μS) (ν := μW) G
    ((hc0.mul hc1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner : ∀ u : Fin 2 → SpatialSlice3DConfig N b,
      (∫ w : Fin 2 → ChordInteriorConfig N b m, G (u, w) ∂μW) =
        halfTorusSliceKernel N b m β (u 0) (u 1) *
          halfTorusSliceKernel N b m β (u 0) (spatialCenterTwist z (u 1)) := by
    intro u
    let H : ChordInteriorConfig N b m × ChordInteriorConfig N b m → ℝ :=
      fun p => chordIntegrand β (u 0) p.1 (u 1) *
        chordIntegrand β (spatialCenterTwist z (u 1)) p.2 (u 0)
    have hfinW := (measurePreserving_finTwoArrow (chordHaar N b m)).integral_comp' H
    have heqW : (∫ w : Fin 2 → ChordInteriorConfig N b m, G (u, w) ∂μW) =
        ∫ w : Fin 2 → ChordInteriorConfig N b m,
          H (MeasurableEquiv.finTwoArrow w) ∂μW := rfl
    rw [heqW, hfinW]
    dsimp only [H]
    rw [MeasureTheory.integral_prod_mul (μ := chordHaar N b m) (ν := chordHaar N b m)
      (fun w₀ => chordIntegrand β (u 0) w₀ (u 1))
      (fun w₁ => chordIntegrand β (spatialCenterTwist z (u 1)) w₁ (u 0))]
    change halfTorusSliceKernel N b m β (u 0) (u 1) *
      halfTorusSliceKernel N b m β (spatialCenterTwist z (u 1)) (u 0) = _
    rw [halfTorusSliceKernel_symm N b m β (spatialCenterTwist z (u 1)) (u 0)]
  simp_rw [hinner]
  let F₂ : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b → ℝ :=
    fun p => halfTorusSliceKernel N b m β p.1 p.2 *
      halfTorusSliceKernel N b m β p.1 (spatialCenterTwist z p.2)
  have hF₂_c : Continuous F₂ :=
    (((continuous_halfTorusSliceKernel N b m β).congr fun ⟨_, _⟩ => rfl).mul
      (continuous_kernel_twist_right (continuous_halfTorusSliceKernel N b m β) z)).congr
      fun _ => rfl
  have hfinS := (measurePreserving_finTwoArrow (slice3DHaar N b)).integral_comp' F₂
  have heqS : (∫ u : Fin 2 → SpatialSlice3DConfig N b,
      halfTorusSliceKernel N b m β (u 0) (u 1) *
        halfTorusSliceKernel N b m β (u 0) (spatialCenterTwist z (u 1)) ∂μS) =
      ∫ u : Fin 2 → SpatialSlice3DConfig N b,
        F₂ (MeasurableEquiv.finTwoArrow u) ∂μS := rfl
  rw [heqS, hfinS, MeasureTheory.integral_prod (μ := slice3DHaar N b) (ν := slice3DHaar N b) F₂
    (hF₂_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rfl

/-- **Exact Measure-Preserving Thick-Vortex Dressing Formula for `Z_N^{twist = z} / Z_N`**:
For any 4D anchor site `a` and any Haar-measure-preserving transformation `Φ` on 4D gauge fields
(including triangular gauge-covariant thick-vortex dressings and background Cartan link shifts
`V * U`), `Z_N^{twist = z} / Z_N = ⟨exp(-(S^{twist}_{z, a}(β, Φ(U)) - S(β, U)))⟩`. -/
theorem twistedKChordTwoPartitionFunction_div_eq_wilsonExpectation_comp
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (kChordTorusDim 2 m b)) (β : ℝ)
    {Φ : GaugeConfig N (kChordTorusDim 2 m b) → GaugeConfig N (kChordTorusDim 2 m b)}
    (hΦ : MeasurePreserving Φ (configHaar N (kChordTorusDim 2 m b))
      (configHaar N (kChordTorusDim 2 m b))) :
    twistedKChordTwoPartitionFunction N b m β z /
        partitionFunction N (kChordTorusDim 2 m b) β =
      wilsonExpectation N (kChordTorusDim 2 m b) β
        (fun U => Real.exp (-(twistedWilsonAction z a β (Φ U) - wilsonAction β U))) := by
  have hmap : (∫ U : GaugeConfig N (kChordTorusDim 2 m b),
      twistedBoltzmannWeight z a β U ∂(configHaar N (kChordTorusDim 2 m b))) =
      ∫ U : GaugeConfig N (kChordTorusDim 2 m b),
        twistedBoltzmannWeight z a β (Φ U) ∂(configHaar N (kChordTorusDim 2 m b)) := by
    conv_lhs => rw [← hΦ.map_eq]
    exact integral_map hΦ.measurable.aemeasurable
      (continuous_twistedBoltzmannWeight z a β).aestronglyMeasurable
  rw [twistedKChordTwoPartitionFunction_eq_integral_twistedBoltzmannWeight N b m z a β, hmap]
  unfold wilsonExpectation
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only [Function.comp, twistedBoltzmannWeight, boltzmannWeight]
  rw [← Real.exp_add]
  congr 1; ring

/-- **Exact 4D Wilson Gibbs Expectation Formula for `Z_N^{twist = z} / Z_N` at Any Anchor `a`**. -/
theorem twistedKChordTwoPartitionFunction_div_eq_wilsonExpectation
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (kChordTorusDim 2 m b)) (β : ℝ) :
    twistedKChordTwoPartitionFunction N b m β z /
        partitionFunction N (kChordTorusDim 2 m b) β =
      wilsonExpectation N (kChordTorusDim 2 m b) β
        (fun U => Real.exp (-(twistedWilsonAction z a β U - wilsonAction β U))) :=
  twistedKChordTwoPartitionFunction_div_eq_wilsonExpectation_comp N b m z a β
    (MeasurePreserving.id (configHaar N (kChordTorusDim 2 m b)))

/-- **Exact 4D Spacetime Site-Averaged Wilson Gibbs Expectation Formula for `Z_N^{twist = z} / Z_N`**. -/
theorem twistedKChordTwoPartitionFunction_div_eq_siteAvg_wilsonExpectation
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (β : ℝ) :
    twistedKChordTwoPartitionFunction N b m β z /
        partitionFunction N (kChordTorusDim 2 m b) β =
      (Fintype.card (Site4D (kChordTorusDim 2 m b)) : ℝ)⁻¹ *
        ∑ a : Site4D (kChordTorusDim 2 m b),
          wilsonExpectation N (kChordTorusDim 2 m b) β
            (fun U => Real.exp (-(twistedWilsonAction z a β U - wilsonAction β U))) := by
  simp_rw [← twistedKChordTwoPartitionFunction_div_eq_wilsonExpectation N b m z _ β,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Site4D (kChordTorusDim 2 m b)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel_left₀ hcard]

/-- **General 4D Wilson Gibbs–Bogoliubov–Jensen Inequality**:
`exp(-⟨Δ⟩_{N, L, β}) ≤ ⟨exp(-Δ)⟩_{N, L, β}` for every continuous real observable `Δ`. -/
theorem exp_neg_wilsonExpectation_le_wilsonExpectation_exp_neg
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    {Δ : GaugeConfig N L → ℝ} (hΔ : Continuous Δ) :
    Real.exp (-wilsonExpectation N L β Δ) ≤
      wilsonExpectation N L β (fun U => Real.exp (-Δ U)) := by
  set μΔ : ℝ := wilsonExpectation N L β Δ
  set Z : ℝ := partitionFunction N L β
  have hZ_pos : 0 < Z := partitionFunction_pos N L β
  have hbw_c : Continuous (fun U : GaugeConfig N L => boltzmannWeight β U) :=
    continuous_boltzmannWeight β
  have hint_bw : Integrable (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
    hbw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Δ : Integrable (fun U : GaugeConfig N L => Δ U * boltzmannWeight β U)
      (configHaar N L) :=
    (hΔ.mul hbw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_exp : Integrable (fun U : GaugeConfig N L => Real.exp (-Δ U) * boltzmannWeight β U)
      (configHaar N L) :=
    ((Real.continuous_exp.comp hΔ.neg).mul hbw_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : GaugeConfig N L,
      Real.exp (-μΔ) * (1 + μΔ) * boltzmannWeight β U -
          Real.exp (-μΔ) * (Δ U * boltzmannWeight β U) ≤
        Real.exp (-Δ U) * boltzmannWeight β U := by
    intro U
    have htan : 1 + (μΔ - Δ U) ≤ Real.exp (μΔ - Δ U) := by
      have h1 := Real.add_one_le_exp (μΔ - Δ U)
      linarith
    have hexp : Real.exp (-μΔ) * (1 + (μΔ - Δ U)) ≤ Real.exp (-Δ U) := by
      calc
        Real.exp (-μΔ) * (1 + (μΔ - Δ U))
            ≤ Real.exp (-μΔ) * Real.exp (μΔ - Δ U) :=
              mul_le_mul_of_nonneg_left htan (Real.exp_nonneg _)
        _ = Real.exp (-μΔ + (μΔ - Δ U)) := (Real.exp_add _ _).symm
        _ = Real.exp (-Δ U) := by congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt (boltzmannWeight_pos β U))
    linarith
  have hint_le :
      (∫ U : GaugeConfig N L,
        (Real.exp (-μΔ) * (1 + μΔ) * boltzmannWeight β U -
          Real.exp (-μΔ) * (Δ U * boltzmannWeight β U)) ∂(configHaar N L)) ≤
      ∫ U : GaugeConfig N L, Real.exp (-Δ U) * boltzmannWeight β U ∂(configHaar N L) :=
    integral_mono ((hint_bw.const_mul _).sub (hint_Δ.const_mul _)) hint_exp hpt
  rw [integral_sub (hint_bw.const_mul _) (hint_Δ.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  have hdiv : (Real.exp (-μΔ) * (1 + μΔ) * Z -
      Real.exp (-μΔ) * ∫ U : GaugeConfig N L, Δ U * boltzmannWeight β U ∂(configHaar N L)) / Z ≤
      wilsonExpectation N L β (fun U => Real.exp (-Δ U)) :=
    div_le_div_of_nonneg_right hint_le (le_of_lt hZ_pos)
  have hlhs : (Real.exp (-μΔ) * (1 + μΔ) * Z -
      Real.exp (-μΔ) * ∫ U : GaugeConfig N L, Δ U * boltzmannWeight β U ∂(configHaar N L)) / Z =
      Real.exp (-μΔ) := by
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hZ_pos), mul_div_assoc]
    change Real.exp (-μΔ) * (1 + μΔ) - Real.exp (-μΔ) * μΔ = Real.exp (-μΔ)
    ring
  rw [hlhs] at hdiv
  exact hdiv

/-- **Variational Thick-Vortex Gibbs–Bogoliubov–Jensen Upper Bound on Center-Vortex Free Energy**:
For any 4D anchor site `a` and any continuous Haar-measure-preserving dressing `Φ` on 4D gauge
configurations, `log(Z_N / Z_N^{twist = z}) ≤ ⟨S^{twist}_{z, a}(β, Φ(U)) - S(β, U)⟩`. -/
theorem log_div_twistedKChordTwoPartitionFunction_le_wilsonExpectation_comp
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (kChordTorusDim 2 m b)) (β : ℝ)
    {Φ : GaugeConfig N (kChordTorusDim 2 m b) → GaugeConfig N (kChordTorusDim 2 m b)}
    (hΦ_mp : MeasurePreserving Φ (configHaar N (kChordTorusDim 2 m b))
      (configHaar N (kChordTorusDim 2 m b)))
    (hΦ_c : Continuous Φ) :
    Real.log (partitionFunction N (kChordTorusDim 2 m b) β /
        twistedKChordTwoPartitionFunction N b m β z) ≤
      wilsonExpectation N (kChordTorusDim 2 m b) β
        (fun U => twistedWilsonAction z a β (Φ U) - wilsonAction β U) := by
  have hZ_pos : 0 < partitionFunction N (kChordTorusDim 2 m b) β :=
    partitionFunction_pos N (kChordTorusDim 2 m b) β
  have hZt_pos : 0 < twistedKChordTwoPartitionFunction N b m β z :=
    twistedKChordTwoPartitionFunction_pos N b m β z
  have hΔ_c : Continuous (fun U : GaugeConfig N (kChordTorusDim 2 m b) =>
      twistedWilsonAction z a β (Φ U) - wilsonAction β U) :=
    ((continuous_twistedWilsonAction z a β).comp hΦ_c).sub (continuous_wilsonAction β)
  have hjensen := exp_neg_wilsonExpectation_le_wilsonExpectation_exp_neg
    N (kChordTorusDim 2 m b) β hΔ_c
  rw [← twistedKChordTwoPartitionFunction_div_eq_wilsonExpectation_comp N b m z a β hΦ_mp]
    at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, Real.log_div (ne_of_gt hZt_pos) (ne_of_gt hZ_pos)] at hlog
  rw [Real.log_div (ne_of_gt hZ_pos) (ne_of_gt hZt_pos)]
  linarith

/-- **Background Link-Multiplication Thick-Vortex Variational Upper Bound**:
Specializes `log_div_twistedKChordTwoPartitionFunction_le_wilsonExpectation_comp` to left
multiplication `U ↦ V * U` by any smooth background 4D link field `V` (such as a spread Cartan
vortex flux across the `2m × 2b` cross-section). -/
theorem log_div_twistedKChordTwoPartitionFunction_le_wilsonExpectation_leftMul
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m]
    (z : Fin 3 → ZMod N) (a : Site4D (kChordTorusDim 2 m b)) (β : ℝ)
    (V : GaugeConfig N (kChordTorusDim 2 m b)) :
    Real.log (partitionFunction N (kChordTorusDim 2 m b) β /
        twistedKChordTwoPartitionFunction N b m β z) ≤
      wilsonExpectation N (kChordTorusDim 2 m b) β
        (fun U => twistedWilsonAction z a β (V * U) - wilsonAction β U) := by
  have hmp : MeasurePreserving (fun U : GaugeConfig N (kChordTorusDim 2 m b) => V * U)
      (configHaar N (kChordTorusDim 2 m b)) (configHaar N (kChordTorusDim 2 m b)) :=
    measurePreserving_mul_left (configHaar N (kChordTorusDim 2 m b)) V
  have hc : Continuous (fun U : GaugeConfig N (kChordTorusDim 2 m b) => V * U) :=
    continuous_pi fun l => continuous_const.mul (continuous_apply l)
  exact log_div_twistedKChordTwoPartitionFunction_le_wilsonExpectation_comp
    N b m z a β hmp hc

end TruthMines.YangMills4DMassGap
