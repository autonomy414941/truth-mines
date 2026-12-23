module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing

/-!
# Indexed Balanced-Tube Haar Equivalences, `SU(2)` Geodesic Square Roots, and Periodic 1-Axis Coarsening

Supporting product-Haar skew-product reparametrization machinery for multiscale finite-lattice
gauge coarsening (motivated by block-spin lattice gauge renormalization, cf. T. Balaban,
*Commun. Math. Phys.* 95 (1984), 17–40 and 96 (1984), 223–250; E. Seiler, *Lecture Notes in
Physics* 159, Springer, 1982, §III.A):

1. **Indexed Balanced-Tube Product-Haar Equivalence (`indexedBalancedTubeEquiv`)**:
   - For finite index types `Base`, `Detail`, projection `proj : Detail → Base`, and any measurable
     family of balancing factors `ψ : (Detail → SUN N) → Base → SUN N`, the nonlinear skew-product
     reparametrization
     `(V, Ξ) ↦ (fun b => (ψ Ξ b)⁻¹ * V b, fun d => Ξ d * ((ψ Ξ (proj d))⁻¹ * V (proj d)))`
     is a bijective measurable equivalence preserving product Haar probability measure identically
     (`measurePreserving_indexedBalancedTubeEquiv`, via Mathlib's `MeasurePreserving.skew_product`).
2. **Algebraic `SU(2)` Matrix Square Root (`su2GeodesicMidpoint`)**:
   - Closed-form square root `φ_{1/2}(Ξ) = (2 + Re Tr Ξ)^{-1/2} (I_2 + Ξ)` (`I_2` at
     `Ξ = su2NegOne = -I_2`) on `SUN 2`, satisfying Borel measurability
     (`measurable_su2GeodesicMidpoint`), `SU(2)` conjugation equivariance everywhere on `SUN 2`
     (`su2GeodesicMidpoint_conj`), and `(su2GeodesicMidpoint Ξ) * (su2GeodesicMidpoint Ξ) = Ξ` for
     all `Ξ ≠ su2NegOne` (`su2GeodesicMidpoint_sq`).
3. **Periodic 4D 1-Axis Block-Spin Coarse-Detail Fubini Factorization**:
   - Combining `evenIntraPairForest L μ₀` (`L μ₀ = 2 * M`) with `indexedBalancedTubeEquiv` across
     all transverse directions `ν ≠ μ₀`: for any Borel-measurable map `φ : SUN N → SUN N`,
     `partitionFunction N L β` equals the integral over `GaugeConfig N (halveAxisDim L μ₀ M)` of a
     strictly positive coarse weight `periodicAxisCoarseWeight` (`partitionFunction_eq_coarseAxisIntegral`,
     `periodicAxisCoarseWeight_pos`); when `φ` is conjugation-equivariant, `periodicAxisCoarseWeight`
     is invariant under coarse 4D local `SU(N)` gauge transformations
     (`periodicAxisCoarseWeight_gaugeTransform`).
   - For any continuous gauge-invariant fine observable `F`, `wilsonExpectation_eq_coarseAxisIntegral`
     gives an iterated coarse-plus-detail Haar integral (retaining `F` inside the detail integral),
     while `wilsonExpectation_coarseLongitudinal_eq` factors `periodicAxisCoarseWeight` out of the
     detail integral for observables of the two-step longitudinal holonomies `coarseLongitudinalLink`.
   - Specializing `φ` to `su2GeodesicMidpoint` yields the unconditional `SU(2)` 1-axis periodic
     coarsening and coarse gauge-invariance identity
     `partitionFunction_su2_eq_geodesicMidpoint_coarseAxisIntegral`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Indexed Skew-Product Haar Preservation and Balanced-Tube Equivalences -/

private theorem measurePreserving_skew_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : β → α → α} (hf : Measurable (fun p : α × β => f p.2 p.1))
    (hmp : ∀ b : β, MeasurePreserving (f b) μ μ) :
    MeasurePreserving (fun p : α × β => (f p.2 p.1, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hcomp : (fun p : α × β => (f p.2 p.1, p.2)) =
      Prod.swap ∘ (fun q : β × α => (q.1, f q.1 q.2)) ∘ Prod.swap := rfl
  rw [hcomp]
  have hmid : MeasurePreserving (fun q : β × α => (q.1, f q.1 q.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (hf.comp measurable_swap)
      (Eventually.of_forall fun b => (hmp b).map_eq)
  exact Measure.measurePreserving_swap.comp (hmid.comp Measure.measurePreserving_swap)

/-- **Indexed Balanced-Tube Block-Spin Measurable Equivalence**:
Maps `(V, Ξ) ∈ (Base → SUN N) × (Detail → SUN N)` bijectively to `(W₀, W)` via
`W₀ b = (ψ Ξ b)⁻¹ * V b` and `W d = Ξ d * W₀ (proj d)`. -/
noncomputable def indexedBalancedTubeEquiv {N : ℕ}
    {Base Detail : Type*} [Fintype Base] [Fintype Detail]
    (proj : Detail → Base)
    (ψ : (Detail → SUN N) → Base → SUN N)
    (hψ : ∀ b : Base, Measurable (fun Ξ : Detail → SUN N => ψ Ξ b)) :
    ((Base → SUN N) × (Detail → SUN N)) ≃ᵐ ((Base → SUN N) × (Detail → SUN N)) :=
  let step1 : ((Base → SUN N) × (Detail → SUN N)) ≃ᵐ ((Base → SUN N) × (Detail → SUN N)) :=
    { toFun := fun p => (fun b => (ψ p.2 b)⁻¹ * p.1 b, p.2)
      invFun := fun q => (fun b => ψ q.2 b * q.1 b, q.2)
      left_inv := fun ⟨V, Ξ⟩ => by ext b <;> simp
      right_inv := fun ⟨W₀, Ξ⟩ => by ext b <;> simp
      measurable_toFun :=
        (measurable_pi_iff.mpr fun b =>
          (((hψ b).comp measurable_snd).inv).mul
            ((measurable_pi_apply b).comp measurable_fst)).prodMk measurable_snd
      measurable_invFun :=
        (measurable_pi_iff.mpr fun b =>
          ((hψ b).comp measurable_snd).mul
            ((measurable_pi_apply b).comp measurable_fst)).prodMk measurable_snd }
  let step2 : ((Base → SUN N) × (Detail → SUN N)) ≃ᵐ ((Base → SUN N) × (Detail → SUN N)) :=
    { toFun := fun q => (q.1, fun d => q.2 d * q.1 (proj d))
      invFun := fun r => (r.1, fun d => r.2 d * (r.1 (proj d))⁻¹)
      left_inv := fun ⟨W₀, Ξ⟩ => by ext d <;> simp
      right_inv := fun ⟨W₀, W⟩ => by ext d <;> simp
      measurable_toFun :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun d =>
          ((measurable_pi_apply d).comp measurable_snd).mul
            ((measurable_pi_apply (proj d)).comp measurable_fst))
      measurable_invFun :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun d =>
          ((measurable_pi_apply d).comp measurable_snd).mul
            (((measurable_pi_apply (proj d)).comp measurable_fst).inv)) }
  step1.trans step2

@[simp]
theorem indexedBalancedTubeEquiv_apply {N : ℕ}
    {Base Detail : Type*} [Fintype Base] [Fintype Detail]
    (proj : Detail → Base)
    (ψ : (Detail → SUN N) → Base → SUN N)
    (hψ : ∀ b : Base, Measurable (fun Ξ : Detail → SUN N => ψ Ξ b))
    (p : (Base → SUN N) × (Detail → SUN N)) :
    indexedBalancedTubeEquiv proj ψ hψ p =
      (fun b => (ψ p.2 b)⁻¹ * p.1 b,
        fun d => p.2 d * ((ψ p.2 (proj d))⁻¹ * p.1 (proj d))) :=
  rfl

/-- **Exact Product-Haar Preservation of `indexedBalancedTubeEquiv`**:
Follows directly from Mathlib's `MeasurePreserving.skew_product` applied to the two skew
translation factors. -/
theorem measurePreserving_indexedBalancedTubeEquiv {N : ℕ}
    {Base Detail : Type*} [Fintype Base] [Fintype Detail]
    (proj : Detail → Base)
    (ψ : (Detail → SUN N) → Base → SUN N)
    (hψ : ∀ b : Base, Measurable (fun Ξ : Detail → SUN N => ψ Ξ b)) :
    MeasurePreserving (indexedBalancedTubeEquiv proj ψ hψ)
      ((Measure.pi fun _ : Base => sunHaar N).prod (Measure.pi fun _ : Detail => sunHaar N))
      ((Measure.pi fun _ : Base => sunHaar N).prod (Measure.pi fun _ : Detail => sunHaar N)) := by
  let μB := Measure.pi fun _ : Base => sunHaar N
  let μD := Measure.pi fun _ : Detail => sunHaar N
  let step1 : (Base → SUN N) × (Detail → SUN N) → (Base → SUN N) × (Detail → SUN N) :=
    fun p => (fun b => (ψ p.2 b)⁻¹ * p.1 b, p.2)
  let step2 : (Base → SUN N) × (Detail → SUN N) → (Base → SUN N) × (Detail → SUN N) :=
    fun q => (q.1, fun d => q.2 d * q.1 (proj d))
  have hcoe : (⇑(indexedBalancedTubeEquiv proj ψ hψ) :
      (Base → SUN N) × (Detail → SUN N) → (Base → SUN N) × (Detail → SUN N)) =
      step2 ∘ step1 := rfl
  rw [hcoe]
  have hmp1 : MeasurePreserving step1 (μB.prod μD) (μB.prod μD) := by
    refine measurePreserving_skew_fst
      (f := fun (Ξ : Detail → SUN N) (V : Base → SUN N) (b : Base) => (ψ Ξ b)⁻¹ * V b)
      (measurable_pi_iff.mpr fun b =>
        (((hψ b).comp measurable_snd).inv).mul ((measurable_pi_apply b).comp measurable_fst))
      fun Ξ => ?_
    simpa [μB, leftRightMulPiEquiv] using
      (measurePreserving_leftRightMulPiEquiv (N := N) (ι := Base)
        (fun b => (ψ Ξ b)⁻¹) (fun _ => (1 : SUN N)))
  have hmp2 : MeasurePreserving step2 (μB.prod μD) (μB.prod μD) :=
    (MeasurePreserving.id μB).skew_product
      (measurable_pi_iff.mpr fun d =>
        ((measurable_pi_apply d).comp measurable_snd).mul
          ((measurable_pi_apply (proj d)).comp measurable_fst))
      (Eventually.of_forall fun W₀ => by
        have h : MeasurePreserving (fun (Ξ : Detail → SUN N) (d : Detail) => Ξ d * W₀ (proj d))
            μD μD := by
          simpa [μD, leftRightMulPiEquiv] using
            (measurePreserving_leftRightMulPiEquiv (N := N) (ι := Detail)
              (fun _ => (1 : SUN N)) (fun d => W₀ (proj d)))
        exact h.map_eq)
  exact hmp2.comp hmp1

/-! ## Section 2: Algebraic `SU(2)` Matrix Square Root -/

/-- Entrywise quaternion conjugation relations for `A ∈ SU(2)`:
`A₁₁ = star A₀₀` and `A₁₀ = -star A₀₁`. -/
theorem su2_entries_conj (A : SUN 2) :
    A.1 1 1 = star (A.1 0 0) ∧ A.1 1 0 = -star (A.1 0 1) := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp A.2 with ⟨hU, hdet⟩
  have hstar_mul : A.1ᴴ * A.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [Matrix.det_fin_two] at hdet
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0]
  have hAB : A.1 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hdet
    · ring
    · ring
    · linear_combination hdet
  have hEq : B = A.1ᴴ := calc
    B = (A.1ᴴ * A.1) * B := by rw [hstar_mul, Matrix.one_mul]
    _ = A.1ᴴ * (A.1 * B) := Matrix.mul_assoc _ _ _
    _ = A.1ᴴ := by rw [hAB, Matrix.mul_one]
  have h00 := congrFun (congrFun hEq 0) 0
  have h10 := congrFun (congrFun hEq 1) 0
  simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.conjTranspose_apply] at h00 h10
  exact ⟨h00, by linear_combination -h10⟩

/-- The fundamental trace of a special unitary two-by-two matrix is real. -/
theorem su2_trace_eq_ofReal_re (A : SUN 2) :
    A.1.trace = (A.1.trace.re : ℂ) := by
  rcases su2_entries_conj A with ⟨h11, _⟩
  have htr : A.1.trace = A.1 0 0 + star (A.1 0 0) := by
    simp [Matrix.trace, Fin.sum_univ_two, h11]
  rw [htr, Complex.star_def]
  apply Complex.ext <;> simp

private theorem su2_add_conjTranspose_eq (A : SUN 2) :
    A.1 + A.1ᴴ = (A.1.trace.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases su2_entries_conj A with ⟨h11, h10⟩
  have htr : (A.1.trace.re : ℂ) = A.1 0 0 + star (A.1 0 0) := by
    rw [← su2_trace_eq_ofReal_re A]
    simp [Matrix.trace, Fin.sum_univ_two, h11]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [htr]
  · simp [h10]
  · simp [h10]
  · simp [htr, h11, add_comm]

private theorem su2_two_add_re_trace_nonneg (A : SUN 2) :
    0 ≤ 2 + A.1.trace.re := by
  have habs : |A.1.trace.re| ≤ (2 : ℝ) := by
    simpa using abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp A.2).1)
  linarith [(abs_le.mp habs).1]

/-- Antipodal center element `-I₂ ∈ SUN 2` (`(-I₂)(-I₂)ᴴ = I₂`, `det(-I₂) = (-1)² = 1`). -/
def su2NegOne : SUN 2 :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · simp [Matrix.det_fin_two]⟩

private theorem su2_two_add_re_trace_le_zero_iff (A : SUN 2) :
    2 + A.1.trace.re ≤ 0 ↔ A = su2NegOne := by
  constructor
  · intro hle
    have hge := su2_two_add_re_trace_nonneg A
    have htr : A.1.trace.re = -2 := by linarith
    rcases su2_entries_conj A with ⟨h11, h10⟩
    have hre00 : (A.1 0 0).re = -1 := by
      have htr_re : A.1.trace.re = 2 * (A.1 0 0).re := by
        have h1 : A.1.trace = A.1 0 0 + star (A.1 0 0) := by
          simp [Matrix.trace, Fin.sum_univ_two, h11]
        have h2 := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at h2
        linarith
      linarith
    rcases Matrix.mem_specialUnitaryGroup_iff.mp A.2 with ⟨hU, _⟩
    have hunit_mat : A.1 * A.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    have hunit00 := congrFun (congrFun hunit_mat 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at hunit00
    have hnorm_sum : (A.1 0 0).re ^ 2 + (A.1 0 0).im ^ 2 +
        ((A.1 0 1).re ^ 2 + (A.1 0 1).im ^ 2) = 1 := by
      have hre := congrArg Complex.re hunit00
      simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.one_re] at hre
      linarith
    rw [hre00] at hnorm_sum
    have him00 : (A.1 0 0).im = 0 := by
      nlinarith [sq_nonneg (A.1 0 0).im, sq_nonneg (A.1 0 1).re, sq_nonneg (A.1 0 1).im]
    have hre01 : (A.1 0 1).re = 0 := by
      nlinarith [sq_nonneg (A.1 0 0).im, sq_nonneg (A.1 0 1).re, sq_nonneg (A.1 0 1).im]
    have him01 : (A.1 0 1).im = 0 := by
      nlinarith [sq_nonneg (A.1 0 0).im, sq_nonneg (A.1 0 1).re, sq_nonneg (A.1 0 1).im]
    have hA00 : A.1 0 0 = -1 := by
      apply Complex.ext <;> simp [hre00, him00]
    have hA01 : A.1 0 1 = 0 := by
      apply Complex.ext <;> simp [hre01, him01]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2NegOne, hA00, hA01, h11, h10]
  · rintro rfl
    simp [su2NegOne, Matrix.trace]

private theorem su2_one_add_mul_conjTranspose (A : SUN 2) :
    (1 + A.1) * (1 + A.1)ᴴ = ((2 + A.1.trace.re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp A.2 with ⟨hU, _⟩
  have hAA : A.1 * A.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  calc
    (1 + A.1) * (1 + A.1)ᴴ = 1 + (A.1 + A.1ᴴ) + A.1 * A.1ᴴ := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (A.1.trace.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 := by
      rw [su2_add_conjTranspose_eq A, hAA]
    _ = ((2 + A.1.trace.re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem su2_det_one_add (A : SUN 2) :
    (1 + A.1).det = ((2 + A.1.trace.re : ℝ) : ℂ) := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp A.2 with ⟨_, hdet⟩
  rw [Matrix.det_fin_two] at hdet ⊢
  have htr : ((A.1.trace.re : ℝ) : ℂ) = A.1 0 0 + A.1 1 1 := by
    rw [← su2_trace_eq_ofReal_re A]
    simp [Matrix.trace, Fin.sum_univ_two]
  push_cast
  rw [htr]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 from rfl,
    show (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 from rfl, zero_add]
  linear_combination hdet

private theorem su2_sq_one_add (A : SUN 2) :
    (1 + A.1) * (1 + A.1) = ((2 + A.1.trace.re : ℝ) : ℂ) • A.1 := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp A.2 with ⟨hU, _⟩
  have hstarA : A.1ᴴ * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hCH : A.1 * A.1 + 1 = (A.1.trace.re : ℂ) • A.1 := by
    have hmul := congrArg (· * A.1) (su2_add_conjTranspose_eq A)
    simpa only [Matrix.add_mul, hstarA, Matrix.smul_mul, Matrix.one_mul] using hmul
  calc
    (1 + A.1) * (1 + A.1) = (A.1 * A.1 + 1) + ((2 : ℂ) • A.1) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    _ = (A.1.trace.re : ℂ) • A.1 + ((2 : ℂ) • A.1) := by rw [hCH]
    _ = ((2 + A.1.trace.re : ℝ) : ℂ) • A.1 := by
      ext i j; simp; ring

/-- **Closed-Form Algebraic `SU(2)` Geodesic Midpoint**:
Maps `Ξ ∈ SUN 2` to `(2 + Re Tr Ξ)^{-1/2} (I₂ + Ξ) ∈ SUN 2` for `Ξ ≠ -I₂`, and `I₂` at `Ξ = -I₂`. -/
noncomputable def su2GeodesicMidpoint (Ξ : SUN 2) : SUN 2 :=
  if h : 2 + Ξ.1.trace.re ≤ 0 then 1
  else
    ⟨(((Real.sqrt (2 + Ξ.1.trace.re))⁻¹ : ℝ) : ℂ) • (1 + Ξ.1), by
      have hpos : 0 < 2 + Ξ.1.trace.re := lt_of_not_ge h
      set s : ℝ := Real.sqrt (2 + Ξ.1.trace.re)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
      have hs_neR : s ≠ 0 := ne_of_gt hs_pos
      have hsq : s ^ 2 = 2 + Ξ.1.trace.re := Real.sq_sqrt hpos.le
      have hcoeffR : s⁻¹ * (s⁻¹ * (2 + Ξ.1.trace.re)) = 1 := by
        rw [← hsq]
        field_simp [hs_neR]
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, su2_one_add_mul_conjTranspose Ξ]
        have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * ((2 + Ξ.1.trace.re : ℝ) : ℂ)) = 1 := by
          exact_mod_cast hcoeffR
        rw [hcoeff, one_smul]
      · rw [Matrix.det_smul, Fintype.card_fin, su2_det_one_add Ξ]
        have hdetR : (s⁻¹) ^ 2 * (2 + Ξ.1.trace.re) = 1 := by
          rw [← hsq]
          field_simp [hs_neR]
        exact_mod_cast hdetR⟩

theorem measurable_su2GeodesicMidpoint : Measurable su2GeodesicMidpoint := by
  have hentry : ∀ i : Fin 2, Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) := by
    intro i
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  have htr_cont : Continuous (fun Ξ : SUN 2 => 2 + Ξ.1.trace.re) := by
    have hsum : (fun Ξ : SUN 2 => 2 + Ξ.1.trace.re) =
        fun Ξ => 2 + ((Ξ.1 0 0).re + (Ξ.1 1 1).re) := by
      funext Ξ; simp [Matrix.trace, Fin.sum_univ_two]
    rw [hsum]
    have c0 : Continuous (fun Ξ : SUN 2 => (Ξ.1 0 0).re) :=
      Complex.continuous_re.comp ((hentry 0).comp continuous_subtype_val)
    have c1 : Continuous (fun Ξ : SUN 2 => (Ξ.1 1 1).re) :=
      Complex.continuous_re.comp ((hentry 1).comp continuous_subtype_val)
    exact continuous_const.add (c0.add c1)
  let Uopen : Set (SUN 2) := { Ξ : SUN 2 | 0 < 2 + Ξ.1.trace.re }
  have hU_open : IsOpen Uopen := isOpen_lt continuous_const htr_cont
  have hcont_on : ContinuousOn su2GeodesicMidpoint Uopen := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : Uopen => (su2GeodesicMidpoint x.1).1)
    have hpt : (fun x : Uopen => (su2GeodesicMidpoint x.1).1) =
        fun x : Uopen =>
          (((Real.sqrt (2 + x.1.1.trace.re))⁻¹ : ℝ) : ℂ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) + x.1.1) := by
      funext ⟨Ξ, hΞ⟩
      have hnot : ¬(2 + Ξ.1.trace.re ≤ 0) := not_le_of_gt hΞ
      simp [su2GeodesicMidpoint, hnot]
    rw [hpt]
    have hpos_sub : ∀ x : Uopen, Real.sqrt (2 + x.1.1.trace.re) ≠ 0 :=
      fun ⟨Ξ, hΞ⟩ => ne_of_gt (Real.sqrt_pos.mpr hΞ)
    have hcoef_cont : Continuous (fun x : Uopen =>
        (((Real.sqrt (2 + x.1.1.trace.re))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((Real.continuous_sqrt.comp (htr_cont.comp continuous_subtype_val)).inv₀ hpos_sub))
    exact hcoef_cont.smul (continuous_const.add (continuous_subtype_val.comp continuous_subtype_val))
  refine measurable_of_isOpen fun V hV => ?_
  have hsplit : su2GeodesicMidpoint ⁻¹' V =
      (Uopen ∩ su2GeodesicMidpoint ⁻¹' V) ∪ (Uopenᶜ ∩ su2GeodesicMidpoint ⁻¹' V) := by
    ext Ξ
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · exact (hcont_on.isOpen_inter_preimage hU_open hV).measurableSet
  · by_cases h1 : (1 : SUN 2) ∈ V
    · have heq : Uopenᶜ ∩ su2GeodesicMidpoint ⁻¹' V = Uopenᶜ := by
        ext Ξ
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, and_iff_left_iff_imp]
        intro hnot
        have hle : 2 + Ξ.1.trace.re ≤ 0 := not_lt.mp hnot
        simpa [su2GeodesicMidpoint, hle] using h1
      rw [heq]
      exact hU_open.isClosed_compl.measurableSet
    · have heq : Uopenᶜ ∩ su2GeodesicMidpoint ⁻¹' V = ∅ := by
        ext Ξ
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hnot
        have hle : 2 + Ξ.1.trace.re ≤ 0 := not_lt.mp hnot
        simpa [su2GeodesicMidpoint, hle] using h1
      rw [heq]
      exact MeasurableSet.empty

/-- **Global `SU(2)` Adjoint Conjugation Equivariance of `su2GeodesicMidpoint`** (valid at every
point of `SUN 2`, including the antipodal element `su2NegOne = -I₂`). -/
theorem su2GeodesicMidpoint_conj (g Ξ : SUN 2) :
    su2GeodesicMidpoint (g * Ξ * g⁻¹) = g * su2GeodesicMidpoint Ξ * g⁻¹ := by
  have htr : (g * Ξ * g⁻¹).1.trace = Ξ.1.trace := by
    change (g.1 * Ξ.1 * (g⁻¹).1).trace = Ξ.1.trace
    rw [Matrix.trace_mul_cycle]
    have hinv : (g⁻¹ * g).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [inv_mul_cancel]; rfl
    change ((g⁻¹ * g).1 * Ξ.1).trace = Ξ.1.trace
    rw [hinv, Matrix.one_mul]
  have htr_re : (g * Ξ * g⁻¹).1.trace.re = Ξ.1.trace.re := congrArg Complex.re htr
  ext1
  unfold su2GeodesicMidpoint
  by_cases h : 2 + Ξ.1.trace.re ≤ 0
  · have hg : 2 + (g * Ξ * g⁻¹).1.trace.re ≤ 0 := by rwa [htr_re]
    simp only [h, hg, ↓reduceDIte]
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = (g * 1 * g⁻¹).1
    rw [mul_one, mul_inv_cancel]
    rfl
  · simp only [h, htr_re, ↓reduceDIte]
    change (((Real.sqrt (2 + Ξ.1.trace.re))⁻¹ : ℝ) : ℂ) • (1 + (g.1 * Ξ.1 * (g⁻¹).1)) =
      g.1 * ((((Real.sqrt (2 + Ξ.1.trace.re))⁻¹ : ℝ) : ℂ) • (1 + Ξ.1)) * (g⁻¹).1
    have hginv : g.1 * (g⁻¹).1 = 1 := by
      change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hginv]

/-- **Exact Geodesic Square-Root Property on `SUN 2 \ {-I₂}`**:
for every `Ξ ≠ su2NegOne`, `(su2GeodesicMidpoint Ξ) * (su2GeodesicMidpoint Ξ) = Ξ`. -/
theorem su2GeodesicMidpoint_sq {Ξ : SUN 2} (hΞ : Ξ ≠ su2NegOne) :
    su2GeodesicMidpoint Ξ * su2GeodesicMidpoint Ξ = Ξ := by
  have hnot : ¬(2 + Ξ.1.trace.re ≤ 0) :=
    fun hle => hΞ ((su2_two_add_re_trace_le_zero_iff Ξ).mp hle)
  have hpos : 0 < 2 + Ξ.1.trace.re := lt_of_not_ge hnot
  set s : ℝ := Real.sqrt (2 + Ξ.1.trace.re)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_neR : s ≠ 0 := ne_of_gt hs_pos
  have hsq : s ^ 2 = 2 + Ξ.1.trace.re := Real.sq_sqrt hpos.le
  have hcoeffR : s⁻¹ * (s⁻¹ * (2 + Ξ.1.trace.re)) = 1 := by
    rw [← hsq]; field_simp [hs_neR]
  ext1
  have hmid_mat : (su2GeodesicMidpoint Ξ).1 =
      (((s⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Ξ.1)) := by
    unfold su2GeodesicMidpoint; simp only [hnot, ↓reduceDIte]; rfl
  change (su2GeodesicMidpoint Ξ).1 * (su2GeodesicMidpoint Ξ).1 = Ξ.1
  rw [hmid_mat]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, su2_sq_one_add Ξ]
  have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * ((2 + Ξ.1.trace.re : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hcoeffR
  rw [hcoeff, one_smul]

/-! ## Section 3: Periodic 4D 1-Axis Block-Spin Coarse-Detail Fubini Factorization -/

/-- Coarse 4D periodic torus dimensions obtained by replacing `L μ₀` (`= 2 * M`) with `M`. -/
def halveAxisDim (L : Fin 4 → ℕ) (μ₀ : Fin 4) (M : ℕ) : Fin 4 → ℕ :=
  Function.update L μ₀ M

instance instNeZeroHalveAxisDim {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (μ : Fin 4) :
    NeZero (halveAxisDim L μ₀ M μ) := by
  by_cases h : μ = μ₀
  · subst h; simp only [halveAxisDim, Function.update_self]; infer_instance
  · simp only [halveAxisDim, Function.update_of_ne h]; infer_instance

/-- Coarse links transverse to the decimated axis `μ₀`. -/
abbrev TransverseCoarseLink (L : Fin 4 → ℕ) (μ₀ : Fin 4) (M : ℕ) :=
  { e : Link4D (halveAxisDim L μ₀ M) // e.2 ≠ μ₀ }

/-- Product Haar probability measure on transverse 1-axis detail fibers. -/
noncomputable def transverseDetailHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] :
    Measure (TransverseCoarseLink L μ₀ M → SUN N) :=
  Measure.pi fun _ : TransverseCoarseLink L μ₀ M => sunHaar N

instance instIsProbabilityMeasureTransverseDetailHaar (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (transverseDetailHaar N L μ₀ M) := by
  unfold transverseDetailHaar; infer_instance

/-- Project a fine 4D site `x : Site4D L` to its coarse block site by halving coordinate `μ₀`. -/
def projectCoarseSite {L : Fin 4 → ℕ} (μ₀ : Fin 4) (M : ℕ) (x : Site4D L) :
    Site4D (halveAxisDim L μ₀ M) :=
  fun ν =>
    if ν = μ₀ then (((x μ₀).val / 2 : ℕ) : ZMod (halveAxisDim L μ₀ M ν))
    else ((x ν).val : ZMod (halveAxisDim L μ₀ M ν))

/-- Lift a coarse site `y` to the even fine slice `2 * (y μ₀).val` along `μ₀`. -/
def liftCoarseEvenSite {L : Fin 4 → ℕ} (μ₀ : Fin 4) (M : ℕ)
    (y : Site4D (halveAxisDim L μ₀ M)) : Site4D L :=
  fun ν =>
    if ν = μ₀ then (((2 * (y μ₀).val : ℕ) : ZMod (L ν)))
    else ((y ν).val : ZMod (L ν))

/-- Lift a coarse site `y` to the odd fine slice `2 * (y μ₀).val + 1` along `μ₀`. -/
def liftCoarseOddSite {L : Fin 4 → ℕ} (μ₀ : Fin 4) (M : ℕ)
    (y : Site4D (halveAxisDim L μ₀ M)) : Site4D L :=
  fun ν =>
    if ν = μ₀ then (((2 * (y μ₀).val + 1 : ℕ) : ZMod (L ν)))
    else ((y ν).val : ZMod (L ν))

private theorem val_liftCoarseEvenSite_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (halveAxisDim L μ₀ M)) :
    ((liftCoarseEvenSite μ₀ M y) μ₀).val = 2 * (y μ₀).val := by
  have hy_lt : (y μ₀).val < M := by
    simpa [halveAxisDim] using ZMod.val_lt (y μ₀)
  simp only [liftCoarseEvenSite, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by omega)

private theorem val_liftCoarseOddSite_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (halveAxisDim L μ₀ M)) :
    ((liftCoarseOddSite μ₀ M y) μ₀).val = 2 * (y μ₀).val + 1 := by
  have hy_lt : (y μ₀).val < M := by
    simpa [halveAxisDim] using ZMod.val_lt (y μ₀)
  simp only [liftCoarseOddSite, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by omega)

private theorem projectCoarseSite_liftEven {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (halveAxisDim L μ₀ M)) :
    projectCoarseSite μ₀ M (liftCoarseEvenSite μ₀ M y) = y := by
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [projectCoarseSite, ↓reduceIte]
    rw [val_liftCoarseEvenSite_self heven y]
    have hdiv : 2 * (y ν).val / 2 = (y ν).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  · simp only [projectCoarseSite, liftCoarseEvenSite, hν, ↓reduceIte]
    have hy_lt : (y ν).val < L ν := by
      simpa [halveAxisDim, Function.update_of_ne hν] using ZMod.val_lt (y ν)
    rw [ZMod.val_natCast_of_lt hy_lt, ZMod.natCast_zmod_val]

private theorem projectCoarseSite_liftOdd {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (y : Site4D (halveAxisDim L μ₀ M)) :
    projectCoarseSite μ₀ M (liftCoarseOddSite μ₀ M y) = y := by
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [projectCoarseSite, ↓reduceIte]
    rw [val_liftCoarseOddSite_self heven y]
    have hdiv : (2 * (y ν).val + 1) / 2 = (y ν).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  · simp only [projectCoarseSite, liftCoarseOddSite, hν, ↓reduceIte]
    have hy_lt : (y ν).val < L ν := by
      simpa [halveAxisDim, Function.update_of_ne hν] using ZMod.val_lt (y ν)
    rw [ZMod.val_natCast_of_lt hy_lt, ZMod.natCast_zmod_val]

private theorem liftEven_projectCoarseSite {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    {x : Site4D L} (hpar : (x μ₀).val % 2 = 0) :
    liftCoarseEvenSite μ₀ M (projectCoarseSite μ₀ M x) = x := by
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [liftCoarseEvenSite, ↓reduceIte]
    have hx_lt : (x ν).val < L ν := ZMod.val_lt (x ν)
    have hdiv_lt : (x ν).val / 2 < halveAxisDim L ν M ν := by
      simp only [halveAxisDim, Function.update_self]; omega
    have hproj_val : ((projectCoarseSite ν M x) ν).val = (x ν).val / 2 := by
      simp only [projectCoarseSite, ↓reduceIte]
      exact ZMod.val_natCast_of_lt hdiv_lt
    rw [hproj_val, show 2 * ((x ν).val / 2) = (x ν).val by omega, ZMod.natCast_zmod_val]
  · simp only [liftCoarseEvenSite, hν, ↓reduceIte]
    have hx_lt : (x ν).val < halveAxisDim L μ₀ M ν := by
      simpa [halveAxisDim, Function.update_of_ne hν] using ZMod.val_lt (x ν)
    have hproj_val : ((projectCoarseSite μ₀ M x) ν).val = (x ν).val := by
      simp only [projectCoarseSite, hν, ↓reduceIte]
      exact ZMod.val_natCast_of_lt hx_lt
    rw [hproj_val, ZMod.natCast_zmod_val]

private theorem liftOdd_projectCoarseSite {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    {x : Site4D L} (hpar : ¬((x μ₀).val % 2 = 0)) :
    liftCoarseOddSite μ₀ M (projectCoarseSite μ₀ M x) = x := by
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [liftCoarseOddSite, ↓reduceIte]
    have hx_lt : (x ν).val < L ν := ZMod.val_lt (x ν)
    have hdiv_lt : (x ν).val / 2 < halveAxisDim L ν M ν := by
      simp only [halveAxisDim, Function.update_self]; omega
    have hproj_val : ((projectCoarseSite ν M x) ν).val = (x ν).val / 2 := by
      simp only [projectCoarseSite, ↓reduceIte]
      exact ZMod.val_natCast_of_lt hdiv_lt
    rw [hproj_val, show 2 * ((x ν).val / 2) + 1 = (x ν).val by omega, ZMod.natCast_zmod_val]
  · simp only [liftCoarseOddSite, hν, ↓reduceIte]
    have hx_lt : (x ν).val < halveAxisDim L μ₀ M ν := by
      simpa [halveAxisDim, Function.update_of_ne hν] using ZMod.val_lt (x ν)
    have hproj_val : ((projectCoarseSite μ₀ M x) ν).val = (x ν).val := by
      simp only [projectCoarseSite, hν, ↓reduceIte]
      exact ZMod.val_natCast_of_lt hx_lt
    rw [hproj_val, ZMod.natCast_zmod_val]

private theorem projectCoarseSite_shiftSite_even {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    {x : Site4D L} (hpar : (x μ₀).val % 2 = 0) :
    projectCoarseSite μ₀ M (shiftSite x μ₀) = projectCoarseSite μ₀ M x := by
  have hx_lt : (x μ₀).val < L μ₀ := ZMod.val_lt (x μ₀)
  have hlt1 : (x μ₀).val + 1 < L μ₀ := by omega
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [projectCoarseSite, ↓reduceIte, val_shiftSite_self_of_lt hlt1]
    congr 1; omega
  · simp [projectCoarseSite, hν, shiftSite]

private theorem projectCoarseSite_shiftSite_odd {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    {x : Site4D L} (hpar : ¬((x μ₀).val % 2 = 0)) :
    projectCoarseSite μ₀ M (shiftSite x μ₀) =
      shiftSite (projectCoarseSite μ₀ M x) μ₀ := by
  have hx_lt : (x μ₀).val < L μ₀ := ZMod.val_lt (x μ₀)
  ext ν
  by_cases hν : ν = μ₀
  · subst hν
    simp only [projectCoarseSite, shiftSite, Function.update_self, ↓reduceIte]
    by_cases hwrap : (x ν).val + 1 < L ν
    · have hsh_val : (x ν + 1).val = (x ν).val + 1 := by
        have hcast : x ν + 1 = (((x ν).val + 1 : ℕ) : ZMod (L ν)) := by simp
        rw [hcast, ZMod.val_natCast_of_lt hwrap]
      rw [hsh_val, show ((x ν).val + 1) / 2 = (x ν).val / 2 + 1 by omega]
      push_cast; rfl
    · have htop : (x ν).val + 1 = L ν := by omega
      have hsh_zero : x ν + 1 = 0 := by
        have hcast : x ν + 1 = (((x ν).val + 1 : ℕ) : ZMod (L ν)) := by simp
        rw [hcast, htop, ZMod.natCast_self]
      rw [hsh_zero, ZMod.val_zero, Nat.cast_zero]
      have hq : (x ν).val / 2 + 1 = halveAxisDim L ν M ν := by
        simp only [halveAxisDim, Function.update_self]; omega
      have hcastM : ((((x ν).val / 2 : ℕ) : ZMod (halveAxisDim L ν M ν)) + 1) =
          ((halveAxisDim L ν M ν : ℕ) : ZMod (halveAxisDim L ν M ν)) := by
        rw [← hq]; push_cast; rfl
      rw [hcastM, ZMod.natCast_self]
  · simp [projectCoarseSite, hν, shiftSite]

private theorem projectCoarseSite_shiftSite_trans {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ μ : Fin 4} (hμ : μ ≠ μ₀) (M : ℕ) [NeZero M] (x : Site4D L) :
    projectCoarseSite μ₀ M (shiftSite x μ) =
      shiftSite (projectCoarseSite μ₀ M x) μ := by
  ext ν
  by_cases hν₀ : ν = μ₀
  · subst hν₀
    simp [projectCoarseSite, shiftSite, Function.update_of_ne (Ne.symm hμ)]
  · by_cases hνμ : ν = μ
    · subst hνμ
      simp only [projectCoarseSite, hν₀, ↓reduceIte, shiftSite, Function.update_self]
      have hmod : halveAxisDim L μ₀ M ν = L ν := by simp [halveAxisDim, Function.update_of_ne hν₀]
      -- Both sides live in `ZMod (halveAxisDim L μ₀ M ν)` where modulus equals `L ν`!
      have hcast_eq : ∀ z : ZMod (L ν),
          ((z + 1).val : ZMod (halveAxisDim L μ₀ M ν)) =
            (z.val : ZMod (halveAxisDim L μ₀ M ν)) + 1 := by
        intro z
        by_cases hw : z.val + 1 < L ν
        · have hv : (z + 1).val = z.val + 1 := by
            have hc : z + 1 = (((z.val + 1 : ℕ) : ZMod (L ν))) := by simp
            rw [hc, ZMod.val_natCast_of_lt hw]
          rw [hv]; push_cast; rfl
        · have htop : z.val + 1 = L ν := by have := ZMod.val_lt z; omega
          have hz0 : z + 1 = 0 := by
            have hc : z + 1 = (((z.val + 1 : ℕ) : ZMod (L ν))) := by simp
            rw [hc, htop, ZMod.natCast_self]
          rw [hz0, ZMod.val_zero, Nat.cast_zero]
          have h1 : ((z.val : ZMod (halveAxisDim L μ₀ M ν)) + 1) =
              (((z.val + 1 : ℕ) : ZMod (halveAxisDim L μ₀ M ν))) := by push_cast; rfl
          rw [h1, htop, ← hmod, ZMod.natCast_self]
      exact hcast_eq (x ν)
    · simp [projectCoarseSite, hν₀, shiftSite, Function.update_of_ne hνμ]

/-- Base chord predicate on `ChordLinkSub (evenIntraPairForest L μ₀)`: holds on odd longitudinal
chords (`μ = μ₀`) and even transverse wires (`μ ≠ μ₀`, `(x μ₀).val % 2 = 0`). -/
def IsBaseAxisChord {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (μ₀ : Fin 4)
    (ec : ChordLinkSub (evenIntraPairForest L μ₀)) : Prop :=
  ec.1.2 = μ₀ ∨ (ec.1.1 μ₀).val % 2 = 0

instance instDecidablePredIsBaseAxisChord {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (μ₀ : Fin 4) :
    DecidablePred (IsBaseAxisChord (L := L) μ₀) := by
  intro ec; unfold IsBaseAxisChord; infer_instance

/-- Equivalence between coarse 4D links and base chords outside `evenIntraPairForest L μ₀`. -/
def baseAxisChordEquiv {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M) :
    Link4D (halveAxisDim L μ₀ M) ≃
      { ec : ChordLinkSub (evenIntraPairForest L μ₀) // IsBaseAxisChord μ₀ ec } where
  toFun e :=
    if hμ : e.2 = μ₀ then
      ⟨⟨(liftCoarseOddSite μ₀ M e.1, e.2), by
        simp only [InForest, evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and]
        intro _
        rw [val_liftCoarseOddSite_self heven e.1]
        omega⟩, Or.inl hμ⟩
    else
      ⟨⟨(liftCoarseEvenSite μ₀ M e.1, e.2), by
        simp only [InForest, evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and]
        intro hfalse
        exact absurd hfalse hμ⟩, Or.inr (by rw [val_liftCoarseEvenSite_self heven e.1]; omega)⟩
  invFun ec := (projectCoarseSite μ₀ M ec.1.1.1, ec.1.1.2)
  left_inv := by
    rintro ⟨y, μ⟩
    by_cases hμ : μ = μ₀
    · simp [hμ, projectCoarseSite_liftOdd heven y]
    · simp [hμ, projectCoarseSite_liftEven heven y]
  right_inv := by
    rintro ⟨⟨⟨x, μ⟩, hnot⟩, hbase⟩
    ext1; ext1
    dsimp only at hnot hbase ⊢
    by_cases hμ : μ = μ₀
    · subst hμ
      have hodd : ¬((x μ).val % 2 = 0) := by
        intro hev
        exact hnot (by simp [InForest, evenIntraPairForest, hev])
      simp [liftOdd_projectCoarseSite heven hodd]
    · rcases hbase with hfalse | hev
      · exact absurd hfalse hμ
      · simp [hμ, liftEven_projectCoarseSite heven hev]

/-- Equivalence between transverse coarse links and odd transverse detail chords. -/
def oddTransChordEquiv {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M) :
    TransverseCoarseLink L μ₀ M ≃
      { ec : ChordLinkSub (evenIntraPairForest L μ₀) // ¬IsBaseAxisChord μ₀ ec } where
  toFun et :=
    ⟨⟨(liftCoarseOddSite μ₀ M et.1.1, et.1.2), by
      simp only [InForest, evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and]
      intro hfalse
      exact absurd hfalse et.2⟩, by
      simp only [IsBaseAxisChord, not_or]
      refine ⟨et.2, ?_⟩
      rw [val_liftCoarseOddSite_self heven et.1.1]
      omega⟩
  invFun ec :=
    ⟨(projectCoarseSite μ₀ M ec.1.1.1, ec.1.1.2), fun hμ => ec.2 (Or.inl hμ)⟩
  left_inv := by
    rintro ⟨⟨y, μ⟩, hμ⟩
    ext1
    simp [projectCoarseSite_liftOdd heven y]
  right_inv := by
    rintro ⟨⟨⟨x, μ⟩, hnot⟩, hnb⟩
    ext1; ext1
    simp only [IsBaseAxisChord, not_or] at hnb
    dsimp only at hnb ⊢
    simp [liftOdd_projectCoarseSite heven hnb.2]

/-- Reconstruct the surviving chord configuration outside `evenIntraPairForest L μ₀` from a coarse
4D configuration `V` and transverse balanced-tube detail variables `Ξ`. -/
def reconstructAxisChordCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : SUN N → SUN N) (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (V : GaugeConfig N (halveAxisDim L μ₀ M))
    (Ξ : TransverseCoarseLink L μ₀ M → SUN N) :
    ChordLinkSub (evenIntraPairForest L μ₀) → SUN N :=
  fun ec =>
    let y := projectCoarseSite μ₀ M ec.1.1
    if hμ : ec.1.2 = μ₀ then
      V (y, μ₀)
    else if (ec.1.1 μ₀).val % 2 = 0 then
      (φ (Ξ ⟨(y, ec.1.2), hμ⟩))⁻¹ * V (y, ec.1.2)
    else
      Ξ ⟨(y, ec.1.2), hμ⟩ * ((φ (Ξ ⟨(y, ec.1.2), hμ⟩))⁻¹ * V (y, ec.1.2))

/-- Full fine 4D gauge configuration reconstructed from `(V, Ξ)` with intra-pair forest links `1`. -/
def reconstructPeriodicAxisCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : SUN N → SUN N) (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (V : GaugeConfig N (halveAxisDim L μ₀ M))
    (Ξ : TransverseCoarseLink L μ₀ M → SUN N) : GaugeConfig N L :=
  forestChordEmbed (evenIntraPairForest L μ₀) (reconstructAxisChordCfg φ μ₀ M V Ξ)

/-- Coarse balancing factor on `Link4D (halveAxisDim L μ₀ M)`: identity on longitudinal links
`e.2 = μ₀` and `φ (Ξ ⟨e, hμ⟩)` on transverse links `e.2 ≠ μ₀`. -/
def axisBalanceFactor {N : ℕ} {L : Fin 4 → ℕ} (φ : SUN N → SUN N) (μ₀ : Fin 4) (M : ℕ)
    (Ξ : TransverseCoarseLink L μ₀ M → SUN N)
    (e : Link4D (halveAxisDim L μ₀ M)) : SUN N :=
  if hμ : e.2 = μ₀ then 1 else φ (Ξ ⟨e, hμ⟩)

theorem measurable_axisBalanceFactor {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : SUN N → SUN N) (hφ : Measurable φ) (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (e : Link4D (halveAxisDim L μ₀ M)) :
    Measurable (fun Ξ : TransverseCoarseLink L μ₀ M → SUN N => axisBalanceFactor φ μ₀ M Ξ e) := by
  by_cases hμ : e.2 = μ₀
  · simp only [axisBalanceFactor, hμ, ↓reduceDIte]; exact measurable_const
  · simp only [axisBalanceFactor, hμ, ↓reduceDIte]
    exact hφ.comp (measurable_pi_apply (⟨e, hμ⟩ : TransverseCoarseLink L μ₀ M))

/-- Measurable equivalence identifying `(V, Ξ)` on `GaugeConfig N (halveAxisDim L μ₀ M) ×
(TransverseCoarseLink L μ₀ M → SUN N)` with the surviving chord configuration outside
`evenIntraPairForest L μ₀`, built directly by composing `indexedBalancedTubeEquiv` with the
chord-partition equivalences. -/
noncomputable def reconstructAxisChordEquiv {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hφ : Measurable φ) :
    (GaugeConfig N (halveAxisDim L μ₀ M) × (TransverseCoarseLink L μ₀ M → SUN N)) ≃ᵐ
      (ChordLinkSub (evenIntraPairForest L μ₀) → SUN N) :=
  (indexedBalancedTubeEquiv
    (Subtype.val : TransverseCoarseLink L μ₀ M → Link4D (halveAxisDim L μ₀ M))
    (axisBalanceFactor φ μ₀ M)
    (measurable_axisBalanceFactor φ hφ μ₀ M)).trans
    (((MeasurableEquiv.piCongrLeft (fun _ => SUN N) (baseAxisChordEquiv heven)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (oddTransChordEquiv heven))).trans
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : ChordLinkSub (evenIntraPairForest L μ₀) => SUN N) (IsBaseAxisChord μ₀)).symm)

@[simp]
theorem reconstructAxisChordEquiv_apply {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hφ : Measurable φ)
    (p : GaugeConfig N (halveAxisDim L μ₀ M) × (TransverseCoarseLink L μ₀ M → SUN N)) :
    reconstructAxisChordEquiv heven φ hφ p = reconstructAxisChordCfg φ μ₀ M p.1 p.2 := by
  rcases p with ⟨V, Ξ⟩
  funext ec
  simp only [reconstructAxisChordEquiv, MeasurableEquiv.trans_apply,
    indexedBalancedTubeEquiv_apply, MeasurableEquiv.prodCongr]
  dsimp only [MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk]
  by_cases hb : IsBaseAxisChord μ₀ ec
  · rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
      (fun _ : ChordLinkSub (evenIntraPairForest L μ₀) => SUN N) (IsBaseAxisChord μ₀) _ hb]
    simp only [Equiv.prodCongr_apply, Prod.map_fst]
    have h2 : (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (baseAxisChordEquiv heven)).toEquiv
        (fun e => (axisBalanceFactor φ μ₀ M Ξ e)⁻¹ * V e) ⟨ec, hb⟩ =
        (fun e => (axisBalanceFactor φ μ₀ M Ξ e)⁻¹ * V e)
          ((baseAxisChordEquiv heven).symm ⟨ec, hb⟩) := by
      change (Equiv.piCongrLeft (fun _ => SUN N) (baseAxisChordEquiv heven)) _ ⟨ec, hb⟩ = _
      simp [Equiv.piCongrLeft_apply]
    rw [h2]
    dsimp only [baseAxisChordEquiv, Equiv.coe_fn_symm_mk, axisBalanceFactor,
      reconstructAxisChordCfg]
    by_cases hμ : ec.1.2 = μ₀
    · simp [hμ]
    · rcases hb with hfalse | hev
      · exact absurd hfalse hμ
      · simp [hμ, hev]
  · rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
      (fun _ : ChordLinkSub (evenIntraPairForest L μ₀) => SUN N) (IsBaseAxisChord μ₀) _ hb]
    simp only [Equiv.prodCongr_apply, Prod.map_snd]
    have h2 : (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (oddTransChordEquiv heven)).toEquiv
        (fun et : TransverseCoarseLink L μ₀ M =>
          Ξ et * ((axisBalanceFactor φ μ₀ M Ξ et.1)⁻¹ * V et.1)) ⟨ec, hb⟩ =
        (fun et : TransverseCoarseLink L μ₀ M =>
          Ξ et * ((axisBalanceFactor φ μ₀ M Ξ et.1)⁻¹ * V et.1))
          ((oddTransChordEquiv heven).symm ⟨ec, hb⟩) := by
      change (Equiv.piCongrLeft (fun _ => SUN N) (oddTransChordEquiv heven)) _ ⟨ec, hb⟩ = _
      simp [Equiv.piCongrLeft_apply]
    rw [h2]
    simp only [IsBaseAxisChord, not_or] at hb
    dsimp only [oddTransChordEquiv, Equiv.coe_fn_symm_mk, axisBalanceFactor,
      reconstructAxisChordCfg]
    simp [hb.1, hb.2]

theorem measurePreserving_reconstructAxisChordEquiv {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hφ : Measurable φ) :
    MeasurePreserving
      (reconstructAxisChordEquiv (N := N) heven φ hφ)
      ((configHaar N (halveAxisDim L μ₀ M)).prod (transverseDetailHaar N L μ₀ M))
      (chordHaar N (evenIntraPairForest L μ₀)) := by
  let Tfor := evenIntraPairForest L μ₀
  have hmpTube := measurePreserving_indexedBalancedTubeEquiv
    (Subtype.val : TransverseCoarseLink L μ₀ M → Link4D (halveAxisDim L μ₀ M))
    (axisBalanceFactor φ μ₀ M)
    (measurable_axisBalanceFactor φ hφ μ₀ M)
  have hmpBase : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (baseAxisChordEquiv heven))
      (configHaar N (halveAxisDim L μ₀ M))
      (Measure.pi fun _ : { ec : ChordLinkSub Tfor // IsBaseAxisChord μ₀ ec } => sunHaar N) :=
    measurePreserving_piCongrLeft (fun _ => sunHaar N) (baseAxisChordEquiv heven)
  have hmpOdd : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (oddTransChordEquiv heven))
      (transverseDetailHaar N L μ₀ M)
      (Measure.pi fun _ : { ec : ChordLinkSub Tfor // ¬IsBaseAxisChord μ₀ ec } => sunHaar N) :=
    measurePreserving_piCongrLeft (fun _ => sunHaar N) (oddTransChordEquiv heven)
  have hmpSplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ChordLinkSub Tfor => SUN N)
        (IsBaseAxisChord μ₀))
      (chordHaar N Tfor)
      ((Measure.pi fun _ : { ec : ChordLinkSub Tfor // IsBaseAxisChord μ₀ ec } => sunHaar N).prod
        (Measure.pi fun _ : { ec : ChordLinkSub Tfor // ¬IsBaseAxisChord μ₀ ec } => sunHaar N)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => sunHaar N) (IsBaseAxisChord μ₀)
  exact hmpTube.trans ((hmpBase.prod hmpOdd).trans hmpSplit.symm)

/-- Integrated 1-axis coarse effective Boltzmann weight on `GaugeConfig N (halveAxisDim L μ₀ M)`. -/
noncomputable def periodicAxisCoarseWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : SUN N → SUN N) (μ₀ : Fin 4) (M : ℕ) [NeZero M] (β : ℝ)
    (V : GaugeConfig N (halveAxisDim L μ₀ M)) : ℝ :=
  ∫ Ξ : TransverseCoarseLink L μ₀ M → SUN N,
    boltzmannWeight β (reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
    ∂(transverseDetailHaar N L μ₀ M)

/-- **Exact 1-Axis Periodic Block-Spin Partition-Function Fubini Identity**:
For any measurable balancing map `φ : SUN N → SUN N` and even side `L μ₀ = 2 * M`,
`partitionFunction N L β` equals the coarse product-Haar integral of `periodicAxisCoarseWeight`. -/
theorem partitionFunction_eq_coarseAxisIntegral
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hφ : Measurable φ) (β : ℝ) :
    partitionFunction N L β =
      ∫ V : GaugeConfig N (halveAxisDim L μ₀ M),
        periodicAxisCoarseWeight φ μ₀ M β V
        ∂(configHaar N (halveAxisDim L μ₀ M)) := by
  rw [partitionFunction_eq_chordHaar_integral N L (isRankedForest_evenIntraPairForest heven) β]
  have hmp := measurePreserving_reconstructAxisChordEquiv (N := N) heven φ hφ
  have hB_int : Integrable
      (fun uC : ChordLinkSub (evenIntraPairForest L μ₀) → SUN N =>
        boltzmannWeight β (forestChordEmbed (evenIntraPairForest L μ₀) uC))
      (chordHaar N (evenIntraPairForest L μ₀)) :=
    ((continuous_boltzmannWeight β).comp
      (continuous_forestChordEmbed (evenIntraPairForest L μ₀))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod_int := hmp.integrable_comp_of_integrable hB_int
  rw [← hmp.integral_comp' (fun uC =>
    boltzmannWeight β (forestChordEmbed (evenIntraPairForest L μ₀) uC))]
  simpa only [Function.comp_def, reconstructAxisChordEquiv_apply, reconstructPeriodicAxisCfg,
    periodicAxisCoarseWeight] using integral_prod _ hprod_int

theorem measurable_reconstructPeriodicAxisCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : SUN N → SUN N) (hφ : Measurable φ) (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (V : GaugeConfig N (halveAxisDim L μ₀ M)) :
    Measurable (fun Ξ : TransverseCoarseLink L μ₀ M → SUN N =>
      reconstructPeriodicAxisCfg φ μ₀ M V Ξ) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ evenIntraPairForest L μ₀
  · simp only [reconstructPeriodicAxisCfg, forestChordEmbed_mem _ _ h]
    exact measurable_const
  · simp only [reconstructPeriodicAxisCfg, forestChordEmbed_notMem _ _ h,
      reconstructAxisChordCfg]
    by_cases hμ : e.2 = μ₀
    · simp only [hμ, ↓reduceDIte]; exact measurable_const
    · simp only [hμ, ↓reduceDIte]
      let et : TransverseCoarseLink L μ₀ M := ⟨(projectCoarseSite μ₀ M e.1, e.2), hμ⟩
      by_cases hp : (e.1 μ₀).val % 2 = 0
      · simp only [hp, ↓reduceIte]
        exact ((hφ.comp (measurable_pi_apply et)).inv).mul measurable_const
      · simp only [hp, ↓reduceIte]
        exact (measurable_pi_apply et).mul
          (((hφ.comp (measurable_pi_apply et)).inv).mul measurable_const)

theorem periodicAxisCoarseWeight_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M]
    (φ : SUN N → SUN N) (hφ : Measurable φ) (β : ℝ)
    (V : GaugeConfig N (halveAxisDim L μ₀ M)) :
    0 < periodicAxisCoarseWeight φ μ₀ M β V := by
  set c : ℝ := Real.exp (- (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))))
  have hc_pos : 0 < c := Real.exp_pos _
  have hrec_meas := measurable_reconstructPeriodicAxisCfg φ hφ μ₀ M V
  have hint : Integrable (fun Ξ : TransverseCoarseLink L μ₀ M → SUN N =>
      boltzmannWeight β (reconstructPeriodicAxisCfg φ μ₀ M V Ξ))
      (transverseDetailHaar N L μ₀ M) :=
    Integrable.of_bound ((continuous_boltzmannWeight β).measurable.comp hrec_meas).aestronglyMeasurable
      (Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))))
      (Filter.Eventually.of_forall fun Ξ => by
        rw [Real.norm_eq_abs, abs_of_pos (boltzmannWeight_pos β _)]
        exact boltzmannWeight_le_exp β _)
  have hc_int : (∫ _Ξ : TransverseCoarseLink L μ₀ M → SUN N, c
      ∂(transverseDetailHaar N L μ₀ M)) = c := by
    simp [Measure.real, measure_univ]
  have hle : c ≤ periodicAxisCoarseWeight φ μ₀ M β V := by
    rw [← hc_int]
    unfold periodicAxisCoarseWeight
    exact integral_mono (integrable_const c) hint fun Ξ => exp_neg_le_boltzmannWeight β _
  exact lt_of_lt_of_le hc_pos hle

/-- **Exact Coarse 4D Local `SU(N)` Gauge Invariance of `periodicAxisCoarseWeight`**:
Whenever `φ : SUN N → SUN N` is conjugation-equivariant, integrating out the balanced-tube
detail fibers preserves exact local `SU(N)` gauge invariance on the coarse 4D torus. -/
theorem periodicAxisCoarseWeight_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hconj : ∀ g Ξ : SUN N, φ (g * Ξ * g⁻¹) = g * φ Ξ * g⁻¹)
    (β : ℝ) (gc : Site4D (halveAxisDim L μ₀ M) → SUN N)
    (V : GaugeConfig N (halveAxisDim L μ₀ M)) :
    periodicAxisCoarseWeight φ μ₀ M β (gaugeTransform gc V) =
      periodicAxisCoarseWeight φ μ₀ M β V := by
  let gf : Site4D L → SUN N := fun x => gc (projectCoarseSite μ₀ M x)
  let eqΞ := leftRightMulPiEquiv
    (fun et : TransverseCoarseLink L μ₀ M => gc et.1.1)
    (fun et : TransverseCoarseLink L μ₀ M => (gc et.1.1)⁻¹)
  have hmpΞ : MeasurePreserving eqΞ
      (transverseDetailHaar N L μ₀ M) (transverseDetailHaar N L μ₀ M) := by
    unfold transverseDetailHaar
    exact measurePreserving_leftRightMulPiEquiv _ _
  have hrec_eq : ∀ Ξ : TransverseCoarseLink L μ₀ M → SUN N,
      gaugeTransform gf (reconstructPeriodicAxisCfg φ μ₀ M V Ξ) =
        reconstructPeriodicAxisCfg φ μ₀ M (gaugeTransform gc V) (eqΞ Ξ) := by
    intro Ξ
    funext ⟨x, μ⟩
    by_cases hfor : (x, μ) ∈ evenIntraPairForest L μ₀
    · unfold gaugeTransform reconstructPeriodicAxisCfg
      rw [forestChordEmbed_mem _ _ hfor, forestChordEmbed_mem _ _ hfor]
      simp only [evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and] at hfor
      rcases hfor with ⟨rfl, hpar⟩
      dsimp only [gf]
      rw [projectCoarseSite_shiftSite_even heven hpar]
      group
    · unfold gaugeTransform reconstructPeriodicAxisCfg
      rw [forestChordEmbed_notMem _ _ hfor, forestChordEmbed_notMem _ _ hfor]
      dsimp only [reconstructAxisChordCfg, gf, eqΞ, leftRightMulPiEquiv]
      by_cases hμ : μ = μ₀
      · subst hμ
        have hodd : ¬((x μ).val % 2 = 0) := fun hev =>
          hfor (by simp [evenIntraPairForest, hev])
        simp only [↓reduceDIte, projectCoarseSite_shiftSite_odd heven hodd]
      · simp only [hμ, ↓reduceDIte, projectCoarseSite_shiftSite_trans hμ M x]
        let y := projectCoarseSite μ₀ M x
        let et : TransverseCoarseLink L μ₀ M := ⟨(y, μ), hμ⟩
        have hφ_eq : φ (gc y * Ξ et * (gc y)⁻¹) = gc y * φ (Ξ et) * (gc y)⁻¹ :=
          hconj (gc y) (Ξ et)
        by_cases hp : (x μ₀).val % 2 = 0
        · simp only [hp, ↓reduceIte]
          change gc y * ((φ (Ξ et))⁻¹ * V (y, μ)) * (gc (shiftSite y μ))⁻¹ =
            (φ (gc y * Ξ et * (gc y)⁻¹))⁻¹ * (gc y * V (y, μ) * (gc (shiftSite y μ))⁻¹)
          rw [hφ_eq]
          group
        · simp only [hp, ↓reduceIte]
          change gc y * (Ξ et * ((φ (Ξ et))⁻¹ * V (y, μ))) * (gc (shiftSite y μ))⁻¹ =
            (gc y * Ξ et * (gc y)⁻¹) *
              ((φ (gc y * Ξ et * (gc y)⁻¹))⁻¹ * (gc y * V (y, μ) * (gc (shiftSite y μ))⁻¹))
          rw [hφ_eq]
          group
  unfold periodicAxisCoarseWeight
  rw [← hmpΞ.integral_comp' (fun Ξ =>
    boltzmannWeight β (reconstructPeriodicAxisCfg φ μ₀ M (gaugeTransform gc V) Ξ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Ξ => ?_)
  dsimp only
  rw [← hrec_eq Ξ]
  unfold boltzmannWeight
  rw [wilsonAction_gaugeTransform]

/-- **Exact 1-Axis Periodic Block-Spin Expectation Identity for Any Gauge-Invariant Observable**:
For any continuous gauge-invariant observable `F : GaugeConfig N L → ℝ` on the fine 4D torus,
its Wilson expectation decomposes as a Fubini integral over coarse links `V` and balanced-tube
detail fibers `Ξ`. -/
theorem wilsonExpectation_eq_coarseAxisIntegral
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hφ : Measurable φ) (β : ℝ)
    {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U) :
    wilsonExpectation N L β F =
      (∫ V : GaugeConfig N (halveAxisDim L μ₀ M),
        (∫ Ξ : TransverseCoarseLink L μ₀ M → SUN N,
          F (reconstructPeriodicAxisCfg φ μ₀ M V Ξ) *
            boltzmannWeight β (reconstructPeriodicAxisCfg φ μ₀ M V Ξ)
          ∂(transverseDetailHaar N L μ₀ M))
        ∂(configHaar N (halveAxisDim L μ₀ M))) /
      partitionFunction N L β := by
  have hF_int : Integrable F (configHaar N L) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wilsonExpectation_eq_chordHaar N L (isRankedForest_evenIntraPairForest heven) β
    hF_int hF_gauge,
    ← partitionFunction_eq_chordHaar_integral N L (isRankedForest_evenIntraPairForest heven) β]
  congr 1
  have hmp := measurePreserving_reconstructAxisChordEquiv (N := N) heven φ hφ
  have hFB_int : Integrable
      (fun uC : ChordLinkSub (evenIntraPairForest L μ₀) → SUN N =>
        F (forestChordEmbed (evenIntraPairForest L μ₀) uC) *
          boltzmannWeight β (forestChordEmbed (evenIntraPairForest L μ₀) uC))
      (chordHaar N (evenIntraPairForest L μ₀)) :=
    ((hF_cont.mul (continuous_boltzmannWeight β)).comp
      (continuous_forestChordEmbed (evenIntraPairForest L μ₀))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod_int := hmp.integrable_comp_of_integrable hFB_int
  rw [← hmp.integral_comp' (fun uC =>
    F (forestChordEmbed (evenIntraPairForest L μ₀) uC) *
      boltzmannWeight β (forestChordEmbed (evenIntraPairForest L μ₀) uC))]
  simpa only [Function.comp_def, reconstructAxisChordEquiv_apply, reconstructPeriodicAxisCfg] using
    integral_prod _ hprod_int

/-- Coarse 2-step longitudinal link holonomy along axis `μ₀` on the fine 4D torus. -/
def coarseLongitudinalLink {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M] (U : GaugeConfig N L)
    (y : Site4D (halveAxisDim L μ₀ M)) : SUN N :=
  U (liftCoarseEvenSite μ₀ M y, μ₀) * U (liftCoarseOddSite μ₀ M y, μ₀)

/-- On any reconstructed balanced-tube configuration `reconstructPeriodicAxisCfg φ μ₀ M V Ξ`,
the 2-step longitudinal holonomy equals `V (y, μ₀)` identically (independent of `Ξ` and `φ`). -/
@[simp]
theorem coarseLongitudinalLink_reconstructPeriodicAxisCfg
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N)
    (V : GaugeConfig N (halveAxisDim L μ₀ M))
    (Ξ : TransverseCoarseLink L μ₀ M → SUN N)
    (y : Site4D (halveAxisDim L μ₀ M)) :
    coarseLongitudinalLink μ₀ M (reconstructPeriodicAxisCfg φ μ₀ M V Ξ) y = V (y, μ₀) := by
  unfold coarseLongitudinalLink reconstructPeriodicAxisCfg
  have hmem : (liftCoarseEvenSite μ₀ M y, μ₀) ∈ evenIntraPairForest L μ₀ := by
    simp only [evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [val_liftCoarseEvenSite_self heven y]
    omega
  have hnot : (liftCoarseOddSite μ₀ M y, μ₀) ∉ evenIntraPairForest L μ₀ := by
    simp only [evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    rw [val_liftCoarseOddSite_self heven y] at h
    omega
  rw [forestChordEmbed_mem _ _ hmem, forestChordEmbed_notMem _ _ hnot, one_mul]
  simp [reconstructAxisChordCfg, projectCoarseSite_liftOdd heven y]

/-- **Exact Coarse Expectation Identity for Longitudinal Observables (Polyakov / Slab Correlators)**:
For any continuous gauge-invariant fine observable of the form `U ↦ G (coarseLongitudinalLink μ₀ M U)`,
the inner detail fiber integral factors directly into `periodicAxisCoarseWeight φ μ₀ M β V`. -/
theorem wilsonExpectation_coarseLongitudinal_eq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M)
    (φ : SUN N → SUN N) (hφ : Measurable φ) (β : ℝ)
    {G : (Site4D (halveAxisDim L μ₀ M) → SUN N) → ℝ} (hG_cont : Continuous G)
    (hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      G (coarseLongitudinalLink μ₀ M (gaugeTransform g U)) = G (coarseLongitudinalLink μ₀ M U)) :
    wilsonExpectation N L β (fun U => G (coarseLongitudinalLink μ₀ M U)) =
      (∫ V : GaugeConfig N (halveAxisDim L μ₀ M),
        G (fun y => V (y, μ₀)) * periodicAxisCoarseWeight φ μ₀ M β V
        ∂(configHaar N (halveAxisDim L μ₀ M))) /
      partitionFunction N L β := by
  have hcl_cont : Continuous (coarseLongitudinalLink (N := N) (L := L) μ₀ M) :=
    continuous_pi fun y => (continuous_apply _).mul (continuous_apply _)
  rw [wilsonExpectation_eq_coarseAxisIntegral N L heven φ hφ β
    (F := fun U => G (coarseLongitudinalLink μ₀ M U)) (hG_cont.comp hcl_cont) hG_gauge]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have hconst : ∀ Ξ : TransverseCoarseLink L μ₀ M → SUN N,
      G (coarseLongitudinalLink μ₀ M (reconstructPeriodicAxisCfg φ μ₀ M V Ξ)) =
        G (fun y => V (y, μ₀)) := by
    intro Ξ
    congr 1
    funext y
    exact coarseLongitudinalLink_reconstructPeriodicAxisCfg heven φ V Ξ y
  simp_rw [hconst, integral_const_mul]
  rfl

/-- **Concrete 4D `SU(2)` Periodic 1-Axis Coarsening Theorem via `su2GeodesicMidpoint`**:
Unconditional specialization of `partitionFunction_eq_coarseAxisIntegral` and
`periodicAxisCoarseWeight_gaugeTransform` to `SU(2)` using the cutoff-free geodesic square root. -/
theorem partitionFunction_su2_eq_geodesicMidpoint_coarseAxisIntegral
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} [NeZero M] (heven : L μ₀ = 2 * M) (β : ℝ) :
    partitionFunction 2 L β =
      ∫ V : GaugeConfig 2 (halveAxisDim L μ₀ M),
        periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β V
        ∂(configHaar 2 (halveAxisDim L μ₀ M)) ∧
    ∀ (gc : Site4D (halveAxisDim L μ₀ M) → SUN 2)
      (V : GaugeConfig 2 (halveAxisDim L μ₀ M)),
      periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β (gaugeTransform gc V) =
        periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β V :=
  ⟨partitionFunction_eq_coarseAxisIntegral 2 L heven su2GeodesicMidpoint
      measurable_su2GeodesicMidpoint β,
    fun gc V => periodicAxisCoarseWeight_gaugeTransform heven su2GeodesicMidpoint
      su2GeodesicMidpoint_conj β gc V⟩

end TruthMines.Core.MeasureTheory.GaugeTheory
